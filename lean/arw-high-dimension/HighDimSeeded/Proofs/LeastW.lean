/-
Least action for the weak stabilization with killing and held sites. A legal list which
stabilizes the domain uses at every site at least as many instructions as any legal list, it
determines the final state and the instruction counts, and the sites visited by the weak
stabilization are the sites which hold an active particle at some time along this list.

The proof rests on a bookkeeping identity for lists in which every toppled site is active. At a
site, the number of particles (a sleeper counts as one) plus the number of jumps sent out equals
the initial number plus the number of retained jumps received. Moreover the site carries a sleeper
only if its last used instruction was a sleep (or it started asleep and was never toppled), and in
that situation an active state has at least two particles. Hence the state at a site depends
monotonically on the instruction counts, as long as the count at the site itself is fixed.
-/
import HighDimSeeded.Shared
import HighDimSeeded.Proofs.Shared.RunK
import Mathlib.Data.Nat.Count

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

section LeastW

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The number of particles in a state; a sleeper counts as one. -/
private def lwMass : Option ℕ → ℕ
  | none => 1
  | some k => k

/-- Whether instruction number `j` at `y` is a retained jump to `x`. -/
private def lwHit (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (x y : V) (j : ℕ) : Bool :=
  match κ.1.2 y j with
  | none => false
  | some e => κ.2 y j && decide (nxt y e = x)

/-- The number of retained jumps to `x` among the first `c y` instructions of the sites `y ∈ S`. -/
private def lwArr (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (S : Finset V) (c : V → ℕ)
    (x : V) : ℕ :=
  ∑ y ∈ S, Nat.count (fun j => lwHit nxt κ x y j = true) (c y)

/-- The number of jumps among the first `c` instructions at `x`. -/
private def lwJumps (κ : KEnvV V d) (x : V) (c : ℕ) : ℕ :=
  Nat.count (fun j => (κ.1.2 x j).isSome = true) c

/-- The last used instruction at `x` is a sleep; if none was used, `x` started asleep. -/
private def lwLast (κ : KEnvV V d) (x : V) : ℕ → Prop
  | 0 => κ.1.1 x = true
  | c + 1 => κ.1.2 x c = none

/-- A sleeper only under the condition `p`, and under `p` an active state has two particles. -/
private def lwGood (p : Prop) : Option ℕ → Prop
  | none => p
  | some n => p → 2 ≤ n

variable {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ} {κ : KEnvV V d}

private lemma mass_arrive (o : Option ℕ) : arrive o = some (lwMass o + 1) := by
  cases o <;> rfl

private lemma mass_arrive' (o : Option ℕ) : lwMass (arrive o) = lwMass o + 1 := by
  cases o <;> rfl

private lemma mass_iter (o : Option ℕ) (n : ℕ) : lwMass (arrive^[n] o) = lwMass o + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', mass_arrive']
    omega

private lemma good_arrive {p : Prop} {o : Option ℕ} (h : lwGood p o) : lwGood p (arrive o) := by
  cases o with
  | none => simp [lwGood, arrive]
  | some n =>
    simp only [lwGood, arrive] at h ⊢
    exact fun hp => by have := h hp; omega

private lemma count_snoc (l : List V) (y x : V) :
    (l ++ [y]).count x = l.count x + if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp
  · simp [List.count_append, h, Ne.symm h]

private lemma runListK_snd (l : List V) : (runListK nxt α κ l).2 = fun x => l.count x :=
  funext (RunK.run_count l)

omit [DecidableEq V] in
/-- A property of all prefixes passes to the prefixes of a prefix. -/
private lemma prefix_take {P : List V → V → Prop} {l : List V}
    (h : ∀ k (hk : k < l.length), P (l.take k) l[k]) (n : ℕ) :
    ∀ k (hk : k < (l.take n).length), P ((l.take n).take k) (l.take n)[k] := by
  intro k hk
  have hk' : k < n ∧ k < l.length := by simpa using hk
  have e : (l.take n).take k = l.take k := by
    rw [List.take_take, min_eq_left hk'.1.le]
  rw [e, List.getElem_take]
  exact h k hk'.2

omit [DecidableEq V] in
private lemma prefix_snoc {P : List V → V → Prop} {l : List V} {y : V}
    (h : ∀ k (hk : k < (l ++ [y]).length), P ((l ++ [y]).take k) (l ++ [y])[k]) :
    (∀ k (hk : k < l.length), P (l.take k) l[k]) ∧ P l y := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h k (by simp; omega)
    rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
  · have := h l.length (by simp)
    rw [List.take_left] at this
    simpa using this

private lemma arr_snoc (S : Finset V) (l : List V) (y : V) (hy : y ∈ S) (x : V) :
    lwArr nxt κ S (fun z => (l ++ [y]).count z) x =
      lwArr nxt κ S (fun z => l.count z) x + if lwHit nxt κ x y (l.count y) then 1 else 0 := by
  have h : ∀ z ∈ S.erase y, Nat.count (fun j => lwHit nxt κ x z j = true) ((l ++ [y]).count z)
      = Nat.count (fun j => lwHit nxt κ x z j = true) (l.count z) := by
    intro z hz
    rw [count_snoc, ite_eq_right (Finset.ne_of_mem_erase hz), add_zero]
  simp only [lwArr]
  rw [← Finset.add_sum_erase S _ hy, ← Finset.add_sum_erase S _ hy, Finset.sum_congr rfl h,
    count_snoc, ite_eq_left rfl]
  simp only [Nat.count_succ]
  omega

private lemma arr_mono (S : Finset V) {c c' : V → ℕ} (h : ∀ y, c y ≤ c' y) (x : V) :
    lwArr nxt κ S c x ≤ lwArr nxt κ S c' x :=
  Finset.sum_le_sum fun y _ => Nat.count_monotone _ (h y)

/-- A jump at `y`: the site `y` loses a particle and a retained jump adds one at its target. -/
private lemma useK_some {y : V} {j : ℕ} {e : Fin d × Bool} (s : V → Option ℕ)
    (hi : κ.1.2 y j = some e) (x : V) :
    useK nxt y (κ.1.2 y j) (κ.2 y j) s x =
      if lwHit nxt κ x y j then arrive (Function.update s y (some (actives (s y) - 1)) x)
      else Function.update s y (some (actives (s y) - 1)) x := by
  cases hb : κ.2 y j
  · simp [useK, lwHit, hi, hb]
  · by_cases he : nxt y e = x
    · subst he; simp [useK, lwHit, hi, hb]
    · simp [useK, lwHit, hi, hb, he, Function.update_of_ne (Ne.symm he)]

/-- Away from the toppled site, the state changes only by an arrival. -/
private lemma useK_ne {y x : V} (j : ℕ) (s : V → Option ℕ) (hyx : y ≠ x) :
    useK nxt y (κ.1.2 y j) (κ.2 y j) s x =
      if lwHit nxt κ x y j then arrive (s x) else s x := by
  have : κ.1.2 y j = none ∨ ∃ e, κ.1.2 y j = some e := by cases κ.1.2 y j <;> simp
  rcases this with hi | ⟨e, hi⟩
  · simp [useK, lwHit, hi, Function.update_of_ne (Ne.symm hyx)]
  · rw [useK_some s hi, Function.update_of_ne (Ne.symm hyx)]

private lemma sleep_step (k : ℕ) {p : Prop} (hp : p) :
    lwMass (sleepTry (some (k + 1))) = k + 1 ∧ lwGood p (sleepTry (some (k + 1))) := by
  cases k with
  | zero => exact ⟨rfl, hp⟩
  | succ k => exact ⟨rfl, fun _ => by omega⟩

omit [DecidableEq V] in
private lemma init_inv (x : V) :
    lwMass (initK α κ.1.1 x) = α x + (if κ.1.1 x then 1 else 0) ∧
      lwGood (κ.1.1 x = true) (initK α κ.1.1 x) := by
  simp only [initK]
  refine ⟨?_, ?_⟩
  · rw [mass_iter]
    cases κ.1.1 x <;> simp [lwMass]
    omega
  · cases hn : α x with
    | zero => cases κ.1.1 x <;> simp [lwGood]
    | succ n =>
      rw [Function.iterate_succ_apply', mass_arrive, mass_iter]
      cases κ.1.1 x <;> simp [lwGood, lwMass]

/-- The bookkeeping identity and the condition for a sleeper, along a list in which every
toppled site is active. -/
private lemma lw_inv (S : Finset V) (x : V) (l : List V) (hl : LegalK nxt α κ l)
    (hS : ∀ y ∈ l, y ∈ S) :
    lwMass ((runListK nxt α κ l).1 x) + lwJumps κ x (l.count x) =
        α x + (if κ.1.1 x then 1 else 0) + lwArr nxt κ S (fun y => l.count y) x ∧
      lwGood (lwLast κ x (l.count x)) ((runListK nxt α κ l).1 x) := by
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨h1, h2⟩ := init_inv (α := α) (κ := κ) x
    simp only [runListK, List.foldl_nil, List.count_nil, lwJumps, lwArr, Nat.count_zero,
      Finset.sum_const_zero]
    exact ⟨by omega, h2⟩
  | append_singleton l y ih =>
    obtain ⟨hl', hy⟩ := prefix_snoc (P := fun p z => 0 < actives ((runListK nxt α κ p).1 z)) hl
    have hy' : 0 < actives ((runListK nxt α κ l).1 y) := hy
    obtain ⟨ih1, ih2⟩ := ih hl' (fun z hz => hS z (List.mem_append_left _ hz))
    rw [arr_snoc S l y (hS y (by simp))]
    simp only [RunK.run_snoc, toppleK, runListK_snd, count_snoc]
    generalize (runListK nxt α κ l).1 = s at ih1 ih2 hy' ⊢
    by_cases hxy : y = x
    · subst hxy
      rw [ite_eq_left rfl]
      obtain ⟨k, hk⟩ : ∃ k, s y = some (k + 1) := by
        cases h : s y with
        | none => simp [h, actives] at hy'
        | some k =>
          cases k with
          | zero => simp [h, actives] at hy'
          | succ k => exact ⟨k, rfl⟩
      rw [hk] at ih1
      have : κ.1.2 y (l.count y) = none ∨ ∃ e, κ.1.2 y (l.count y) = some e := by
        cases κ.1.2 y (l.count y) <;> simp
      rcases this with hi | ⟨e, hi⟩
      · have hJ : lwJumps κ y (l.count y + 1) = lwJumps κ y (l.count y) := by
          simp [lwJumps, Nat.count_succ, hi]
        have hH : (if lwHit nxt κ y y (l.count y) = true then 1 else 0) = 0 := by
          simp [lwHit, hi]
        have hu : useK nxt y (κ.1.2 y (l.count y)) (κ.2 y (l.count y)) s y =
            sleepTry (some (k + 1)) := by
          simp [useK, hi, hk]
        obtain ⟨m1, m2⟩ := sleep_step k (p := lwLast κ y (l.count y + 1)) hi
        rw [hu, hJ, hH, m1]
        simp only [lwMass] at ih1
        exact ⟨by omega, m2⟩
      · have hJ : lwJumps κ y (l.count y + 1) = lwJumps κ y (l.count y) + 1 := by
          simp [lwJumps, Nat.count_succ, hi]
        have hL : ¬ lwLast κ y (l.count y + 1) := by simp [lwLast, hi]
        rw [useK_some s hi, Function.update_self, hk, hJ]
        have ha : actives (some (k + 1)) - 1 = k := by simp [actives]
        rw [ha]
        simp only [lwMass] at ih1
        by_cases hh : lwHit nxt κ y y (l.count y) = true
        · rw [ite_eq_left hh, ite_eq_left hh, mass_arrive]
          exact ⟨by simp only [lwMass]; omega, fun h => absurd h hL⟩
        · rw [ite_eq_right hh, ite_eq_right hh]
          exact ⟨by simp only [lwMass]; omega, fun h => absurd h hL⟩
    · rw [useK_ne _ s hxy, ite_eq_right (Ne.symm hxy), add_zero]
      by_cases hh : lwHit nxt κ x y (l.count y) = true
      · rw [ite_eq_left hh, ite_eq_left hh]
        exact ⟨by rw [mass_arrive']; omega, good_arrive ih2⟩
      · rw [ite_eq_right hh, ite_eq_right hh]
        exact ⟨by omega, ih2⟩

/-- Comparison: with fewer instructions elsewhere and as many at `x`, the site `x` has at most
as many active particles. -/
private lemma lw_compare {m n : List V} (hm : LegalK nxt α κ m) (hn : LegalK nxt α κ n)
    (hc : ∀ y, m.count y ≤ n.count y) (x : V) (hx : m.count x = n.count x) :
    actives ((runListK nxt α κ m).1 x) ≤ actives ((runListK nxt α κ n).1 x) := by
  have hS : ∀ y ∈ m, y ∈ n.toFinset := fun y hy =>
    List.mem_toFinset.2 (List.count_pos_iff.1 ((List.count_pos_iff.2 hy).trans_le (hc y)))
  obtain ⟨h1, h2⟩ := lw_inv n.toFinset x m hm hS
  obtain ⟨h3, h4⟩ := lw_inv n.toFinset x n hn (fun y hy => List.mem_toFinset.2 hy)
  have ha := arr_mono (nxt := nxt) (κ := κ) n.toFinset hc x
  rw [hx] at h1 h2
  generalize (runListK nxt α κ m).1 x = o1 at h1 h2 ⊢
  generalize (runListK nxt α κ n).1 x = o2 at h3 h4 ⊢
  cases o1 with
  | none => simp [actives]
  | some a =>
    cases o2 with
    | none =>
      simp only [lwGood] at h2 h4
      have := h2 h4
      simp only [lwMass] at h1 h3
      omega
    | some b =>
      simp only [lwMass, actives, Option.getD_some] at h1 h3 ⊢
      omega

/-- Two lists with active topplings and the same instruction counts give the same state. -/
private lemma lw_same_state {m n : List V} (hm : LegalK nxt α κ m) (hn : LegalK nxt α κ n)
    (hc : ∀ y, m.count y = n.count y) : runListK nxt α κ m = runListK nxt α κ n := by
  have hfun : (fun y => m.count y) = fun y => n.count y := funext hc
  refine Prod.ext (funext fun x => ?_) (by rw [runListK_snd, runListK_snd, hfun])
  have hS : ∀ y ∈ m, y ∈ n.toFinset := fun y hy => List.mem_toFinset.2
    (List.count_pos_iff.1 (by rw [← hc y]; exact List.count_pos_iff.2 hy))
  obtain ⟨h1, h2⟩ := lw_inv n.toFinset x m hm hS
  obtain ⟨h3, h4⟩ := lw_inv n.toFinset x n hn (fun y hy => List.mem_toFinset.2 hy)
  rw [hfun, hc x] at h1
  rw [hc x] at h2
  generalize (runListK nxt α κ m).1 x = o1 at h1 h2 ⊢
  generalize (runListK nxt α κ n).1 x = o2 at h3 h4 ⊢
  cases o1 with
  | none =>
    cases o2 with
    | none => rfl
    | some b =>
      simp only [lwGood] at h2 h4
      have := h4 h2
      simp only [lwMass] at h1 h3
      omega
  | some a =>
    cases o2 with
    | none =>
      simp only [lwGood] at h2 h4
      have := h2 h4
      simp only [lwMass] at h1 h3
      omega
    | some b =>
      simp only [lwMass] at h1 h3
      rw [show a = b by omega]

private lemma legalK_of_legalW {D H : Set V} {l : List V} (h : LegalW nxt D H α κ l) :
    LegalK nxt α κ l :=
  fun k hk => lt_of_le_of_lt (Nat.zero_le _) (h k hk).2

/-- Least action: a legal stabilizing list uses at least the instructions of any legal list. -/
private lemma lw_least {D H : Set V} {l l' : List V} (hl : LegalW nxt D H α κ l)
    (hs : StableW nxt D H α κ l) (hl' : LegalW nxt D H α κ l') (x : V) :
    l'.count x ≤ l.count x := by
  have key : ∀ k z, (l'.take k).count z ≤ l.count z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      by_cases hk : k < l'.length
      · rw [List.take_succ_eq_append_getElem hk]
        intro z
        rw [count_snoc]
        by_cases hz : z = l'[k]
        · rw [ite_eq_left hz]
          subst hz
          suffices (l'.take k).count l'[k] ≠ l.count l'[k] by have := ih l'[k]; omega
          intro he
          have hlg := hl' k hk
          have hm : LegalK nxt α κ (l'.take k) :=
            prefix_take (P := fun p z => 0 < actives ((runListK nxt α κ p).1 z))
              (legalK_of_legalW hl') k
          have hcmp := lw_compare hm (legalK_of_legalW hl) ih l'[k] he
          have hst := hs l'[k] hlg.1
          omega
        · rw [ite_eq_right hz, add_zero]
          exact ih z
      · rw [List.take_of_length_le (show l'.length ≤ k + 1 by omega)]
        rw [List.take_of_length_le (show l'.length ≤ k by omega)] at ih
        exact ih
  have := key l'.length x
  rwa [List.take_of_length_le le_rfl] at this

/-- An arrival at `x` along a list makes `x` active right after it. -/
private lemma active_of_arr (S : Finset V) (x : V) (l : List V) (hS : ∀ y ∈ l, y ∈ S)
    (h : 0 < lwArr nxt κ S (fun y => l.count y) x) :
    ∃ k ≤ l.length, 0 < actives ((runListK nxt α κ (l.take k)).1 x) := by
  induction l using List.reverseRecOn with
  | nil => simp [lwArr] at h
  | append_singleton l y ih =>
    rw [arr_snoc S l y (hS y (by simp))] at h
    by_cases h0 : 0 < lwArr nxt κ S (fun y => l.count y) x
    · obtain ⟨k, hk, hpos⟩ := ih (fun z hz => hS z (List.mem_append_left _ hz)) h0
      refine ⟨k, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hk]
    · have hh : lwHit nxt κ x y (l.count y) = true := by
        by_contra hne
        simp [hne] at h
        omega
      refine ⟨(l ++ [y]).length, le_rfl, ?_⟩
      rw [List.take_of_length_le le_rfl, RunK.run_snoc]
      simp only [toppleK, runListK_snd]
      by_cases hyx : y = x
      · subst hyx
        have : κ.1.2 y (l.count y) = none ∨ ∃ e, κ.1.2 y (l.count y) = some e := by
          cases κ.1.2 y (l.count y) <;> simp
        rcases this with hi | ⟨e, hi⟩
        · simp [lwHit, hi] at hh
        · rw [useK_some _ hi, ite_eq_left hh, mass_arrive]
          simp [actives]
      · rw [useK_ne _ _ hyx, ite_eq_left hh, mass_arrive]
        simp [actives]

/-- A site which is active after some legal list is active at some time along a legal
stabilizing list. -/
private lemma lw_visited {D H : Set V} {l l' : List V} (hl : LegalW nxt D H α κ l)
    (hs : StableW nxt D H α κ l) (hl' : LegalW nxt D H α κ l') (x : V)
    (hpos : 0 < actives ((runListK nxt α κ l').1 x)) :
    ∃ k ≤ l.length, 0 < actives ((runListK nxt α κ (l.take k)).1 x) := by
  by_cases h0 : α x = 0
  · have hc := lw_least hl hs hl'
    have hS : ∀ y ∈ l', y ∈ l.toFinset := fun y hy =>
      List.mem_toFinset.2 (List.count_pos_iff.1 ((List.count_pos_iff.2 hy).trans_le (hc y)))
    obtain ⟨h1, h2⟩ := lw_inv l.toFinset x l' (legalK_of_legalW hl') hS
    have harr : 0 < lwArr nxt κ l.toFinset (fun y => l'.count y) x := by
      generalize (runListK nxt α κ l').1 x = o at h1 h2 hpos
      cases o with
      | none => simp [actives] at hpos
      | some n =>
        simp only [actives, Option.getD_some, lwMass, lwGood] at hpos h1 h2
        rw [h0] at h1
        by_contra hz
        cases hcx : l'.count x with
        | zero =>
          rw [hcx] at h1 h2
          simp only [lwJumps, Nat.count_zero, lwLast] at h1 h2
          cases ha : κ.1.1 x <;> simp [ha] at h1 h2 <;> omega
        | succ c =>
          rw [hcx] at h1 h2
          simp only [lwJumps, Nat.count_succ, lwLast] at h1 h2
          cases ha : κ.1.1 x <;> cases hi : κ.1.2 x c <;> simp [ha, hi] at h1 h2 <;> omega
    exact active_of_arr l.toFinset x l (fun y hy => List.mem_toFinset.2 hy)
      (lt_of_lt_of_le harr (arr_mono l.toFinset hc x))
  · refine ⟨0, Nat.zero_le _, ?_⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    show 0 < actives (initK α κ.1.1 x)
    simp only [initK]
    rw [hn, Function.iterate_succ_apply', mass_arrive]
    simp [actives]

end LeastW

/-- Least action for the weak stabilization: a legal stabilizing list dominates every legal list,
it gives the result of the weak stabilization, and it carries the visited sites. -/
theorem LeastWStmt_holds : LeastWStmt := by
  intro V inst d nxt D H α κ l hl hs
  refine ⟨fun l' hl' x => lw_least hl hs hl' x, ?_, fun x => ⟨?_, ?_⟩⟩
  · have hex : ∃ l, LegalW nxt D H α κ l ∧ StableW nxt D H α κ l := ⟨l, hl, hs⟩
    rw [holdK, dite_eq_left hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    exact lw_same_state (legalK_of_legalW h1) (legalK_of_legalW hl) fun y =>
      le_antisymm (lw_least hl hs h1 y) (lw_least h1 h2 hl y)
  · rintro ⟨hxD, l', hl', hpos⟩
    exact ⟨hxD, lw_visited hl hs hl' x hpos⟩
  · rintro ⟨hxD, k, -, hk⟩
    exact ⟨hxD, l.take k,
      prefix_take (P := fun p z => z ∈ D ∧ keepsW H z < actives ((runListK nxt α κ p).1 z))
        hl k, hk⟩

end ArwHighDim.Seeded
