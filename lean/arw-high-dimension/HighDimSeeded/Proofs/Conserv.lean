/-
Particle conservation for the walk with retention: `ConservStmt`. Almost surely both the full
stabilization and the weak stabilization with one held site end. On the visited set the particles
at the end, the killed jumps and the particles at the start balance. Taking expectations, the
initial sleeper at a site is independent of the event that the site is visited, and the retention
of an instruction is independent of the event that the instruction is used.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.Shared.RunK
import HighDimSeeded.Proofs.Shared.Counts
import ArwDensity.StackProb
import HighDimSeeded.UpperTrialsRoot

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

open Counts (particles count_append jumpCount_eq jumpCount_append mp_update indep_entry)

section Comb
variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ}

private lemma act_arrive (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

private lemma act_iter (n : ℕ) (b : Bool) :
    0 < actives (arrive^[n] (if b then none else some 0)) ↔ 0 < n := by
  cases n with
  | zero => cases b <;> simp [actives]
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact iff_of_true (act_arrive _) n.succ_pos

private lemma legal_split {D H : Set V} {κ : KEnvV V d} {l t : List V}
    (h : LegalW nxt D H α κ (l ++ t)) : LegalW nxt D H α κ l := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t y ih =>
    rw [← List.append_assoc] at h
    exact ih (RunK.legalW_snoc.1 h).1

/-- A legal list for any held set is legal when nothing is held. -/
private lemma legal_free {H : Set V} {κ : KEnvV V d} {l : List V}
    (h : LegalW nxt Set.univ H α κ l) : LegalW nxt Set.univ ∅ α κ l := fun k hk =>
  ⟨Set.mem_univ _, by
    have := (h k hk).2
    simp only [keepsW, Set.mem_empty_iff_false, ite_false]
    omega⟩

/-! ### What a run reads -/

private lemma legal_congr {κ κ' : KEnvV V d} (ha : κ.1.1 = κ'.1.1) {D H : Set V} (l : List V)
    (h : ∀ y j, j < l.count y → κ.1.2 y j = κ'.1.2 y j ∧ κ.2 y j = κ'.2 y j)
    (hl : LegalW nxt D H α κ l) : LegalW nxt D H α κ' l := by
  intro k hk
  rw [← RunK.run_congr ha (l.take k) fun y j hj =>
    h y j (hj.trans_le ((List.take_sublist k l).count_le y))]
  exact hl k hk

/-- Changing the sleeper bit of a site which is not toppled changes only the start there. -/
private lemma run_sleeper {κ κ' : KEnvV V d} {x : V} (ha : ∀ z, z ≠ x → κ.1.1 z = κ'.1.1 z)
    (hi : κ.1.2 = κ'.1.2) (hk : κ.2 = κ'.2) (l : List V) (hx : x ∉ l) :
    (∀ z, z ≠ x → (runListK nxt α κ l).1 z = (runListK nxt α κ' l).1 z) ∧
      ∃ m, (runListK nxt α κ l).1 x = arrive^[m] (initK α κ.1.1 x) ∧
        (runListK nxt α κ' l).1 x = arrive^[m] (initK α κ'.1.1 x) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun z hz => ?_, 0, by simp [runListK], by simp [runListK]⟩
    simp [runListK, initK, ha z hz]
  | append_singleton l y ih =>
    rw [List.mem_append, List.mem_singleton, not_or] at hx
    obtain ⟨hoff, m, h1, h2⟩ := ih hx.1
    have hxy : x ≠ y := hx.2
    rw [RunK.run_fst_snoc, RunK.run_fst_snoc, hi, hk]
    refine ⟨fun z hz => RunK.useK_local y z _ _ _ _ (hoff y (Ne.symm hxy)) (hoff z hz), ?_⟩
    rw [RunK.useK_off hxy, RunK.useK_off hxy, h1, h2]
    by_cases hj : ∃ e, κ'.1.2 y (l.count y) = some e ∧ κ'.2 y (l.count y) = true ∧ nxt y e = x
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact ⟨m + 1, (Function.iterate_succ_apply' _ _ _).symm,
        (Function.iterate_succ_apply' _ _ _).symm⟩
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact ⟨m, rfl, rfl⟩

private lemma visited_sleeper {κ κ' : KEnvV V d} {x : V} (ha : ∀ z, z ≠ x → κ.1.1 z = κ'.1.1 z)
    (hi : κ.1.2 = κ'.1.2) (hk : κ.2 = κ'.2) (h : x ∈ VisitedK nxt α κ) :
    x ∈ VisitedK nxt α κ' := by
  obtain ⟨l, hl, hact⟩ := h
  have short : ∃ s : List V, LegalW nxt Set.univ ∅ α κ s ∧ x ∉ s ∧
      0 < actives ((runListK nxt α κ s).1 x) := by
    have hw : LegalW nxt Set.univ ∅ α κ l := fun k hk =>
      ⟨Set.mem_univ _, by simpa [keepsW] using hl k hk⟩
    by_cases hx : x ∈ l
    · obtain ⟨s, t, hst, hxs⟩ := List.eq_append_cons_of_mem hx
      have h1 : LegalW nxt Set.univ ∅ α κ (s ++ [x]) := by
        refine legal_split (t := t) ?_
        simpa [hst] using hw
      obtain ⟨hs, _, hax⟩ := RunK.legalW_snoc.1 h1
      exact ⟨s, hs, hxs, by simpa [keepsW] using hax⟩
    · exact ⟨l, hw, hx, hact⟩
  obtain ⟨s, hs, hxs, hax⟩ := short
  have key : ∀ t : List V, x ∉ t → (∀ z, z ≠ x → (runListK nxt α κ t).1 z
      = (runListK nxt α κ' t).1 z) ∧ (0 < actives ((runListK nxt α κ t).1 x)
        ↔ 0 < actives ((runListK nxt α κ' t).1 x)) := by
    intro t ht
    obtain ⟨hoff, m, h1, h2⟩ := run_sleeper (nxt := nxt) (α := α) ha hi hk t ht
    refine ⟨hoff, ?_⟩
    rw [h1, h2]
    simp only [initK, ← Function.iterate_add_apply, act_iter]
  refine ⟨s, fun k hk' => ?_, (key s hxs).2.1 hax⟩
  have hxt : x ∉ s.take k := fun h => hxs (List.mem_of_mem_take h)
  have hne : s[k] ≠ x := fun h => hxs (h ▸ List.getElem_mem hk')
  rw [← (key _ hxt).1 _ hne]
  have := (hs k hk').2
  simp only [keepsW, Set.mem_empty_iff_false, ite_false] at this
  exact this

/-- A held site which has an active particle keeps one. -/
private lemma held_keeps {v : V} {κ : KEnvV V d} (l : List V)
    (hl : LegalW nxt Set.univ {v} α κ l) (k : ℕ)
    (h : 0 < actives ((runListK nxt α κ (l.take k)).1 v)) :
    0 < actives ((runListK nxt α κ l).1 v) := by
  induction l using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l y ih =>
    obtain ⟨hl', _, hay⟩ := RunK.legalW_snoc.1 hl
    rcases le_or_gt (l ++ [y]).length k with hk | hk
    · rwa [List.take_of_length_le hk] at h
    rw [List.length_append, List.length_singleton] at hk
    rw [List.take_append_of_le_length (by omega)] at h
    have h1 := ih hl' h
    rw [RunK.run_fst_snoc]
    by_cases hvy : v = y
    · subst hvy
      simp only [keepsW, Set.mem_singleton_iff, ite_true] at hay
      obtain ⟨a, ha⟩ : ∃ a, (runListK nxt α κ l).1 v = some (a + 2) := by
        cases hc : (runListK nxt α κ l).1 v with
        | none => simp [hc, actives] at hay
        | some n =>
          rw [hc] at hay
          simp only [actives, Option.getD_some] at hay
          exact ⟨n - 2, congrArg some (by omega)⟩
      cases hins : κ.1.2 v (l.count v) with
      | none => simp [useK, ha, sleepTry, actives]
      | some e =>
        cases κ.2 v (l.count v) with
        | false => simp [useK, ha, actives]
        | true =>
          by_cases hn : nxt v e = v
          · simp [useK, ha, hn, arrive, actives]
          · simp [useK, ha, Function.update_of_ne (Ne.symm hn), actives]
    · rw [RunK.useK_off hvy]
      split_ifs
      · exact act_arrive _
      · exact h1

/-! ### Measurability -/

private lemma meas_active (l : List V) (z : V) :
    MeasurableSet {κ : KEnvV V d | 0 < actives ((runListK nxt α κ l).1 z)} := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  exact ((measurable_pi_apply z).comp (RunK.measurable_run l))
    (MeasurableSpace.measurableSet_top (s := {o | 0 < actives o}))

/-- The instruction `i` at `x` is used. -/
private def UsedE (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (x : V) (i : ℕ) :
    Set (KEnvV V d) :=
  {κ | ∃ l : List V, LegalK nxt α κ l ∧ l.count x = i ∧
    0 < actives ((runListK nxt α κ l).1 x)}

private lemma meas_used [Countable V] (x : V) (i : ℕ) :
    MeasurableSet (UsedE (d := d) nxt α x i) := by
  have e : UsedE (d := d) nxt α x i = ⋃ (l : List V) (_ : l.count x = i),
      (⋂ (k : ℕ) (h : k < l.length),
          {κ | 0 < actives ((runListK nxt α κ (l.take k)).1 l[k])})
        ∩ {κ | 0 < actives ((runListK nxt α κ l).1 x)} := by
    ext κ
    simp only [UsedE, LegalK, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, exists_prop]
    exact exists_congr fun l => and_left_comm
  rw [e]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => meas_active _ _).inter
      (meas_active _ _)

private lemma used_retention {x : V} {i : ℕ} {κ κ' : KEnvV V d} (ha : κ.1.1 = κ'.1.1)
    (hi : κ.1.2 = κ'.1.2) (hk : ∀ y j, (y, j) ≠ (x, i) → κ.2 y j = κ'.2 y j)
    (h : κ ∈ UsedE nxt α x i) : κ' ∈ UsedE nxt α x i := by
  obtain ⟨l, hl, hc, hact⟩ := h
  have hr : ∀ y j, j < l.count y → κ.1.2 y j = κ'.1.2 y j ∧ κ.2 y j = κ'.2 y j := by
    intro y j hj
    refine ⟨by rw [hi], hk y j fun h => ?_⟩
    have h1 : y = x := congrArg Prod.fst h
    have h2 : j = i := congrArg Prod.snd h
    subst h1 h2
    omega
  refine ⟨l, fun k hk' => ?_, hc, by rwa [← RunK.run_congr ha l hr]⟩
  rw [← RunK.run_congr ha (l.take k) fun y j hj =>
    hr y j (hj.trans_le ((List.take_sublist k l).count_le y))]
  exact hl k hk'

/-! ### Counting -/

private lemma take_at {L : List V} {x : V} {i : ℕ} (h : i < L.count x) :
    ∃ l t : List V, L = l ++ x :: t ∧ l.count x = i := by
  induction L using List.reverseRecOn with
  | nil => simp at h
  | append_singleton M y ih =>
    rcases lt_or_ge i (M.count x) with h1 | h1
    · obtain ⟨l, t, hM, hc⟩ := ih h1
      exact ⟨l, t ++ [y], by rw [hM, List.append_assoc, List.cons_append], hc⟩
    · rw [List.count_append, List.count_singleton] at h
      split_ifs at h with hy
      · have : y = x := by simpa using hy
        subst this
        exact ⟨M, [], rfl, by omega⟩
      · omega

end Comb

/-! ### On `ℤ^d` -/

section Lattice
variable {d : ℕ}

private def nr (z : Site d) : ℕ := ∑ i, (z i).natAbs

private def box (d N : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

private lemma mem_box {N : ℕ} {z : Site d} (h : nr z ≤ N) : z ∈ box d N := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have : (z i).natAbs ≤ nr z :=
    Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

private lemma nr_nbr (y : Site d) (e : Fin d × Bool) : nr (nbr y e) ≤ nr y + 1 := by
  have h : ∀ i, (nbr y e i).natAbs ≤ (y i).natAbs + if i = e.1 then 1 else 0 := by
    intro i
    by_cases hi : i = e.1
    · subst hi
      simp only [nbr, Function.update_self, ite_true]
      split_ifs <;> omega
    · simp [nbr, hi]
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ e.1 fun _ => 1]
  simp [nr]

private lemma δ₀_of_ne {z : Site d} (hz : z ≠ 0) : δ₀ d z = 0 := by
  simp [δ₀, hz]

private lemma origin_visited (κ : KEnv d) : (0 : Site d) ∈ VisitedK nbr (δ₀ d) κ := by
  refine ⟨[], fun k hk => by simp at hk, ?_⟩
  have h : δ₀ d 0 = 1 := by simp [δ₀]
  show 0 < actives (arrive^[δ₀ d 0] (if κ.1.1 0 then none else some 0))
  rw [act_iter, h]
  exact Nat.one_pos

/-- Active sites and toppled sites are within the number of jumps of the origin. -/
private lemma within (κ : KEnv d) (l : List (Site d))
    (hl : LegalW nbr Set.univ ∅ (δ₀ d) κ l) :
    (∀ z, 0 < actives ((runListK nbr (δ₀ d) κ l).1 z) → nr z ≤ jumpCountK κ l) ∧
      ∀ z ∈ l, nr z ≤ jumpCountK κ l := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun z hz => ?_, fun z hz => by simp at hz⟩
    by_cases h0 : z = 0
    · subst h0
      simp [nr]
    · change 0 < actives (arrive^[δ₀ d z] (if κ.1.1 z then none else some 0)) at hz
      rw [act_iter, δ₀_of_ne h0] at hz
      omega
  | append_singleton l y ih =>
    obtain ⟨hl', _, ha⟩ := RunK.legalW_snoc.1 hl
    obtain ⟨h1, h2⟩ := ih hl'
    have hy : nr y ≤ jumpCountK κ l := h1 y (by simpa [keepsW] using ha)
    have hJ := jumpCount_append κ l y
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · by_cases hzy : z = y
      · subst hzy
        omega
      rw [RunK.run_fst_snoc, RunK.useK_off hzy] at hz
      split_ifs at hz with hj
      · obtain ⟨e, he, _, hn⟩ := hj
        rw [ite_eq_left (by rw [he]; simp)] at hJ
        have := nr_nbr y e
        rw [hn] at this
        omega
      · have := h1 z hz
        omega
    · rcases List.mem_append.1 hz with hz | hz
      · have := h2 z hz
        omega
      · rw [List.mem_singleton] at hz
        subst hz
        omega

/-- If the number of jumps is bounded and every site has infinitely many jump instructions, the
stabilization with any held set ends. -/
private lemma stab_exists (H : Set (Site d)) (κ : KEnv d) (N : ℕ)
    (hJ : ∀ l, LegalK nbr (δ₀ d) κ l → jumpCountK κ l ≤ N)
    (hinf : ∀ y : Site d, {j : ℕ | κ.1.2 y j ≠ none}.Infinite) :
    ∃ l, LegalW nbr Set.univ H (δ₀ d) κ l ∧ StableW nbr Set.univ H (δ₀ d) κ l := by
  classical
  have many : ∀ y : Site d, ∃ M : ℕ,
      N < ((Finset.range M).filter fun j => κ.1.2 y j ≠ none).card := by
    intro y
    obtain ⟨t, ht, hcard⟩ := (hinf y).exists_subset_card_eq (N + 1)
    refine ⟨t.sup id + 1, ?_⟩
    have hsub : t ⊆ (Finset.range (t.sup id + 1)).filter fun j => κ.1.2 y j ≠ none := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hi), ht hi⟩
    have := Finset.card_le_card hsub
    omega
  choose M hM using many
  have short : ∀ l, LegalW nbr Set.univ H (δ₀ d) κ l → l.length ≤ ∑ y ∈ box d N, M y := by
    intro l hl
    have hf := legal_free hl
    have hJl : jumpCountK κ l ≤ N := hJ l fun k hk => by simpa [keepsW] using (hf k hk).2
    have hbox : ∀ y ∈ l, y ∈ box d N := fun y hy =>
      mem_box (((within κ l hf).2 y hy).trans hJl)
    have hlen : ∑ y ∈ box d N, l.count y = l.length := by
      have h1 : ∑ y ∈ box d N, Multiset.count y (l : Multiset (Site d))
          = Multiset.card (l : Multiset (Site d)) :=
        Multiset.sum_count_eq_card fun a ha => hbox a (by simpa using ha)
      simpa only [Multiset.coe_count, Multiset.coe_card] using h1
    rw [← hlen]
    refine Finset.sum_le_sum fun y hy => le_of_not_gt fun h => ?_
    have h1 : ((Finset.range (M y)).filter fun j => κ.1.2 y j ≠ none).card
        ≤ ((Finset.range (l.count y)).filter fun j => κ.1.2 y j ≠ none).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h.le))
    have h2 : ((Finset.range (l.count y)).filter fun j => κ.1.2 y j ≠ none).card
        ≤ jumpCountK κ l := by
      rw [jumpCount_eq κ l (box d N) hbox]
      exact Finset.single_le_sum
        (f := fun x => ((Finset.range (l.count x)).filter fun j => κ.1.2 x j ≠ none).card)
        (fun _ _ => Nat.zero_le _) hy
    have := hM y
    omega
  by_contra hno
  have next : ∀ l, LegalW nbr Set.univ H (δ₀ d) κ l →
      ∃ y, LegalW nbr Set.univ H (δ₀ d) κ (l ++ [y]) := by
    intro l hl
    have hs : ¬ StableW nbr Set.univ H (δ₀ d) κ l := fun hs => hno ⟨l, hl, hs⟩
    simp only [StableW, not_forall, not_le] at hs
    obtain ⟨y, hy, ha⟩ := hs
    exact ⟨y, RunK.legalW_snoc.2 ⟨hl, hy, ha⟩⟩
  have long : ∀ n : ℕ, ∃ l, LegalW nbr Set.univ H (δ₀ d) κ l ∧ l.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], fun k hk => absurd hk (by simp), rfl⟩
    | succ n ih =>
      obtain ⟨l, hl, hn⟩ := ih
      obtain ⟨y, hy⟩ := next l hl
      exact ⟨l ++ [y], hy, by simp [hn]⟩
  obtain ⟨l, hl, hlen⟩ := long (∑ y ∈ box d N, M y + 1)
  have := short l hl
  omega

private lemma visitedW_eq (κ : KEnv d) :
    VisitedW nbr Set.univ ∅ (δ₀ d) κ = VisitedK nbr (δ₀ d) κ := by
  ext x
  constructor
  · rintro ⟨_, l, hl, h⟩
    exact ⟨l, fun k hk => by simpa [keepsW] using (hl k hk).2, h⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨Set.mem_univ _, l, fun k hk => ⟨Set.mem_univ _, by simpa [keepsW] using hl k hk⟩, h⟩

open scoped Classical in
/-- What holds in every environment in which both stabilizations end. -/
private lemma pointwise (hL : LeastWStmt) (κ : KEnv d) (N : ℕ)
    (hJ : ∀ l, LegalK nbr (δ₀ d) κ l → jumpCountK κ l ≤ N)
    (hinf : ∀ y : Site d, {j : ℕ | κ.1.2 y j ≠ none}.Infinite) :
    ((∑' x : Site d, if x ∈ VisitedK nbr (δ₀ d) κ
            ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true then (1 : ℝ≥0∞) else 0)
        + (∑' x : Site d, ∑' i : ℕ,
            if κ ∈ UsedE nbr (δ₀ d) x i ∧ κ.1.2 x i ≠ none ∧ κ.2 x i = false
            then (1 : ℝ≥0∞) else 0)
      = (∑' x : Site d, if x ∈ VisitedK nbr (δ₀ d) κ ∧ κ.1.1 x = true then (1 : ℝ≥0∞) else 0)
        + 1)
    ∧ (∑' x : Site d, ∑' i : ℕ,
          if κ ∈ UsedE nbr (δ₀ d) x i ∧ κ.1.2 x i ≠ none then (1 : ℝ≥0∞) else 0)
        = (JK nbr (δ₀ d) κ : ℝ≥0∞)
    ∧ ∀ v : Site d, Held v 0 κ ↔ v ∈ VisitedK nbr (δ₀ d) κ := by
  obtain ⟨L, hLl, hLs⟩ := stab_exists ∅ κ N hJ hinf
  obtain ⟨hmax, hhold, hvis⟩ := hL (Site d) d nbr Set.univ ∅ (δ₀ d) κ L hLl hLs
  have hLK : LegalK nbr (δ₀ d) κ L := fun k hk => by simpa [keepsW] using (hLl k hk).2
  have hJN : jumpCountK κ L ≤ N := hJ L hLK
  have hvisit : ∀ x, x ∈ VisitedK nbr (δ₀ d) κ ↔
      ∃ k ≤ L.length, 0 < actives ((runListK nbr (δ₀ d) κ (L.take k)).1 x) := by
    intro x
    rw [← visitedW_eq, hvis x]
    simp
  set S := box d (N + 1) with hS
  have htop : ∀ y ∈ L, y ∈ S ∧ ∀ e, nbr y e ∈ S := by
    intro y hy
    have h := ((within κ L hLl).2 y hy).trans hJN
    exact ⟨mem_box (h.trans (Nat.le_succ N)),
      fun e => mem_box ((nr_nbr y e).trans (Nat.succ_le_succ h))⟩
  have hVS : ∀ x ∈ VisitedK nbr (δ₀ d) κ, x ∈ S := by
    intro x hx
    obtain ⟨k, _, hk⟩ := (hvisit x).1 hx
    have hpre : LegalW nbr Set.univ ∅ (δ₀ d) κ (L.take k) :=
      legal_split (t := L.drop k) (by rwa [List.take_append_drop])
    have hpreK : LegalK nbr (δ₀ d) κ (L.take k) := fun j hj => by
      simpa [keepsW] using (hpre j hj).2
    exact mem_box ((((within κ _ hpre).1 x hk).trans (hJ _ hpreK)).trans (Nat.le_succ N))
  have h0 : (0 : Site d) ∈ VisitedK nbr (δ₀ d) κ := origin_visited κ
  -- sites which are never active are as at the start
  have quiet : ∀ x, x ∉ VisitedK nbr (δ₀ d) κ →
      (runListK nbr (δ₀ d) κ L).1 x = initK (δ₀ d) κ.1.1 x := by
    intro x hx
    have key : ∀ l, LegalW nbr Set.univ ∅ (δ₀ d) κ l →
        (runListK nbr (δ₀ d) κ l).1 x = initK (δ₀ d) κ.1.1 x := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp [runListK]
      | append_singleton l y ih =>
        intro hl
        obtain ⟨hl', _, ha⟩ := RunK.legalW_snoc.1 hl
        have hxy : x ≠ y := by
          rintro rfl
          exact hx ⟨l, fun k hk => by simpa [keepsW] using (hl' k hk).2,
            by simpa [keepsW] using ha⟩
        have hnew : ¬ 0 < actives ((runListK nbr (δ₀ d) κ (l ++ [y])).1 x) := fun h =>
          hx ⟨l ++ [y], fun k hk => by simpa [keepsW] using (hl k hk).2, h⟩
        rw [RunK.run_fst_snoc, RunK.useK_off hxy] at hnew ⊢
        split_ifs at hnew ⊢
        · exact absurd (act_arrive _) hnew
        · exact ih hl'
    exact key L hLl
  set W := S.filter fun x => x ∈ VisitedK nbr (δ₀ d) κ with hW
  have memW : ∀ x, x ∈ W ↔ x ∈ VisitedK nbr (δ₀ d) κ := fun x => by
    rw [hW, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hVS x h, h⟩⟩
  have hinit : ∀ x, RunK.cnt (initK (δ₀ d) κ.1.1 x)
      = (if κ.1.1 x = true then 1 else 0) + δ₀ d x := by
    intro x
    have h : ∀ (n : ℕ) (o : Option ℕ), RunK.cnt (arrive^[n] o) = RunK.cnt o + n := by
      intro n o
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', RunK.cnt_arrive, ih, add_assoc]
    rw [initK, h]
    cases κ.1.1 x <;> simp [RunK.cnt]
  have hδ : ∑ x ∈ S, δ₀ d x = 1 := by
    rw [Finset.sum_eq_single_of_mem (0 : Site d) (hVS 0 h0) fun x _ hx => δ₀_of_ne hx]
    simp [δ₀]
  have hbal : (∑ x ∈ W, if occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true then 1 else 0)
      + (∑ x ∈ S, ((Finset.range (L.count x)).filter
          fun i => κ.1.2 x i ≠ none ∧ κ.2 x i = false).card)
      = (∑ x ∈ W, if κ.1.1 x = true then 1 else 0) + 1 := by
    have h := particles (nxt := nbr) (α := δ₀ d) S κ L hLl htop
    have hR : ∑ x ∈ S, RunK.cnt (initK (δ₀ d) κ.1.1 x)
        = (∑ x ∈ W, if κ.1.1 x = true then 1 else 0)
          + (∑ x ∈ S.filter (fun x => x ∉ VisitedK nbr (δ₀ d) κ),
              if κ.1.1 x = true then 1 else 0) + 1 := by
      rw [Finset.sum_congr rfl fun x _ => hinit x, Finset.sum_add_distrib, hδ, hW,
        Finset.sum_filter_add_sum_filter_not]
    have hE : ∑ x ∈ S, RunK.cnt ((runListK nbr (δ₀ d) κ L).1 x)
        = (∑ x ∈ W, if occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true then 1 else 0)
          + ∑ x ∈ S.filter (fun x => x ∉ VisitedK nbr (δ₀ d) κ),
              if κ.1.1 x = true then 1 else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not S fun x => x ∈ VisitedK nbr (δ₀ d) κ, ← hW,
        hhold]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        have hst := hLs x (Set.mem_univ x)
        simp only [keepsW, Set.mem_empty_iff_false, ite_false] at hst
        cases hc : (runListK nbr (δ₀ d) κ L).1 x with
        | none => simp [occW, RunK.cnt, hc]
        | some n =>
          rw [hc] at hst
          simp only [actives, Option.getD_some] at hst
          obtain rfl : n = 0 := by omega
          simp [occW, RunK.cnt, hc]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hx' := (Finset.mem_filter.1 hx).2
        have hx0 : x ≠ 0 := fun h => hx' (h ▸ h0)
        rw [quiet x hx', hinit, δ₀_of_ne hx0, add_zero]
    omega
  have huse : ∀ x i, κ ∈ UsedE nbr (δ₀ d) x i ↔ i < L.count x := by
    intro x i
    constructor
    · rintro ⟨l, hl, hc, hact⟩
      have h1 : LegalW nbr Set.univ ∅ (δ₀ d) κ (l ++ [x]) :=
        RunK.legalW_snoc.2 ⟨fun k hk => ⟨Set.mem_univ _, by simpa [keepsW] using hl k hk⟩,
          Set.mem_univ _, by simpa [keepsW] using hact⟩
      have := hmax _ h1 x
      rw [List.count_append, List.count_singleton_self] at this
      omega
    · intro h
      obtain ⟨l, t, hLt, hc⟩ := take_at h
      have h1 : LegalW nbr Set.univ ∅ (δ₀ d) κ (l ++ [x]) := by
        refine legal_split (t := t) ?_
        rw [List.append_assoc]
        exact hLt ▸ hLl
      obtain ⟨hl, _, ha⟩ := RunK.legalW_snoc.1 h1
      exact ⟨l, fun k hk => by simpa [keepsW] using (hl k hk).2, hc, by simpa [keepsW] using ha⟩
  have hsum : ∀ (P : Site d → ℕ → Prop) [∀ x i, Decidable (P x i)],
      (∑' x : Site d, ∑' i : ℕ, if κ ∈ UsedE nbr (δ₀ d) x i ∧ P x i then (1 : ℝ≥0∞) else 0)
        = ((∑ x ∈ S, ((Finset.range (L.count x)).filter (P x)).card : ℕ) : ℝ≥0∞) := by
    intro P _
    have inner : ∀ x, (∑' i : ℕ, if κ ∈ UsedE nbr (δ₀ d) x i ∧ P x i then (1 : ℝ≥0∞) else 0)
        = (((Finset.range (L.count x)).filter (P x)).card : ℝ≥0∞) := by
      intro x
      rw [tsum_eq_sum (s := Finset.range (L.count x)) fun i hi => ite_eq_right
        fun h => hi (Finset.mem_range.2 ((huse x i).1 h.1)), Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [(huse x i).2 (Finset.mem_range.1 hi), true_and]
    simp only [inner, Nat.cast_sum]
    refine tsum_eq_sum fun x hx => ?_
    rw [List.count_eq_zero.2 fun h => hx (htop x h).1]
    simp
  have hsite : ∀ (P : Site d → Prop) [DecidablePred P],
      (∑' x : Site d, if x ∈ VisitedK nbr (δ₀ d) κ ∧ P x then (1 : ℝ≥0∞) else 0)
        = ((∑ x ∈ W, if P x then 1 else 0 : ℕ) : ℝ≥0∞) := by
    intro P _
    rw [Nat.cast_sum, tsum_eq_sum (s := W) fun x hx => ite_eq_right
      fun h => hx ((memW x).2 h.1)]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [(memW x).1 hx, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [hsite, hsite, hsum, ← Nat.cast_add, hbal, Nat.cast_add, Nat.cast_one]
  · have hjk : JK nbr (δ₀ d) κ = (jumpCountK κ L : ℕ∞) := by
      refine le_antisymm (iSup₂_le fun l hl => ?_)
        (le_iSup₂ (f := fun l (_ : LegalK nbr (δ₀ d) κ l) => (jumpCountK κ l : ℕ∞)) L hLK)
      have hw : LegalW nbr Set.univ ∅ (δ₀ d) κ l := fun k hk =>
        ⟨Set.mem_univ _, by simpa [keepsW] using hl k hk⟩
      have hc := hmax l hw
      have hsub : ∀ y ∈ l, y ∈ S := fun y hy => by
        have : 0 < L.count y := (List.count_pos_iff.2 hy).trans_le (hc y)
        exact (htop y (List.count_pos_iff.1 this)).1
      rw [ENat.natCast_le_natCast, jumpCount_eq κ l S hsub,
        jumpCount_eq κ L S fun y hy => (htop y hy).1]
      exact Finset.sum_le_sum fun x _ => Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_mono (hc x)))
    rw [hsum, hjk, ← jumpCount_eq κ L S fun y hy => (htop y hy).1]
    rfl
  · obtain ⟨w, hw⟩ := stab_exists {v} κ N hJ hinf
    have hex : ∃ l : List (Site d),
        (∀ (k : ℕ) (hk : k < l.length),
          keepsW {v} l[k] < actives ((runListK nbr (δ₀ d) κ ([] ++ l.take k)).1 l[k])) ∧
        (∀ x, actives ((runListK nbr (δ₀ d) κ ([] ++ l)).1 x) ≤ keepsW {v} x) :=
      ⟨w, fun k hk => (hw.1 k hk).2, fun x => hw.2 x (Set.mem_univ x)⟩
    have hrel : relList v κ 0 = hex.choose := by
      simp only [relList, relExt]
      rw [dite_eq_left hex, List.nil_append]
    obtain ⟨c1, c2⟩ := hex.choose_spec
    have hcl : LegalW nbr Set.univ {v} (δ₀ d) κ hex.choose := fun k hk =>
      ⟨Set.mem_univ _, c1 k hk⟩
    have hck : LegalK nbr (δ₀ d) κ hex.choose := fun k hk => by
      simpa [keepsW] using (legal_free hcl k hk).2
    unfold Held
    rw [hrel]
    constructor
    · intro h
      exact ⟨_, hck, h⟩
    · intro hv
      by_contra h
      have hst : StableW nbr Set.univ ∅ (δ₀ d) κ hex.choose := by
        intro x _
        by_cases hx : x = v
        · subst hx
          simp only [keepsW, Set.mem_empty_iff_false, ite_false]
          exact Nat.le_of_not_lt h
        · have := c2 x
          rw [List.nil_append] at this
          simpa [keepsW, hx] using this
      obtain ⟨_, _, hvis'⟩ :=
        hL (Site d) d nbr Set.univ ∅ (δ₀ d) κ _ (legal_free hcl) hst
      rw [← visitedW_eq, hvis' v] at hv
      obtain ⟨_, k, _, hk⟩ := hv
      exact h (held_keeps _ hcl k hk)

end Lattice

/-! ### Product measures -/

/-- A set which does not depend on one coordinate is independent of it. -/
private lemma indep_coord {ι : Type} [DecidableEq ι] {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] (x : ι) (S : Set (∀ i, β i))
    (hS : MeasurableSet S) (hinv : ∀ f b, Function.update f x b ∈ S ↔ f ∈ S) (B : Set (β x))
    (hB : MeasurableSet B) :
    Measure.infinitePi ν (S ∩ {f | f x ∈ B}) = ν x B * Measure.infinitePi ν S := by
  have h := mp_update ν x
  have hm : MeasurableSet (S ∩ {f | f x ∈ B}) := hS.inter (measurable_pi_apply x hB)
  have e : (fun q : (∀ i, β i) × β x => Function.update q.1 x q.2) ⁻¹' (S ∩ {f | f x ∈ B})
      = S ×ˢ B := by
    ext ⟨f, b⟩
    simp [hinv]
  rw [← h.measure_preimage hm.nullMeasurableSet, e, Measure.prod_prod, mul_comm]

/-! ### The two independences -/

private lemma indep_sleeper {d : ℕ} {lam r p : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : Site d) (S : Set (KEnv d)) (hS : MeasurableSet S)
    (hinv : ∀ (κ : KEnv d) (b : Bool), ((Function.update κ.1.1 x b, κ.1.2), κ.2) ∈ S ↔ κ ∈ S) :
    lawK d lam r p (S ∩ {κ | κ.1.1 x = true}) = ENNReal.ofReal r * lawK d lam r p S := by
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr
  have hm : MeasurableSet (S ∩ {κ : KEnv d | κ.1.1 x = true}) :=
    hS.inter ((show Measurable fun κ : KEnv d => κ.1.1 x by fun_prop)
      (measurableSet_singleton true))
  have h1 : coin r {true} = ENNReal.ofReal r := by simp [coin]
  unfold lawK lawKV
  rw [Measure.prod_apply_symm hm, Measure.prod_apply_symm hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun k => ?_
  rw [Measure.prod_apply_symm (hm.preimage measurable_prodMk_right),
    Measure.prod_apply_symm (hS.preimage measurable_prodMk_right),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  have h := indep_coord (fun _ : Site d => coin r) x ((fun a => ((a, s), k)) ⁻¹' S)
    (hS.preimage (by fun_prop)) (fun a b => hinv ((a, s), k) b) {true} (measurableSet_singleton _)
  rw [h1] at h
  exact h

private lemma indep_retention {d : ℕ} {lam r p : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : Site d) (i : ℕ)
    (S : Set (KEnv d)) (hS : MeasurableSet S)
    (hinv : ∀ (κ : KEnv d) (b : Bool),
      (κ.1, Function.update κ.2 x (Function.update (κ.2 x) i b)) ∈ S ↔ κ ∈ S) :
    lawK d lam r p (S ∩ {κ | κ.2 x i = false})
      = ENNReal.ofReal (1 - p) * lawK d lam r p S := by
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr
  have hm : MeasurableSet (S ∩ {κ : KEnv d | κ.2 x i = false}) :=
    hS.inter ((show Measurable fun κ : KEnv d => κ.2 x i by fun_prop)
      (measurableSet_singleton false))
  have h1 : coin01 p {false} = ENNReal.ofReal (1 - p) := by
    rw [coin01, min_eq_left hp.2, max_eq_right hp.1]
    simp [coin]
  unfold lawK lawKV
  rw [Measure.prod_apply hm, Measure.prod_apply hS,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ab => ?_
  have h := indep_entry (coin01 p) x i (Prod.mk ab ⁻¹' S) (hS.preimage measurable_prodMk_left)
    (fun g b => hinv (ab, g) b) {false} (measurableSet_singleton _)
  rw [h1] at h
  exact h

/-! ### The expectations -/

private lemma alive_retained {d : ℕ} {h : ℕ∞} {ω : Marks d} (k : ℕ) (hk : Alive false h ω k) :
    Retained ω k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hm
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : ∀ n : ℕ, parent^[n] 0 = 0 := fun n => Function.iterate_fixed rfl n
      exact hm (this m)
    have hlt : parent k < k := by unfold parent; omega
    have h2 : (data false h ω (parent k)).1 = true ∧ (ω k).2.2.2 = true := by
      unfold Alive at hk
      rw [data] at hk
      simp only [dite_eq_right hk0, Bool.and_eq_true] at hk
      exact hk.1
    cases m with
    | zero => exact h2.2
    | succ m =>
      rw [Function.iterate_succ_apply] at hm ⊢
      exact ih (parent k) hlt h2.1 m hm

private lemma meas_marks {d : ℕ} {β : Type*} [MeasurableSpace β] (n : ℕ) (f : Marks d → β)
    (hf : ∀ ω ω' : Marks d, (∀ j ≤ n, ω j = ω' j) → f ω = f ω') : Measurable f := by
  have e : f = (fun w : Fin (n + 1) → Mark d =>
      f fun j => if h : j < n + 1 then w ⟨j, h⟩ else (0, false, false, false))
        ∘ fun ω j => ω j.1 := by
    funext ω
    exact hf _ _ fun j hj => by simp [show j < n + 1 by omega]
  rw [e]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun j => measurable_pi_apply _)

open scoped Classical in
private lemma meas_counts {d : ℕ} (seed : Bool) (h : ℕ∞) :
    Measurable (fun ω : Marks d => (newCount seed h ω, jumpTotal seed h ω)) := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.tsum fun k => meas_marks k _ fun ω ω' hk => ?_
    have hA : ∀ j ≤ k, (Alive seed h ω j ↔ Alive seed h ω' j) := fun j hj => by
      unfold Alive
      rw [data_congr seed h j fun i hi => hk i (hi.trans hj)]
    have hq : ∀ j ≤ k, pos ω j = pos ω' j := fun j hj =>
      pos_congr j fun i hi => hk i (hi.trans hj)
    have hN : IsNew seed h ω k ↔ IsNew seed h ω' k :=
      forall₂_congr fun j hj => by rw [hA j hj.le, hq j hj.le, hq k le_rfl]
    exact if_congr (and_congr (hA k le_rfl) hN) rfl rfl
  · refine Measurable.tsum fun k => meas_marks k _ fun ω ω' hk => ?_
    have hD := data_congr seed h k hk
    refine if_congr (by unfold Alive; rw [hD]) ?_ rfl
    unfold emitted
    rw [hD, hk k le_rfl]

private lemma walk_means (hW : WalkReadingStmt) (hC : SubcritStmt) {d : ℕ} {lam r p : ℝ}
    (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp : p < 1 / 8) :
    (∫⁻ κ, (RK nbr (δ₀ d) κ : ℝ≥0∞) ∂lawK d lam r p) = newMean d lam ⊤ r p ∧
    (∫⁻ κ, (JK nbr (δ₀ d) κ : ℝ≥0∞) ∂lawK d lam r p) = jumpMean d lam ⊤ r p ∧
    newMean d lam ⊤ r p ≠ ⊤ ∧ jumpMean d lam ⊤ r p ≠ ⊤ ∧
    Measurable (fun κ : KEnv d => (RK nbr (δ₀ d) κ : ℝ≥0∞)) ∧
    Measurable (fun κ : KEnv d => (JK nbr (δ₀ d) κ : ℝ≥0∞)) := by
  classical
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr
  have hprob : IsProbabilityMeasure (lawK d lam r p) := by
    unfold lawK lawKV
    infer_instance
  obtain ⟨hmeas, hlaw⟩ := hW d lam r p false hd hlam hr hp1
  have hseed : ∀ κ : KEnv d, seedEnv false κ = κ := fun κ => by simp [seedEnv]
  simp only [hseed] at hlaw
  have hcast : Measurable fun n : ℕ∞ => (n : ℝ≥0∞) := measurable_of_countable _
  have hR : Measurable fun κ : KEnv d => (RK nbr (δ₀ d) κ : ℝ≥0∞) :=
    hcast.comp (hmeas (δ₀ d)).1
  have hJ : Measurable fun κ : KEnv d => (JK nbr (δ₀ d) κ : ℝ≥0∞) :=
    hcast.comp (hmeas (δ₀ d)).2
  have hF : Measurable fun κ : KEnv d =>
      ((RK nbr (δ₀ d) κ : ℝ≥0∞), (JK nbr (δ₀ d) κ : ℝ≥0∞)) := hR.prodMk hJ
  have hG : Measurable fun ω : Marks d => (newCount false ⊤ ω, jumpTotal false ⊤ ω) :=
    meas_counts false ⊤
  have push : ∀ g : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable g →
      (∫⁻ κ, g ((RK nbr (δ₀ d) κ : ℝ≥0∞), (JK nbr (δ₀ d) κ : ℝ≥0∞)) ∂lawK d lam r p)
        = ∫⁻ ω, g (newCount false ⊤ ω, jumpTotal false ⊤ ω) ∂marksLaw d lam r p := by
    intro g hg
    rw [← lintegral_map hg hF]
    exact (congrArg (fun μ => ∫⁻ q, g q ∂μ) hlaw).trans (lintegral_map hg hG)
  have h1 := push Prod.fst measurable_fst
  have h2 := push Prod.snd measurable_snd
  obtain ⟨C, hC'⟩ := hC lam hlam p hp0 hp 1
  have hret := (hC' d r ⊤ hd hr).2
  simp only [pow_one] at hret
  set Q := fun ω : Marks d => ∑' k, if Retained ω k then (1 : ℝ≥0∞) else 0 with hQ
  have hQfin : (∫⁻ ω, Q ω ∂marksLaw d lam r p) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hret
  have hN : ∀ ω : Marks d, newCount false ⊤ ω ≤ Q ω := by
    intro ω
    refine ENNReal.tsum_le_tsum fun k => ?_
    split_ifs with h h'
    · exact le_rfl
    · exact absurd (alive_retained k h.1) h'
    · exact zero_le_one
    · exact le_rfl
  have hJm : ∀ ω : Marks d, jumpTotal false ⊤ ω ≤ 2 * Q ω := by
    intro ω
    rw [jumpTotal, hQ]
    simp only
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    split_ifs with h h'
    · have : emitted false ⊤ ω k ≤ 2 := by
        have := Bool.toNat_le (data false ⊤ ω k).2
        unfold emitted
        omega
      rw [mul_one]
      exact_mod_cast this
    · exact absurd (alive_retained k h) h'
    all_goals exact zero_le
  refine ⟨h1, h2, ?_, ?_, hR, hJ⟩
  · exact ne_top_of_le_ne_top hQfin (lintegral_mono hN)
  · refine ne_top_of_le_ne_top ?_ (lintegral_mono hJm)
    rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hQfin

/-- Almost surely every site has infinitely many jump instructions. -/
private lemma ae_jumps {d : ℕ} {lam r p : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ κ ∂lawK d lam r p, ∀ y : Site d, {j : ℕ | κ.1.2 y j ≠ none}.Infinite := by
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := RunK.isProb_coin hr
  have hs : instrLaw d lam {none} < 1 := RunK.instrLaw_sleep_lt_one d hlam
  have one : ∀ (y : Site d) (N : ℕ),
      ∀ᵐ b ∂(Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam),
        ∃ j, N < j ∧ b y j ≠ none := by
    intro y N
    rw [ae_iff]
    have hle : ∀ k : ℕ,
        (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
          {b | ¬ ∃ j, N < j ∧ b y j ≠ none} ≤ instrLaw d lam {none} ^ k := by
      intro k
      obtain ⟨t, ht, hcard⟩ := (Set.Ioi_infinite N).exists_subset_card_eq k
      calc (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
            {b | ¬ ∃ j, N < j ∧ b y j ≠ none}
          ≤ (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
              ((fun b => b y) ⁻¹' Set.pi (t : Set ℕ) fun _ => {none}) := by
            refine measure_mono fun b hb j hj => ?_
            simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hb
            exact hb j (ht hj)
        _ = (Measure.infinitePi fun _ : ℕ => instrLaw d lam)
              (Set.pi (t : Set ℕ) fun _ => {none}) :=
            (measurePreserving_eval_infinitePi
                (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
                y).measure_preimage
              (MeasurableSet.pi t.countable_toSet fun _ _ =>
                MeasurableSet.of_discrete).nullMeasurableSet
        _ = instrLaw d lam {none} ^ k := by
            rw [Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete, Finset.prod_const,
              hcard]
    exact le_antisymm
      (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hs) hle) bot_le
  have all : ∀ᵐ b ∂(Measure.infinitePi fun _ : Site d =>
      Measure.infinitePi fun _ : ℕ => instrLaw d lam),
      ∀ (y : Site d) (N : ℕ), ∃ j, N < j ∧ b y j ≠ none :=
    ae_all_iff.2 fun y => ae_all_iff.2 fun N => one y N
  unfold lawK lawKV
  have hq : Measure.QuasiMeasurePreserving (fun κ : KEnv d => κ.1.2)
      (((Measure.infinitePi fun _ : Site d => coin r).prod
          (Measure.infinitePi fun _ : Site d =>
            Measure.infinitePi fun _ : ℕ => instrLaw d lam)).prod
        (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p))
      (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam) :=
    Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
  filter_upwards [hq.ae all] with κ hκ
  intro y
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨j, hj, hne⟩ := hκ y a
  exact ⟨j, hne, hj⟩

/-! ### Conservation -/

open scoped Classical in
private lemma conserv (hW : WalkReadingStmt) (hC : SubcritStmt) (hL : LeastWStmt)
    (hM : MeasWStmt) {d : ℕ} {lam r p : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) (hp : p < 1 / 8) :
    Summable (fun v : Site d => pRel d lam r p v 0) ∧
      Tm d lam r p = ∑' v : Site d, pRel d lam r p v 0 ∧ 1 ≤ Tm d lam r p ∧
      1 = Tm d lam r p * (sOf lam - r) + (1 - p) * Jm d lam r p + Xm d lam r p := by
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  obtain ⟨hRm, hJmean, hTfin, hJfin, hRmeas, hJmeas⟩ := walk_means hW hC hd hlam hr hp0 hp
  set μ := lawK d lam r p with hμ
  have hprob : IsProbabilityMeasure μ := by
    have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
    have hA : IsProbabilityMeasure (coin r) := by
      have : coin01 r = coin r := by rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
      rw [← this]
      infer_instance
    rw [hμ]
    unfold lawK lawKV
    infer_instance
  have hVm : ∀ x : Site d, MeasurableSet {κ : KEnv d | x ∈ VisitedK nbr (δ₀ d) κ} := by
    intro x
    have h := ((hM (Site d) d nbr Set.univ ∅ (δ₀ d)).2 x).1
    simpa only [visitedW_eq] using h
  have hOm : ∀ x : Site d, MeasurableSet {κ : KEnv d | x ∈ VisitedK nbr (δ₀ d) κ
      ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true} := by
    intro x
    have h := (((hM (Site d) d nbr Set.univ ∅ (δ₀ d)).2 x).2.1 (some 0)).compl
    have e : {κ : KEnv d | x ∈ VisitedK nbr (δ₀ d) κ
          ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true}
        = {κ | x ∈ VisitedK nbr (δ₀ d) κ}
          ∩ {κ | (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = some 0}ᶜ := by
      ext κ
      simp [occW]
    rw [e]
    exact (hVm x).inter h
  have hSm : ∀ x : Site d, MeasurableSet {κ : KEnv d | x ∈ VisitedK nbr (δ₀ d) κ
      ∧ κ.1.1 x = true} := fun x => (hVm x).inter
    ((show Measurable fun κ : KEnv d => κ.1.1 x by fun_prop) (measurableSet_singleton true))
  have hUm : ∀ (x : Site d) (i : ℕ), MeasurableSet (UsedE (d := d) nbr (δ₀ d) x i
      ∩ {κ | κ.1.2 x i ≠ none}) := fun x i => (meas_used x i).inter
    ((show Measurable fun κ : KEnv d => κ.1.2 x i by fun_prop)
      (MeasurableSet.of_discrete (s := {a : Instr d | a ≠ none})))
  have hKm : ∀ (x : Site d) (i : ℕ), MeasurableSet {κ : KEnv d |
      κ ∈ UsedE nbr (δ₀ d) x i ∧ κ.1.2 x i ≠ none ∧ κ.2 x i = false} := by
    intro x i
    have e : {κ : KEnv d | κ ∈ UsedE nbr (δ₀ d) x i ∧ κ.1.2 x i ≠ none ∧ κ.2 x i = false}
        = (UsedE (d := d) nbr (δ₀ d) x i ∩ {κ | κ.1.2 x i ≠ none}) ∩ {κ | κ.2 x i = false} := by
      ext κ
      exact and_assoc.symm
    rw [e]
    exact (hUm x i).inter ((show Measurable fun κ : KEnv d => κ.2 x i by fun_prop)
      (measurableSet_singleton false))
  have ind : ∀ (s : Set (KEnv d)) [DecidablePred (· ∈ s)], MeasurableSet s →
      Measurable (fun κ => if κ ∈ s then (1 : ℝ≥0∞) else 0) ∧
        (∫⁻ κ, (if κ ∈ s then (1 : ℝ≥0∞) else 0) ∂μ) = μ s := by
    intro s _ hs
    refine ⟨Measurable.ite hs measurable_const measurable_const, ?_⟩
    rw [← lintegral_indicator_one hs]
    exact lintegral_congr fun κ => by simp [Set.indicator_apply]
  have sumI : ∀ (s : Site d → Set (KEnv d)) [∀ x, DecidablePred (· ∈ s x)],
      (∀ x, MeasurableSet (s x)) →
      Measurable (fun κ => ∑' x, if κ ∈ s x then (1 : ℝ≥0∞) else 0) ∧
        (∫⁻ κ, ∑' x, (if κ ∈ s x then (1 : ℝ≥0∞) else 0) ∂μ) = ∑' x, μ (s x) := by
    intro s _ hs
    refine ⟨Measurable.tsum fun x => (ind (s x) (hs x)).1, ?_⟩
    rw [lintegral_tsum fun x => (ind (s x) (hs x)).1.aemeasurable]
    exact tsum_congr fun x => (ind (s x) (hs x)).2
  have sumI2 : ∀ (s : Site d → ℕ → Set (KEnv d)) [∀ x i, DecidablePred (· ∈ s x i)],
      (∀ x i, MeasurableSet (s x i)) →
      Measurable (fun κ => ∑' x, ∑' i, if κ ∈ s x i then (1 : ℝ≥0∞) else 0) ∧
        (∫⁻ κ, ∑' x, ∑' i, (if κ ∈ s x i then (1 : ℝ≥0∞) else 0) ∂μ)
          = ∑' x, ∑' i, μ (s x i) := by
    intro s _ hs
    have hm : ∀ x, Measurable fun κ => ∑' i, if κ ∈ s x i then (1 : ℝ≥0∞) else 0 := fun x =>
      Measurable.tsum fun i => (ind (s x i) (hs x i)).1
    refine ⟨Measurable.tsum hm, ?_⟩
    rw [lintegral_tsum fun x => (hm x).aemeasurable]
    refine tsum_congr fun x => ?_
    rw [lintegral_tsum fun i => (ind (s x i) (hs x i)).1.aemeasurable]
    exact tsum_congr fun i => (ind (s x i) (hs x i)).2
  set T := newMean d lam ⊤ r p with hT
  set J := jumpMean d lam ⊤ r p with hJdef
  set A := ∑' x : Site d, μ {κ | x ∈ VisitedK nbr (δ₀ d) κ
    ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true} with hAdef
  -- the range is the sum of the indicators of the visits
  have hrange : ∑' x : Site d, μ {κ | x ∈ VisitedK nbr (δ₀ d) κ} = T := by
    rw [← (sumI _ hVm).2, ← hRm]
    refine lintegral_congr fun κ => ?_
    have h := ENNReal.tsum_set_const (VisitedK nbr (δ₀ d) κ) 1
    rw [mul_one, tsum_subtype (VisitedK nbr (δ₀ d) κ) fun _ => (1 : ℝ≥0∞)] at h
    rw [RK, ← h]
    exact tsum_congr fun x => by simp [Set.indicator_apply]
  -- the sleeper at a site and the visit to it are independent
  have hsleep : ∑' x : Site d, μ {κ | x ∈ VisitedK nbr (δ₀ d) κ ∧ κ.1.1 x = true}
      = ENNReal.ofReal r * T := by
    rw [← hrange, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => indep_sleeper hd hlam hr x _ (hVm x) fun κ b => ?_
    have hoff : ∀ z, z ≠ x → Function.update κ.1.1 x b z = κ.1.1 z := fun z hz =>
      Function.update_of_ne hz _ _
    exact ⟨visited_sleeper (κ := ((Function.update κ.1.1 x b, κ.1.2), κ.2)) (κ' := κ) hoff rfl rfl,
      visited_sleeper (κ := κ) (κ' := ((Function.update κ.1.1 x b, κ.1.2), κ.2))
        (fun z hz => (hoff z hz).symm) rfl rfl⟩
  -- retention is independent of the use of the instruction
  have hkill : ∑' x : Site d, ∑' i : ℕ, μ {κ | κ ∈ UsedE nbr (δ₀ d) x i
        ∧ κ.1.2 x i ≠ none ∧ κ.2 x i = false}
      = ENNReal.ofReal (1 - p)
        * ∑' x : Site d, ∑' i : ℕ, μ (UsedE (d := d) nbr (δ₀ d) x i ∩ {κ | κ.1.2 x i ≠ none}) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    have e : {κ : KEnv d | κ ∈ UsedE nbr (δ₀ d) x i ∧ κ.1.2 x i ≠ none ∧ κ.2 x i = false}
        = (UsedE (d := d) nbr (δ₀ d) x i ∩ {κ | κ.1.2 x i ≠ none}) ∩ {κ | κ.2 x i = false} := by
      ext κ
      exact and_assoc.symm
    rw [e]
    refine indep_retention hd hlam hr hp1 x i _ (hUm x i) fun κ b => ?_
    set κ' : KEnv d := (κ.1, Function.update κ.2 x (Function.update (κ.2 x) i b)) with hκ'
    have hsame : ∀ y j, (y, j) ≠ (x, i) → κ'.2 y j = κ.2 y j := by
      intro y j h
      by_cases hy : y = x
      · subst hy
        have hj : j ≠ i := fun hj => h (by rw [hj])
        simp [hκ', Function.update_of_ne hj]
      · simp [hκ', Function.update_of_ne hy]
    exact and_congr
      ⟨used_retention (κ := κ') (κ' := κ) rfl rfl hsame,
        used_retention (κ := κ) (κ' := κ') rfl rfl fun y j h => (hsame y j h).symm⟩ Iff.rfl
  -- almost every environment
  have hae : ∀ᵐ κ ∂μ, ∃ N : ℕ, (∀ l, LegalK nbr (δ₀ d) κ l → jumpCountK κ l ≤ N) ∧
      ∀ y : Site d, {j : ℕ | κ.1.2 y j ≠ none}.Infinite := by
    have hfin : (∫⁻ κ, (JK nbr (δ₀ d) κ : ℝ≥0∞) ∂μ) ≠ ⊤ := by rw [hJmean]; exact hJfin
    filter_upwards [ae_lt_top hJmeas hfin, ae_jumps (p := p) hd hlam hr] with κ h1 h2
    have h3 : JK nbr (δ₀ d) κ ≠ ⊤ := fun h => by rw [h] at h1; simp at h1
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h3
    refine ⟨N, fun l hl => ?_, h2⟩
    have := le_iSup₂ (f := fun l (_ : LegalK nbr (δ₀ d) κ l) => (jumpCountK κ l : ℕ∞)) l hl
    rw [show (⨆ (l) (_ : LegalK nbr (δ₀ d) κ l), (jumpCountK κ l : ℕ∞)) = JK nbr (δ₀ d) κ
      from rfl, ← hN] at this
    exact_mod_cast this
  have hUsedJ : ∑' x : Site d, ∑' i : ℕ,
      μ (UsedE (d := d) nbr (δ₀ d) x i ∩ {κ | κ.1.2 x i ≠ none}) = J := by
    rw [← (sumI2 _ hUm).2, ← hJmean]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with κ ⟨N, hN, hinf⟩
    exact (pointwise hL κ N hN hinf).2.1
  have hbal : A + ENNReal.ofReal (1 - p) * J = ENNReal.ofReal r * T + 1 := by
    have h : (∫⁻ κ, ((∑' x : Site d, if κ ∈ {κ : KEnv d | x ∈ VisitedK nbr (δ₀ d) κ
              ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true} then (1 : ℝ≥0∞) else 0)
          + ∑' x : Site d, ∑' i : ℕ, if κ ∈ {κ : KEnv d | κ ∈ UsedE nbr (δ₀ d) x i
              ∧ κ.1.2 x i ≠ none ∧ κ.2 x i = false} then (1 : ℝ≥0∞) else 0) ∂μ)
        = ∫⁻ κ, ((∑' x : Site d, if κ ∈ {κ : KEnv d | x ∈ VisitedK nbr (δ₀ d) κ
              ∧ κ.1.1 x = true} then (1 : ℝ≥0∞) else 0) + 1) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with κ ⟨N, hN, hinf⟩
      exact (pointwise hL κ N hN hinf).1
    rw [lintegral_add_left (sumI _ hOm).1, lintegral_add_left (sumI _ hSm).1, (sumI _ hOm).2,
      (sumI2 _ hKm).2, (sumI _ hSm).2, lintegral_one, measure_univ, hkill, hUsedJ,
      hsleep] at h
    exact h
  have hAT : A ≤ T := by
    rw [hAdef, ← hrange]
    exact ENNReal.tsum_le_tsum fun x => measure_mono fun κ h => h.1
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top hTfin hAT
  have hheld : ∀ v : Site d, pRel d lam r p v 0 = μ.real {κ | v ∈ VisitedK nbr (δ₀ d) κ} := by
    intro v
    refine measureReal_congr ?_
    filter_upwards [hae] with κ ⟨N, hN, hinf⟩
    exact propext ((pointwise hL κ N hN hinf).2.2 v)
  have hVfin : ∑' x : Site d, μ {κ | x ∈ VisitedK nbr (δ₀ d) κ} ≠ ⊤ := by
    rw [hrange]; exact hTfin
  have hVsum : Summable fun x : Site d => μ.real {κ | x ∈ VisitedK nbr (δ₀ d) κ} :=
    ENNReal.summable_toReal hVfin
  have hVtsum : ∑' x : Site d, μ.real {κ | x ∈ VisitedK nbr (δ₀ d) κ} = T.toReal := by
    rw [← hrange, ENNReal.tsum_toReal_eq fun x => measure_ne_top _ _]
    rfl
  have hOsum : Summable fun x : Site d => μ.real {κ | x ∈ VisitedK nbr (δ₀ d) κ
      ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true} := ENNReal.summable_toReal hAfin
  have hOtsum : ∑' x : Site d, μ.real {κ | x ∈ VisitedK nbr (δ₀ d) κ
      ∧ occW (holdK nbr Set.univ ∅ (δ₀ d) κ).1 x = true} = A.toReal := by
    rw [hAdef, ENNReal.tsum_toReal_eq fun x => measure_ne_top _ _]
    rfl
  have hTm : Tm d lam r p = T.toReal := rfl
  have hJm : Jm d lam r p = J.toReal := rfl
  have hXm : Xm d lam r p = A.toReal - sOf lam * T.toReal := by
    rw [Xm, ← hμ, hOsum.tsum_sub (hVsum.mul_left _), tsum_mul_left, hOtsum, hVtsum]
  have hreal : A.toReal + (1 - p) * J.toReal = r * T.toReal + 1 := by
    have h := congrArg ENNReal.toReal hbal
    rw [ENNReal.toReal_add hAfin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJfin),
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTfin) ENNReal.one_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (by linarith [hp1.2]), ENNReal.toReal_ofReal hr.1] at h
    exact h
  refine ⟨by simpa only [hheld] using hVsum, ?_, ?_, ?_⟩
  · simp only [hheld, hVtsum, hTm]
  · rw [hTm, ← hVtsum]
    refine le_trans (le_of_eq ?_) (hVsum.le_tsum 0 fun _ _ => measureReal_nonneg)
    have h : {κ : KEnv d | (0 : Site d) ∈ VisitedK nbr (δ₀ d) κ} = Set.univ :=
      Set.eq_univ_of_forall fun κ => origin_visited κ
    rw [h, probReal_univ]
  · rw [hTm, hJm, hXm]
    linear_combination -hreal

theorem ConservStmt_holds : ConservStmt := by
  intro hW hC hL hM lam hlam p hp0 hp
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 : sOf lam < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨0, min (sOf lam) (1 - sOf lam), 1, lt_min hs0 (by linarith), fun d hd r hr => ?_⟩
  have h := abs_le.1 hr
  have h1 := min_le_left (sOf lam) (1 - sOf lam)
  have h2 := min_le_right (sOf lam) (1 - sOf lam)
  exact conserv hW hC hL hM hd hlam ⟨by linarith [h.1], by linarith [h.2]⟩ hp0 hp

end ArwHighDim.Seeded
