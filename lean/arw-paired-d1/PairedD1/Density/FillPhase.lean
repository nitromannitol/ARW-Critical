/-
`FillPhase` (l.308): on the event that the first half of the particles fills the interval, the
phases after the filling of all particles have density at most `3` with respect to fair ones, and
the directions which are left are fresh.
-/
import PairedD1.Density.Statements
import ArwDensity.Conservation
import ArwDensity.BoxOdo
import ArwDensity.ReachStep
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwPoint
open ArwStacks (coin greenMat pot)
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired.FillPhaseAux

variable {d : ℕ}

/-! ### Elementary facts -/

lemma nbr_back (x : Site d) (p : Fin d × Bool) : nbr (nbr x p) (p.1, !p.2) = x := by
  obtain ⟨i, b⟩ := p
  funext j
  by_cases h : j = i
  · subst h
    cases b <;> simp [nbr]
  · simp [nbr, Function.update_of_ne h]

lemma jumpsOut_succ (ω : Stacks d) (x : Site d) (k : ℕ) :
    jumpsOut d ω x (k + 1) = jumpsOut d ω x k + if ω.2 x k ≠ none then 1 else 0 := by
  unfold jumpsOut
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

lemma legal_mem {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)} (hl : Legal d V ω l) :
    ∀ y ∈ l, y ∈ V := fun y hy => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  exact (hl k hk).1

lemma odoV_eq_zero_of_notMem {V : Finset (Site d)} (ω : Stacks d) {x : Site d} (hx : x ∉ V) :
    odoV d V ω x = 0 := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
  rw [List.count_eq_zero.2 fun h => hx (legal_mem hl x h)]
  simp

/-- One use at an active site `a` changes the number of particles at `z` by the jump into `z`
minus the jump out of `z`. -/
lemma count_useInstr (a z : Site d) (ins : Instr d) (η : Site d → Option ℕ)
    (ha : 0 < actives (η a)) :
    ArwMonotonicity.count (useInstr d a ins η z) + (if z = a ∧ ins ≠ none then 1 else 0)
      = ArwMonotonicity.count (η z) + (if ∃ p, ins = some p ∧ nbr a p = z then 1 else 0) := by
  cases ins with
  | none =>
    by_cases h : z = a
    · subst h
      simp [useInstr, count_sleepTry]
    · simp [useInstr, Function.update_of_ne h]
  | some p =>
    have hne : nbr a p ≠ a := nbr_ne a p
    have hex : (∃ q, some p = some q ∧ nbr a q = z) ↔ nbr a p = z := by simp
    simp only [hex, ne_eq, reduceCtorEq, not_false_eq_true, and_true, useInstr]
    by_cases hz : z = nbr a p
    · subst hz
      rw [Function.update_self, Function.update_of_ne hne, count_arrive', ite_eq_right hne,
        ite_eq_left rfl, add_zero]
    · rw [Function.update_of_ne hz, ite_eq_right (Ne.symm hz), add_zero]
      by_cases h : z = a
      · subst h
        rw [Function.update_self, ite_eq_left rfl]
        cases hη : η z with
        | none => simp [hη, actives] at ha
        | some k =>
          simp only [hη, actives, Option.getD_some] at ha ⊢
          simp only [ArwMonotonicity.count]
          omega
      · rw [Function.update_of_ne h, ite_eq_right h, add_zero]

/-! ### The count of particles -/

/-- The number of particles at `x` plus the number of jumps out of `x` is the initial number plus
the number of jumps into `x`. -/
theorem count_add_jumpsOut (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d))
    (hl : Legal d V ω l) (x : Site d) :
    ArwMonotonicity.count ((runList d ω l).1 x) + jumpsOut d ω x (l.count x)
      = ω.1 x + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (l.count y) := by
  induction l using List.reverseRecOn with
  | nil => simp [runList, jumpsOut, jumpsTo, ArwMonotonicity.count]
  | append_singleton l a ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    have hs : (runList d ω (l ++ [a])).1 =
        useInstr d a (ω.2 a (l.count a)) (runList d ω l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    have h1 := count_useInstr a x (ω.2 a (l.count a)) _ ha
    have e : ∀ y, jumpsTo d ω y x ((l ++ [a]).count y) = jumpsTo d ω y x (l.count y)
        + if y = a then (if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0)
          else 0 := by
      intro y
      rw [List.count_append, List.count_singleton]
      by_cases h : y = a
      · subst h
        simp [jumpsTo_succ]
      · simp [h, Ne.symm h]
    have hsum : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x ((l ++ [a]).count y)
        = (∑ y ∈ Finset.univ.image (nbr x), jumpsTo d ω y x (l.count y))
          + if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0 := by
      simp_rw [e]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      congr 1
      by_cases h : ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x
      · have hmem : a ∈ Finset.univ.image (nbr x) := by
          obtain ⟨p, -, rfl⟩ := h
          exact Finset.mem_image.2 ⟨(p.1, !p.2), Finset.mem_univ _, nbr_back a p⟩
        rw [ite_eq_left hmem]
      · rw [ite_eq_right h, ite_self]
    have hout : jumpsOut d ω x ((l ++ [a]).count x) = jumpsOut d ω x (l.count x)
        + if x = a ∧ ω.2 a (l.count a) ≠ none then 1 else 0 := by
      rw [List.count_append, List.count_singleton]
      by_cases h : x = a
      · subst h
        simp [jumpsOut_succ]
      · simp [h, Ne.symm h]
    rw [hs, hsum, hout]
    omega
/-! ### Filling lists -/

/-- Every site of `l` is in `V` and has at least two particles when its turn comes. -/
def FillLegal (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (hk : k < l.length), l[k] ∈ V ∧ 2 ≤ actives ((runList d ω (l.take k)).1 l[k])

lemma fillLegal_nil (V : Finset (Site d)) (ω : Stacks d) : FillLegal d V ω [] := fun k h => by
  simp at h

lemma fillLegal_snoc (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) (a : Site d) :
    FillLegal d V ω (l ++ [a]) ↔
      FillLegal d V ω l ∧ a ∈ V ∧ 2 ≤ actives ((runList d ω l).1 a) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, ha⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using ha

lemma FillLegal.legal {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) : Legal d V ω l :=
  fun k hk => ⟨(hl k hk).1, lt_of_lt_of_le Nat.two_pos (hl k hk).2⟩

/-- A filling list leaves no sleeper, and every site which had a turn keeps a particle. -/
private lemma fill_active {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) :
    ∀ x, ∃ k, (runList d ω l).1 x = some k ∧ (x ∈ l → 1 ≤ k) := by
  induction l using List.reverseRecOn with
  | nil => exact fun x => ⟨ω.1 x, rfl, fun h => by simp at h⟩
  | append_singleton l a ih =>
    rw [fillLegal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    intro x
    have hs : (runList d ω (l ++ [a])).1 =
        useInstr d a (ω.2 a (l.count a)) (runList d ω l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    obtain ⟨m, hm, hm2⟩ : ∃ m, (runList d ω l).1 a = some m ∧ 2 ≤ m := by
      obtain ⟨m, hm, -⟩ := ih a
      rw [hm] at ha
      exact ⟨m, hm, ha⟩
    obtain ⟨n, hn, hn1⟩ := ih x
    have hmem : x ∈ l ++ [a] → x ≠ a → x ∈ l := fun h hne => by
      rcases List.mem_append.1 h with h | h
      · exact h
      · exact absurd (List.mem_singleton.1 h) hne
    rw [hs]
    cases hins : ω.2 a (l.count a) with
    | none =>
      simp only [useInstr]
      by_cases hx : x = a
      · subst hx
        refine ⟨m, ?_, fun _ => by omega⟩
        rw [Function.update_self, hm]
        match m, hm2 with
        | _ + 2, _ => rfl
      · rw [Function.update_of_ne hx]
        exact ⟨n, hn, fun h => hn1 (hmem h hx)⟩
    | some p =>
      have hne : nbr a p ≠ a := nbr_ne a p
      simp only [useInstr]
      by_cases hz : x = nbr a p
      · subst hz
        refine ⟨n + 1, ?_, fun _ => by omega⟩
        rw [Function.update_self, Function.update_of_ne hne, hn]
        rfl
      · rw [Function.update_of_ne hz]
        by_cases hx : x = a
        · subst hx
          refine ⟨m - 1, ?_, fun _ => by omega⟩
          rw [Function.update_self, hm]
          rfl
        · rw [Function.update_of_ne hx]
          exact ⟨n, hn, fun h => hn1 (hmem h hx)⟩

/-- The state after a filling list: every particle is active, and the numbers are `partCount`. -/
lemma fill_state {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (x : Site d) :
    (runList d ω l).1 x = some (partCount d ω (fun y => l.count y) x) := by
  obtain ⟨k, hk, -⟩ := fill_active hl x
  have h1 := count_add_jumpsOut V ω l hl.legal x
  rw [hk] at h1 ⊢
  simp only [ArwMonotonicity.count] at h1
  simp only [partCount]
  congr 1
  omega

lemma fill_two {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (x : Site d) :
    actives ((runList d ω l).1 x) = partCount d ω (fun y => l.count y) x := by
  rw [fill_state hl x]
  rfl

lemma fill_le {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)} (hl : FillLegal d V ω l)
    (x : Site d) : (l.count x : ℕ∞) ≤ fillOdo d V ω x :=
  le_iSup₂ (f := fun (l : List (Site d)) (_ : FillLegal d V ω l) => (l.count x : ℕ∞)) l hl

lemma fillOdo_le_odoV (V : Finset (Site d)) (ω : Stacks d) (x : Site d) :
    fillOdo d V ω x ≤ odoV d V ω x :=
  iSup₂_le fun l (hl : FillLegal d V ω l) =>
    le_iSup₂ (f := fun (l : List (Site d)) (_ : Legal d V ω l) => (l.count x : ℕ∞)) l hl.legal

/-- Two filling lists can be joined: the first one, followed by the turns of the second which it
lacks. -/
lemma fill_join {V : Finset (Site d)} {ω : Stacks d} {l₁ l₂ : List (Site d)}
    (h1 : FillLegal d V ω l₁) (h2 : FillLegal d V ω l₂) :
    ∃ m, FillLegal d V ω (l₁ ++ m) ∧ ∀ x, (l₁ ++ m).count x = max (l₁.count x) (l₂.count x) := by
  induction l₂ using List.reverseRecOn with
  | nil => exact ⟨[], by rwa [List.append_nil], fun x => by simp⟩
  | append_singleton p a ih =>
    rw [fillLegal_snoc] at h2
    obtain ⟨hp, haV, ha⟩ := h2
    obtain ⟨m, hm, hc⟩ := ih hp
    have hsnoc : ∀ x, (p ++ [a]).count x = p.count x + if x = a then 1 else 0 := by
      intro x
      rw [List.count_append, List.count_singleton]
      by_cases hx : x = a
      · subst hx
        simp
      · simp [hx, Ne.symm hx]
    by_cases hlt : p.count a < l₁.count a
    · refine ⟨m, hm, fun x => ?_⟩
      rw [hc x, hsnoc x]
      split_ifs with hx
      · subst hx
        omega
      · rw [add_zero]
    · have hca : (l₁ ++ m).count a = p.count a := by
        rw [hc a]
        omega
      refine ⟨m ++ [a], ?_, fun x => ?_⟩
      · rw [← List.append_assoc, fillLegal_snoc]
        refine ⟨hm, haV, ?_⟩
        rw [fill_two hm]
        rw [fill_two hp] at ha
        refine le_trans ha ?_
        simp only [partCount]
        rw [hca]
        refine Nat.sub_le_sub_right (Nat.add_le_add_left (Finset.sum_le_sum fun y _ => ?_) _) _
        refine jumpsTo_mono ω y a ?_
        change p.count y ≤ (l₁ ++ m).count y
        rw [hc y]
        exact le_max_right _ _
      · have e : (l₁ ++ (m ++ [a])).count x = (l₁ ++ m).count x + if x = a then 1 else 0 := by
          rw [← List.append_assoc, List.count_append, List.count_singleton]
          by_cases hx : x = a
          · subst hx
            simp
          · simp [hx, Ne.symm hx]
        rw [e, hc x, hsnoc x]
        split_ifs with hx
        · subst hx
          omega
        · rw [add_zero, add_zero]

/-- If the filling odometer is finite, one filling list realizes it at all sites. -/
lemma fill_max (V : Finset (Site d)) (ω : Stacks d) (hfin : ∀ x, fillOdo d V ω x ≠ ⊤) :
    ∃ l, FillLegal d V ω l ∧ ∀ x, fillOdo d V ω x = (l.count x : ℕ∞) := by
  have one : ∀ x, ∃ l, FillLegal d V ω l ∧ fillOdo d V ω x ≤ (l.count x : ℕ∞) := by
    intro x
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin x)
    cases n with
    | zero => exact ⟨[], fillLegal_nil _ _, by rw [← hn]; simp⟩
    | succ n =>
      by_contra hcon
      push Not at hcon
      have h : fillOdo d V ω x ≤ (n : ℕ∞) := by
        refine iSup₂_le fun l (hl : FillLegal d V ω l) => ?_
        have := hcon l hl
        rw [← hn, ENat.natCast_lt_natCast] at this
        exact ENat.natCast_le_natCast.2 (Nat.le_of_lt_succ this)
      rw [← hn, ENat.natCast_le_natCast] at h
      omega
  have all : ∀ S : Finset (Site d),
      ∃ l, FillLegal d V ω l ∧ ∀ x ∈ S, fillOdo d V ω x ≤ (l.count x : ℕ∞) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], fillLegal_nil _ _, fun x hx => by simp at hx⟩
    | insert a S _ ih =>
      obtain ⟨l₁, h1, k1⟩ := ih
      obtain ⟨l₂, h2, k2⟩ := one a
      obtain ⟨m, hm, hc⟩ := fill_join h1 h2
      refine ⟨l₁ ++ m, hm, fun x hx => ?_⟩
      rw [hc x]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_trans k2 (ENat.natCast_le_natCast.2 (le_max_right _ _))
      · exact le_trans (k1 x hx) (ENat.natCast_le_natCast.2 (le_max_left _ _))
  obtain ⟨l, hl, k⟩ := all V
  refine ⟨l, hl, fun x => le_antisymm ?_ (fill_le hl x)⟩
  by_cases hx : x ∈ V
  · exact k x hx
  · refine le_trans (fillOdo_le_odoV V ω x) ?_
    rw [odoV_eq_zero_of_notMem ω hx]
    exact zero_le

/-- When the filling is complete every site of `V` holds at most one particle, and an empty site
has had no turn. -/
lemma fill_final {V : Finset (Site d)} {ω : Stacks d} {l : List (Site d)}
    (hl : FillLegal d V ω l) (hmax : ∀ x, fillOdo d V ω x = (l.count x : ℕ∞))
    (x : Site d) (hx : x ∈ V) :
    partCount d ω (fun y => l.count y) x ≤ 1 ∧
      (partCount d ω (fun y => l.count y) x = 0 → l.count x = 0) := by
  refine ⟨?_, fun h0 => ?_⟩
  · by_contra h
    have hl' : FillLegal d V ω (l ++ [x]) := by
      rw [fillLegal_snoc]
      refine ⟨hl, hx, ?_⟩
      rw [fill_two hl]
      omega
    have := fill_le hl' x
    rw [hmax x, ENat.natCast_le_natCast, List.count_append, List.count_singleton_self] at this
    omega
  · by_contra h
    obtain ⟨k, hk, hk1⟩ := fill_active hl x
    have h1 := hk1 (List.count_pos_iff.1 (Nat.pos_of_ne_zero h))
    rw [fill_state hl x, Option.some_inj] at hk
    omega

/-! ### Stacks of directions, all of them jumps -/

/-- The stacks with the particles `g` and the directions `a`. -/
private def stk (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) : Stacks 1 :=
  (g, fun y k => some (a y k))

/-- The initial particles of `x` and those which arrive after `u y` jumps from every `y`. -/
private def inc (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ) (x : Site 1) :
    ℕ :=
  g x + arrivals a u (nbrs x) x

private lemma endConf_eq (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ)
    (x : Site 1) : endConf g a u x = inc g a u x - u x := rfl

private lemma jumpsTo_stk (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (y x : Site 1)
    (k : ℕ) : jumpsTo 1 (stk g a) y x k = ((Finset.range k).filter fun j => nbr y (a y j) = x).card := by
  unfold jumpsTo stk
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  simp

private lemma jumpsOut_stk (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (x : Site 1)
    (k : ℕ) : jumpsOut 1 (stk g a) x k = k := by
  unfold jumpsOut stk
  rw [Finset.filter_true_of_mem fun j _ => by simp, Finset.card_range]

private lemma partCount_stk (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (u : Site 1 → ℕ)
    (x : Site 1) : partCount 1 (stk g a) u x = endConf g a u x := by
  unfold partCount endConf arrivals nbrs
  rw [jumpsOut_stk]
  congr 2
  exact Finset.sum_congr rfl fun y _ => jumpsTo_stk g a y x (u y)

/-- With jumps only, nobody ever sleeps. -/
private lemma state_some (g : Site 1 → ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) (l : List (Site 1)) :
    ∀ x, ∃ n, (runList 1 (stk g a) l).1 x = some n := by
  induction l using List.reverseRecOn with
  | nil => exact fun x => ⟨g x, rfl⟩
  | append_singleton l y ih =>
    intro x
    rw [runList_snoc, toppleAt]
    obtain ⟨p, hp⟩ : ∃ p, (stk g a).2 y ((runList 1 (stk g a) l).2 y) = some p := ⟨_, rfl⟩
    simp only [hp, useInstr]
    have h1 : ∀ z, ∃ n, Function.update (runList 1 (stk g a) l).1 y
        (some (actives ((runList 1 (stk g a) l).1 y) - 1)) z = some n := by
      intro z
      by_cases hz : z = y
      · subst hz
        exact ⟨_, Function.update_self ..⟩
      · rw [Function.update_of_ne hz]
        exact ih z
    by_cases hx : x = nbr y p
    · subst hx
      rw [Function.update_self]
      obtain ⟨n, hn⟩ := h1 (nbr y p)
      rw [hn]
      exact ⟨n + 1, rfl⟩
    · rw [Function.update_of_ne hx]
      exact h1 x

/-- The exact count along a legal list. -/
private lemma legal_count {V : Finset (Site 1)} {g : Site 1 → ℕ}
    {a : Site 1 → ℕ → Fin 1 × Bool} {l : List (Site 1)} (hl : Legal 1 V (stk g a) l)
    (x : Site 1) :
    actives ((runList 1 (stk g a) l).1 x) + l.count x = inc g a (fun y => l.count y) x := by
  have h := count_add_jumpsOut V (stk g a) l hl x
  obtain ⟨n, hn⟩ := state_some g a l x
  rw [jumpsOut_stk, hn] at h
  rw [hn]
  have e : (∑ y ∈ Finset.univ.image (nbr x), jumpsTo 1 (stk g a) y x (l.count y))
      = arrivals a (fun y => l.count y) (nbrs x) x :=
    Finset.sum_congr rfl fun y _ => jumpsTo_stk g a y x _
  rw [e] at h
  exact h

/-! ### Walking particles and filling -/

/-- The particles `g` with one more on every site of `V`. -/
private def plus (V : Finset (Site 1)) (g : Site 1 → ℕ) : Site 1 → ℕ :=
  fun x => g x + if x ∈ V then 1 else 0

private lemma legal_iff_fill (V : Finset (Site 1)) (g : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (l : List (Site 1)) :
    Legal 1 V (stk g a) l ↔ FillLegal 1 V (stk (plus V g) a) l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => fillLegal_nil _ _, fun _ => legal_nil _ _⟩
  | append_singleton l y ih =>
    rw [legal_snoc, fillLegal_snoc, ← ih]
    refine and_congr_right fun hl => and_congr_right fun hy => ?_
    have h1 := legal_count hl y
    have h2 := legal_count (ih.1 hl).legal y
    have e : inc (plus V g) a (fun z => l.count z) y = inc g a (fun z => l.count z) y + 1 := by
      unfold inc plus
      rw [ite_eq_left hy]
      omega
    omega

private lemma walk_eq_fill (V : Finset (Site 1)) (g : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (x : Site 1) :
    walkOdo 1 V g a x = fillOdo 1 V (stk (plus V g) a) x := by
  change (⨆ (l : List (Site 1)) (_ : Legal 1 V (stk g a) l), (l.count x : ℕ∞))
    = ⨆ (l : List (Site 1)) (_ : FillLegal 1 V (stk (plus V g) a) l), (l.count x : ℕ∞)
  exact iSup_congr fun l => iSup_congr_Prop (legal_iff_fill V g a l) fun _ => rfl

private lemma fillLegal_mono {V : Finset (Site 1)} {g g' : Site 1 → ℕ}
    (hg : ∀ x, g x ≤ g' x) {a : Site 1 → ℕ → Fin 1 × Bool} {l : List (Site 1)}
    (hl : FillLegal 1 V (stk g a) l) : FillLegal 1 V (stk g' a) l := by
  induction l using List.reverseRecOn with
  | nil => exact fillLegal_nil _ _
  | append_singleton l y ih =>
    rw [fillLegal_snoc] at hl ⊢
    obtain ⟨hl, hy, h2⟩ := hl
    have hl' := ih hl
    refine ⟨hl', hy, ?_⟩
    have e1 := legal_count hl.legal y
    have e2 := legal_count hl'.legal y
    have : inc g a (fun z => l.count z) y ≤ inc g' a (fun z => l.count z) y :=
      Nat.add_le_add_right (hg y) _
    omega

/-- The directions after `u y` of them are used add their arrivals. -/
private lemma arrivals_add (a : Site 1 → ℕ → Fin 1 × Bool) (u v : Site 1 → ℕ)
    (F : Finset (Site 1)) (x : Site 1) :
    arrivals a (fun y => u y + v y) F x = arrivals a u F x + arrivals (shiftArr u a) v F x := by
  unfold arrivals
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.card_filter]
  rw [Finset.sum_range_add]
  rfl

/-- After a filling of `g` which leaves one particle at every site, the filling of `g + e` is the
walk of the `e` further particles, on the directions which are left. -/
private lemma fill_after {V : Finset (Site 1)} {g e : Site 1 → ℕ}
    {a : Site 1 → ℕ → Fin 1 × Bool} {l₁ : List (Site 1)}
    (h1 : FillLegal 1 V (stk g a) l₁)
    (hfull : ∀ x ∈ V, endConf g a (fun y => l₁.count y) x = 1) (l₂ : List (Site 1)) :
    FillLegal 1 V (stk (g + e) a) (l₁ ++ l₂) ↔
      FillLegal 1 V (stk (plus V e) (shiftArr (fun y => l₁.count y) a)) l₂ := by
  have h1' : FillLegal 1 V (stk (g + e) a) l₁ :=
    fillLegal_mono (fun x => Nat.le_add_right _ _) h1
  induction l₂ using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    exact ⟨fun _ => fillLegal_nil _ _, fun _ => h1'⟩
  | append_singleton l y ih =>
    rw [← List.append_assoc, fillLegal_snoc, fillLegal_snoc]
    refine Iff.trans (and_congr_left' ih) (and_congr_right fun hl => and_congr_right fun hy => ?_)
    have c1 := legal_count (ih.2 hl).legal y
    have c2 := legal_count hl.legal y
    have c0 := legal_count h1.legal y
    have hf := hfull y hy
    rw [endConf_eq] at hf
    have esum : inc (g + e) a (fun z => (l₁ ++ l).count z) y
        + 1 = inc g a (fun z => l₁.count z) y
          + inc (plus V e) (shiftArr (fun y => l₁.count y) a) (fun z => l.count z) y := by
      have ec : (fun z => (l₁ ++ l).count z) = fun z => l₁.count z + l.count z :=
        funext fun z => List.count_append
      unfold inc plus
      rw [ec, arrivals_add, ite_eq_left hy, Pi.add_apply]
      omega
    have ecy : (l₁ ++ l).count y = l₁.count y + l.count y := List.count_append
    omega

private lemma fillOdo_after {V : Finset (Site 1)} {g e : Site 1 → ℕ}
    {a : Site 1 → ℕ → Fin 1 × Bool} {l₁ : List (Site 1)}
    (h1 : FillLegal 1 V (stk g a) l₁)
    (hfull : ∀ x ∈ V, endConf g a (fun y => l₁.count y) x = 1) (x : Site 1) :
    fillOdo 1 V (stk (g + e) a) x = (l₁.count x : ℕ∞)
      + fillOdo 1 V (stk (plus V e) (shiftArr (fun y => l₁.count y) a)) x := by
  have h1' : FillLegal 1 V (stk (g + e) a) l₁ :=
    fillLegal_mono (fun x => Nat.le_add_right _ _) h1
  refine le_antisymm (iSup₂_le fun l (hl : FillLegal 1 V (stk (g + e) a) l) => ?_) ?_
  · obtain ⟨m, hm, hc⟩ := fill_join h1' hl
    have hm2 := (fill_after h1 hfull m).1 hm
    calc (l.count x : ℕ∞) ≤ ((l₁ ++ m).count x : ℕ∞) := by
          rw [hc x]
          exact ENat.natCast_le_natCast.2 (le_max_right _ _)
      _ = (l₁.count x : ℕ∞) + (m.count x : ℕ∞) := by rw [List.count_append, Nat.cast_add]
      _ ≤ _ := add_le_add le_rfl (fill_le hm2 x)
  · set S := stk (plus V e) (shiftArr (fun y => l₁.count y) a) with hS
    have esub : fillOdo 1 V S x
        = ⨆ l : {l // FillLegal 1 V S l}, ((l.1.count x : ℕ) : ℕ∞) :=
      (iSup_subtype' (p := fun l => FillLegal 1 V S l)
        (f := fun l _ => (l.count x : ℕ∞)))
    have : Nonempty {l // FillLegal 1 V S l} := ⟨⟨[], fillLegal_nil _ _⟩⟩
    rw [esub, ENat.add_iSup]
    refine iSup_le fun l => ?_
    have h := (fill_after (e := e) h1 hfull l.1).2 l.2
    have := fill_le h x
    rwa [List.count_append, Nat.cast_add] at this

/-! ### The event that the filling odometer is `u` -/

/-- The directions for which some filling list with counts `u` leaves at most one particle at
every site of `V`. -/
private def filled (V : Finset (Site 1)) (g u : Site 1 → ℕ) :
    Set (Site 1 → ℕ → Fin 1 × Bool) :=
  {a | ∃ l, FillLegal 1 V (stk g a) l ∧ (∀ x, l.count x = u x) ∧ ∀ x ∈ V, endConf g a u x ≤ 1}

private lemma mem_filled_iff (V : Finset (Site 1)) (g u : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) :
    a ∈ filled V g u ↔ ∀ x, fillOdo 1 V (stk g a) x = (u x : ℕ∞) := by
  constructor
  · rintro ⟨l, hl, hc, hp⟩ x
    refine le_antisymm (iSup₂_le fun l' (hl' : FillLegal 1 V (stk g a) l') => ?_) ?_
    · obtain ⟨m, hm, hc'⟩ := fill_join hl hl'
      cases m with
      | nil =>
        have := hc' x
        rw [List.append_nil] at this
        rw [← hc x]
        exact ENat.natCast_le_natCast.2 (by omega)
      | cons b m =>
        have h1 := hm l.length (by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.take_left] at h1
        have h2 := hp b h1.1
        have e : (fun y => l.count y) = u := funext hc
        rw [fill_two hl, partCount_stk, e] at h1
        omega
    · rw [← hc x]
      exact fill_le hl x
  · intro hu
    obtain ⟨l, hl, hmax⟩ := fill_max V (stk g a) fun x => by
      rw [hu x]
      exact ENat.natCast_ne_top _
    have hc : ∀ x, l.count x = u x := fun x => by
      have := (hmax x).symm.trans (hu x)
      exact_mod_cast this
    refine ⟨l, hl, hc, fun x hx => ?_⟩
    have e : (fun y => l.count y) = u := funext hc
    rw [← e, ← partCount_stk]
    exact (fill_final hl hmax x hx).1

/-! ### These events read only the directions below `u` -/

private lemma runList_local (g : Site 1 → ℕ) (a a' : Site 1 → ℕ → Fin 1 × Bool)
    (l : List (Site 1)) (e : ∀ y k, k < l.count y → a y k = a' y k) :
    runList 1 (stk g a) l = runList 1 (stk g a') l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have ih := ih fun z k hk => e z k (by rw [List.count_append]; omega)
    have ea : a y (l.count y) = a' y (l.count y) :=
      e y _ (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [runList_snoc, runList_snoc, ← ih]
    unfold toppleAt
    rw [runList_snd]
    change (useInstr 1 y (some (a y (l.count y))) _, _)
      = (useInstr 1 y (some (a' y (l.count y))) _, _)
    rw [ea]

private lemma fillLegal_local (V : Finset (Site 1)) (g : Site 1 → ℕ)
    (a a' : Site 1 → ℕ → Fin 1 × Bool) (l : List (Site 1))
    (e : ∀ y k, k < l.count y → a y k = a' y k) (hl : FillLegal 1 V (stk g a) l) :
    FillLegal 1 V (stk g a') l := by
  intro k hk
  have er : runList 1 (stk g a) (l.take k) = runList 1 (stk g a') (l.take k) :=
    runList_local g a a' _ fun y j hj =>
      e y j (lt_of_lt_of_le hj ((List.take_sublist k l).count_le y))
  rw [← er]
  exact hl k hk

private lemma endConf_local (g u : Site 1 → ℕ) (a a' : Site 1 → ℕ → Fin 1 × Bool)
    (e : ∀ y k, k < u y → a y k = a' y k) (x : Site 1) : endConf g a u x = endConf g a' u x := by
  have : arrivals a u (nbrs x) x = arrivals a' u (nbrs x) x :=
    Finset.sum_congr rfl fun y _ => congrArg Finset.card
      (Finset.filter_congr fun j hj => by rw [e y j (Finset.mem_range.1 hj)])
  unfold endConf
  rw [this]

private lemma filled_local (V : Finset (Site 1)) (g u : Site 1 → ℕ)
    (a a' : Site 1 → ℕ → Fin 1 × Bool) (e : ∀ y k, k < u y → a y k = a' y k)
    (hA : a ∈ filled V g u) : a' ∈ filled V g u := by
  obtain ⟨l, hl, hc, hp⟩ := hA
  refine ⟨l, fillLegal_local V g a a' l (fun y k hk => e y k (by rwa [hc y] at hk)) hl, hc,
    fun x hx => ?_⟩
  rw [← endConf_local g u a a' e x]
  exact hp x hx

/-- A set of direction lists which is decided by finitely many entries is measurable. -/
private lemma measurableSet_of_entries (S : Finset (Site 1 × ℕ))
    (A : Set (Site 1 → ℕ → Fin 1 × Bool))
    (hA : ∀ a a', (∀ p ∈ S, a p.1 p.2 = a' p.1 p.2) → a ∈ A → a' ∈ A) :
    MeasurableSet A := by
  set r : (Site 1 → ℕ → Fin 1 × Bool) → (S → Fin 1 × Bool) := fun a p => a p.1.1 p.1.2 with hr
  have hm : Measurable r := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  have e : A = r ⁻¹' (r '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) fun a ha => ?_
    obtain ⟨a', h', he⟩ := ha
    exact hA a' a (fun p hp => congrFun he ⟨p, hp⟩) h'
  rw [e]
  exact hm (Set.toFinite (r '' A)).measurableSet

/-- `u` vanishes off `V`, so an event which reads the directions below `u` is measurable. -/
private lemma measurableSet_of_below (V : Finset (Site 1)) (u : Site 1 → ℕ)
    (hu : ∀ y, y ∉ V → u y = 0) (A : Set (Site 1 → ℕ → Fin 1 × Bool))
    (hA : ∀ a a', (∀ y k, k < u y → a y k = a' y k) → a ∈ A → a' ∈ A) : MeasurableSet A := by
  refine measurableSet_of_entries (V ×ˢ Finset.range (∑ y ∈ V, u y)) A fun a a' e =>
    hA a a' fun y k hk => ?_
  have hy : y ∈ V := by
    by_contra hy
    rw [hu y hy] at hk
    omega
  exact e (y, k) (Finset.mem_product.2 ⟨hy, Finset.mem_range.2
    (lt_of_lt_of_le hk (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy))⟩)

/-! ### Fresh directions -/

private lemma map_uncurry_arrows :
    (arrowMeasure 1).map (fun a (p : Site 1 × ℕ) => a p.1 p.2)
      = Measure.infinitePi fun _ : Site 1 × ℕ => arrowLaw 1 :=
  Measure.infinitePi_map_curry_symm fun (_ : Site 1) (_ : ℕ) => arrowLaw 1

private lemma measurable_entry (p : Site 1 × ℕ) :
    Measurable fun a : Site 1 → ℕ → Fin 1 × Bool => a p.1 p.2 :=
  (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private lemma map_entry (p : Site 1 × ℕ) :
    (arrowMeasure 1).map (fun a => a p.1 p.2) = arrowLaw 1 := by
  have e : (fun a : Site 1 → ℕ → Fin 1 × Bool => a p.1 p.2)
      = (fun f : Site 1 × ℕ → Fin 1 × Bool => f p) ∘ fun a p => a p.1 p.2 := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply p) (Measurable.of_eval measurable_entry),
    map_uncurry_arrows, Measure.infinitePi_map_eval]

lemma iIndepFun_entries :
    iIndepFun (fun (p : Site 1 × ℕ) (a : Site 1 → ℕ → Fin 1 × Bool) => a p.1 p.2)
      (arrowMeasure 1) := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_entry).2 ?_
  rw [map_uncurry_arrows]
  exact congrArg _ (funext fun p => (map_entry p).symm)

private lemma measurable_shiftArr (u : Site 1 → ℕ) : Measurable (shiftArr u) :=
  Measurable.of_eval fun y => Measurable.of_eval fun k =>
    (measurable_pi_apply (u y + k)).comp (measurable_pi_apply y)

/-- Removing a fixed number of directions at every site does not change their law. -/
lemma shiftArr_preserving (u : Site 1 → ℕ) :
    MeasurePreserving (shiftArr u) (arrowMeasure 1) (arrowMeasure 1) := by
  have hT := measurable_shiftArr u
  refine ⟨hT, ?_⟩
  set g : Site 1 × ℕ → Site 1 × ℕ := fun p => (p.1, u p.1 + p.2) with hg
  have ginj : Function.Injective g := by
    rintro ⟨y, k⟩ ⟨z, j⟩ e
    simp only [hg, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact Prod.ext rfl (by simpa using e)
  have h1 := (iIndepFun_entries.precomp ginj).map_fun_eq_infinitePi_map
    fun p => measurable_entry (g p)
  have h2 := iIndepFun_entries.map_fun_eq_infinitePi_map measurable_entry
  refine (MeasurableEquiv.curry (Site 1) ℕ (Fin 1 × Bool)).symm.map_measurableEquiv_injective ?_
  change ((arrowMeasure 1).map (shiftArr u)).map
      (fun (a : Site 1 → ℕ → Fin 1 × Bool) (p : Site 1 × ℕ) => a p.1 p.2)
    = (arrowMeasure 1).map (fun (a : Site 1 → ℕ → Fin 1 × Bool) (p : Site 1 × ℕ) => a p.1 p.2)
  rw [Measure.map_map (Measurable.of_eval measurable_entry) hT]
  change (arrowMeasure 1).map
    (fun (a : Site 1 → ℕ → Fin 1 × Bool) (p : Site 1 × ℕ) => a (g p).1 (g p).2) = _
  rw [h1, h2]
  refine congrArg _ (funext fun p => ?_)
  rw [map_entry, map_entry]

/-- An event which reads only the directions below `u` is independent of the directions from `u`
on, which have the law of fresh ones. -/
private lemma fresh (u : Site 1 → ℕ) (A B : Set (Site 1 → ℕ → Fin 1 × Bool))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hloc : ∀ a a', (∀ y k, k < u y → a y k = a' y k) → a ∈ A → a' ∈ A) :
    arrowMeasure 1 (A ∩ shiftArr u ⁻¹' B) = arrowMeasure 1 A * arrowMeasure 1 B := by
  rw [← (shiftArr_preserving u).measure_preimage hB.nullMeasurableSet]
  set m : Site 1 × ℕ → MeasurableSpace (Site 1 → ℕ → Fin 1 × Bool) := fun p =>
    MeasurableSpace.comap (fun a => a p.1 p.2) inferInstance with hm
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p =>
    Measurable.comap_le (measurable_entry p)
  have hind : iIndep m (arrowMeasure 1) :=
    (iIndepFun_iff_iIndep _ _ _).1 iIndepFun_entries
  set S : Set (Site 1 × ℕ) := {p | p.2 < u p.1} with hS
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have entry : ∀ (T : Set (Site 1 × ℕ)) (p : Site 1 × ℕ), p ∈ T →
      Measurable[⨆ q ∈ T, m q] fun a : Site 1 → ℕ → Fin 1 × Bool => a p.1 p.2 := fun T p hp =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) p hp)
  set e : (Site 1 → ℕ → Fin 1 × Bool) → Site 1 → ℕ → Fin 1 × Bool :=
    fun a y k => if k < u y then a y k else (0, true) with he
  have hem : Measurable[⨆ q ∈ S, m q] e := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun k => ?_
    by_cases hk : k < u y
    · have : (fun a => e a y k) = fun a => a y k := funext fun _ => ite_eq_left hk
      rw [this]
      exact entry S (y, k) hk
    · have : (fun a => e a y k) = fun _ => ((0 : Fin 1), true) := funext fun _ => ite_eq_right hk
      rw [this]
      exact measurable_const
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] (shiftArr u) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    refine entry Sᶜ (y, u y + k) ?_
    change ¬ u y + k < u y
    omega
  have eA : A = e ⁻¹' A := by
    ext a
    have h1 : ∀ y k, k < u y → a y k = e a y k := fun y k hk => (ite_eq_left hk).symm
    exact ⟨hloc a (e a) h1, hloc (e a) a fun y k hk => (h1 y k hk).symm⟩
  have mA : MeasurableSet[⨆ q ∈ S, m q] A := by
    rw [eA]
    exact hem hA
  exact (Indep_iff _ _ _).1 key A _ mA (hsm hB)

/-! ### The proof -/

/-- A vector of counts on `V` as counts on the line. -/
private def ext0 (V : Finset (Site 1)) (f : V → ℕ) : Site 1 → ℕ :=
  fun y => if hy : y ∈ V then f ⟨y, hy⟩ else 0

private lemma ext0_off (V : Finset (Site 1)) (f : V → ℕ) (y : Site 1) (hy : y ∉ V) :
    ext0 V f y = 0 := dite_eq_right hy

private lemma ext0_count {V : Finset (Site 1)} {g : Site 1 → ℕ} {a : Site 1 → ℕ → Fin 1 × Bool}
    {l : List (Site 1)} (hl : FillLegal 1 V (stk g a) l) (y : Site 1) :
    ext0 V (fun v => l.count v.1) y = l.count y := by
  unfold ext0
  split_ifs with hy
  · rfl
  · exact (List.count_eq_zero.2 fun h => hy (legal_mem hl.legal y h)).symm

private lemma ext0_injective (V : Finset (Site 1)) : Function.Injective (ext0 V) := by
  intro f g h
  funext v
  have := congrFun h v.1
  simpa [ext0, v.2] using this

private lemma filled_disjoint (V : Finset (Site 1)) (g : Site 1 → ℕ) :
    Pairwise (Function.onFun Disjoint fun f : V → ℕ => filled V g (ext0 V f)) := by
  intro f f' hf
  refine Set.disjoint_left.2 fun a h1 h2 => hf (ext0_injective V (funext fun y => ?_))
  have e := ((mem_filled_iff V g _ a).1 h1 y).symm.trans ((mem_filled_iff V g _ a).1 h2 y)
  exact_mod_cast e

private lemma measurableSet_filled (V : Finset (Site 1)) (g : Site 1 → ℕ) (f : V → ℕ) :
    MeasurableSet (filled V g (ext0 V f)) :=
  measurableSet_of_below V _ (ext0_off V f) _ fun a a' e => filled_local V g _ a a' e

end ArwPaired.FillPhaseAux

namespace ArwPaired

open FillPhaseAux

theorem FillPhase_holds (hG : Green1) (hFin : OdoFinite) (hP : Parity1) : FillPhase := by
  obtain ⟨c, hc, hPar⟩ := hP
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨8 * Real.log 2 / c, div_pos (by positivity) hc, fun m hm h k hk hmean => ?_⟩
  set V := cube 1 m with hV
  set h' : Site 1 → ℕ := fun x => h x / 2 with hh'
  set e : Site 1 → ℕ := fun x => h x - h x / 2 with he
  have hsplit : h = h' + e := funext fun x => by
    simp only [hh', he, Pi.add_apply]
    omega
  have hcard : V.card = m := by simp [hV, cube]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : 8 * Real.log 2 / c * (m : ℝ) ^ 2 ≤ k := hk
  have hk0 : (0 : ℝ) < k :=
    lt_of_lt_of_le (mul_pos (div_pos (by positivity) hc) (by positivity)) hk'
  -- the second half has enough mean visits
  have hmean2 : ∀ j : V, (k : ℝ) / 4 ≤ meanVisits 1 V e j := by
    intro j
    have hnn : ∀ i : V, 0 ≤ greenMat 1 V j i := fun i =>
      ((hG m hm V V (isSeg_cube m) subset_rfl).2 j i).1
    have h1 : meanVisits 1 V h j / 2 ≤ meanVisits 1 V e j := by
      unfold meanVisits pot Matrix.mulVec dotProduct
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hnn i)
      have : h i.1 ≤ 2 * e i.1 := by
        simp only [he]
        omega
      have : (h i.1 : ℝ) ≤ 2 * (e i.1 : ℝ) := by exact_mod_cast this
      linarith
    have := hmean j
    linarith
  -- the parities of the second walk
  have hpar : ∀ β : V → Bool,
      arrowMeasure 1 {b | ∀ j : V, (walkOdo 1 V e b j).toNat % 2 = (β j).toNat}
        ≤ ENNReal.ofReal (3 * (1 / 2) ^ m) := by
    intro β
    refine le_trans (hPar m hm V (isSeg_cube m) e (k / 4) (by positivity) hmean2 β)
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hcard]
    have hexp : Real.exp (-c * (k / 4) / (2 * m)) ≤ (1 / 2) ^ m := by
      have e2 : ((1 : ℝ) / 2) ^ m = Real.exp (-(m * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
      rw [e2, Real.exp_le_exp, div_le_iff₀ (by positivity)]
      have h1 : 8 * Real.log 2 * (m : ℝ) ^ 2 ≤ c * k := by
        have := mul_le_mul_of_nonneg_left hk' hc.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
      nlinarith
    have h2 : (2 : ℝ) ^ m * Real.exp (-c * (k / 4) / (2 * m)) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left hexp (by positivity)) ?_
      rw [← mul_pow]
      norm_num
    rw [mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- it is enough to treat measurable sets
  intro E
  set ρ := (fairBits V).prod (arrowMeasure 1) with hρ
  suffices main : ∀ F : Set ((V → Bool) × (Site 1 → ℕ → Fin 1 × Bool)), MeasurableSet F →
      arrowMeasure 1 {a | Filled V (half (h, a)) ∧ (parOf V (h, a), restArr V (h, a)) ∈ F}
        ≤ 3 * ρ F by
    have h1 := main (toMeasurable ρ E) (measurableSet_toMeasurable _ _)
    rw [measure_toMeasurable] at h1
    refine le_trans (measure_mono ?_) h1
    intro a ha
    exact ⟨ha.1, subset_toMeasurable ρ E ha.2⟩
  intro F hF
  have : IsProbabilityMeasure (fairBits V) := by
    unfold fairBits
    infer_instance
  set φ : (V → Bool) → ℝ≥0∞ := fun p => arrowMeasure 1 (Prod.mk p ⁻¹' F) with hφ
  set A : (V → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool) := fun f =>
    filled V h' (ext0 V f) ∩ {a | ∀ x ∈ V, endConf h' a (ext0 V f) x = 1} with hA
  set W : (V → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool) := fun g =>
    filled V (plus V e) (ext0 V g) with hW
  set pat : (V → ℕ) → (V → ℕ) → V → Bool := fun f g x => decide ((f x + g x) % 2 = 1) with hpat
  set B : (V → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool) := fun f =>
    ⋃ g : V → ℕ, W g ∩ shiftArr (ext0 V g) ⁻¹' (Prod.mk (pat f g) ⁻¹' F) with hB
  have hFs : ∀ p : V → Bool, MeasurableSet (Prod.mk p ⁻¹' F) := fun p => measurable_prodMk_left hF
  have hWm : ∀ g, MeasurableSet (W g) := fun g => measurableSet_filled V _ g
  have hBm : ∀ f, MeasurableSet (B f) := fun f => MeasurableSet.iUnion fun g =>
    (hWm g).inter (measurable_shiftArr _ (hFs _))
  have hAloc : ∀ f, ∀ a a', (∀ y k, k < ext0 V f y → a y k = a' y k) → a ∈ A f → a' ∈ A f := by
    intro f a a' hag ha
    refine ⟨filled_local V h' _ a a' hag ha.1, fun x hx => ?_⟩
    rw [← endConf_local h' _ a a' hag x]
    exact ha.2 x hx
  have hAm : ∀ f, MeasurableSet (A f) := fun f =>
    measurableSet_of_below V _ (ext0_off V f) _ (hAloc f)
  have hAdisj : Pairwise (Function.onFun Disjoint A) := fun f f' hf =>
    (filled_disjoint V h' hf).mono Set.inter_subset_left Set.inter_subset_left
  -- the event, stack by stack
  have hcover : ∀ᵐ a ∂arrowMeasure 1,
      a ∈ {a | Filled V (half (h, a)) ∧ (parOf V (h, a), restArr V (h, a)) ∈ F} →
        a ∈ ⋃ f, A f ∩ shiftArr (ext0 V f) ⁻¹' B f := by
    filter_upwards [hFin] with a ha
    rintro ⟨hfill, hmem⟩
    have hfin' : ∀ x, fillOdo 1 V (stk h' a) x ≠ ⊤ := fun x =>
      ne_top_of_le_ne_top (ha V h' x) (fillOdo_le_odoV V (stk h' a) x)
    obtain ⟨l₁, hl₁, hmax₁⟩ := fill_max V (stk h' a) hfin'
    set f : V → ℕ := fun v => l₁.count v.1 with hf
    have euf : ext0 V f = fun y => l₁.count y := funext fun y => ext0_count hl₁ y
    have efill : (fun y => (fOdo V (half (h, a)) y).toNat) = ext0 V f := funext fun y => by
      change (fillOdo 1 V (stk h' a) y).toNat = _
      rw [hmax₁ y, ENat.toNat_natCast, euf]
    have hfull : ∀ x ∈ V, endConf h' a (fun y => l₁.count y) x = 1 := by
      intro x hx
      have := hfill x hx
      rw [efill, euf] at this
      exact this
    have hAa : a ∈ A f := by
      refine ⟨⟨l₁, hl₁, fun x => by rw [euf], fun x hx => ?_⟩, fun x hx => ?_⟩
      · rw [euf]
        exact (hfull x hx).le
      · rw [euf]
        exact hfull x hx
    set b := shiftArr (ext0 V f) a with hb
    have hsum : ∀ x, fillOdo 1 V (stk h a) x
        = (l₁.count x : ℕ∞) + fillOdo 1 V (stk (plus V e) b) x := by
      intro x
      rw [hb, euf, hsplit]
      exact fillOdo_after hl₁ hfull x
    have hfin : ∀ x, fillOdo 1 V (stk h a) x ≠ ⊤ := fun x =>
      ne_top_of_le_ne_top (ha V h x) (fillOdo_le_odoV V (stk h a) x)
    have hfin₂ : ∀ x, fillOdo 1 V (stk (plus V e) b) x ≠ ⊤ := fun x htop => by
      apply hfin x
      rw [hsum x, htop, add_top]
    obtain ⟨l₂, hl₂, hmax₂⟩ := fill_max V (stk (plus V e) b) hfin₂
    set g : V → ℕ := fun v => l₂.count v.1 with hg
    have eug : ext0 V g = fun y => l₂.count y := funext fun y => ext0_count hl₂ y
    have hWb : b ∈ W g := (mem_filled_iff V _ _ b).2 fun x => by rw [hmax₂ x, eug]
    have eall : (fun y => (fOdo V (h, a) y).toNat)
        = fun y => ext0 V f y + ext0 V g y := funext fun y => by
      change (fillOdo 1 V (stk h a) y).toNat = _
      rw [hsum y, hmax₂ y, ← Nat.cast_add, ENat.toNat_natCast, euf, eug]
    have epar : parOf V (h, a) = pat f g := funext fun x => by
      have := congrFun eall x.1
      simp only [parOf, hpat]
      rw [this]
      simp only [ext0, dite_eq_left x.2]
    have erest : restArr V (h, a) = shiftArr (ext0 V g) b := by
      unfold restArr
      rw [eall, hb]
      funext y k
      simp only [shiftArr, add_assoc]
    refine Set.mem_iUnion.2 ⟨f, hAa, Set.mem_iUnion.2 ⟨g, hWb, ?_⟩⟩
    change (pat f g, shiftArr (ext0 V g) b) ∈ F
    rw [← epar, ← erest]
    exact hmem
  -- the second walk
  have hBbound : ∀ f, arrowMeasure 1 (B f) ≤ 3 * ρ F := by
    intro f
    have h1 : arrowMeasure 1 (B f) ≤ ∑' g, arrowMeasure 1 (W g) * φ (pat f g) := by
      refine le_trans (measure_iUnion_le _) (le_of_eq (tsum_congr fun g => ?_))
      exact fresh (ext0 V g) (W g) _ (hWm g) (hFs _) fun a a' hag => filled_local V _ _ a a' hag
    have h2 : ∑' g, arrowMeasure 1 (W g) * φ (pat f g)
        = ∑ p : V → Bool, (∑' g, if pat f g = p then arrowMeasure 1 (W g) else 0) * φ p := by
      simp_rw [← ENNReal.tsum_mul_right]
      rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine tsum_congr fun g => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    have h3 : ∀ p : V → Bool, (∑' g, if pat f g = p then arrowMeasure 1 (W g) else 0)
        ≤ ENNReal.ofReal (3 * (1 / 2) ^ m) := by
      intro p
      set W' : (V → ℕ) → Set (Site 1 → ℕ → Fin 1 × Bool) := fun g =>
        if pat f g = p then W g else ∅ with hW'
      have e1 : ∀ g, (if pat f g = p then arrowMeasure 1 (W g) else 0)
          = arrowMeasure 1 (W' g) := fun g => by
        simp only [hW']
        split_ifs <;> simp
      have hsub : ∀ g, W' g ⊆ W g := fun g => by
        simp only [hW']
        split_ifs
        · exact subset_rfl
        · exact Set.empty_subset _
      have hdis : Pairwise (Function.onFun Disjoint W') := fun g g' hg =>
        (filled_disjoint V _ hg).mono (hsub g) (hsub g')
      have hm' : ∀ g, MeasurableSet (W' g) := fun g => by
        simp only [hW']
        split_ifs
        · exact hWm g
        · exact MeasurableSet.empty
      rw [tsum_congr e1, ← measure_iUnion hdis hm']
      refine le_trans (measure_mono (Set.iUnion_subset fun g b hb => ?_))
        (hpar fun j => decide ((f j + (p j).toNat) % 2 = 1))
      simp only [hW'] at hb
      split_ifs at hb with hg
      · intro j
        have ew : walkOdo 1 V e b j.1 = (g j : ℕ∞) := by
          rw [walk_eq_fill, (mem_filled_iff V _ _ b).1 hb j.1]
          simp only [ext0, dite_eq_left j.2]
        have ep : p j = decide ((f j + g j) % 2 = 1) := by rw [← hg]
        rw [ew, ENat.toNat_natCast, ep]
        by_cases hodd : (f j + g j) % 2 = 1
        · rw [decide_eq_true hodd]
          by_cases h5 : (f j + Bool.toNat true) % 2 = 1
          · rw [decide_eq_true h5]
            simp only [Bool.toNat_true] at h5 ⊢
            omega
          · rw [decide_eq_false h5]
            simp only [Bool.toNat_true, Bool.toNat_false] at h5 ⊢
            omega
        · rw [decide_eq_false hodd]
          by_cases h5 : (f j + Bool.toNat false) % 2 = 1
          · rw [decide_eq_true h5]
            simp only [Bool.toNat_true, Bool.toNat_false] at h5 ⊢
            omega
          · rw [decide_eq_false h5]
            simp only [Bool.toNat_false] at h5 ⊢
            omega
      · exact absurd hb (Set.notMem_empty b)
    have hρF : ρ F = ∑ p : V → Bool, φ p * ENNReal.ofReal ((1 / 2) ^ m) := by
      rw [hρ, Measure.prod_apply hF, lintegral_fintype]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hs : fairBits V {p} = ENNReal.ofReal ((1 / 2) ^ m) := by
        have hcoin : ∀ b : Bool, (coin (1 / 2)).toMeasure {b} = ENNReal.ofReal (1 / 2) := by
          intro b
          rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
          have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
            rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
          cases b <;> simp [coin, PMF.ofFintype_apply, ENNReal.one_sub_inv_two]
        unfold fairBits
        rw [Measure.pi_singleton, Finset.prod_congr rfl fun i _ => hcoin (p i),
          Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard,
          ENNReal.ofReal_pow (by norm_num)]
      rw [hs]
    refine le_trans h1 (le_trans (le_of_eq h2) ?_)
    rw [hρF, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    refine le_trans (mul_le_mul_left (h3 p) _) (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    ring
  -- the first stage
  calc arrowMeasure 1 {a | Filled V (half (h, a)) ∧ (parOf V (h, a), restArr V (h, a)) ∈ F}
      ≤ arrowMeasure 1 (⋃ f, A f ∩ shiftArr (ext0 V f) ⁻¹' B f) := measure_mono_ae hcover
    _ ≤ ∑' f, arrowMeasure 1 (A f ∩ shiftArr (ext0 V f) ⁻¹' B f) := measure_iUnion_le _
    _ = ∑' f, arrowMeasure 1 (A f) * arrowMeasure 1 (B f) :=
        tsum_congr fun f => fresh (ext0 V f) (A f) (B f) (hAm f) (hBm f) (hAloc f)
    _ ≤ ∑' f, arrowMeasure 1 (A f) * (3 * ρ F) :=
        ENNReal.tsum_le_tsum fun f => mul_le_mul_right (hBbound f) _
    _ = (∑' f, arrowMeasure 1 (A f)) * (3 * ρ F) := ENNReal.tsum_mul_right
    _ ≤ 1 * (3 * ρ F) := by
        refine mul_le_mul_left ?_ _
        rw [← measure_iUnion hAdisj hAm]
        exact prob_le_one
    _ = 3 * ρ F := one_mul _

end ArwPaired

#print axioms ArwPaired.FillPhase_holds
