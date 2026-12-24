/-
The interval with fair steps. The letters at index zero have no cycle exactly when they step left
below some point and right from it on, so there are `n + 1` such patterns, each of probability
`2⁻ⁿ`.
-/
import ArwStacks.PopMeasurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

namespace Line

variable {n : ℕ} (line : Net (Fin n) fun _ => Bool) (ν : Measure (Bits (Fin n)))

/-- The environments whose letters at zero step left below `B` and right from `B` on. -/
private def point (B : ℕ) : Set (Env fun _ : Fin n => Bool) :=
  {ω | ∀ i : Fin n, ω.1 i 0 = decide (B ≤ i.1)}

private lemma true_succ (ht : ∀ i, line.head i true
      = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none)
    (hf : ∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
    (a : Fin n → Bool) (ha : line.Acyclic a) (i : ℕ) (hi : i + 1 < n)
    (h : a ⟨i, by omega⟩ = true) : a ⟨i + 1, hi⟩ = true := by
  by_contra hc
  rw [Bool.not_eq_true] at hc
  set x : Fin n := ⟨i, by omega⟩ with hx
  set y : Fin n := ⟨i + 1, hi⟩ with hy
  have hxy : line.head x (a x) = some y := by
    rw [h, ht, dite_eq_left (show x.1 + 1 < n from hi)]
  have hyx : line.head y (a y) = some x := by
    rw [hc, hf, ite_eq_right (show y.1 ≠ 0 from Nat.succ_ne_zero i)]
    rfl
  obtain ⟨k, hk, hout⟩ := ha {x, y} ⟨x, by simp⟩
  rcases Finset.mem_insert.1 hk with rfl | hk
  · exact hout y (by simp) hxy
  · rw [Finset.mem_singleton] at hk
    subst hk
    exact hout x (by simp) hyx

private lemma exists_point (ht : ∀ i, line.head i true
      = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none)
    (hf : ∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
    (a : Fin n → Bool) (ha : line.Acyclic a) :
    ∃ B ≤ n, ∀ i : Fin n, a i = decide (B ≤ i.1) := by
  classical
  have up : ∀ i : Fin n, a i = true → ∀ m (hm : i.1 + m < n), a ⟨i.1 + m, hm⟩ = true := by
    intro i hi m
    induction m with
    | zero => exact fun _ => hi
    | succ m ih =>
      intro hm
      exact true_succ line ht hf a ha (i.1 + m) hm (ih (by omega))
  have hex : ∃ B, B = n ∨ ∃ h : B < n, a ⟨B, h⟩ = true := ⟨n, Or.inl rfl⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (Or.inl rfl), fun i => ?_⟩
  by_cases hi : Nat.find hex ≤ i.1
  · rw [decide_eq_true hi]
    rcases Nat.find_spec hex with h | ⟨h, hB⟩
    · omega
    · have := up ⟨_, h⟩ hB (i.1 - Nat.find hex) (by dsimp only; omega)
      simpa only [Nat.add_sub_cancel' hi] using this
  · rw [decide_eq_false hi, ← Bool.not_eq_true]
    exact fun hc => hi (Nat.find_min' hex (Or.inr ⟨i.2, hc⟩))

private lemma acyclic_point (ht : ∀ i, line.head i true
      = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none)
    (hf : ∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
    (B : ℕ) : line.Acyclic fun i => decide (B ≤ i.1) := by
  intro C hC
  set m := C.min' hC with hm
  by_cases hB : B ≤ m.1
  · refine ⟨C.max' hC, C.max'_mem hC, fun j hj h => ?_⟩
    have hM : B ≤ (C.max' hC).1 := le_trans hB (C.min'_le _ (C.max'_mem hC))
    dsimp only at h
    rw [decide_eq_true hM, ht] at h
    split_ifs at h
    have h1 : j.1 ≤ (C.max' hC).1 := C.le_max' j hj
    have h2 := congrArg Fin.val (Option.some.inj h)
    dsimp only at h2
    omega
  · refine ⟨m, C.min'_mem hC, fun j hj h => ?_⟩
    dsimp only at h
    rw [decide_eq_false hB, hf] at h
    split_ifs at h with h0
    have h1 : m.1 ≤ j.1 := C.min'_le j hj
    have h2 := congrArg Fin.val (Option.some.inj h)
    dsimp only at h2
    omega

private lemma mem_Fev_iff (ht : ∀ i, line.head i true
      = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none)
    (hf : ∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
    (ω : Env fun _ : Fin n => Bool) :
    ω ∈ line.Fev ↔ ∃ B ≤ n, ∀ i : Fin n, ω.1 i 0 = decide (B ≤ i.1) := by
  constructor
  · exact fun h => exists_point line ht hf _ h
  · rintro ⟨B, -, h⟩
    change line.Acyclic fun i => ω.1 i 0
    rw [show (fun i => ω.1 i 0) = fun i : Fin n => decide (B ≤ i.1) from funext h]
    exact acyclic_point line ht hf B

private lemma measurableSet_point (B : ℕ) : MeasurableSet (point (n := n) B) := by
  simp only [point, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  exact (show Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.1 i 0 by fun_prop)
    (measurableSet_singleton _)

private lemma law_point (hν : Stationary ν) (hp : ∀ i b, line.p i b = 2⁻¹) (B : ℕ) :
    line.law ν (point B) = (2⁻¹ : ℝ≥0∞) ^ n := by
  have := hν.prob
  set S : Fin n → Set (ℤ → Bool) :=
    fun i => Set.pi ({0} : Finset ℤ) fun _ => {decide (B ≤ i.1)} with hS
  have h : point B = Set.pi (Finset.univ : Finset (Fin n)) S ×ˢ Set.univ := by
    ext ω
    simp [point, hS]
  have hdir : line.dirLaw (Set.pi (Finset.univ : Finset (Fin n)) S) = (2⁻¹ : ℝ≥0∞) ^ n := by
    unfold Net.dirLaw
    rw [Measure.infinitePi_pi _ fun i _ => by
      exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_singleton _]
    have h1 : ∀ i : Fin n,
        Measure.infinitePi (fun _ : ℤ => (line.p i).toMeasure) (S i) = 2⁻¹ := by
      intro i
      rw [hS, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _,
        Finset.prod_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp]
    simp [h1]
  have : IsProbabilityMeasure line.dirLaw := by unfold Net.dirLaw; infer_instance
  rw [h, Net.law, Measure.prod_prod, hdir, measure_univ, mul_one]

private lemma law_Fev (hν : Stationary ν) (hp : ∀ i b, line.p i b = 2⁻¹)
    (ht : ∀ i, line.head i true = if h : i.1 + 1 < n then some ⟨i.1 + 1, h⟩ else none)
    (hf : ∀ i, line.head i false =
      if i.1 = 0 then none else some ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
    line.law ν line.Fev = ((n : ℝ≥0∞) + 1) * (2⁻¹ : ℝ≥0∞) ^ n := by
  have hU : line.Fev = ⋃ B ∈ Finset.range (n + 1), point B := by
    ext ω
    simp [mem_Fev_iff line ht hf, point]
  have hd : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint (point (n := n)) := by
    intro B hB C hC hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    rw [Finset.coe_range, Set.mem_Iio] at hB hC
    by_contra hBC
    have hm : min B C < n := by omega
    have h1 := (h ⟨_, hm⟩).symm.trans (h' ⟨_, hm⟩)
    rw [decide_eq_decide] at h1
    dsimp only at h1
    omega
  rw [hU, measure_biUnion_finset hd fun B _ => measurableSet_point B,
    Finset.sum_congr rfl fun B _ => law_point line ν hν hp B]
  simp

end Line

open Line in
theorem LineProb_holds (n : ℕ) : LineProb n := by
  intro line ν hν hp ht hf
  rw [law_Fev line ν hν hp ht hf, ← ENNReal.inv_pow, div_eq_mul_inv]

open Line in
theorem LineTree_holds (n : ℕ) : LineTree n := by
  intro line ν hν hp ht hf
  refine ⟨mem_Fev_iff line ht hf, fun B hB => ?_⟩
  have hsub : point B ⊆ line.Fev := fun ω h => (mem_Fev_iff line ht hf ω).2 ⟨B, hB, h⟩
  have hF : MeasurableSet line.Fev := PopMeasurable_holds line |>.1
  have h2 : (2⁻¹ : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have h2' : (2⁻¹ : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
  change line.lawF ν (point B) = _
  rw [Net.lawF, cond_apply hF, Set.inter_eq_right.2 hsub, law_point line ν hν hp,
    law_Fev line ν hν hp ht hf, ENNReal.mul_inv (Or.inr h2') (Or.inr h2), mul_assoc,
    ENNReal.inv_mul_cancel h2 h2', mul_one]

end ArwStacks
