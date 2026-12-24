/-
`e:visits` of `localization.tex` (l.514-530): the walk sum is finite and solves the mass
balance.
-/
import Localization.Loss

open ArwMonotonicity ArwDensity Filter
open scoped NNReal Classical Topology

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

lemma walkH_out (x : V) (n : ℕ) {y : Site d} (hy : y ∉ V) (μ : Fn d V) :
    walkH d lam V x n y μ = 0 := by
  cases n <;> simp [walkH, hy]

lemma walkH_succ (x i : V) (n : ℕ) (μ : Fn d V) :
    walkH d lam V x (n + 1) i μ
      = (if i = x then mOp d lam V i μ (fun _ => 1) else 0)
        + ∑ j, (net d lam V).P i j * walkH d lam V x n j (mOp d lam V i μ) := by
  rw [← nbr_mean_eq_row (lam := lam) i (fun y => walkH d lam V x n y (mOp d lam V i μ))
    (fun y hy => walkH_out x n hy _)]
  simp [walkH]

/-- The walk sum from the neighbours of `x`, in one identity with the sums from `i`. -/
lemma walkH_row (hd : 1 ≤ d) (hlam : 0 < lam) (x : V) (n : ℕ) (i : V) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) :
    ∑ y : V, walkH d lam V y n i μ * (net d lam V).P y x
      = walkH d lam V x (n + 1) i μ + walkD d lam V x (n + 1) i μ
        - (if i = x then μ (fun _ => 1) else 0) := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have mass : ∀ (ν : Fn d V) (j : V), mOp d lam V j ν (fun _ => 1)
      = ν (fun _ => 1) - sP lam * qMass d lam V j ν := fun _ _ => rfl
  induction n generalizing i μ with
  | zero =>
    have z : ∀ y : V, walkH d lam V y 0 i μ = 0 := fun _ => rfl
    have zH : ∀ (y : Site d) (ν : Fn d V), walkH d lam V x 0 y ν = 0 := fun _ _ => rfl
    have zD : ∀ (y : Site d) (ν : Fn d V), walkD d lam V x 0 y ν = 0 := fun _ _ => rfl
    simp only [z, zero_mul, Finset.sum_const_zero, walkH_succ, walkD_succ, zH, zD, mul_zero,
      add_zero, mass]
    split <;> ring
  | succ n ih =>
    have hK := (keepInCone _ (net d lam V) hN Finset.univ μ hμ i (Finset.mem_univ _)).1
    set ν := mOp d lam V i μ with hν
    set P := (net d lam V).P with hP
    have lhs : ∑ y : V, walkH d lam V y (n + 1) i μ * P y x
        = P i x * ν (fun _ => 1) + ∑ j, P i j * ∑ y : V, walkH d lam V y n j ν * P y x := by
      simp only [walkH_succ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← hν, ← hP, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) (by ring) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
    have inner : ∑ j, P i j * ∑ y : V, walkH d lam V y n j ν * P y x
        = ∑ j, P i j * walkH d lam V x (n + 1) j ν
          + ∑ j, P i j * walkD d lam V x (n + 1) j ν - P i x * ν (fun _ => 1) := by
      have e : ∀ j, P i j * ∑ y : V, walkH d lam V y n j ν * P y x
          = P i j * walkH d lam V x (n + 1) j ν + P i j * walkD d lam V x (n + 1) j ν
            - (if j = x then P i j * ν (fun _ => 1) else 0) := by
        intro j
        rw [ih j ν hK]
        split <;> ring
      simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have m := mass μ i
    rw [← hν] at m
    rw [lhs, inner, walkH_succ x i (n + 1), walkD_succ x i (n + 1), ← hν, ← hP, m]
    split <;> ring

lemma walkH_nonneg_and_le_succ (hd : 1 ≤ d) (hlam : 0 < lam) (x : V) (n : ℕ) (i : V)
    (μ : Fn d V) (hμ : InCone (net d lam V) Finset.univ μ) :
    0 ≤ walkH d lam V x n i μ ∧ walkH d lam V x n i μ ≤ walkH d lam V x (n + 1) i μ := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have mass : ∀ (ν : Fn d V), InCone (net d lam V) Finset.univ ν → 0 ≤ ν (fun _ => 1) :=
    fun ν hν => hν.nonneg _ fun _ _ => zero_le_one
  induction n generalizing i μ with
  | zero =>
    have hK := (keepInCone _ (net d lam V) hN Finset.univ μ hμ i (Finset.mem_univ _)).1
    have z : ∀ (y : Site d) (ν : Fn d V), walkH d lam V x 0 y ν = 0 := fun _ _ => rfl
    refine ⟨(z _ _).ge, ?_⟩
    rw [z, walkH_succ]
    simp only [z, mul_zero, Finset.sum_const_zero, add_zero]
    split
    exacts [mass _ hK, le_rfl]
  | succ n ih =>
    have hK := (keepInCone _ (net d lam V) hN Finset.univ μ hμ i (Finset.mem_univ _)).1
    have le : walkH d lam V x (n + 1) i μ ≤ walkH d lam V x (n + 1 + 1) i μ := by
      rw [walkH_succ, walkH_succ x i (n + 1)]
      exact add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j _ hK).2 (hN.nonneg _ _))
    exact ⟨(ih i μ hμ).1.trans (ih i μ hμ).2, le⟩

lemma walkH_le_sum (hd : 1 ≤ d) (hlam : 0 < lam) (x : V) (n : ℕ) (i : V) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) :
    walkH d lam V x n i μ ≤ μ (fun _ => 1) * (∑ k ∈ Finset.range n, (net d lam V).P ^ k) i x := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  induction n generalizing i μ with
  | zero => simp [walkH]
  | succ n ih =>
    have hK := keepInCone _ (net d lam V) hN Finset.univ μ hμ i (Finset.mem_univ _)
    have m0 : 0 ≤ μ (fun _ => 1) := hμ.nonneg _ fun _ _ => zero_le_one
    have S0 : ∀ j, 0 ≤ (∑ k ∈ Finset.range n, (net d lam V).P ^ k) j x := fun j => by
      rw [Matrix.sum_apply]
      exact Finset.sum_nonneg fun k _ => pow_entry_nonneg hd hlam _ _ _
    rw [walkH_succ, geom_sum_succ, Matrix.add_apply, Matrix.mul_apply, mul_add, add_comm,
      Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · rw [mul_left_comm (μ fun _ => 1)]
      refine mul_le_mul_of_nonneg_left ((ih j _ hK.1).trans ?_) (hN.nonneg _ _)
      exact mul_le_mul_of_nonneg_right hK.2 (S0 j)
    · rw [Matrix.one_apply]
      split
      · rw [mul_one]; exact hK.2
      · rw [mul_zero]

/-- The partial sums of the powers of the matrix are bounded. -/
lemma bddAbove_powers (hd : 1 ≤ d) (hlam : 0 < lam) (i x : V) :
    BddAbove (Set.range fun n => (∑ k ∈ Finset.range n, (net d lam V).P ^ k) i x) := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  set P := (net d lam V).P with hP
  have h1 : Tendsto (fun n => 1 - P ^ n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : Matrix V V ℝ))).sub hN.transient
  have hdet : (1 - P).det ≠ 0 := by
    intro h0
    have h2 : Tendsto (fun n => (1 - P ^ n).det) atTop (𝓝 (1 : Matrix V V ℝ).det) :=
      (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp h1
    have z : (fun n => (1 - P ^ n).det) = fun _ => (0 : ℝ) := funext fun n => by
      rw [← geom_sum_mul_neg, Matrix.det_mul, h0, mul_zero]
    rw [z, Matrix.det_one] at h2
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)
  have e : ∀ n, ∑ k ∈ Finset.range n, P ^ k = (1 - P ^ n) * (1 - P)⁻¹ := fun n => by
    rw [← geom_sum_mul_neg, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hdet)]
  have h3 : Tendsto (fun n => ∑ k ∈ Finset.range n, P ^ k) atTop (𝓝 (1 * (1 - P)⁻¹)) := by
    simp only [e]
    exact h1.mul_const _
  exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h3 i) x).bddAbove_range

/-- `e:visits`. -/
theorem Visits_holds : Visits := by
  intro d lam hd hlam V μ hμ i
  have m0 : 0 ≤ μ (fun _ => 1) := hμ.nonneg _ fun _ _ => zero_le_one
  have bdd : ∀ x : V, BddAbove (Set.range fun n => walkH d lam V x n (i : Site d) μ) := by
    intro x
    obtain ⟨C, hC⟩ := bddAbove_powers hd hlam i x
    refine ⟨μ (fun _ => 1) * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (walkH_le_sum hd hlam x n i μ hμ).trans
      (mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) m0)
  have lim : ∀ x : V, Tendsto (fun n => walkH d lam V x n (i : Site d) μ) atTop
      (𝓝 (hJumps d lam V i x μ)) := fun x =>
    tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun n => (walkH_nonneg_and_le_succ hd hlam x n i μ hμ).2) (bdd x)
  refine ⟨bdd, fun x => ?_⟩
  have left := tendsto_finsetSum Finset.univ fun (y : V) _ =>
    (lim y).mul_const ((net d lam V).P y x)
  have right := (((lim x).comp (tendsto_add_atTop_nat 1)).add
    ((Loss_holds d lam hd hlam V μ hμ i x).comp (tendsto_add_atTop_nat 1))).sub_const
      (if i = x then μ (fun _ => 1) else 0)
  have key := tendsto_nhds_unique left (right.congr fun n => (walkH_row hd hlam x n i μ hμ).symm)
  rw [key]
  by_cases h : x = i
  · subst h
    simp only [ite_true]
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

end ArwLocalization
