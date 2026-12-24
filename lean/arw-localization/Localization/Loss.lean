/-
`e:loss` of `localization.tex` (l.509-511): the change of the occupation is the walk sum of the
losses of mass.
-/
import Localization.Recursion
import ArwDensity.Invisible

open ArwMonotonicity ArwDensity Filter
open scoped NNReal Classical Topology

namespace ArwLocalization

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-- The mean over the neighbours of a function which vanishes outside `V` is the row of the
matrix. -/
lemma nbr_mean_eq_row (i : V) (F : Site d → ℝ) (hF : ∀ y ∉ V, F y = 0) :
    (∑ e : Fin d × Bool, F (nbr (i : Site d) e)) / (2 * d)
      = ∑ j : V, (net d lam V).P i j * F j := by
  have inj : Function.Injective (nbr (i : Site d)) := by
    rintro ⟨k, a⟩ ⟨l, b⟩ h
    have hk := congrFun h k
    have hkl : k = l := by
      by_contra hne
      rw [nbr, nbr, Function.update_self, Function.update_of_ne hne] at hk
      cases a <;> simp at hk
    subst hkl
    rw [nbr, nbr, Function.update_self, Function.update_self] at hk
    cases a <;> cases b <;> simp at hk ⊢
  have img : (Finset.univ.image (nbr (i : Site d))).filter (· ∈ V)
      = V.filter (fun y => Adj (i : Site d) y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, rfl⟩, hy⟩
      exact ⟨hy, adj_nbr _ _⟩
    · rintro ⟨hy, ha⟩
      obtain ⟨e, he⟩ := exists_nbr_of_adj ha
      exact ⟨⟨e, he.symm⟩, hy⟩
  have h1 : ∑ e : Fin d × Bool, F (nbr (i : Site d) e)
      = ∑ y ∈ V.filter (fun y => Adj (i : Site d) y), F y := by
    rw [← img, Finset.sum_filter_of_ne (fun y _ hy => by_contra fun hv => hy (hF y hv)),
      Finset.sum_image fun a _ b _ h => inj h]
  have h2 : ∑ j : V, (net d lam V).P i j * F j
      = ∑ y ∈ V, (if Adj (i : Site d) y then 1 / (2 * (d : ℝ)) else 0) * F y :=
    Finset.sum_coe_sort V (fun y => (if Adj (i : Site d) y then 1 / (2 * (d : ℝ)) else 0) * F y)
  rw [h1, h2, Finset.sum_filter, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split <;> ring

lemma walkD_out (x : V) (n : ℕ) {y : Site d} (hy : y ∉ V) (μ : Fn d V) :
    walkD d lam V x n y μ = 0 := by
  cases n <;> simp [walkD, hy]

lemma walkD_succ (x i : V) (n : ℕ) (μ : Fn d V) :
    walkD d lam V x (n + 1) i μ
      = (if i = x then sP lam * qMass d lam V i μ else 0)
        + ∑ j, (net d lam V).P i j * walkD d lam V x n j (mOp d lam V i μ) := by
  rw [← nbr_mean_eq_row (lam := lam) i (fun y => walkD d lam V x n y (mOp d lam V i μ))
    (fun y hy => walkD_out x n hy _)]
  simp [walkD]

/-- `e:recursive` for the indicator of a sleeper at `x`. -/
lemma occ_recursion (hd : 1 ≤ d) (hlam : 0 < lam) {μ : Fn d V}
    (hμ : InCone (net d lam V) Finset.univ μ) (i x : V) :
    addOp d lam V i μ (occAt d V x) - μ (occAt d V x)
      = (if i = x then sP lam * qMass d lam V i μ else 0)
        + ∑ j, (net d lam V).P i j *
          (addOp d lam V j (mOp d lam V i μ) (occAt d V x)
            - mOp d lam V i μ (occAt d V x)) := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  rw [Recursion_holds d lam hd hlam V μ hμ i (occAt d V x)]
  congr 1
  rw [proj_congr (N := net d lam V) (g' := fun _ => if i = x then (1 : ℝ) else 0)
    (Finset.mem_univ i)]
  · split
    · rfl
    · have z : proj (net d lam V) Finset.univ ∅ i (fun _ => (0 : ℝ)) = fun _ => 0 := by
        funext η
        simpa using proj_sum (R := Finset.univ) hN i (∅ : Finset Unit) (fun _ => (0 : ℝ))
          (fun _ _ => (0 : ℝ)) η
      have z0 : μ (fun _ => (0 : ℝ)) = 0 := (IsLinearMap.mk' μ hμ.lin).map_zero
      rw [z, z0, mul_zero]
  · intro ζ _ h0
    unfold occAt
    by_cases h : i = x
    · subst h
      simp [h0]
    · rw [Function.update_of_ne (Ne.symm h), ite_eq_right h, sub_self]

lemma pow_entry_nonneg (hd : 1 ≤ d) (hlam : 0 < lam) (n : ℕ) (i j : V) :
    0 ≤ ((net d lam V).P ^ n) i j := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  induction n generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hN.nonneg _ _) (ih _)

/-- After `n` steps the error is at most the mass times the chance of survival. -/
lemma loss_error (hd : 1 ≤ d) (hlam : 0 < lam) (x : V) (n : ℕ) (i : V) (μ : Fn d V)
    (hμ : InCone (net d lam V) Finset.univ μ) :
    |addOp d lam V i μ (occAt d V x) - μ (occAt d V x) - walkD d lam V x n i μ|
      ≤ μ (fun _ => 1) * ∑ j, ((net d lam V).P ^ n) i j := by
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  induction n generalizing i μ with
  | zero =>
    have z0 : μ (fun _ => (0 : ℝ)) = 0 := (IsLinearMap.mk' μ hμ.lin).map_zero
    have o0 : ∀ η : Conf V, 0 ≤ occAt d V x η := fun η => by unfold occAt; split <;> norm_num
    have o1 : ∀ η : Conf V, occAt d V x η ≤ 1 := fun η => by unfold occAt; split <;> norm_num
    have a0 : 0 ≤ addOp d lam V i μ (occAt d V x) := z0 ▸ cone_mono hμ fun η _ =>
      stab_nonneg hN (fun ζ _ => o0 ζ) _
    have a1 : addOp d lam V i μ (occAt d V x) ≤ μ (fun _ => 1) := cone_mono hμ fun η _ =>
      (stab_mono hN (fun ζ _ => o1 ζ) _).trans_eq (stab_const hN _ _)
    have b0 : 0 ≤ μ (occAt d V x) := z0 ▸ cone_mono hμ fun η _ => o0 η
    have b1 : μ (occAt d V x) ≤ μ (fun _ => 1) := cone_mono hμ fun η _ => o1 η
    have one : ∑ j, ((net d lam V).P ^ 0) i j = 1 := by simp [Matrix.one_apply]
    rw [one, mul_one, show walkD d lam V x 0 i μ = 0 from rfl, sub_zero, abs_le]
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    have hK := keepInCone _ (net d lam V) hN Finset.univ μ hμ i (Finset.mem_univ _)
    rw [occ_recursion hd hlam hμ i x, walkD_succ, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    have rows : ∑ j, ((net d lam V).P ^ (n + 1)) i j
        = ∑ k, (net d lam V).P i k * ∑ j, ((net d lam V).P ^ n) k j := by
      simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [rows, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hN.nonneg _ _), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((ih k _ hK.1).trans ?_) (hN.nonneg _ _)
    exact mul_le_mul_of_nonneg_right hK.2
      (Finset.sum_nonneg fun j _ => pow_entry_nonneg hd hlam _ _ _)

/-- `e:loss`. -/
theorem Loss_holds : Loss := by
  intro d lam hd hlam V μ hμ i x
  have hN : Admissible (net d lam V) := gridAdmissible d hd lam hlam V
  have h0 : Tendsto (fun n => μ (fun _ => 1) * ∑ j, ((net d lam V).P ^ n) i j) atTop (𝓝 0) := by
    have h := (tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hN.transient i) j).const_mul (μ (fun _ => 1))
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact loss_error hd hlam x n i μ hμ

end ArwLocalization
