import HighDimSeeded.Lower.Proofs.Shared.TruncErr

/-!
The truncation error of the increase in the second rule.  By the abelian property the increase of
the product vanishes unless the released site is visited; then the true product and the truncated
one agree unless a delivery to a site of `F` comes after the truncation depth.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

open TruncErr

/-- **The truncation error of the increase in `(R2)`.** -/
theorem R2TruncStmt_holds : R2TruncStmt := by
  intro abel meas interp late d n lam r p hd hlam hr hp α b₀ S F j hjS hF
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have := isProbabilityMeasure_lawT (n := n) (p := p) hd hlam hrI
  have hm := fun x => meas d n α b₀ S j x
  have hm' := fun x => (meas d n α b₀ (insert j S) j x).1
  have hjF : j ∉ F := fun h => hjS (hF h)
  set μ := lawT d n lam r p with hμ
  set P : KEnvV (Torus d n) d → ℝ := fun κ => ∏ i ∈ F, ind (visT α S i) κ with hPdef
  set P' : KEnvV (Torus d n) d → ℝ := fun κ => ∏ i ∈ F, ind (visT α (insert j S) i) κ
    with hP'def
  set H : KEnvV (Torus d n) d → ℝ := fun κ => ∏ i ∈ F, ind (visHat α b₀ S j i) κ with hHdef
  set v : KEnvV (Torus d n) d → ℝ := ind (visT α (insert j S) j) with hvdef
  have mP : Measurable P := measurable_prod_ind F _ fun i _ => (hm i).1
  have mP' : Measurable P' := measurable_prod_ind F _ fun i _ => hm' i
  have mH : Measurable H := measurable_prod_ind F _ fun i _ => (hm i).2.2.2.1
  have mv : Measurable v := measurable_ind (hm' j)
  have bound : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → |x - y| ≤ 1 :=
    fun x y hx hy => abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have one : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → |x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have iP : Integrable P μ :=
    integrable_of_abs_le_one _ mP fun κ => one _ (prod_ind_mem_Icc _ _ _)
  have iP' : Integrable P' μ :=
    integrable_of_abs_le_one _ mP' fun κ => one _ (prod_ind_mem_Icc _ _ _)
  have iv : Integrable (fun κ => v κ * (H κ - P' κ)) μ := by
    refine integrable_of_abs_le_one _ (mv.mul (mH.sub mP')) fun κ => ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (one _ (ind_mem_Icc _ _))).trans
      (bound _ _ (prod_ind_mem_Icc _ _ _) (prod_ind_mem_Icc _ _ _))
  have hsum : ∑ t' : Term d n, K2 lam r p b₀ (insert j S, F, ∅) j t' * Lt lam r p α t'
      = ∫ κ, v κ * (H κ - P' κ) ∂μ := by
    have h := interp d n lam r p hd hlam hr hp α b₀ (insert j S) F j
      (hF.trans (Finset.subset_insert _ _)) (Finset.mem_insert_self _ _) hjF
    rwa [Finset.erase_insert hjS] at h
  have hL : ∀ T : Finset (Torus d n),
      Lf lam r p α T F ∅ = ∫ κ, ∏ i ∈ F, ind (visT α T i) κ ∂μ := fun T => by
    simp only [Lf, Finset.prod_empty, mul_one, hμ]
  rw [hsum, hL, hL, sub_sub, ← integral_add iP' iv]
  refine abs_integral_sub_le μ iP (g := fun κ => P' κ + v κ * (H κ - P' κ)) (iP'.add iv) F
    (fun x => lateEv α b₀ S j x) (fun x _ => (hm x).2.2.2.2.1) ?_
  filter_upwards [abel d n lam r p hd hlam hrI hp α S j hjS,
    late abel d n lam r p hd hlam hrI hp α b₀ S j hjS] with κ ha hl
  by_cases hv : κ ∈ visT α (insert j S) j
  swap
  · have h0 : v κ = 0 := Set.indicator_of_notMem hv _
    have h1 : P κ = P' κ := Finset.prod_congr rfl fun i _ => ind_congr ((ha.1 hv).2 i)
    rw [h0, zero_mul, add_zero, h1, sub_self, abs_zero]
    exact Finset.sum_nonneg fun x _ => (ind_mem_Icc _ _).1
  have h1 : v κ = 1 := Set.indicator_of_mem hv _
  rw [h1, one_mul, add_sub_cancel]
  refine abs_sub_le_sum_ind
    (bound _ _ (prod_ind_mem_Icc _ _ _) (prod_ind_mem_Icc _ _ _)) fun h => ?_
  exact Finset.prod_congr rfl fun i hi => ind_congr (hl hv i (h i hi)).1

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.R2TruncStmt_holds
