import StoredChipsShape.Claims
import ArwPoint.TaylorLap

/-!
`CellsAndLaplacian`: the cells of a lattice of real mesh `1/L`, the integral of a function of the
cell, and the lattice Laplacian of a smooth function with compact support. Every `d` is allowed in
the lemmas on cells; the Laplacian needs `d ≥ 1` only because it is divided by `2d`.
-/

open MeasureTheory
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### Cells -/

/-- The cell of `y` is the product of the intervals `[y_i / L, (y_i + 1) / L)`. -/
theorem cell_eq_preimage {L : ℝ} (hL : 0 < L) (y : Site d) :
    {x : Pt d | cellOf L x = y} = (WithLp.ofLp : Pt d → Fin d → ℝ) ⁻¹'
      Set.univ.pi fun i => Set.Ico ((y i : ℝ) / L) (((y i : ℝ) + 1) / L) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, funext_iff, cellOf,
    Int.floor_eq_iff]
  refine forall_congr' fun i => and_congr ?_ ?_
  · rw [div_le_iff₀' hL]
  · rw [lt_div_iff₀' hL]

private lemma measurableSet_box (L : ℝ) (y : Site d) : MeasurableSet
    (Set.univ.pi fun i => Set.Ico ((y i : ℝ) / L) (((y i : ℝ) + 1) / L)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- The cells are measurable. -/
theorem measurableSet_cell {L : ℝ} (hL : 0 < L) (y : Site d) :
    MeasurableSet {x : Pt d | cellOf L x = y} := by
  rw [cell_eq_preimage hL]
  exact (measurableSet_box L y).preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable

/-- The volume of a cell is `L^(-d)`. -/
theorem volume_cell {L : ℝ} (hL : 0 < L) (y : Site d) :
    volume {x : Pt d | cellOf L x = y} = ENNReal.ofReal ((L ^ d)⁻¹) := by
  rw [cell_eq_preimage hL]
  refine ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (measurableSet_box L y).nullMeasurableSet).trans ?_
  have h : ∀ i, ((y i : ℝ) + 1) / L - (y i : ℝ) / L = L⁻¹ := fun i => by ring
  simp only [Real.volume_pi_Ico, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (inv_pos.2 hL).le, inv_pow]

/-- A function of the cell with finite support is integrable, and its integral is `L^(-d)` times
its sum. -/
theorem integral_cell {L : ℝ} (hL : 0 < L) (f : Site d → ℝ) (hf : (Function.support f).Finite) :
    Integrable (fun x : Pt d => f (cellOf L x)) ∧
      ∫ x : Pt d, f (cellOf L x) = (L ^ d)⁻¹ * ∑ᶠ y, f y := by
  classical
  have hsum : (fun x : Pt d => f (cellOf L x)) = fun x => ∑ y ∈ hf.toFinset,
      {x : Pt d | cellOf L x = y}.indicator (fun _ => f y) x := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simpa using h
  have hint : ∀ y ∈ hf.toFinset, Integrable
      ({x : Pt d | cellOf L x = y}.indicator fun _ => f y) volume := fun y _ =>
    (integrableOn_const (by rw [volume_cell hL]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      (measurableSet_cell hL y)
  rw [hsum]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint, finsum_eq_sum f hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (measurableSet_cell hL y), measureReal_def, volume_cell hL,
    ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hL.le d)), smul_eq_mul]

/-! ### The lattice Laplacian -/

/-- The second difference in the direction `v`, `‖v‖ = 1`, for a function whose second derivative
is Lipschitz with the constant `M`. -/
private lemma second_difference {φ : Pt d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hd1 : Differentiable ℝ φ)
    (hd2 : Differentiable ℝ (fderiv ℝ φ))
    (hlip : ∀ a b, ‖iteratedFDeriv ℝ 2 φ b - iteratedFDeriv ℝ 2 φ a‖ ≤ M * ‖b - a‖)
    (x v : Pt d) (hv : ‖v‖ = 1) {h : ℝ} (hh : 0 ≤ h) :
    |φ (x + h • v) + φ (x + (-h) • v) - 2 * φ x - h ^ 2 * iteratedFDeriv ℝ 2 φ x ![v, v]|
      ≤ 2 * M * h ^ 3 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ (x + t • v) v) t :=
    fun t => (hd1 _).hasFDerivAt.comp_hasDerivAt t (hline t)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • v) v)
      (iteratedFDeriv ℝ 2 φ (x + t • v) ![v, v]) t := fun t => by
    have := ((hd2 _).hasFDerivAt.comp_hasDerivAt t (hline t)).clm_apply (hasDerivAt_const t v)
    simpa [iteratedFDeriv_two_apply] using this
  have hl : ∀ t : ℝ, |iteratedFDeriv ℝ 2 φ (x + t • v) ![v, v]
      - iteratedFDeriv ℝ 2 φ (x + (0 : ℝ) • v) ![v, v]| ≤ M * |t| := by
    intro t
    rw [zero_smul, add_zero, ← Real.norm_eq_abs, ← _root_.sub_apply]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv, mul_one]
    refine (hlip x (x + t • v)).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
  simpa only [zero_smul, add_zero] using
    ArwPoint.abs_second_difference_le _ _ _ M h hM hh h1 h2 hl

/-- For a smooth function with compact support the lattice Laplacian at the mesh `h` is
`h^2 / (2d)` times the Laplacian, up to `M h^3`. -/
theorem lattice_laplacian [NeZero d] {φ : Pt d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∃ M : ℝ, ∀ h : ℝ, 0 ≤ h → ∀ y : Site d,
      |nbrAvg (fun z => φ (h • toPt z)) y - φ (h • toPt y)
        - h ^ 2 * Laplacian.laplacian φ (h • toPt y) / (2 * d)| ≤ M * h ^ 3 := by
  have h3c : Continuous (iteratedFDeriv ℝ 3 φ) :=
    hφ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  obtain ⟨M, hM⟩ := (hsupp.iteratedFDeriv 3).exists_bound_of_continuous h3c
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h2d : Differentiable ℝ (iteratedFDeriv ℝ 2 φ) :=
    hφ.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2))
  have hlip : ∀ a b : Pt d, ‖iteratedFDeriv ℝ 2 φ b - iteratedFDeriv ℝ 2 φ a‖ ≤ M * ‖b - a‖ :=
    fun a b => convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => h2d x)
      (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact hM x) (Set.mem_univ a)
      (Set.mem_univ b)
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero
  refine ⟨M, fun h hh y => ?_⟩
  set x : Pt d := h • toPt y with hx
  set v : Fin d → Pt d := fun i => EuclideanSpace.single i 1 with hv
  have hT := fun i => second_difference hM0 hd1 hd2 hlip x (v i) (by simp [hv]) hh
  have hnbr : ∀ (i : Fin d) (b : Bool),
      h • toPt (nbr y (i, b)) = x + (if b then h else -h) • v i := by
    intro i b
    ext j
    change h * ((nbr y (i, b) j : ℤ) : ℝ) = h * (y j : ℝ) + (if b then h else -h) * v i j
    simp only [nbr, hv, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ite_eq_left rfl]
      cases b <;> simp <;> ring
    · rw [Function.update_of_ne hj, ite_eq_right hj, mul_zero, add_zero]
  have hlap : Laplacian.laplacian φ x = ∑ i, iteratedFDeriv ℝ 2 φ x ![v i, v i] := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply, hv]
  have hd0 : (0 : ℝ) < 2 * d := mul_pos two_pos (Nat.cast_pos.2 (NeZero.pos d))
  have hkey : nbrAvg (fun z => φ (h • toPt z)) y - φ x
        - h ^ 2 * Laplacian.laplacian φ x / (2 * d)
      = (∑ i, (φ (x + h • v i) + φ (x + (-h) • v i) - 2 * φ x
          - h ^ 2 * iteratedFDeriv ℝ 2 φ x ![v i, v i])) / (2 * d) := by
    unfold nbrAvg
    rw [Fintype.sum_prod_type, hlap]
    simp only [Fintype.sum_bool, hnbr, ite_true, Bool.false_eq_true, ite_false]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [eq_div_iff hd0.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hd0.ne',
      div_mul_cancel₀ _ hd0.ne']
    ring
  rw [hkey, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hT i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Proof of `CellsAndLaplacian`. -/
theorem cellsAndLaplacian_holds : CellsAndLaplacian := by
  intro d _
  refine ⟨fun L hL y => ⟨measurableSet_cell hL y, volume_cell hL y⟩,
    fun L hL f hf => (integral_cell hL f hf).2, fun φ hφ hsupp => ?_⟩
  obtain ⟨M, hM⟩ := lattice_laplacian hφ hsupp
  refine ⟨M, fun L hL y => ?_⟩
  have h := hM L⁻¹ (inv_pos.2 hL).le y
  have e : (L⁻¹) ^ 2 * Laplacian.laplacian φ (L⁻¹ • toPt y) / (2 * d)
      = Laplacian.laplacian φ (L⁻¹ • toPt y) / (2 * d * L ^ 2) := by
    rw [inv_pow, inv_mul_eq_div, div_div, mul_comm (L ^ 2)]
  rwa [e, inv_pow, ← div_eq_mul_inv] at h

end HeightStacks.Shape
