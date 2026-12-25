import StoredChipsShape.PotentialCells
import ArwPoint.WeakMax
import ArwPoint.CutIdentity

/-!
The equation of the limit of scaled potentials (S l.293-297). The potential is summed by parts
against a smooth function with compact support in the open cube. The sums are integrals of functions
of the cell, and both sides converge by dominated convergence. Uniqueness is the maximum principle
for continuous functions that are subharmonic as distributions.
-/

open MeasureTheory Filter
open scoped Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

open CellFields

variable {d : ℕ}

/-! ### The limit equation -/

private lemma limit_eq [NeZero d] (h0 : CellsAndLaplacian) {M : ℝ} {L : ℕ → ℝ} {n : ℕ → ℕ}
    {z : ℕ → Site d}
    {a : Fin d → ℝ} {ℓ : ℝ} (hS : ScaledCubes L n z a ℓ) {f : ℕ → Site d → ℝ}
    (hf : ∀ k, ∀ x ∈ shift d (z k) (cube d (n k)), |f k x| ≤ M) {U : Pt d → ℝ}
    (hUc : Continuous U) (hU0 : ∀ x ∉ openCube a ℓ, U x = 0)
    (hU : TendstoUniformly
      (fun k => scaledPot (L k) (shift d (z k) (cube d (n k))) (f k)) U atTop)
    {φ : Pt d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ openCube a ℓ) :
    Tendsto (fun k => ∫ x, f k (cellOf (L k) x) * φ x) atTop
      (𝓝 (-∫ x, U x * (Laplacian.laplacian φ x / (2 * d)))) := by
  obtain ⟨⟨hΔs, hΔc⟩, -⟩ := ArwPoint.Moll.test_laplacian (ψ := φ) ⟨hφ, hφc⟩
  obtain ⟨C, hC⟩ := (h0 d).2.2 φ hφ hφc
  set Δ : Pt d → ℝ := Laplacian.laplacian φ with hΔ
  set V : ℕ → Finset (Site d) := fun k => shift d (z k) (cube d (n k)) with hV
  set c : ℕ → Pt d → Pt d := fun k x => (L k)⁻¹ • toPt (cellOf (L k) x) with hc
  set g : ℕ → Site d → ℝ := fun k y => φ ((L k)⁻¹ • toPt y) with hg
  set H : ℕ → Site d → ℝ := fun k y => L k ^ 2 * (nbrAvg (g k) y - g k y) with hH
  set B : Set (Pt d) := {x : Pt d | ∀ i, a i - 1 ≤ x i ∧ x i ≤ a i + ℓ + 3} with hB
  have hBm : MeasurableSet B := by
    have hcl : IsClosed B := by
      have e : B = ⋂ i, {x : Pt d | a i - 1 ≤ x i ∧ x i ≤ a i + ℓ + 3} := by
        ext x
        simp [hB]
      rw [e]
      refine isClosed_iInter fun i => ?_
      have hx : Continuous fun x : Pt d => x i := PiLp.continuous_apply 2 _ i
      exact (isClosed_le continuous_const hx).inter (isClosed_le hx continuous_const)
    exact hcl.measurableSet
  have hBi : ∀ A : ℝ, Integrable (B.indicator fun _ => A) volume := fun A =>
    (integrableOn_const
      (bounded_box (fun i => a i - 1) fun i => a i + ℓ + 3).measure_lt_top.ne).integrable_indicator
        hBm
  obtain ⟨Bφ, hBφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  obtain ⟨BΔ, hBΔ⟩ := hΔc.exists_bound_of_continuous hΔs.continuous
  have hUcs : HasCompactSupport U := HasCompactSupport.intro
    (bounded_cube a ℓ).isCompact_closure fun x hx => hU0 x fun h => hx (subset_closure h)
  obtain ⟨BU, hBU⟩ := hUcs.exists_bound_of_continuous hUc
  have hd0 : (0 : ℝ) < 2 * d := mul_pos two_pos (Nat.cast_pos.2 (NeZero.pos d))
  have hcx : ∀ x, Tendsto (fun k => c k x) atTop (𝓝 x) := corner_tendsto hS.1
  have hCL : Tendsto (fun k => C / L k) atTop (𝓝 0) := hS.1.const_div_atTop C
  -- the scaled lattice Laplacian of the test function
  have hHΔ : ∀ᶠ k in atTop, ∀ y : Site d,
      |H k y - Δ ((L k)⁻¹ • toPt y) / (2 * d)| ≤ C / L k := by
    filter_upwards [hS.1.eventually_gt_atTop 0] with k hk y
    have h1 := mul_le_mul_of_nonneg_left (hC (L k) hk y) (sq_nonneg (L k))
    have e1 : L k ^ 2 * (C / L k ^ 3) = C / L k := by field_simp
    have e2 : H k y - Δ ((L k)⁻¹ • toPt y) / (2 * d) = L k ^ 2 * (nbrAvg (g k) y - g k y
        - Δ ((L k)⁻¹ • toPt y) / (2 * d * L k ^ 2)) := by
      have e3 : L k ^ 2 * (Δ ((L k)⁻¹ • toPt y) / (2 * d * L k ^ 2))
          = Δ ((L k)⁻¹ • toPt y) / (2 * d) := by field_simp
      rw [← e3]
      exact (mul_sub _ _ _).symm
    rw [e2, abs_mul, abs_of_nonneg (sq_nonneg (L k)), ← e1]
    exact h1
  -- the cells of the support lie in the cubes
  have hin := sites_inside hS hφc hsupp
  have hcorner : ∀ᶠ k in atTop, ∀ y ∉ V k, g k y = 0 := by
    filter_upwards [hin, hS.1.eventually_gt_atTop 0] with k hk hL y hy
    by_contra h
    refine hy (hk ((L k)⁻¹ • toPt y) (subset_tsupport φ h) y fun i => ?_)
    have e : L k * ((L k)⁻¹ • toPt y : Pt d) i = y i := by
      change L k * ((L k)⁻¹ * (y i : ℝ)) = y i
      rw [mul_inv_cancel_left₀ hL.ne']
    rw [e, sub_self, abs_zero]
    exact zero_le_one
  have hpoint : ∀ᶠ k in atTop, ∀ x, cellOf (L k) x ∉ V k → φ x = 0 := by
    filter_upwards [hin] with k hk x hx
    by_contra h
    refine hx (hk x (subset_tsupport φ h) _ fun i => ?_)
    have a3 : (cellOf (L k) x i : ℝ) ≤ L k * x i := Int.floor_le _
    have a4 : L k * x i < cellOf (L k) x i + 1 := Int.lt_floor_add_one _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcells := cells_bounded hS
  -- the potentials against the Laplacians
  have hA : Tendsto (fun k => ∫ x, scaledPot (L k) (V k) (f k) x * H k (cellOf (L k) x)) atTop
      (𝓝 (∫ x, U x * (Δ x / (2 * d)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (B.indicator fun _ => (BU + 1) * (BΔ / (2 * d) + 1))
      (Eventually.of_forall fun k => ?_) ?_ (hBi _) (Eventually.of_forall fun x => ?_)
    · exact (measurable_cell (L k)
        fun y => gpot (V k) (f k) y / L k ^ 2 * H k y).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.1 hU 1 one_pos, hHΔ, hcells,
        hCL.eventually_lt_const one_pos] with k h1 h2 h3 h4
      refine Eventually.of_forall fun x => ?_
      by_cases hx : cellOf (L k) x ∈ V k
      · rw [Set.indicator_of_mem (show x ∈ B from h3 x hx), norm_mul]
        have a1 := h1 x
        rw [dist_comm, dist_eq_norm] at a1
        have a2 : ‖scaledPot (L k) (V k) (f k) x‖ ≤ BU + 1 := by
          have := norm_le_norm_add_norm_sub' (scaledPot (L k) (V k) (f k) x) (U x)
          linarith [hBU x]
        have a3 : ‖H k (cellOf (L k) x)‖ ≤ BΔ / (2 * d) + 1 := by
          have b1 := norm_le_norm_add_norm_sub' (H k (cellOf (L k) x)) (Δ (c k x) / (2 * d))
          have b2 : ‖H k (cellOf (L k) x) - Δ (c k x) / (2 * d)‖ ≤ C / L k := h2 _
          have b3 : ‖Δ (c k x) / (2 * d)‖ ≤ BΔ / (2 * d) := by
            rw [norm_div, Real.norm_of_nonneg hd0.le]
            exact div_le_div_of_nonneg_right (hBΔ _) hd0.le
          linarith
        exact mul_le_mul a2 a3 (norm_nonneg _) ((norm_nonneg _).trans a2)
      · have e : scaledPot (L k) (V k) (f k) x = 0 := by simp [scaledPot, gpot, ext0, hx]
        rw [e, zero_mul, norm_zero]
        refine Set.indicator_nonneg (fun _ _ => ?_) x
        have a1 := (norm_nonneg _).trans (hBU 0)
        have a2 := div_nonneg ((norm_nonneg _).trans (hBΔ 0)) hd0.le
        exact mul_nonneg (by linarith) (by linarith)
    · refine (hU.tendsto_at x).mul ?_
      have a1 : Tendsto (fun k => Δ (c k x) / (2 * d)) atTop (𝓝 (Δ x / (2 * d))) :=
        ((hΔs.continuous.tendsto x).comp (hcx x)).div_const _
      have a2 : Tendsto (fun k => H k (cellOf (L k) x) - Δ (c k x) / (2 * d)) atTop (𝓝 0) :=
        squeeze_zero_norm' (hHΔ.mono fun k hk => hk _) hCL
      simpa using a2.add a1
  -- the test function may be read at the corners of the cells
  have hbd : ∀ᶠ k in atTop, ∀ x, ‖f k (cellOf (L k) x) * (φ (c k x) - φ x)‖
      ≤ B.indicator (fun _ => |M| * (Bφ + Bφ)) x := by
    filter_upwards [hcorner, hpoint, hcells] with k h1 h2 h3 x
    by_cases hx : cellOf (L k) x ∈ V k
    · rw [Set.indicator_of_mem (show x ∈ B from h3 x hx), norm_mul]
      exact mul_le_mul ((hf k _ hx).trans (le_abs_self M))
        ((norm_sub_le _ _).trans (add_le_add (hBφ _) (hBφ _))) (norm_nonneg _) (abs_nonneg M)
    · have e : φ (c k x) = 0 := h1 _ hx
      rw [e, h2 x hx, sub_zero, mul_zero, norm_zero]
      refine Set.indicator_nonneg (fun _ _ => ?_) x
      have := (norm_nonneg _).trans (hBφ 0)
      positivity
  have hmeas : ∀ k, AEStronglyMeasurable
      (fun x => f k (cellOf (L k) x) * (φ (c k x) - φ x)) volume := fun k =>
    ((measurable_cell (L k) (f k)).mul ((measurable_cell (L k) (g k)).sub
      hφ.continuous.measurable)).aestronglyMeasurable
  have hD : Tendsto (fun k => ∫ x, f k (cellOf (L k) x) * (φ (c k x) - φ x)) atTop (𝓝 0) := by
    have hlim : ∀ x, Tendsto (fun k => f k (cellOf (L k) x) * (φ (c k x) - φ x)) atTop
        (𝓝 0) := by
      intro x
      have a1 : Tendsto (fun k => |M| * ‖φ (c k x) - φ x‖) atTop (𝓝 0) := by
        have := (((hφ.continuous.tendsto x).comp (hcx x)).sub_const (φ x)).norm.const_mul |M|
        simpa using this
      refine squeeze_zero_norm' ?_ a1
      filter_upwards [hcorner, hpoint] with k h1 h2
      rw [norm_mul]
      by_cases hx : cellOf (L k) x ∈ V k
      · exact mul_le_mul_of_nonneg_right ((hf k _ hx).trans (le_abs_self M)) (norm_nonneg _)
      · have e : φ (c k x) = 0 := h1 _ hx
        rw [e, h2 x hx, sub_zero, norm_zero, mul_zero, mul_zero]
    simpa using tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (Pt d))) (f := fun _ => (0 : ℝ)) _ (Eventually.of_forall hmeas)
      (hbd.mono fun k hk => Eventually.of_forall hk) (hBi _) (Eventually.of_forall hlim)
  have hfin := hA.neg.sub hD
  rw [sub_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [hcorner, hbd, hpoint, hcells, hS.1.eventually_gt_atTop 0] with k h1 h2 h3 h4 hL
  have i1 : Integrable (fun x => f k (cellOf (L k) x) * (φ (c k x) - φ x)) volume :=
    (hBi _).mono' (hmeas k) (Eventually.of_forall h2)
  have i2 : Integrable (fun x => f k (cellOf (L k) x) * φ x) volume := by
    refine (hBi (|M| * Bφ)).mono' ((measurable_cell (L k) (f k)).mul
      hφ.continuous.measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : cellOf (L k) x ∈ V k
    · rw [Set.indicator_of_mem (show x ∈ B from h4 x hx), norm_mul]
      exact mul_le_mul ((hf k _ hx).trans (le_abs_self M)) (hBφ x) (norm_nonneg _) (abs_nonneg M)
    · rw [h3 x hx, mul_zero, norm_zero]
      refine Set.indicator_nonneg (fun _ _ => ?_) x
      have := (norm_nonneg _).trans (hBφ 0)
      positivity
  have hp : ∫ x : Pt d, f k (cellOf (L k) x) * φ (c k x)
      = -∫ x, scaledPot (L k) (V k) (f k) x * H k (cellOf (L k) x) :=
    parts h0 hL (V k) (f k) (g k) h1
  have e : ∫ x : Pt d, f k (cellOf (L k) x) * φ (c k x)
      = (∫ x, f k (cellOf (L k) x) * (φ (c k x) - φ x)) + ∫ x, f k (cellOf (L k) x) * φ x := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (by ring : f k (cellOf (L k) x) * φ (c k x)
        = f k (cellOf (L k) x) * (φ (c k x) - φ x) + f k (cellOf (L k) x) * φ x))
  rw [← hp, e]
  exact add_sub_cancel_left _ _

/-! ### Uniqueness -/

private lemma solution_le [NeZero d] {a : Fin d → ℝ} {ℓ : ℝ} {g U W : Pt d → ℝ}
    (hU : CubeSolution a ℓ g U) (hW : CubeSolution a ℓ g W) (x : Pt d) : U x ≤ W x := by
  by_cases hx : x ∈ openCube a ℓ
  swap
  · rw [hU.2.1 x hx, hW.2.1 x hx]
  have hd0 : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne d))
  refine sub_nonpos.1 (ArwPoint.WeakMax_holds d (NeZero.pos d) (openCube a ℓ) (isOpen_cube a ℓ)
    (bounded_cube a ℓ) (fun y => U y - W y) (hU.1.sub hW.1).continuousOn
    (fun φ hφ hφc hs _ => ?_) (fun y hy => ?_) x hx)
  · obtain ⟨⟨hΔs, hΔc⟩, -⟩ := ArwPoint.Moll.test_laplacian (ψ := φ) ⟨hφ, hφc⟩
    have full : ∀ X : Pt d → ℝ, (∀ y ∉ openCube a ℓ, X y = 0) →
        ∫ y in openCube a ℓ, X y * Laplacian.laplacian φ y
          = ∫ y, X y * Laplacian.laplacian φ y := fun X hX =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hX y hy, zero_mul]
    have int : ∀ X : Pt d → ℝ, Continuous X →
        Integrable fun y => X y * Laplacian.laplacian φ y := fun X hX =>
      (hX.mul hΔs.continuous).integrable_of_hasCompactSupport hΔc.mul_left
    have h := (hU.2.2 φ hφ hφc hs).trans (hW.2.2 φ hφ hφc hs).symm
    rw [full U hU.2.1, full W hW.2.1, div_left_inj' hd0, neg_inj] at h
    simp only [sub_mul]
    rw [integral_sub (int U hU.1) (int W hW.1), h, sub_self]
  · have hy' : y ∉ openCube a ℓ := by
      rw [(isOpen_cube a ℓ).frontier_eq] at hy
      exact hy.2
    simp [hU.2.1 y hy', hW.2.1 y hy']

/-- Proof of `PotentialLimitEquation`. -/
theorem potentialLimitEquation_holds : PotentialCompactness → CellsAndLaplacian →
    PotentialLimitEquation := by
  intro h2b h0 d _
  refine ⟨fun M L n z a ℓ hℓ hS f hf g hg U hU => ?_, fun a ℓ g U W hU hW =>
    funext fun x => le_antisymm (solution_le hU hW x) (solution_le hW hU x)⟩
  obtain ⟨ψ, hψ, U', hc', h0', hU'⟩ := (h2b d).2 M L n z a ℓ hℓ hS f hf
  have hUU : U = U' := funext fun x => tendsto_nhds_unique
    ((hU.tendsto_at x).comp hψ.tendsto_atTop) (hU'.tendsto_at x)
  subst hUU
  refine ⟨hc', h0', fun φ hφ hφc hs => ?_⟩
  have h := tendsto_nhds_unique (hg φ hφ.continuous hφc hs) (limit_eq h0 hS hf hc' h0' hU hφ hφc hs)
  have k1 : ∫ y in openCube a ℓ, U y * Laplacian.laplacian φ y
      = ∫ y, U y * Laplacian.laplacian φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [h0' y hy, zero_mul]
  have k2 : ∫ y in openCube a ℓ, g y * φ y = ∫ y, g y * φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hy (hs h), mul_zero]
  change -(∫ y in openCube a ℓ, U y * Laplacian.laplacian φ y) / (2 * d)
    = ∫ y in openCube a ℓ, g y * φ y
  rw [k1, k2, h, neg_div, ← integral_div]
  simp only [mul_div_assoc]

end HeightStacks.Shape
