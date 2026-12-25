import StoredChipsShape.Claims
import ArwPoint.ProfileSolves
import ArwPoint.BoundedNear0
import ArwPoint.PuncturedMax
import ArwPoint.WeakMax
import ArwPoint.SingularUnique

/-!
# Uniqueness for the equation with the pole (S l.391)

For `d ≥ 2` this is the uniqueness theorem of the library `ArwPoint`. For `d = 1` both
solutions are continuous, and the weak maximum principle is applied to their difference on the
set where it has a sign.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

private lemma nontriv (d : ℕ) [NeZero d] : Nontrivial (Pt d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos d)

private lemma bigCube_open (d J : ℕ) : IsOpen (bigCube d J) := by
  have h : bigCube d J
      = ⋂ i : Fin d, (fun x : Pt d => x i) ⁻¹' Set.Ioo (-(J : ℝ)) (-(J : ℝ) + 2 * J) := by
    ext x
    simp [bigCube, openCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

private lemma mem_bigCube {J : ℕ} {x : Pt d} : x ∈ bigCube d J ↔ ∀ i, |x i| < (J : ℝ) := by
  show (∀ i, -(J : ℝ) < x i ∧ x i < -(J : ℝ) + 2 * J) ↔ _
  refine forall_congr' fun i => ?_
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

private lemma bigCube_bounded (d J : ℕ) : Bornology.IsBounded (bigCube d J) := by
  refine (Metric.isBounded_closedBall (x := (0 : Pt d))
    (r := Real.sqrt (d * (J : ℝ) ^ 2))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (mem_bigCube.1 hx i).le 2

/-- The Laplacian of a test function is continuous, with compact support in the support. -/
private lemma lap_facts {φ : Pt d → ℝ}
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h2 : HasCompactSupport φ) :
    Continuous (Laplacian.laplacian φ) ∧ HasCompactSupport (Laplacian.laplacian φ) ∧
      ∀ x ∉ tsupport φ, Laplacian.laplacian φ x = 0 := by
  have h0 : ∀ x ∉ tsupport φ, Laplacian.laplacian φ x = 0 := fun x hx => by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    rw [(InnerProductSpace.laplacian_congr_nhds hx).eq_of_nhds,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  have hsub : tsupport (Laplacian.laplacian φ) ⊆ tsupport φ :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) (isClosed_tsupport _)
  refine ⟨?_, h2.of_isClosed_subset (isClosed_tsupport _) hsub, h0⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous (iteratedFDeriv ℝ 2 φ) :=
    h1.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pt d) ℝ _).continuous.comp h

/-- The equation with the integral over the whole space. -/
private lemma eq_whole [NeZero d] {J : ℕ} {ρ : ℝ} {v φ : Pt d → ℝ} (hv : SolvesObstacle d ρ J v)
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h2 : HasCompactSupport φ)
    (h3 : tsupport φ ⊆ bigCube d J) :
    ∫ x, v x * Laplacian.laplacian φ x
      = -(2 * d) * (φ 0 - ρ * ∫ x in bigCube d J ∩ {y | 0 < v y}, φ x) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have h : -(∫ x in bigCube d J, v x * Laplacian.laplacian φ x) / (2 * d)
      = φ 0 - ρ * ∫ x in bigCube d J ∩ {y | 0 < v y}, φ x := hv.2 φ h1 h2 h3
  have hw : ∫ x in bigCube d J, v x * Laplacian.laplacian φ x
      = ∫ x, v x * Laplacian.laplacian φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(lap_facts h1 h2).2.2 x fun hc => hx (h3 hc), mul_zero]
  rw [hw, div_eq_iff (by positivity)] at h
  linarith

/-- Comparison of two continuous solutions which vanish off the cube. -/
private lemma cont_le [NeZero d] {J : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {v w : Pt d → ℝ}
    (hv : Continuous v) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hvout : ∀ x ∉ bigCube d J, v x = 0) (hsv : SolvesObstacle d ρ J v)
    (hsw : SolvesObstacle d ρ J w) (x : Pt d) : v x ≤ w x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  set O : Set (Pt d) := {y | w y < v y} with hO
  have hOo : IsOpen O := isOpen_lt hw hv
  have hOC : O ⊆ bigCube d J := fun y (hy : w y < v y) => by
    by_contra hc
    rw [hvout y hc] at hy
    exact absurd (hw0 y) (not_le.2 hy)
  have key : ∀ y ∈ O, v y - w y ≤ 0 := by
    refine ArwPoint.WeakMax_holds d (NeZero.pos d) O hOo ((bigCube_bounded d J).subset hOC)
      (fun y => v y - w y) (hv.sub hw).continuousOn (fun φ h1 h2 h3 h4 => ?_) (fun y hy => ?_)
    · have h3' : tsupport φ ⊆ bigCube d J := h3.trans hOC
      obtain ⟨hLc, hLs, -⟩ := lap_facts h1 h2
      have hiv : Integrable fun y => v y * Laplacian.laplacian φ y :=
        (hv.mul hLc).integrable_of_hasCompactSupport hLs.mul_left
      have hiw : Integrable fun y => w y * Laplacian.laplacian φ y :=
        (hw.mul hLc).integrable_of_hasCompactSupport hLs.mul_left
      have hφ : Integrable φ := h1.continuous.integrable_of_hasCompactSupport h2
      have hI1 : ∫ y in bigCube d J ∩ {y | 0 < v y}, φ y = ∫ y, φ y := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        refine image_eq_zero_of_notMem_tsupport fun hc => hy ?_
        exact ⟨h3' hc, lt_of_le_of_lt (hw0 y) (h3 hc)⟩
      have hI2 : ∫ y in bigCube d J ∩ {y | 0 < w y}, φ y ≤ ∫ y, φ y :=
        setIntegral_le_integral hφ (Eventually.of_forall h4)
      simp only [sub_mul]
      rw [integral_sub hiv hiw, eq_whole hsv h1 h2 h3', eq_whole hsw h1 h2 h3', hI1]
      have := mul_le_mul_of_nonneg_left hI2 (show (0 : ℝ) ≤ 2 * d * ρ by positivity)
      linarith
    · rw [hOo.frontier_eq] at hy
      exact sub_nonpos.2 (not_lt.1 hy.2)
  by_contra h
  have h' : w x < v x := not_le.1 h
  exact absurd (sub_nonpos.1 (key x h')) h

/-- The case `d ≥ 2`. -/
private lemma singular [NeZero d] (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) {J : ℕ}
    (hJ : 2 * radius d ρ + 4 < (J : ℝ)) (u : Pt d → ℝ) (hucont : ContinuousOn u {0}ᶜ)
    (hu0 : ∀ x, x ≠ 0 → 0 ≤ u x) (huout : ∀ x ∉ bigCube d J, u x = 0)
    (hsol : SolvesObstacle d ρ J u) (x : Pt d) (hx : x ≠ 0) : u x = profile d ρ x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hcube : ArwPoint.openCube d J = bigCube d J := by
    ext y
    exact mem_bigCube.symm
  refine ArwPoint.SingularUnique_holds ArwPoint.ProfileSolves_holds ArwPoint.BoundedNear0_holds
    (ArwPoint.PuncturedMax_holds ArwPoint.WeakMax_holds) d hd ρ hρ J hJ u hucont hu0
    (fun y _ hy => huout y (by rwa [hcube] at hy)) (by rw [hcube]; exact hsol.1)
    (fun φ hφ => ?_) x hx
  obtain ⟨h1, h2, h3⟩ := hφ
  rw [hcube] at h3
  have hum : Measurable u := measurable_of_continuousOn_compl_singleton 0 hucont
  have hS : MeasurableSet {y : Pt d | 0 < u y} := measurableSet_lt measurable_const hum
  have hI : ∫ y in bigCube d J ∩ {y | 0 < u y}, φ y = ∫ y in {y | 0 < u y}, φ y := by
    have hsupp : (bigCube d J).indicator φ = φ :=
      Set.indicator_eq_self.2 ((subset_tsupport φ).trans h3)
    rw [Set.inter_comm, ← setIntegral_indicator (bigCube_open d J).measurableSet, hsupp]
  have hR : ∫ y, (if 0 < u y then ρ else 0) * φ y
      = ρ * ∫ y in {y | 0 < u y}, φ y := by
    rw [← integral_indicator hS, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : 0 < u y
    · simp [hy]
    · simp [hy]
  rw [eq_whole hsol h1 h2 h3, hI, hR]
  have h2d : (2 * (d : ℝ)) ≠ 0 := by positivity
  rw [neg_mul (2 * (d : ℝ)), neg_mul_neg, ← mul_assoc, one_div_mul_cancel h2d, one_mul]

/-- Proof of `ObstacleUnique` (S l.391). -/
theorem obstacleUnique_holds : ObstacleEquation → ObstacleUnique := by
  intro h8 R d _ ρ J hs u hu0 hucont hu1 huout hsol x hx
  have hρ : 0 < ρ := hs.1
  by_cases hd : 2 ≤ d
  · exact singular hd hρ hs.2.2 u hucont hu0 huout hsol x hx
  have hd1 : d = 1 := by
    have := NeZero.ne d
    omega
  obtain ⟨-, hFsol, -, hF1, hFnn, -⟩ := h8 R d ρ J hs
  have hrad : 0 ≤ radius d ρ :=
    Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hρ.le) _
  have hFout : ∀ y ∉ bigCube d J, profile d ρ y = 0 := fun y hy => by
    unfold StoredChips.Shape.profile
    refine ite_eq_right fun hlt => hy (mem_bigCube.2 fun i => ?_)
    have h1 := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at h1
    have h2 := hs.2.2
    linarith
  have hun : ∀ y, 0 ≤ u y := fun y => by
    have := nontriv d
    have hsub : ({0}ᶜ : Set (Pt d)) ⊆ {y | 0 ≤ u y} := fun z hz => hu0 z hz
    exact (isClosed_le continuous_const (hu1 hd1)).closure_subset_iff.2 hsub
      (dense_compl_singleton (0 : Pt d) y)
  exact le_antisymm (cont_le hρ (hu1 hd1) (hF1 hd1) hFnn huout hsol hFsol x)
    (cont_le hρ (hF1 hd1) (hu1 hd1) hun hFout hFsol hsol x)

end HeightStacks.Shape
