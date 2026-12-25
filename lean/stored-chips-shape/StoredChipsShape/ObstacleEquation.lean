import StoredChipsShape.ProfileLine
import ArwPoint.CutIdentity
import ArwPoint.TestC2

/-!
`ObstacleEquation` (S l.387-391): the limit `u` of the rescaled counts solves
`-Δu/(2d) = δ_0 - ρ 1_{u > 0}` in the cube, and so does the profile `F`; the facts on `F` used
later.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology
open StoredChips (Rule)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

private lemma bigCube_subset (d J : ℕ) :
    bigCube d J ⊆ Metric.closedBall 0 √((d : ℝ) * (J : ℝ) ^ 2) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ∀ i, x i ^ 2 ≤ (J : ℝ) ^ 2 := fun i => by
    have h1 : -(J : ℝ) < x i ∧ x i < -(J : ℝ) + 2 * J := hx i
    exact sq_le_sq' h1.1.le (by linarith [h1.2])
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, (J : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = d * (J : ℝ) ^ 2 := by simp

private lemma integrableOn_bigCube {F : Pt d → ℝ} (hF : LocallyIntegrable F) (J : ℕ) :
    IntegrableOn F (bigCube d J) :=
  (hF.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set (bigCube_subset d J)

private lemma measurableSet_pos {u : Pt d → ℝ} (hu : ContinuousOn u {0}ᶜ) :
    MeasurableSet {y | 0 < u y} := by
  have h1 : IsOpen ({0}ᶜ ∩ u ⁻¹' Set.Ioi 0) :=
    hu.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have h2 : MeasurableSet ({y | 0 < u y} ∩ {0}) :=
    (Set.subsingleton_singleton.anti Set.inter_subset_right).measurableSet
  have e : {y | 0 < u y} = ({0}ᶜ ∩ u ⁻¹' Set.Ioi 0) ∪ ({y | 0 < u y} ∩ {0}) := by
    ext y
    constructor
    · intro hy
      by_cases h : y = 0
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨h, hy⟩
    · rintro (hy | hy)
      · exact hy.2
      · exact hy.1
  rw [e]
  exact h1.measurableSet.union h2

/-- The right side of the equation, with the indicator inside the integral. -/
private lemma integral_pos_part {u : Pt d → ℝ} (hu : ContinuousOn u {0}ᶜ) (ρ : ℝ) (J : ℕ)
    (φ : Pt d → ℝ) : ∫ x in bigCube d J, (if 0 < u x then ρ else 0) * φ x
      = ρ * ∫ x in bigCube d J ∩ {y | 0 < u y}, φ x := by
  rw [← integral_const_mul, ← setIntegral_indicator (measurableSet_pos hu)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (if 0 < u x then ρ else 0) * φ x = {y | 0 < u y}.indicator (fun x => ρ * φ x) x
  by_cases h : 0 < u x
  · have h' : x ∈ {y | 0 < u y} := h
    rw [ite_eq_left h, Set.indicator_of_mem h']
  · have h' : x ∉ {y | 0 < u y} := h
    rw [ite_eq_right h, Set.indicator_of_notMem h', zero_mul]

/-- A solution on the whole space solves the equation in the cube. -/
private lemma obstacle_of_space {F : Pt d → ℝ} {ρ : ℝ} (J : ℕ) (hF : LocallyIntegrable F)
    (hc : ContinuousOn F {0}ᶜ)
    (h : ∀ φ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      -(1 / (2 * (d : ℝ))) * ∫ x, F x * Laplacian.laplacian φ x
        = φ 0 - ∫ x, (if 0 < F x then ρ else 0) * φ x) : SolvesObstacle d ρ J F := by
  refine ⟨integrableOn_bigCube hF J, fun φ hφ hφc hs => ?_⟩
  change -(∫ x in bigCube d J, F x * Laplacian.laplacian φ x) / (2 * (d : ℝ))
    = φ 0 - ρ * ∫ x in bigCube d J ∩ {y | 0 < F y}, φ x
  have e1 : ∫ x in bigCube d J, F x * Laplacian.laplacian φ x
      = ∫ x, F x * Laplacian.laplacian φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [ArwPoint.laplacian_eq_zero_off fun h' => hx (hs h'), mul_zero]
  have e2 : ∫ x in bigCube d J, (if 0 < F x then ρ else 0) * φ x
      = ∫ x, (if 0 < F x then ρ else 0) * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hs h'), mul_zero]
  rw [← integral_pos_part hc ρ J φ, e1, e2, ← h φ hφ hφc]
  ring

/-- The difference of the Green function and of the solution for `f` solves the equation, if `f` is
`ρ` where it is positive and `0` where it vanishes. -/
private lemma obstacle_of_diff {J : ℕ} {ρ : ℝ} {f u S W : Pt d → ℝ} (hS : PoleGreen d J S)
    (hW : CubeSolution (fun _ => -(J : ℝ)) (2 * J) f W) (e : ∀ x, x ≠ 0 → u x = S x - W x)
    (hpos : ∀ x, x ≠ 0 → 0 ≤ S x - W x) (h1 : ∀ᵐ x, 0 < u x → f x = ρ)
    (h2 : ∀ᵐ x, u x = 0 → f x = 0) [Nonempty (Fin d)] : SolvesObstacle d ρ J u := by
  have hne : ∀ᵐ x : Pt d, x ≠ 0 := Measure.ae_ne volume 0
  have hu : ContinuousOn u {0}ᶜ := (hS.1.sub hW.1.continuousOn).congr fun x hx => e x hx
  have hWi : IntegrableOn W (bigCube d J) := integrableOn_bigCube hW.1.locallyIntegrable J
  refine ⟨(Integrable.sub hS.2.2.1 hWi).congr (ae_restrict_of_ae ?_), fun φ hφ hφc hs => ?_⟩
  · filter_upwards [hne] with x hx
    exact (e x hx).symm
  change -(∫ x in bigCube d J, u x * Laplacian.laplacian φ x) / (2 * (d : ℝ))
    = φ 0 - ρ * ∫ x in bigCube d J ∩ {y | 0 < u y}, φ x
  have hS' : -(∫ x in bigCube d J, S x * Laplacian.laplacian φ x) / (2 * (d : ℝ)) = φ 0 :=
    hS.2.2.2 φ hφ hφc hs
  have hW' : -(∫ x in bigCube d J, W x * Laplacian.laplacian φ x) / (2 * (d : ℝ))
      = ∫ x in bigCube d J, f x * φ x := hW.2.2 φ hφ hφc hs
  have hΔ : ArwPoint.Moll.Test (Laplacian.laplacian φ) :=
    (ArwPoint.Moll.test_laplacian ⟨hφ, hφc⟩).1
  obtain ⟨C, hC⟩ := hΔ.2.exists_bound_of_continuous hΔ.1.continuous
  have iS : IntegrableOn (fun x => S x * Laplacian.laplacian φ x) (bigCube d J) :=
    Integrable.mul_bdd hS.2.2.1 hΔ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have iW : IntegrableOn (fun x => W x * Laplacian.laplacian φ x) (bigCube d J) :=
    Integrable.mul_bdd hWi hΔ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have eu : ∫ x in bigCube d J, u x * Laplacian.laplacian φ x
      = (∫ x in bigCube d J, S x * Laplacian.laplacian φ x)
        - ∫ x in bigCube d J, W x * Laplacian.laplacian φ x := by
    rw [← integral_sub iS iW]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hne] with x hx
    rw [e x hx, sub_mul]
  have ef : ∫ x in bigCube d J, f x * φ x
      = ∫ x in bigCube d J, (if 0 < u x then ρ else 0) * φ x := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hne, h1, h2] with x hx h1x h2x
    by_cases h : 0 < u x
    · rw [h1x h, ite_eq_left h]
    · have h' : u x = 0 := le_antisymm (not_lt.1 h) (by rw [e x hx]; exact hpos x hx)
      rw [h2x h', ite_eq_right h]
  rw [← integral_pos_part hu ρ J φ, ← ef, eu]
  linear_combination hS' - hW'

/-- The facts on the profile in every dimension. -/
private lemma profile_facts (h0 : CompactnessAndLine) (d : ℕ) [NeZero d] {ρ : ℝ} (hρ : 0 < ρ)
    (J : ℕ) :
    SolvesObstacle d ρ J (profile d ρ) ∧ ContinuousOn (profile d ρ) {0}ᶜ ∧
    (d = 1 → Continuous (profile d ρ)) ∧ (∀ x, 0 ≤ profile d ρ x) ∧
    (∀ x, x ≠ 0 → (0 < profile d ρ x ↔ ‖x‖ < radius d ρ)) ∧ (d = 1 → 0 < profile d ρ 0) ∧
    (2 ≤ d → Tendsto (profile d ρ) (𝓝[≠] 0) atTop) := by
  have hd0 : d ≠ 0 := NeZero.ne d
  rcases (show d = 1 ∨ 2 ≤ d by omega) with hd | hd
  · subst hd
    have hc := profile_one_continuous hρ
    refine ⟨obstacle_of_space J hc.locallyIntegrable hc.continuousOn fun φ hφ _ =>
      profile_line h0 hρ hφ, hc.continuousOn, fun _ => hc, profile_nonneg,
      fun x _ => profile_one_pos hρ x, fun _ => (profile_one_pos hρ 0).2 ?_,
      fun h => absurd h (by norm_num)⟩
    rw [norm_zero]
    exact radius_pos 1 hρ
  · obtain ⟨hF, hc, hzero, hpos, -, heq⟩ := ArwPoint.ProfileSolves_holds d hd ρ hρ
    refine ⟨obstacle_of_space J hF hc heq, hc, fun h => absurd h (by omega), profile_nonneg,
      fun x hx => ⟨fun h => ?_, hpos x hx⟩, fun h => absurd h (by omega), fun _ => ?_⟩
    · by_contra h'
      exact h.ne' (hzero x hx (not_lt.1 h'))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
      exact profile_tendsto k hρ

/-- Proof of `ObstacleEquation`. -/
theorem obstacleEquation_holds : BoxSubsequences → DensityOnPositiveSet → EmptyOnZeroSet →
    CompactnessAndLine → ObstacleEquation := by
  intro h5 h6 h7 h0 R d _ ρ J hset
  obtain ⟨-, S, hS, -, -, h52⟩ := h5 R d ρ J hset
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  refine ⟨?_, profile_facts h0 d hset.1 J⟩
  filter_upwards [h52, h6 R d ρ J hset, h7 R d ρ J hset] with ω h5ω h6ω h7ω φ f u hφ hf hu
  obtain ⟨W, hW, -, hconv, hpos⟩ := h5ω φ f hφ hf
  have e : ∀ x, x ≠ 0 → u x = S x - W x := fun x hx =>
    tendsto_nhds_unique (hu.2.1.tendsto_at hx) (hconv.2.1.tendsto_at hx)
  exact obstacle_of_diff hS hW e hpos (h6ω φ f u hφ hf hu) (h7ω φ f u hφ hf hu)

end HeightStacks.Shape
