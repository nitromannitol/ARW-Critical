import StoredChipsShape.Claims
import ArwPoint.ZeroSet
import ArwPoint.CutLap
import ArwPoint.SecondDeriv
import ArwPoint.LevelSet
import ArwPoint.TestC2

/-! # `f = 0` where `u = 0` (`EmptyOnZeroSet`, S l.385)

Away from the origin `u = S - W` is continuous and `Δu = 2d f` in the sense of distributions, so
`f` vanishes almost everywhere where `u` does. The pole is one point and is not seen. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

private lemma zeroSet_isOpen (d J : ℕ) : IsOpen (bigCube d J) := by
  unfold bigCube openCube
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)

private lemma zeroSet_continuous_laplacian {d : ℕ} {φ : Pt d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) : Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hφ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pt d) ℝ _).continuous.comp h

private lemma zeroSet_zero {d J : ℕ} (hd : 1 ≤ d) {B : ℝ} {f S W : Pt d → ℝ}
    (hfm : AEMeasurable f) (hf : ∀ᵐ x, 0 ≤ f x ∧ f x ≤ B ∧ (x ∉ bigCube d J → f x = 0))
    (hS : PoleGreen d J S) (hW : CubeSolution (fun _ => -(J : ℝ)) (2 * J) f W) :
    ∀ᵐ x, x ≠ 0 → S x - W x = 0 → f x = 0 := by
  have h2d : (2 * d : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))
  set g : Pt d → ℝ := fun x => max 0 (min (hfm.mk f x) B) with hg
  have hgm : Measurable g := measurable_const.max (hfm.measurable_mk.min measurable_const)
  have hfg : ∀ᵐ x, f x = g x := by
    filter_upwards [hfm.ae_eq_mk, hf] with x h1 h2
    simp only [hg, ← h1, min_eq_left h2.2.1, max_eq_right h2.1]
  set Ω : Set (Pt d) := bigCube d J ∩ {0}ᶜ with hΩdef
  have hΩ : IsOpen Ω := (zeroSet_isOpen d J).inter isOpen_compl_singleton
  have hU : ContinuousOn (fun x => S x - W x) Ω :=
    (hS.1.mono Set.inter_subset_right).sub hW.1.continuousOn
  have hbd : ∀ x, |2 * d * g x| ≤ 2 * d * max 0 B := by
    intro x
    have h0 : 0 ≤ g x := le_max_left _ _
    have h1 : g x ≤ max 0 B := max_le_max le_rfl (min_le_right _ _)
    rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdist : ∀ φ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      ∫ x, (S x - W x) * Laplacian.laplacian φ x = ∫ x, 2 * d * g x * φ x := by
    intro φ h1 h2 hts
    have hsub : tsupport φ ⊆ bigCube d J := hts.trans Set.inter_subset_left
    have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hts h).2 rfl
    have hS' : -(∫ x in bigCube d J, S x * Laplacian.laplacian φ x) / (2 * d) = φ 0 :=
      hS.2.2.2 φ h1 h2 hsub
    have hW' : -(∫ x in bigCube d J, W x * Laplacian.laplacian φ x) / (2 * d)
        = ∫ x in bigCube d J, f x * φ x := hW.2.2 φ h1 h2 hsub
    have hΔ := zeroSet_continuous_laplacian h1
    have hΔ0 : ∀ x ∉ bigCube d J, Laplacian.laplacian φ x = 0 := fun x hx =>
      ArwPoint.laplacian_eq_zero_off fun h => hx (hsub h)
    have hΔc : HasCompactSupport (Laplacian.laplacian φ) :=
      HasCompactSupport.intro h2 fun x hx => ArwPoint.laplacian_eq_zero_off hx
    have iS : IntegrableOn (fun x => S x * Laplacian.laplacian φ x) (bigCube d J) := by
      obtain ⟨C, hC⟩ := hΔc.exists_bound_of_continuous hΔ
      exact Integrable.mul_bdd hS.2.2.1 hΔ.aestronglyMeasurable (ae_of_all _ hC)
    have iW : Integrable (fun x => W x * Laplacian.laplacian φ x) :=
      (hW.1.mul hΔ).integrable_of_hasCompactSupport hΔc.mul_left
    have eL : ∫ x, (S x - W x) * Laplacian.laplacian φ x
        = (∫ x in bigCube d J, S x * Laplacian.laplacian φ x)
          - ∫ x in bigCube d J, W x * Laplacian.laplacian φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := bigCube d J)
        (fun x hx => by rw [hΔ0 x hx, mul_zero]), ← integral_sub iS iW.integrableOn]
      simp only [sub_mul]
    have eR : ∫ x, 2 * d * g x * φ x = 2 * d * ∫ x in bigCube d J, f x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := bigCube d J)
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsub h), mul_zero]),
        ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hfg] with x hx
      rw [hx, mul_assoc]
    rw [h0, div_eq_iff h2d, zero_mul] at hS'
    rw [div_eq_iff h2d] at hW'
    rw [eL, eR]
    linarith
  have h := ArwPoint.ZeroSet_holds ArwPoint.CutLap_holds ArwPoint.SecondDeriv_holds
    ArwPoint.LevelSet_holds d hd Ω hΩ (fun x => S x - W x) (fun x => 2 * d * g x) hU
    (measurable_const.mul hgm) ⟨_, hbd⟩ hdist
  filter_upwards [h, hfg, hf] with x h1 h2 h3 hx0 hu
  by_cases hx : x ∈ bigCube d J
  · have h4 : g x = 0 := (mul_eq_zero.1 (h1 ⟨hx, hx0⟩ hu)).resolve_left h2d
    rw [h2, h4]
  · exact h3.2.2 hx

/-- Proof of `EmptyOnZeroSet`. -/
theorem emptyOnZeroSet_holds : BoxSubsequences → EmptyOnZeroSet := by
  intro h5 R d _ ρ J hset
  obtain ⟨h51, S, hS, -, -, h52⟩ := h5 R d ρ J hset
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  filter_upwards [h52] with ω hω φ f u hφ hweak hconv
  obtain ⟨W, hW, -, hconvW, -⟩ := hω φ f hφ hweak
  have h := zeroSet_zero hd hweak.1.aestronglyMeasurable.aemeasurable ((h51 ω φ hφ).2 f hweak) hS hW
  filter_upwards [h, Measure.ae_ne volume (0 : Pt d)] with x h1 hx0 hu
  refine h1 hx0 ?_
  have e : u x = (S - W) x :=
    tendsto_nhds_unique (hconv.2.1.tendsto_at hx0) (hconvW.2.1.tendsto_at hx0)
  rw [← Pi.sub_apply, ← e]
  exact hu

end HeightStacks.Shape
