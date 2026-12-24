import Mathlib
import D4Audit.Vocabulary.Lattice

/-
Test functions, Fourier-side Sobolev norms, bounded domains and the Brownian heat kernel.
Declarations copied word for word from
`Sandpile/Continuum/Kernel.lean` and
`Sandpile/Continuum/Sobolev.lean`
of nitromannitol/Divisible-Sandpile-Percolation at commit
db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c,
and from
`LatticeProb/Analysis/Sobolev/Defs.lean`,
`LatticeProb/Analysis/Sobolev/SobolevYoungConvolution.lean`,
`LatticeProb/Analysis/Sobolev/DualityAssembly.lean`,
`LatticeProb/Analysis/Sobolev/PlancherelPackaging.lean`,
`LatticeProb/Analysis/Sobolev/TestFn.lean` and
`LatticeProb/Analysis/Sobolev/TestFnSub.lean`
of nitromannitol/Lattice-Probability at commit
4813e841be22ce80bb1ad2d24ba606a63eb98b8a.
The only change is the outer namespace `D4Audit`.
-/

open MeasureTheory Filter Set
open scoped ENNReal FourierTransform SchwartzMap ComplexInnerProductSpace ContDiff Topology

namespace D4Audit

namespace LatticeProb.Sobolev

/-- `ℝ^d` as a Euclidean space. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- `φ ∈ C_c^∞(D)`. -/
def IsTestFn {d : ℕ} (D : Set (Space d)) (φ : Space d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- `‖φ‖_{H^s}²`, through the Fourier transform. -/
noncomputable def sobolevNormSq (d : ℕ) (s : ℝ) (φ : Space d → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ : Space d, ENNReal.ofReal
    ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s * ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ ^ 2)

/-- A bounded smooth domain of `ℝ^d`: the paper's `D` in `H^{-s}(D)`.  Only
boundedness, openness, and nonemptiness are used by the statements below. -/
def IsDomain {d : ℕ} (D : Set (Space d)) : Prop :=
  IsOpen D ∧ Bornology.IsBounded D ∧ D.Nonempty

/-- The Sobolev weight of exponent `s` at the frequency `ξ`, namely
`(1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s`.  This is the weight used by `sobolevNormSq`. -/
noncomputable def sobolevWeight {d : ℕ} (s : ℝ) (ξ : Space d) : ℝ :=
  (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s

/-- The Sobolev weight is nonnegative. -/
theorem sobolevWeight_nonneg {d : ℕ} (s : ℝ) (ξ : Space d) : 0 ≤ sobolevWeight s ξ := by
  unfold sobolevWeight
  exact Real.rpow_nonneg (by positivity) s

/-- The definition `sobolevNormSq` written through the named weight `sobolevWeight`. -/
theorem sobolevNormSq_eq_lintegral_weight {d : ℕ} (s : ℝ) (φ : Space d → ℝ) :
    sobolevNormSq d s φ
      = ∫⁻ ξ : Space d, ENNReal.ofReal
          (sobolevWeight s ξ * ‖𝓕 (fun x => (φ x : ℂ)) ξ‖ ^ 2) := by
  unfold sobolevNormSq sobolevWeight
  rfl

/-- The pointwise Fourier transform of an integrable real function is continuous. -/
theorem continuous_fourier_lift {d : ℕ} {f : Space d → ℝ} (hf1 : Integrable f) :
    Continuous (𝓕 (fun x => (f x : ℂ))) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf1.ofReal

/-- The Sobolev weight is continuous. -/
theorem continuous_sobolevWeight {d : ℕ} (s : ℝ) :
    Continuous (fun ξ : Space d => sobolevWeight s ξ) := by
  unfold sobolevWeight
  refine Continuous.rpow_const (by fun_prop) fun ξ => Or.inl ?_
  positivity

/-- On `L¹ ∩ L²` the `L²` Fourier transform is the pointwise Fourier integral, a.e. -/
theorem fourier_toLp_ae_eq {d : ℕ} {F : Space d → ℂ} (hF2 : MemLp F 2 volume)
    (hF1 : Integrable F) : ⇑(𝓕 (hF2.toLp F) : Lp ℂ 2 (volume : Measure (Space d)))
      =ᵐ[volume] 𝓕 F := by
  have hcont : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hF1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  set φ : 𝓢(Space d, ℂ) := hg₁.toSchwartzMap hg₂ with hφ
  have hφg : ∀ x, φ x = (g x : ℂ) := fun x => by simp [hφ]
  have e1 : ∫ x, g x • (𝓕 (hF2.toLp F) : Lp ℂ 2 (volume : Measure (Space d))) x
      = ∫ x, 𝓕 φ x • F x := by
    calc _ = ∫ x, φ x • (𝓕 (hF2.toLp F) : Lp ℂ 2 (volume : Measure (Space d))) x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [hφg, Complex.real_smul]
      _ = Lp.toTemperedDistribution
            (𝓕 (hF2.toLp F) : Lp ℂ 2 (volume : Measure (Space d))) φ :=
          (Lp.toTemperedDistribution_apply _ _).symm
      _ = 𝓕 (Lp.toTemperedDistribution (hF2.toLp F)) φ := by
          rw [Lp.fourier_toTemperedDistribution_eq]
      _ = ∫ x, 𝓕 φ x • (hF2.toLp F : Lp ℂ 2 (volume : Measure (Space d))) x := by
          rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      _ = _ := by
          refine integral_congr_ae ?_
          filter_upwards [hF2.coeFn_toLp] with x hx
          rw [hx]
  have e2 : ∫ x, g x • 𝓕 F x = ∫ x, 𝓕 φ x • F x := by
    calc _ = ∫ ξ, 𝓕 F ξ • φ ξ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp [hφg, Complex.real_smul, mul_comm]
      _ = ∫ x, F x • 𝓕 φ x := by
          have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
            (L := innerₗ (Space d)) Real.continuous_fourierChar continuous_inner hF1 φ.integrable
          first | exact this | simpa using! this
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [mul_comm])
  rw [e1, e2]

/-- The test-function class is closed under multiplication by a constant. -/
theorem IsTestFn.const_mul {d : ℕ} {D : Set (Space d)} {φ : Space d → ℝ}
    (hφ : IsTestFn D φ) (c : ℝ) : IsTestFn D (fun x => c * φ x) := by
  refine ⟨hφ.1.const_smul c, ?_, ?_⟩
  · exact hφ.2.1.mul_left
  · exact (tsupport_smul_subset_right (fun _ : Space d => c) φ).trans hφ.2.2

/-- The test-function class is closed under subtraction. -/
theorem IsTestFn.sub {d : ℕ} {D : Set (Space d)} {φ ψ : Space d → ℝ}
    (hφ : IsTestFn D φ) (hψ : IsTestFn D ψ) : IsTestFn D (fun x => φ x - ψ x) := by
  refine ⟨hφ.1.sub hψ.1, ?_, ?_⟩
  · exact hφ.2.1.sub hψ.2.1
  · calc tsupport (fun x => φ x - ψ x)
        ⊆ closure (Function.support φ ∪ Function.support ψ) :=
          closure_mono (fun x hx => by
            simp only [Function.mem_support, sub_ne_zero] at hx
            by_cases h : φ x = 0
            · exact Or.inr (by simpa [h, eq_comm] using hx)
            · exact Or.inl h)
      _ = tsupport φ ∪ tsupport ψ := closure_union
      _ ⊆ D := Set.union_subset hφ.2.2 hψ.2.2

end LatticeProb.Sobolev

namespace Sandpile.Continuum

open LatticeProb.Sobolev

/-- The Brownian heat kernel `p_t^{BM}(x,y)` for generator `Δ/(2d)`. -/
noncomputable def heatKernelBM (d : ℕ) (t : ℝ) (x y : Space d) : ℝ :=
  (4 * Real.pi * t / (2 * d)) ^ (-(d : ℝ) / 2) * Real.exp (-(d : ℝ) * ‖x - y‖ ^ 2 / (2 * t))

/-- The piecewise-constant embedding `f^{(R)}(z) = f(⌊Rz⌋)`. -/
noncomputable def embed {d : ℕ} (R : ℝ) (f : Site d → ℝ) (z : Space d) : ℝ :=
  f (fun i => ⌊R * z i⌋)

end Sandpile.Continuum

end D4Audit
