import Mathlib.Analysis.InnerProductSpace.Laplacian
import D4Audit.Vocabulary.Setting

/-!
# The further conclusions about the limit

First four definitions copied word for word from `Sandpile/Continuum/Sobolev.lean` and
`Sandpile/Continuum/Membrane.lean` of nitromannitol/Divisible-Sandpile-Percolation at
commit db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c.  Then the definitions and the eleven
statements of `D4/Stage2/Statements2.lean` of the library, copied word for word, and the
structure that collects them, as in `D4/Stage2/Further.lean`.  The only changes are the
outer namespace `D4Audit`, the place of the `open` lines, and one `set_option` line that
silences a linter warning on `noiseSigma`.

Line numbers `l.N` refer to the text `d4-diffusive.tex`.
-/

namespace D4Audit

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace Sandpile.Continuum

open LatticeProb.Sobolev

/-- The pairing `f^{(R)}(φ) = ∫ f(⌊Rz⌋) φ(z) dz`. -/
noncomputable def latticePairing {d : ℕ} (R : ℝ) (f : Site d → ℝ) (φ : Space d → ℝ) : ℝ :=
  ∫ z : Space d, embed R f z * φ z

/-- The covariance of the four-dimensional continuum membrane model `𝒢_4`,
modulo additive constants, with scenery variance `ν2`. -/
noncomputable def membraneCov4 (ν2 : ℝ) (φ ψ : Space 4 → ℝ) : ℝ :=
  64 * ν2 * ∫ ξ : Space 4,
    (𝓕 (fun x => (φ x : ℂ)) ξ * (starRingEnd ℂ) (𝓕 (fun x => (ψ x : ℂ)) ξ) /
      ((2 * Real.pi * ‖ξ‖ : ℝ) ^ 4 : ℂ)).re

/-- `F^ω(φ) = F(φ - ω ∫_D φ)`: the representative on `D` of a distribution modulo
constants whose `ω`-average is zero (`eq:d4-omega-representative`). -/
noncomputable def omegaRep {d : ℕ} (D : Set (Space d)) (w : Space d → ℝ)
    (F : (Space d → ℝ) → ℝ) (φ : Space d → ℝ) : ℝ :=
  F (fun x => φ x - w x * ∫ y in D, φ y)

/-- The `ω`-densities of `eq:d4-omega-representative`: `ω ∈ C_c^∞(D)`, `ω ≥ 0`,
`∫_D ω = 1`. -/
def IsAveragingDensity {d : ℕ} (D : Set (Space d)) (w : Space d → ℝ) : Prop :=
  IsTestFn D w ∧ (∀ x, 0 ≤ w x) ∧ ∫ x in D, w x = 1

end Sandpile.Continuum

open LatticeProb.Sobolev Sandpile.Continuum

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### The mean (l.143-148, l.1533-1547) -/

/-- (eq:meanintro): `E u_j(0) = (ν/ν_*) (log j - (3/4) log log j + C + o(1))`, with one
constant `C` for all `ν > 0`. -/
def MeanIntro : Prop :=
  ∃ C : ℝ, ∀ ν : ℝ, 0 < ν →
    Tendsto (fun j : ℕ => Sandpile.meanOdometer (massesLaw ν) j / (ν / nuStar) -
      (Real.log j - 3 / 4 * Real.log (Real.log j))) atTop (𝓝 C)

/-- `j (E u_{j+1}(0) - E u_j(0)) → ν/ν_*` (l.1540-1542). -/
def MeanIncrement : Prop :=
  ∀ ν : ℝ, 0 < ν →
    Tendsto (fun j : ℕ => (j : ℝ) * (Sandpile.meanOdometer (massesLaw ν) (j + 1) -
      Sandpile.meanOdometer (massesLaw ν) j)) atTop (𝓝 (ν / nuStar))

/-! ### The white noise (l.1550-1592) -/

/-- `U_T(φ)`, the right side of (eq:main) tested against `φ`. -/
noncomputable def limitField (ν : ℝ) (P : Measure Ω) (F : E4 → Ω → ℝ)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (W : ℝ → Ω → E4 → ℝ) (T : ℝ) (φ : E4 → ℝ) (ω : Ω) : ℝ :=
  ν / nuStar * limitPairing P F Xlim W T φ ω

/-- Standard white noise on `ℝ^4`, indexed by the square integrable functions. -/
structure IsWhiteNoise (P : Measure Ω) (Wn : (E4 → ℝ) → Ω → ℝ) : Prop where
  measurable : ∀ f : E4 → ℝ, MemLp f 2 volume → Measurable (Wn f)
  gaussian : IsGaussianProcess (fun f : {f : E4 → ℝ // MemLp f 2 volume} => Wn f.1) P
  centred : ∀ f : E4 → ℝ, MemLp f 2 volume → ∫ ω, Wn f ω ∂P = 0
  covariance : ∀ f g : E4 → ℝ, MemLp f 2 volume → MemLp g 2 volume →
    ∫ ω, Wn f ω * Wn g ω ∂P = ∫ x, f x * g x

/-- `Wn = (8 ν_*)^{-1} Δ(𝒳 + F)`, and `Wn` is standard white noise. -/
structure IsNoise (P : Measure Ω) (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
    (Wn : (E4 → ℝ) → Ω → ℝ) : Prop where
  white : IsWhiteNoise P Wn
  laplacian : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → ∀ᵐ ω ∂P,
    Wn ψ ω = (Xlim (Laplacian.laplacian ψ) ω +
      ∫ x, F x ω * Laplacian.laplacian ψ x) / (8 * nuStar)

/-- For all allowed `χ`, all spaces carrying the two fields, and all constructions. -/
def ForData (Q : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (E4 → Ω → ℝ) →
    ((E4 → ℝ) → Ω → ℝ) → (ℝ → Ω → E4 → ℝ) → Prop) : Prop :=
  ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W → Q Ω P F Xlim W

/-- (prop:nongauss, first claim) `(8 ν_*)^{-1} Δ(𝒳 + F)` is standard white noise. -/
def NoiseExists : Prop :=
  ForData fun _ _ P _ F Xlim _ => ∃ Wn, IsNoise P F Xlim Wn

set_option warn.classDefReducibility false in
/-- The `σ`-algebra of the noise. -/
def noiseSigma (Wn : (E4 → ℝ) → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ f : {f : E4 → ℝ // MemLp f 2 volume}, MeasurableSpace.comap (Wn f.1) (borel ℝ)

/-- (prop:nongauss, second claim) `U_T` is measurable with respect to the noise. -/
def NoiseMeasurable : Prop :=
  ForData fun Ω _ P _ F Xlim W => ∀ Wn, IsNoise P F Xlim Wn →
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      ∃ g : Ω → ℝ, @Measurable Ω ℝ (noiseSigma Wn) _ g ∧
        limitField ν P F Xlim W T φ =ᵐ[P] g

/-! ### The coupling (eq:common) -/

/-- The cell `Q_{N,x} = N^{-1}(x + [0,1)^4)` (l.68). -/
def cellSet (N : ℝ) (x : Sandpile.Site 4) : Set E4 := {z | ∀ i, ⌊N * z i⌋ = x i}

/-- The masses `1 + 8 ζ_N` with `ζ_N(x) = ν N² 𝒲(1_{Q_{N,x}})` (eq:common). -/
noncomputable def coupledMasses (ν N : ℝ) (Wn : (E4 → ℝ) → Ω → ℝ) (ω : Ω) :
    Sandpile.Site 4 → ℝ :=
  fun x => 1 + 8 * (ν * N ^ 2 * Wn ((cellSet N x).indicator 1) ω)

/-- The centred odometer at the step `j`, on the lattice. -/
noncomputable def centredOdometer (ν : ℝ) (j : ℕ) (σ : Sandpile.Site 4 → ℝ) :
    Sandpile.Site 4 → ℝ :=
  fun x => Sandpile.odometer σ j x - Sandpile.meanOdometer (massesLaw ν) j

/-- (prop:nongauss, third claim) In the coupling (eq:common) the centred odometers
converge to `U_T` in `L²` on every smooth compactly supported test. -/
def CoupledL2 : Prop :=
  ForData fun Ω _ P _ F Xlim W => ∀ Wn, IsNoise P F Xlim Wn →
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      let L : ℝ → Ω → ℝ := fun N ω => latticePairing N
        (centredOdometer ν ⌊T * N ^ 2⌋₊ (coupledMasses ν N Wn ω)) φ
      MemLp (limitField ν P F Xlim W T φ) 2 P ∧ (∀ N : ℝ, 1 ≤ N → MemLp (L N) 2 P) ∧
      Tendsto (fun N => eLpNorm (fun ω => L N ω - limitField ν P F Xlim W T φ ω) 2 P)
        atTop (𝓝 0)

/-- (prop:nongauss, last claim) `U_T(φ)` is not Gaussian, a constant included, for a
nonnegative test with positive integral. -/
def NonGaussian : Prop :=
  ForData fun _ _ P _ F Xlim W =>
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      (∀ x, 0 ≤ φ x) → 0 < ∫ x, φ x →
      AEMeasurable (limitField ν P F Xlim W T φ) P ∧
      ∀ (m : ℝ) (v : ℝ≥0), P.map (limitField ν P F Xlim W T φ) ≠ gaussianReal m v

/-! ### Convergence uniformly in time (cor:time, l.1724-1733) -/

/-- The centred field at the step `j` as an element of `H^{-s}(U)`. -/
noncomputable def stepField {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U)
    (ν N : ℝ) (j : ℕ) (σ : Sandpile.Site 4 → ℝ) : domainSobolevZero hs U →L[ℝ] ℝ :=
  latticeDomainDual hs hU.2.1 hU.1.measurableSet N (centredOdometer ν j σ)

/-- The linear interpolation in time between the times `j/N²`. -/
noncomputable def interpField {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U)
    (ν N T : ℝ) (σ : Sandpile.Site 4 → ℝ) : domainSobolevZero hs U →L[ℝ] ℝ :=
  (1 - (T * N ^ 2 - ⌊T * N ^ 2⌋₊)) • stepField hs hU ν N ⌊T * N ^ 2⌋₊ σ +
    (T * N ^ 2 - ⌊T * N ^ 2⌋₊) • stepField hs hU ν N (⌊T * N ^ 2⌋₊ + 1) σ

/-- In the coupling (eq:common) the interpolated fields converge in
`L²(P; C(I, H^{-s}(U)))`, on every compact `I ⊂ (0,∞)`, to a continuous version of
`(U_T)`. -/
def CorTimeAt (ν : ℝ) {s : ℝ} (hs : 0 ≤ s) (U : Set E4) (hU : IsDomain U) : Prop :=
  letI : MeasurableSpace (domainSobolevZero hs U →L[ℝ] ℝ) := borel _
  ForData fun Ω _ P _ F Xlim W => ∀ Wn, IsNoise P F Xlim Wn →
    ∃ Γ : Ω → ℝ → domainSobolevZero hs U →L[ℝ] ℝ,
      (∀ T : ℝ, 0 < T → Measurable fun ω => Γ ω T) ∧
      (∀ᵐ ω ∂P, ContinuousOn (Γ ω) (Set.Ioi 0)) ∧
      (∀ T : ℝ, 0 < T → ∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P,
        Γ ω T (domainTestMapZero hs U φ) = limitField ν P F Xlim W T φ.1 ω) ∧
      ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ →
        let e : ℝ → Ω → ℝ≥0∞ := fun N ω => ⨆ T ∈ Set.Icc t₀ t₁,
          ‖interpField hs hU ν N T (coupledMasses ν N Wn ω) - Γ ω T‖ₑ
        (∀ N : ℝ, 1 ≤ N → AEMeasurable (e N) P) ∧
        Tendsto (fun N => ∫⁻ ω, e N ω ^ 2 ∂P) atTop (𝓝 0)

/-- Corollary cor:time. -/
def CorTime : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U),
    CorTimeAt ν hs.le U hU.1

/-! ### The large-time limit (prop:large, l.1786-1805) -/

/-- `-(ν/ν_*)(𝒳 + F)` tested against `φ`: the membrane field `𝒢_4` in this coupling,
on tests of integral zero. -/
noncomputable def membraneField (ν : ℝ) (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
    (φ : E4 → ℝ) (ω : Ω) : ℝ :=
  -(ν / nuStar) * (Xlim φ ω + ∫ x, F x ω * φ x)

/-- `-Δ g = 8 φ` in the sense of distributions; the text's `g_φ` (l.1808). -/
def IsPotential (φ g : E4 → ℝ) : Prop :=
  ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
    ∫ x, g x * Laplacian.laplacian ψ x = -(8 * ∫ x, φ x * ψ x)

/-- The field of (eq:sameG) is the membrane field `𝒢_4` of the earlier paper: on a test
of integral zero it is centred Gaussian with the covariance of `𝒢_4`, and it is the value
`ν 𝒲(g_φ)` of the heat integral. -/
def MembraneIdentified : Prop :=
  ForData fun _ _ P _ F Xlim _ => ∀ Wn, IsNoise P F Xlim Wn →
    ∀ ν : ℝ, 0 < ν → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ x, φ x = 0 →
      P.map (membraneField ν F Xlim φ) =
        gaussianReal 0 (membraneCov4 (ν ^ 2) φ φ).toNNReal ∧
      (∃ g : E4 → ℝ, MemLp g 2 volume ∧ IsPotential φ g) ∧
      ∀ g : E4 → ℝ, MemLp g 2 volume → IsPotential φ g →
        ∀ᵐ ω ∂P, membraneField ν F Xlim φ ω = ν * Wn g ω

/-- (eq:sameG, second identity) `U_T^ω - 𝒢_4^ω = (ν/ν_*) W(T)^ω`. -/
def SameG : Prop :=
  ForData fun _ _ P _ F Xlim W =>
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ U : Set E4, IsSmoothDomain U →
    ∀ w : E4 → ℝ, IsAveragingDensity U w → ∀ φ : E4 → ℝ, IsTestFn U φ →
      ∀ᵐ ω ∂P,
        omegaRep U w (fun ψ => limitField ν P F Xlim W T ψ ω) φ -
          omegaRep U w (fun ψ => membraneField ν F Xlim ψ ω) φ =
        ν / nuStar * ∫ x, (W T ω x - ∫ y in U, W T ω y * w y) * φ x

/-- (eq:large) For `T > 64` the difference is in `L²(P × U)`, of norm at most
`C T^{-1/5}`, with `C` depending on `ν`, `U`, `ω` only. -/
def LargeBound : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ U : Set E4, IsSmoothDomain U →
    ∀ w : E4 → ℝ, IsAveragingDensity U w → ∃ C : ℝ,
    ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∀ Xlim D v W, IsConstruction P X F Xlim D v W → ∀ T : ℝ, 64 < T →
      let d : Ω × E4 → ℝ := fun q =>
        ν / nuStar * (W T q.1 q.2 - ∫ y in U, W T q.1 y * w y)
      MemLp d 2 (P.prod (volume.restrict U)) ∧
      eLpNorm d 2 (P.prod (volume.restrict U)) ≤ ENNReal.ofReal (C * T ^ (-(1 / 5 : ℝ)))

/-- (eq:diagonal) along integer horizons `j_N` with `j_N/N² → ∞`.  `proj` is
`Z ↦ Z^ω`. -/
def LargeDiagonalAt (ν : ℝ) {s : ℝ} (hs : 0 ≤ s) (U : Set E4) (hU : IsDomain U)
    (w : testFnSubmodule U) : Prop :=
  letI : MeasurableSpace (domainSobolevZero hs U →L[ℝ] ℝ) := borel _
  haveI : BorelSpace (domainSobolevZero hs U →L[ℝ] ℝ) := ⟨rfl⟩
  ForData fun Ω _ P _ F Xlim _ =>
    ∀ j : ℝ → ℕ, Tendsto (fun N : ℝ => (j N : ℝ) / N ^ 2) atTop atTop →
    ∃ proj : (domainSobolevZero hs U →L[ℝ] ℝ) →L[ℝ] (domainSobolevZero hs U →L[ℝ] ℝ),
      (∀ (Z : domainSobolevZero hs U →L[ℝ] ℝ) (φ : testFnSubmodule U),
        proj Z (domainTestMapZero hs U φ) =
          Z (domainTestMapZero hs U φ -
            (∫ y in U, φ.1 y) • domainTestMapZero hs U w)) ∧
      ∃ Γ : Ω → domainSobolevZero hs U →L[ℝ] ℝ, Measurable Γ ∧
        (∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P, Γ ω (domainTestMapZero hs U φ) =
          omegaRep U w.1 (fun ψ => membraneField ν F Xlim ψ ω) φ.1) ∧
        TendstoInDistribution (fun N : ℝ => fun σ => proj (stepField hs hU ν N (j N) σ))
          atTop Γ (fun _ => massesLaw ν) P

/-- Proposition prop:large, the statement along `j/N² → ∞`. -/
def LargeDiagonal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U)
    (w : testFnSubmodule U), IsAveragingDensity U w.1 →
    LargeDiagonalAt ν hs.le U hU.1 w

/-- **The further conclusions** about the limit of the main theorem. -/
structure FurtherConclusions : Prop where
  mean_intro : MeanIntro
  mean_increment : MeanIncrement
  noise_exists : NoiseExists
  noise_measurable : NoiseMeasurable
  coupled_l2 : CoupledL2
  non_gaussian : NonGaussian
  cor_time : CorTime
  membrane_identified : MembraneIdentified
  same_g : SameG
  large_bound : LargeBound
  large_diagonal : LargeDiagonal

end D4Audit
