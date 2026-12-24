/-
Dimension four: the statements for eq:meanintro with its increment (l.1533-1547) and for cor:time
(l.1724-1777), and the theorems which derive them. Line numbers `l.N` refer to the text
`d4-diffusive.tex`.
-/
import D4.Stage2.Statements2
import D4.Pieces.Scales
import D4.Pieces.Walk
import LatticeProb.Analysis.Sobolev.NegEnergy

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The mean -/

/-- MT01. eq:meanlimit along all real `N` (l.1505-1524): the mean odometer at `⌊TN²⌋`
minus `m(V(N))` has a limit. -/
def MT01_meanLimit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T → ∃ L : ℝ,
  Tendsto (fun N : ℝ => Sandpile.meanOdometer (massesLaw nuStar) ⌊T * N ^ 2⌋₊ -
    mlat (Vsc χ N)) atTop (𝓝 L)

/-- MT02. eq:meanintro (l.1533-1539). -/
def MT02_meanIntro : Prop :=
  MT01_meanLimit → S01_admissible → S08_variance → S09_latticeInput →
    S15_representation → MeanIntro

/-- MT03. The increment of the mean, by concavity (l.1540-1545). -/
def MT03_meanIncrement : Prop := MeanIntro → MeanIncrement

/-! ### cor:time -/

/-- CT01. eq:sobmom for the lattice field `h_n` (l.319-336), with a smooth cut-off in the
place of `1_D`: its Fourier `H^{-r}` energy has expectation bounded uniformly in `N`. -/
def CT01_scaleEnergy : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ cut : E4 → ℝ, IsTestFn Set.univ cut → ∀ r : ℝ, 0 < r → ∃ C : ℝ≥0, ∀ N : ℝ, 1 ≤ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  let E : Ω → ℝ≥0∞ := fun ω => fourierNegEnergy 4 r
    (fun z => cut z * embed N (fun x => h (Vsc χ N) x ω) z)
  AEMeasurable E P ∧ ∫⁻ ω, E ω ∂P ≤ C

/-- CT02. In the coupling eq:common the masses have the law of the sandpile masses
(l.1560-1570). -/
def CT02_cellLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wn : (E4 → ℝ) → Ω → ℝ), IsWhiteNoise P Wn → ∀ ν : ℝ, 0 < ν → ∀ N : ℝ, 0 < N →
  Measurable (coupledMasses ν N Wn) ∧ P.map (coupledMasses ν N Wn) = massesLaw ν

/-- cor:time at one time `T` (l.1737-1757): the step fields converge in
`L²(P; H^{-s}(U))`, and the limit is `U_T` on tests. -/
def FixedTimeL2 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U),
    letI : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
    ForData fun Ω _ P _ F Xlim W => ∀ Wn, IsNoise P F Xlim Wn → ∀ T : ℝ, 0 < T →
      ∃ Z : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ, Measurable Z ∧
        (∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P,
          Z ω (domainTestMapZero hs.le U φ) = limitField ν P F Xlim W T φ.1 ω) ∧
        let d : ℝ → Ω → ℝ≥0∞ := fun N ω =>
          ‖stepField hs.le hU.1 ν N ⌊T * N ^ 2⌋₊ (coupledMasses ν N Wn ω) - Z ω‖ₑ
        (∀ N : ℝ, 1 ≤ N → AEMeasurable (d N) P) ∧
        Tendsto (fun N => ∫⁻ ω, d N ω ^ 2 ∂P) atTop (𝓝 0)

/-- The time estimate (l.1759-1773), for the sandpile itself: on a compact time
interval the interpolated fields are Lipschitz in `H^{-s}(U)`, with constants bounded
in `L²` uniformly in large `N`. -/
def TimeLipschitz : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U),
    ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ →
    ∃ C : ℝ≥0, ∃ Lip : ℝ → (Sandpile.Site 4 → ℝ) → ℝ≥0∞, (∀ N, Measurable (Lip N)) ∧
      ∀ᶠ N : ℝ in atTop, ∫⁻ σ, Lip N σ ^ 2 ∂massesLaw ν ≤ C ∧
        ∀ σ, ∀ T ∈ Set.Icc t₀ t₁, ∀ T' ∈ Set.Icc t₀ t₁,
          ‖interpField hs.le hU.1 ν N T σ - interpField hs.le hU.1 ν N T' σ‖ₑ ≤
            Lip N σ * ENNReal.ofReal |T - T'|

/-- CT03. The fixed time statement (l.1737-1757). -/
def CT03_fixedT : Prop :=
  CT01_scaleEnergy → CT02_cellLaw → S09_latticeInput → S12_pinnedGrowthLattice →
    S15_representation → L03_moments → CoupledL2 → FixedTimeL2

/-- CT06. eq:stopping at two times jointly (l.1764-1766): the odometers `(u_p, u_q)`,
as whole fields, have the law of the same pair written with one field `Y_N`, because
`(ν/ν_*)(P - I)Y_N` has the law of the scenery. -/
def CT06_sceneryLaw : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N : ℝ, 1 ≤ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ ν : ℝ, 0 < ν → ∀ p q : ℕ,
    IdentDistrib
      (fun σ => ((fun x => Sandpile.odometer σ p x), (fun x => Sandpile.odometer σ q x)))
      (fun ω =>
        ((fun x => ν / nuStar * (Sval (YN χ N h Fl ω) p x - YN χ N h Fl ω x)),
          (fun x => ν / nuStar * (Sval (YN χ N h Fl ω) q x - YN χ N h Fl ω x))))
      (massesLaw ν) P

/-- CT04. The time estimate (l.1759-1773). -/
def CT04_timeLip : Prop :=
  S09_latticeInput → S15_representation → L03_moments → CT06_sceneryLaw → TimeLipschitz

/-- CT05. Grid, mesh and the continuous version (l.1773-1775): Corollary cor:time. -/
def CT05_corTime : Prop := CT02_cellLaw → FixedTimeL2 → TimeLipschitz → CorTime

/-! ### The derivation -/

theorem meanIntro_of_pieces (mt01 : MT01_meanLimit) (mt02 : MT02_meanIntro)
    (s01 : S01_admissible) (s08 : S08_variance) (s09 : S09_latticeInput)
    (s15 : S15_representation) : MeanIntro :=
  mt02 mt01 s01 s08 s09 s15

theorem meanIncrement_of_pieces (mt01 : MT01_meanLimit) (mt02 : MT02_meanIntro)
    (mt03 : MT03_meanIncrement) (s01 : S01_admissible) (s08 : S08_variance)
    (s09 : S09_latticeInput) (s15 : S15_representation) : MeanIncrement :=
  mt03 (meanIntro_of_pieces mt01 mt02 s01 s08 s09 s15)

theorem corTime_of_pieces (ct01 : CT01_scaleEnergy) (ct02 : CT02_cellLaw)
    (ct03 : CT03_fixedT) (ct04 : CT04_timeLip) (ct05 : CT05_corTime)
    (ct06 : CT06_sceneryLaw) (s09 : S09_latticeInput) (s12 : S12_pinnedGrowthLattice)
    (s15 : S15_representation) (l03 : L03_moments) (coupled : CoupledL2) : CorTime :=
  ct05 ct02 (ct03 ct01 ct02 s09 s12 s15 l03 coupled) (ct04 s09 s15 l03 ct06)

end D4
