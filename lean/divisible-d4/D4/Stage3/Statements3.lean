/-
Dimension four: the constant in the mean, the fluctuations at one point and on small tests,
the scaling in time, the bounds of the mean, the concentration and the ratio (l.1535-1539,
l.1546-1547 and l.1941-2019 of the text).  Statements only.

Line numbers `l.N` refer to the text `d4-diffusive.tex` (sha256 8a8e4ad15a65).
-/
import D4.Stage2.Statements2
import D4.Pieces.Charge

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### 1 and 2. The constant and the mean of the limit (l.1535-1539, l.1546-1547) -/

/-- (l.1535-1539) `C_lat = 2 c_* + (3/4) log 2 + c_0 + W̄(1)` is the constant of
(eq:meanintro), with `c_0 = (1/2) log J_∞` (l.1437).  `J_∞` is the limit of the coefficients
`J(z)` of prop:charge, which `IsCoeff` determines; `c_*` is the limit of `V(N) - log N`; and
`W̄(1)` is the mean of `W(1, x)`, the same for almost every `x`. -/
def LatticeConstant : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  Tendsto (fun N : ℝ => Vsc χ N - Real.log N) atTop (𝓝 (cstar χ)) ∧
  ∃ (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) (Jinf : ℝ),
    IsCoeff χ J Jlim ∧ 0 < Jinf ∧ Tendsto Jlim atTop (𝓝 Jinf) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
    ∃ Wbar : ℝ, (∀ᵐ x : E4, ∫ ω, W 1 ω x ∂P = Wbar) ∧
      ∀ ν : ℝ, 0 < ν →
        Tendsto (fun j : ℕ => Sandpile.meanOdometer (massesLaw ν) j / (ν / nuStar) -
          (Real.log j - 3 / 4 * Real.log (Real.log j))) atTop
          (𝓝 (2 * cstar χ + 3 / 4 * Real.log 2 + Real.log Jinf / 2 + Wbar))

/-- (l.1546-1547) `W̄(T) = W̄(1) + log T`. -/
def MeanShift : Prop :=
  ForData fun _ _ P _ _ _ W => ∃ Wbar : ℝ, ∀ T : ℝ, 0 < T →
    ∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar + Real.log T

/-! ### 3. One point (l.1946-1954) -/

/-- (eq:site) With `N = √j`, `T = 1` and `n = V(√j)`: on every space carrying the lattice
fields, `Z = (ν/ν_*)(S_j Y_N(0) - Y_N(0))` has the law of `u_j(0)`, `h_n(0)` has the law
`N(0, n)`, and `Z - E u_j(0) + (ν/ν_*) h_n(0)` is bounded in `L²` by `C ν`, with `C`
depending on the cutoff `χ` only.  Also `n = (1/2) log j + c_* + o(1)`, and such spaces
exist. -/
def PointRepresentation : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  Tendsto (fun j : ℕ => Vsc χ (Real.sqrt j) - 1 / 2 * Real.log j) atTop (𝓝 (cstar χ)) ∧
  (∀ j : ℕ, 1 ≤ j →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (Real.sqrt j) P h Fl) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (Real.sqrt j) P h Fl →
    let n : ℝ := Vsc χ (Real.sqrt j)
    let Y : Ω → Z4 → ℝ := YN χ (Real.sqrt j) h Fl
    P.map (h n 0) = gaussianReal 0 n.toNNReal ∧
    ∀ ν : ℝ, 0 < ν →
      let Z : Ω → ℝ := fun ω => ν / nuStar * (Sval (Y ω) j 0 - Y ω 0)
      let R : Ω → ℝ := fun ω =>
        Z ω - Sandpile.meanOdometer (massesLaw ν) j + ν / nuStar * h n 0 ω
      IdentDistrib (fun σ => Sandpile.odometer σ j 0) Z (massesLaw ν) P ∧
      MemLp R 2 P ∧ ∫ ω, R ω ^ 2 ∂P ≤ (C * ν) ^ 2

/-- (l.1952-1954) `(u_j(0) - E u_j(0)) / √(log j)` converges in law to `N(0, 4ν²/π²)`, and
the variances converge. -/
def PointGaussian : Prop :=
  ∀ ν : ℝ, 0 < ν →
    TendstoInDistribution (fun (j : ℕ) (σ : Sandpile.Site 4 → ℝ) =>
        (Sandpile.odometer σ j 0 - Sandpile.meanOdometer (massesLaw ν) j) /
          Real.sqrt (Real.log j))
      atTop (id : ℝ → ℝ) (fun _ => massesLaw ν)
      (gaussianReal 0 (4 * ν ^ 2 / Real.pi ^ 2).toNNReal) ∧
    Tendsto (fun j : ℕ => variance (fun σ => Sandpile.odometer σ j 0) (massesLaw ν) /
      Real.log j) atTop (𝓝 (4 * ν ^ 2 / Real.pi ^ 2))

/-! ### 4. Small tests (l.1956-1978) -/

/-- `φ_ε^x(z) = ε^{-4} φ((z - x)/ε)`. -/
noncomputable def shrink (ε : ℝ) (x : E4) (φ : E4 → ℝ) : E4 → ℝ :=
  fun z => (ε ^ 4)⁻¹ * φ (ε⁻¹ • (z - x))

/-- (l.1970-1978) `Var 𝒳(φ_ε^x) = log(1/ε) + O_φ(1)`, uniformly in `x`; `𝒳(φ_ε^x)` is a
centred Gaussian variable. -/
def SmallTestVariance : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ x, φ x = 1 →
  ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
  ∀ (x : E4) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∃ V : ℝ, 0 ≤ V ∧ P.map (Xlim (shrink ε x φ)) = gaussianReal 0 V.toNNReal ∧
      |V - Real.log (1 / ε)| ≤ C

/-- (eq:small) For a test of integral one, `U_T(φ_ε^x) / √(2 log(1/ε))` converges in law to
`N(0, 4ν²/π²)` as `ε ↓ 0`, and the variances converge.  The limit is along every sequence
`ε_k ↓ 0`, which is the same as along `ε ↓ 0`. -/
def SmallTests : Prop :=
  ForData fun _ _ P _ F Xlim W =>
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ x : E4,
    ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ z, φ z = 1 →
    ∀ ε : ℕ → ℝ, (∀ k, 0 < ε k) → Tendsto ε atTop (𝓝 0) →
      TendstoInDistribution (fun k ω => limitField ν P F Xlim W T (shrink (ε k) x φ) ω /
          Real.sqrt (2 * Real.log (1 / ε k)))
        atTop (id : ℝ → ℝ) (fun _ => P)
        (gaussianReal 0 (4 * ν ^ 2 / Real.pi ^ 2).toNNReal) ∧
      Tendsto (fun k => variance (limitField ν P F Xlim W T (shrink (ε k) x φ)) P /
        (2 * Real.log (1 / ε k))) atTop (𝓝 (4 * ν ^ 2 / Real.pi ^ 2))

/-! ### 5. The scaling in time (l.1980-1987) -/

/-- (l.1980-1985) `U_T(φ)` has the law of `U_1(φ^0_{1/√T})`. -/
def TimeScaling : Prop :=
  ForData fun _ _ P _ F Xlim W =>
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      IdentDistrib (limitField ν P F Xlim W T φ)
        (limitField ν P F Xlim W 1 (shrink (1 / Real.sqrt T) 0 φ)) P P

/-- (l.1986-1987) A fixed average of mass one grows on the scale `√(log T)` with the same
Gaussian limit, along every sequence of times `T_k → ∞`. -/
def LargeTimeGaussian : Prop :=
  ForData fun _ _ P _ F Xlim W =>
    ∀ ν : ℝ, 0 < ν → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ z, φ z = 1 →
    ∀ T : ℕ → ℝ, (∀ k, 0 < T k) → Tendsto T atTop atTop →
      TendstoInDistribution (fun k ω => limitField ν P F Xlim W (T k) φ ω /
          Real.sqrt (Real.log (T k)))
        atTop (id : ℝ → ℝ) (fun _ => P)
        (gaussianReal 0 (4 * ν ^ 2 / Real.pi ^ 2).toNNReal) ∧
      Tendsto (fun k => variance (limitField ν P F Xlim W (T k) φ) P / Real.log (T k))
        atTop (𝓝 (4 * ν ^ 2 / Real.pi ^ 2))

/-! ### 6. The logarithmic bounds of the mean (l.1990-1994) -/

/-- (l.1990-1994) For the Gaussian laws `ζ ~ N(0, ν²)` with `ν₀² ≤ ν²` and
`E exp(θ₀ |ζ|) ≤ K₀`: `ν² ≤ 2K₀/θ₀²`, and the mean odometer lies between two constant
multiples of `log j`, `j ≥ 2`, with constants depending on `ν₀, θ₀, K₀` only. -/
def UniformMeanBounds : Prop :=
  ∀ ν₀ θ₀ K₀ : ℝ, 0 < ν₀ → 0 < θ₀ → 0 < K₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν₀ ^ 2 ≤ ν ^ 2 →
      ∫ z, Real.exp (θ₀ * |z|) ∂gaussianReal 0 (ν ^ 2).toNNReal ≤ K₀ →
      ν ^ 2 ≤ 2 * K₀ / θ₀ ^ 2 ∧
      ∀ j : ℕ, 2 ≤ j →
        c * Real.log j ≤ Sandpile.meanOdometer (massesLaw ν) j ∧
        Sandpile.meanOdometer (massesLaw ν) j ≤ C * Real.log j

/-! ### 7. The concentration (l.1994-2017) -/

/-- `∑_{a,b<j} p_{a+b}(0,0)` (l.1997-2000). -/
noncomputable def greenSum (j : ℕ) : ℝ :=
  ∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j, pk (a + b) 0 0

/-- (l.1994-2001) In the standard normal coordinates `ξ`, with masses `1 + 8 ν ξ`, the
odometer `u_j(x)` is Lipschitz with constant `K = ν (∑_{a,b<j} p_{a+b}(0,0))^{1/2}`, and
`K ≤ C ν √(log(j+2))`. -/
def OdometerLipschitz : Prop :=
  (∀ ν : ℝ, 0 < ν → ∀ (j : ℕ) (x : Z4) (ξ ξ' : Z4 → ℝ),
    Summable (fun z => (ξ z - ξ' z) ^ 2) →
    |Sandpile.odometer (fun z => 1 + 8 * (ν * ξ z)) j x -
        Sandpile.odometer (fun z => 1 + 8 * (ν * ξ' z)) j x| ≤
      ν * Real.sqrt (greenSum j) * Real.sqrt (∑' z, (ξ z - ξ' z) ^ 2)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, Real.sqrt (greenSum j) ≤ C * Real.sqrt (Real.log (j + 2))

/-- (l.2002-2014) `E exp(λ (u_j(x) - E u_j(x))) ≤ exp(π² λ² K² / 8)` for every real `λ`. -/
def ExponentialMoment : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ (j : ℕ) (x : Z4) (l : ℝ),
    Integrable (fun σ => Real.exp (l * (Sandpile.odometer σ j x -
      Sandpile.meanOdometer (massesLaw ν) j))) (massesLaw ν) ∧
    ∫ σ, Real.exp (l * (Sandpile.odometer σ j x - Sandpile.meanOdometer (massesLaw ν) j))
        ∂massesLaw ν ≤
      Real.exp (Real.pi ^ 2 * l ^ 2 * (ν ^ 2 * greenSum j) / 8)

/-- (l.2014-2015) The tail `2 exp(-c u² / (ν² log j))` at deviation `u`, `j ≥ 2`. -/
def GaussianTail : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ν : ℝ, 0 < ν → ∀ j : ℕ, 2 ≤ j → ∀ (x : Z4) (u : ℝ), 0 ≤ u →
    massesLaw ν {σ | u ≤ |Sandpile.odometer σ j x -
        Sandpile.meanOdometer (massesLaw ν) j|} ≤
      ENNReal.ofReal (2 * Real.exp (-(c * u ^ 2 / (ν ^ 2 * Real.log j))))

/-- (l.2016) The two-regime bound of the earlier paper for the Gaussian laws of
`UniformMeanBounds`, with constants depending on `θ₀, K₀` only. -/
def TwoRegimeBound : Prop :=
  ∀ θ₀ K₀ : ℝ, 0 < θ₀ → 0 < K₀ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν →
      ∫ z, Real.exp (θ₀ * |z|) ∂gaussianReal 0 (ν ^ 2).toNNReal ≤ K₀ →
    ∀ j : ℕ, 2 ≤ j → ∀ (x : Z4) (u : ℝ), 0 ≤ u →
      massesLaw ν {σ | u ≤ |Sandpile.odometer σ j x -
          Sandpile.meanOdometer (massesLaw ν) j|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * min (u ^ 2 / Real.log j) u)))

/-! ### 8. The ratio (l.2016-2019) -/

/-- (l.2016-2019) `u_j(x) / E u_j(x)` tends to one in `L²` and almost surely. -/
def RatioToOne : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ x : Z4,
    (∀ j : ℕ, MemLp (fun σ => Sandpile.odometer σ j x) 2 (massesLaw ν)) ∧
    Tendsto (fun j : ℕ => ∫ σ, (Sandpile.odometer σ j x /
      Sandpile.meanOdometer (massesLaw ν) j - 1) ^ 2 ∂massesLaw ν) atTop (𝓝 0) ∧
    ∀ᵐ σ ∂massesLaw ν, Tendsto (fun j : ℕ => Sandpile.odometer σ j x /
      Sandpile.meanOdometer (massesLaw ν) j) atTop (𝓝 1)

/-! ### All of the third stage -/

/-- The fourteen statements together. -/
structure ThirdStage : Prop where
  latticeConstant : LatticeConstant
  meanShift : MeanShift
  pointRepresentation : PointRepresentation
  pointGaussian : PointGaussian
  smallTestVariance : SmallTestVariance
  smallTests : SmallTests
  timeScaling : TimeScaling
  largeTimeGaussian : LargeTimeGaussian
  uniformMeanBounds : UniformMeanBounds
  odometerLipschitz : OdometerLipschitz
  exponentialMoment : ExponentialMoment
  gaussianTail : GaussianTail
  twoRegimeBound : TwoRegimeBound
  ratioToOne : RatioToOne

end D4
