/-
The intermediate statements behind `D4/Stage3/Statements3.lean`.  A statement of this file
whose proof needs another one has it as a premise.  `Root.lean` derives `ThirdStage` from
them, and they are proved in `D4/Stage3/Proofs/`.

Line numbers `l.N` refer to the text `d4-diffusive.tex` (sha256 8a8e4ad15a65).
-/
import D4.Stage3.Shrink
import D4.Stage2.NonGauss

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The constant -/

/-- (eq:meanlimit, l.1517-1521, with l.1437) The centred mean at `ν_*` tends to
`(1/2) log J_∞ + W̄(T)`, for every `T > 0`, with one `J_∞` for all `T`. -/
def LC2_meanLimit : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∃ (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) (Jinf : ℝ),
    IsCoeff χ J Jlim ∧ 0 < Jinf ∧ Tendsto Jlim atTop (𝓝 Jinf) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∀ Xlim D v W, IsConstruction P X F Xlim D v W → ∀ T : ℝ, 0 < T →
      ∃ Wbar : ℝ, (∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar) ∧
        Tendsto (fun N : ℝ => Sandpile.meanOdometer (massesLaw nuStar) ⌊T * N ^ 2⌋₊ -
          mlat (Vsc χ N)) atTop (𝓝 (Real.log Jinf / 2 + Wbar))

/-- l.1535-1539: put `T = 1`, `N = √j` in eq:meanlimit and expand `m = 2n - (3/4) log n`. -/
def LC3_constant : Prop := LC2_meanLimit → LatticeConstant

/-- l.1546-1547: compare eq:meanlimit at `(T, N)` with eq:meanlimit at `(1, √T N)`. -/
def LC4_shift : Prop := LC2_meanLimit → MeanShift

/-! ### Gaussian variables with an error bounded in `L²` -/

/-- If `U_k - G_k` is bounded in `L²`, `G_k` is centred Gaussian of variance `s_k`,
`a_k → ∞` and `s_k / a_k → V`, then `U_k / √a_k ⇒ N(0, V)` and `Var U_k / a_k → V`
(used at l.1952-1954 and l.1970-1978 without independence of the error). -/
def GB0_gaussBounded : Prop :=
  ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (U G : ∀ k, Ω k → ℝ) (s a : ℕ → ℝ) (V C : ℝ),
    (∀ k, AEMeasurable (U k) (P k)) → (∀ k, AEMeasurable (G k) (P k)) →
    (∀ᶠ k in atTop, 0 ≤ s k ∧ (P k).map (G k) = gaussianReal 0 (s k).toNNReal) →
    (∀ᶠ k in atTop, MemLp (fun ω => U k ω - G k ω) 2 (P k) ∧
      ∫ ω, (U k ω - G k ω) ^ 2 ∂P k ≤ C) →
    Tendsto a atTop atTop → 0 ≤ V → Tendsto (fun k => s k / a k) atTop (𝓝 V) →
    TendstoInDistribution (fun k ω => U k ω / Real.sqrt (a k)) atTop (id : ℝ → ℝ) P
      (gaussianReal 0 V.toNNReal) ∧
    Tendsto (fun k => variance (U k) (P k) / a k) atTop (𝓝 V)

/-! ### One point -/

/-- eq:site, from the moment bound L03 at `T = 1`, `x = 0`, `N = √j`, and `F_N(0) = 0`. -/
def PT1_site : Prop := PointRepresentation

/-- l.1952-1954: divide eq:site by `√(log j)`. -/
def PT2_gauss : Prop := GB0_gaussBounded → PointRepresentation → PointGaussian

/-! ### Small tests -/

/-- `∬ φ(u) φ(v) κ(r(u - v)) du dv` (l.1973). -/
noncomputable def pairKappa (χ : ℝ → ℝ) (φ : E4 → ℝ) (r : ℝ) : ℝ :=
  ∫ p : E4 × E4, kappa χ (r • (p.1 - p.2)) * (φ p.1 * φ p.2)

/-- l.1970-1974, first equality: `𝒳(φ)` is centred Gaussian, and its variance is the limit of
`∫_0^l pairKappa(e^r) dr` as `l → ∞`. -/
def SH1a_scaleLaw : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
  ∃ V : ℝ, 0 ≤ V ∧
    Tendsto (fun l : ℝ => ∫ r in (0 : ℝ)..l, pairKappa χ φ (Real.exp r)) atTop (𝓝 V) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
      P.map (Xlim φ) = gaussianReal 0 V.toNNReal

/-- l.1977-1978: the inner integral is `1 + O_φ(r²)` near zero and `O_φ(r^{-4})` at infinity;
and for the test `φ_ε^x` it is the inner integral of `φ` at `ε r`. -/
def SH1b_pairBounds : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
    Continuous (pairKappa χ φ) ∧
    (∀ (x : E4) (ε r : ℝ), 0 < ε → pairKappa χ (shrink ε x φ) r = pairKappa χ φ (ε * r)) ∧
    (∫ z, φ z = 1 → ∃ C : ℝ, (∀ r ∈ Set.Icc (0 : ℝ) 1, |pairKappa χ φ r - 1| ≤ C * r ^ 2) ∧
      ∀ r : ℝ, 1 ≤ r → |pairKappa χ φ r| ≤ C / r ^ 4)

/-- l.1970-1978: the variance is `log(1/ε) + O_φ(1)`. -/
def SH1c_smallVar : Prop := SH1a_scaleLaw → SH1b_pairBounds → SmallTestVariance

/-- l.1964-1967: on the lattice, `(S Y_N - m)` against the tests `φ_ε^x`, `0 < ε ≤ 1`, is
bounded in `L²` uniformly in `ε` and large `N` (eq:moments and Minkowski). -/
def SH2a_latticeBound : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
  ∀ x : E4, ∃ C : ℝ, ∀ᶠ N : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    let L : Ω → ℝ := fun ω => latticePairing N (fun z =>
      Sval (YN χ N h Fl ω) ⌊T * N ^ 2⌋₊ z - mlat (Vsc χ N)) (shrink ε x φ)
    MemLp L 2 P ∧ ∫ ω, L ω ^ 2 ∂P ≤ C

/-- l.1967-1969: the contribution of `W(T)` is bounded in `L²` uniformly in `ε`. -/
def SmallMeso : Prop :=
  ForData fun _ _ P _ _ _ W => ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
    ∀ x : E4, ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      MemLp (fun ω => ∫ z, W T ω z * shrink ε x φ z) 2 P ∧
      ∫ ω, (∫ z, W T ω z * shrink ε x φ z) ^ 2 ∂P ≤ C

/-- l.1967-1968: pass to the limit `N → ∞` at each fixed `ε`. -/
def SH2b_limitBound : Prop := SH2a_latticeBound → SmallMeso

/-- l.1969: the contribution of `F` is bounded in `L²` uniformly in `ε` (eq:pinned). -/
def SH2c_pinnedBound : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∀ x : E4,
  ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : E4 → Ω → ℝ), IsPinnedField χ P F → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      MemLp (fun ω => ∫ z, F z ω * shrink ε x φ z) 2 P ∧
      ∫ ω, (∫ z, F z ω * shrink ε x φ z) ^ 2 ∂P ≤ C

/-- eq:small, from the three contributions. -/
def SH3_shrink : Prop :=
  GB0_gaussBounded → SmallTestVariance → SmallMeso → SH2c_pinnedBound → SmallTests

/-! ### The scaling in time -/

/-- l.1980-1985, from the convergence of the lattice fields at `(T, N)` and `(1, √T N)`. -/
def SC1_scaling : Prop := TimeScaling

/-- l.1986-1987: eq:small at `T = 1`, `x = 0`, `ε = 1/√T_k`. -/
def SC2_large : Prop := TimeScaling → SmallTests → LargeTimeGaussian

/-! ### The logarithmic bounds of the mean -/

/-- l.1990-1994. -/
def UM1_uniform : Prop := UniformMeanBounds

/-! ### The concentration -/

/-- l.1994-2001. -/
def CN1_lipschitz : Prop := OdometerLipschitz

/-- l.2002-2009 in finite dimension. -/
def GaussExp : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (K : ℝ), 0 ≤ K → EuclLip K f →
    Integrable f (stdPi n) ∧ ∀ l : ℝ,
    Integrable (fun z => Real.exp (l * (f z - ∫ w, f w ∂stdPi n))) (stdPi n) ∧
    ∫ z, Real.exp (l * (f z - ∫ w, f w ∂stdPi n)) ∂stdPi n ≤
      Real.exp (Real.pi ^ 2 * l ^ 2 * K ^ 2 / 8)

/-- l.2002-2014.  The text proves this by rotating two independent vectors.  Here it follows from
the concentration theorem `LatticeProb.GaussConc.mgf_le_of_lipschitz`, whose constant `1/2` is
smaller than `π²/8`. -/
def CN2_gaussExp : Prop := GaussExp

/-- l.2002-2009 for the odometer: it depends on finitely many of the standard normal
coordinates. -/
def CN3_transfer : Prop := GaussExp → OdometerLipschitz → ExponentialMoment

/-- l.2014-2015: optimize over `λ` of both signs. -/
def CN4_tail : Prop := ExponentialMoment → OdometerLipschitz → GaussianTail

/-- l.2016. -/
def CN5_twoRegime : Prop := GaussianTail → TwoRegimeBound

/-! ### The ratio -/

/-- The first two claims of `RatioToOne`. -/
def RatioL2 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ x : Z4,
    (∀ j : ℕ, MemLp (fun σ => Sandpile.odometer σ j x) 2 (massesLaw ν)) ∧
    Tendsto (fun j : ℕ => ∫ σ, (Sandpile.odometer σ j x /
      Sandpile.meanOdometer (massesLaw ν) j - 1) ^ 2 ∂massesLaw ν) atTop (𝓝 0)

/-- The last claim of `RatioToOne`. -/
def RatioAe : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ x : Z4, ∀ᵐ σ ∂massesLaw ν,
    Tendsto (fun j : ℕ => Sandpile.odometer σ j x /
      Sandpile.meanOdometer (massesLaw ν) j) atTop (𝓝 1)

/-- l.2016-2017: the variance is `O(log j)` and the mean is of order `log j`. -/
def RT1_l2 : Prop := ExponentialMoment → OdometerLipschitz → RatioL2

/-- l.2017-2019: along a sparse subsequence by summability, then by monotonicity. -/
def RT2_as : Prop := GaussianTail → RatioAe

end D4
