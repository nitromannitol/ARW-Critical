/-
The statements for prop:nongauss (l.1555-1722 of the text `d4-diffusive.tex`), and
`nongauss_of_pieces`, which shows that they give `NoiseExists`, `NoiseMeasurable`, `CoupledL2` and
`NonGaussian`. They are proved in `D4/Stage2/Proofs/`.
-/
import D4.Stage2.Statements2
import D4.Stage2.MeanTime
import D4.Pieces.Scales
import D4.Pieces.Walk

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Objects -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The lattice noise of a coupling, `ζ_N = (ν/ν_*)(P - I)Y_N` (l.274-287). -/
noncomputable def latticeNoise (χ : ℝ → ℝ) (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ)
    (ν : ℝ) (ω : Ω) : Z4 → ℝ :=
  fun x => ν / nuStar * (LatticeProb.walkOp (YN χ N h Fl ω) x - YN χ N h Fl ω x)

/-- The noise of (eq:common), `ζ_N(x) = ν N² 𝒲(1_{Q_{N,x}})`. -/
noncomputable def commonNoise (ν N : ℝ) (Wn : (E4 → ℝ) → Ω → ℝ) (ω : Ω) : Z4 → ℝ :=
  fun x => ν * N ^ 2 * Wn ((cellSet N x).indicator 1) ω

/-- The left side of (eq:jointnoise): `N^{-2}/ν Σ_x ζ(x) ψ_N(x)`, with `ψ_N` the cell
averages of `ψ`. -/
noncomputable def noisePairing (ν N : ℝ) (ζ : Z4 → ℝ) (ψ : E4 → ℝ) : ℝ :=
  N ^ 2 / ν * latticePairing N ζ ψ

/-- The right side of (eq:jointnoise): `(8 ν_*)^{-1} (𝒳 + F)(Δψ)`. -/
noncomputable def noiseLimit (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (ψ : E4 → ℝ)
    (ω : Ω) : ℝ :=
  (Xlim (Laplacian.laplacian ψ) ω + ∫ x, F x ω * Laplacian.laplacian ψ x) / (8 * nuStar)

/-- The centred tested odometer `L_N` of (eq:common), with `j = ⌊T N²⌋` (l.1588). -/
noncomputable def testedCommon (ν T N : ℝ) (Wn : (E4 → ℝ) → Ω → ℝ) (φ : E4 → ℝ) (ω : Ω) : ℝ :=
  latticePairing N (centredOdometer ν ⌊T * N ^ 2⌋₊ (coupledMasses ν N Wn ω)) φ

/-- The standard Gaussian on `ℝ^n`. -/
noncomputable def stdPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (stdPi n) := by unfold stdPi; infer_instance

/-- `|∇f|²`. -/
noncomputable def gradSq {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ f x (Pi.single i 1)) ^ 2

/-- The bounds on the stopped occupation `g` (l.1601-1618): sup, total mass, discrete
energy and tail. -/
structure GradientClass (N C c : ℝ) (g : Z4 → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ g y
  le : ∀ y, g y ≤ C / N ^ 2
  summable : Summable g
  mass : ∑' y, g y ≤ C * N ^ 2
  energy : ∑' y, ∑ i : Fin 4, (g (y + Pi.single i 1) - g y) ^ 2 ≤ C / N ^ 2
  tail : ∀ R : ℝ, 0 ≤ R →
    ∑' y, (if R * N < ‖toE y‖ then g y else 0) ≤ C * N ^ 2 * Real.exp (-(c * R ^ 2))

/-- An orthonormal family of test functions, the first nonnegative, in which the
gradients `N² g(⌊N ·⌋)` have uniformly small tails (l.1612-1624). -/
structure IsTailBasis (a : ℕ → E4 → ℝ) : Prop where
  test : ∀ i, IsTestFn Set.univ (a i)
  orth : ∀ i k, ∫ x, a i x * a k x = if i = k then (1 : ℝ) else 0
  nonneg : ∀ x, 0 ≤ a 0 x
  tail : ∀ C c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ N : ℝ, 1 ≤ N →
    ∀ g : Z4 → ℝ, GradientClass N C c g →
      (∫ z : E4, (N ^ 2 * embed N g z) ^ 2) -
        ∑ i ∈ Finset.range m, (∫ z : E4, N ^ 2 * embed N g z * a i z) ^ 2 ≤ ε

/-- The coordinates `Z_i = 𝒲(a_i)`, `i < m`. -/
def noiseCoords (Wn : (E4 → ℝ) → Ω → ℝ) (a : ℕ → E4 → ℝ) (m : ℕ) (ω : Ω) : Fin m → ℝ :=
  fun i => Wn (a i) ω

/-- `h` is `B`-Lipschitz for the Euclidean distance of `ℝ^m` (the constant does not
depend on `m`, unlike for the sup distance of `Fin m → ℝ`). -/
def EuclLip {m : ℕ} (B : ℝ) (h : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ z z', |h z - h z'| ≤ B * Real.sqrt (∑ i, (z i - z' i) ^ 2)

/-! ### Facts owned elsewhere (the law of the masses of (eq:common) is `CT02_cellLaw`) -/

/-- The right side exists on every space carrying the fields
(`MainTheorem.construction_exists`). -/
def ConstructionExists : Prop :=
  ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∃ Xlim D v W, IsConstruction P X F Xlim D v W

/-! ### NG01: the lattice noise of a coupling (l.1571-1583) -/

/-- NG01 (l.1571-1583).  On a lattice input the masses `1 + 8ζ_N` have the right law and
their odometer is `(ν/ν_*)(S_j Y_N - Y_N)`; on a coupling the left side of
(eq:jointnoise) converges in `L²`, and the limit is Gaussian of variance `‖ψ‖²`. -/
def NG01_latticeNoise : Prop :=
  (∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N : ℝ, 1 ≤ N →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    ∀ ν : ℝ, 0 < ν →
      Measurable (fun ω x => 1 + 8 * latticeNoise χ N h Fl ν ω x) ∧
      P.map (fun ω x => 1 + 8 * latticeNoise χ N h Fl ν ω x) = massesLaw ν ∧
      ∀ (ω : Ω) (j : ℕ) (x : Z4),
        Sandpile.odometer (fun z => 1 + 8 * latticeNoise χ N h Fl ν ω z) j x =
          ν / nuStar * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x)) ∧
  (∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ (Nk : ℕ → ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
      (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ),
      IsCoupling χ Nk P h Fl X F Xlim →
    ∀ ν : ℝ, 0 < ν → ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      MemLp (noiseLimit F Xlim ψ) 2 P ∧
      Tendsto (fun k => eLpNorm (fun ω =>
        noisePairing ν (Nk k) (latticeNoise χ (Nk k) (h k) (Fl k) ν ω) ψ -
          noiseLimit F Xlim ψ ω) 2 P) atTop (𝓝 0) ∧
      P.map (noiseLimit F Xlim ψ) = gaussianReal 0 (∫ x, ψ x ^ 2).toNNReal)

/-! ### NG02: the joint law on two spaces (l.1576, l.1639), also for MT01 and Q3 -/

/-- NG02.  Finitely many tests of `W(T_i)`, of `𝒳` and of `F` have the same joint law on
every space carrying the right side, and the mean of `W(T)` is the same function. -/
def NG02_jointLaw : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ), IsInput χ P' X' F' →
  ∀ Xlim' D' v' W', IsConstruction P' X' F' Xlim' D' v' W' →
    (∀ (m : ℕ) (T : Fin m → ℝ) (φ : Fin m → E4 → ℝ), (∀ i, 0 < T i) →
      (∀ i, Continuous (φ i) ∧ HasCompactSupport (φ i)) →
      ∀ (n : ℕ) (ψ : Fin n → E4 → ℝ), (∀ k, IsTestFn Set.univ (ψ k)) →
      ∀ (l : ℕ) (η : Fin l → E4 → ℝ), (∀ k, Continuous (η k) ∧ HasCompactSupport (η k)) →
      IdentDistrib
        (fun ω => ((fun i => ∫ x, W (T i) ω x * φ i x), (fun k => Xlim (ψ k) ω),
          (fun k => ∫ x, F x ω * η k x)))
        (fun ω => ((fun i => ∫ x, W' (T i) ω x * φ i x), (fun k => Xlim' (ψ k) ω),
          (fun k => ∫ x, F' x ω * η k x))) P P') ∧
    (∀ T : ℝ, 0 < T → ∀ᵐ x : E4, ∫ ω, W T ω x ∂P = ∫ ω, W' T ω x ∂P')

/-- NG02b (l.1572-1576).  Along a subsequence there is a coupling with the right side on
which the tested odometers of the lattice noise converge in probability to `U_T`. -/
def NG02b_coupled : Prop :=
  ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ Nk : ℕ → ℝ, Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
  ∃ s : ℕ → ℕ, StrictMono s ∧
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
    (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4)
    (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (W : ℝ → Ω → E4 → ℝ),
    IsCoupling χ (fun k => Nk (s k)) P h Fl X F Xlim ∧ IsConstruction P X F Xlim D v W ∧
    ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      TendstoInMeasure P (fun k ω => latticePairing (Nk (s k))
        (centredOdometer ν ⌊T * Nk (s k) ^ 2⌋₊
          (fun x => 1 + 8 * latticeNoise χ (Nk (s k)) (h k) (Fl k) ν ω x)) φ)
        atTop (limitField ν P F Xlim W T φ)

/-! ### NG03: the white noise (l.1579-1584) -/

/-- NG03 (l.1579-1582): prop:nongauss, first claim. -/
def NG03_noise : Prop :=
  NG01_latticeNoise → NG02_jointLaw → S14_coupling → ConstructionExists → NoiseExists

/-- The conclusion of NG03b. -/
def CellLimit : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wn : (E4 → ℝ) → Ω → ℝ), IsWhiteNoise P Wn → ∀ ν : ℝ, 0 < ν →
    ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      (∀ N : ℝ, 1 ≤ N → MemLp (fun ω => noisePairing ν N (commonNoise ν N Wn ω) ψ) 2 P) ∧
      Tendsto (fun N => eLpNorm
        (fun ω => noisePairing ν N (commonNoise ν N Wn ω) ψ - Wn ψ ω) 2 P) atTop (𝓝 0)

/-- NG03b (l.1582-1584).  Under (eq:common) the left side converges to `𝒲(ψ)`. -/
def NG03b_cells : Prop := CellLimit

/-! ### NG04: the gradient (l.1592-1611) -/

/-- NG04.  The tested odometer depends on finitely many sites, and at every point it has
a subgradient in the class of the stopped occupations.  So it is convex and Lipschitz. -/
def NG04_gradient : Prop :=
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → (∀ x, 0 ≤ φ x) → ∀ T : ℝ, 0 < T →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℝ, 1 ≤ N →
    let L : (Z4 → ℝ) → ℝ := fun ζ =>
      latticePairing N (Sandpile.odometer (fun z => 1 + 8 * ζ z) ⌊T * N ^ 2⌋₊) φ
    ∃ Q : Finset Z4, (∀ ζ ζ', (∀ y ∈ Q, ζ y = ζ' y) → L ζ = L ζ') ∧
      ∀ ζ, ∃ g : Z4 → ℝ, GradientClass N C c g ∧ (∀ y ∉ Q, g y = 0) ∧
        ∀ ζ', L ζ + ∑ y ∈ Q, g y * (ζ' y - ζ y) ≤ L ζ'

/-! ### NG05: the basis (l.1612-1624) -/

/-- NG05.  A basis with uniformly small tails for the gradients. -/
def NG05_basisTail : Prop := ∃ a : ℕ → E4 → ℝ, IsTailBasis a

/-! ### NG06: Gaussian analysis in finite dimensions (l.1625-1636, l.1656-1690) -/

/-- NG06a (l.1625-1628).  The conditional Poincaré inequality for Lipschitz functions;
`m = 0` is the Poincaré inequality. -/
def NG06a_poincare : Prop :=
  ∀ (m k : ℕ) (f : (Fin (m + k) → ℝ) → ℝ) (K : ℝ≥0), LipschitzWith K f →
    MemLp f 2 (stdPi (m + k)) ∧
    ∫ p, (f (Fin.append p.1 p.2) - ∫ w, f (Fin.append p.1 w) ∂stdPi k) ^ 2
        ∂(stdPi m).prod (stdPi k) ≤
      ∫ x, ∑ i : Fin k, (fderiv ℝ f x (Pi.single (Fin.natAdd m i) 1)) ^ 2 ∂stdPi (m + k)

/-- NG06b (l.1656-1668).  The deficit `E|∇f|² - Var f` does not increase when all but
one variable are averaged out. -/
def NG06b_deficit : Prop :=
  ∀ (k : ℕ) (f : (Fin (k + 1) → ℝ) → ℝ) (K : ℝ≥0), LipschitzWith K f →
    let h : ℝ → ℝ := fun s => ∫ w, f (Fin.cons s w) ∂stdPi k
    (∫ s, (deriv h s) ^ 2 ∂gaussianReal 0 1) - variance h (gaussianReal 0 1) ≤
      (∫ x, gradSq f x ∂stdPi (k + 1)) - variance f (stdPi (k + 1))

/-- NG06c (l.1669).  Equality in the one-dimensional inequality makes `h` affine. -/
def NG06c_equality : Prop :=
  ∀ (h : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K h →
    ∫ s, (deriv h s) ^ 2 ∂gaussianReal 0 1 ≤ variance h (gaussianReal 0 1) →
    ∃ a b : ℝ, ∀ s, h s = a * s + b

/-! ### NG07: compactness on the noise space (l.1621-1637) -/

/-- The conclusion of NG07: `L_N` is centred, uniformly close to convex uniformly
Lipschitz functions of finitely many coordinates, and precompact in `L²(P)`. -/
def Precompact : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wn : (E4 → ℝ) → Ω → ℝ), IsWhiteNoise P Wn → ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → (∀ x, 0 ≤ φ x) →
  ∀ a : ℕ → E4 → ℝ, IsTailBasis a →
    (∀ N : ℝ, 1 ≤ N → MemLp (testedCommon ν T N Wn φ) 2 P ∧
      ∫ ω, testedCommon ν T N Wn φ ω ∂P = 0) ∧
    (∃ (B : ℝ≥0) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
      ∀ N : ℝ, 1 ≤ N → ∀ m : ℕ, ∃ h : (Fin m → ℝ) → ℝ,
        EuclLip B h ∧ ConvexOn ℝ Set.univ h ∧
        (fun ω => h (noiseCoords Wn a m ω)) =ᵐ[P]
          P[testedCommon ν T N Wn φ |
            MeasurableSpace.comap (noiseCoords Wn a m) inferInstance] ∧
        ∫ ω, (testedCommon ν T N Wn φ ω - h (noiseCoords Wn a m ω)) ^ 2 ∂P ≤ e m) ∧
    (∀ Nk : ℕ → ℝ, Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Linf : Ω → ℝ, MemLp Linf 2 P ∧
        Tendsto (fun k => eLpNorm
          (fun ω => testedCommon ν T (Nk (s k)) Wn φ ω - Linf ω) 2 P) atTop (𝓝 0))

/-- NG07 (l.1621-1637). -/
def NG07_precompact : Prop := NG04_gradient → NG06a_poincare → CT02_cellLaw → Precompact

/-! ### NG08: identification of the limit (l.1638-1646) -/

/-- NG08 (l.1638-1646): prop:nongauss, second and third claims. -/
def NG08_identify : Prop :=
  NG01_latticeNoise → NG02_jointLaw → NG02b_coupled → CellLimit → CT02_cellLaw →
    NG05_basisTail → Precompact → ConstructionExists → CoupledL2 ∧ NoiseMeasurable

/-! ### NG09: the shift of the first coordinate (l.1691-1721) -/

/-- The conclusion of NG09: the two bounds on the mean of `L_N` under the shift of
`Z = 𝒲(a)` by `θ`, written with the density `e^{θZ - θ²/2}`. -/
def ShiftBounds : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wn : (E4 → ℝ) → Ω → ℝ), IsWhiteNoise P Wn → ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T →
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → (∀ x, 0 ≤ φ x) → 0 < ∫ x, φ x →
  ∀ a : E4 → ℝ, IsTestFn Set.univ a → (∀ x, 0 ≤ a x) → ∫ x, a x ^ 2 = 1 →
    let E : ℝ → ℝ → ℝ := fun N θ =>
      ∫ ω, testedCommon ν T N Wn φ ω * Real.exp (θ * Wn a ω - θ ^ 2 / 2) ∂P
    (∃ C c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 ≤ θ → ∀ᶠ N : ℝ in atTop, c * θ - C ≤ E N θ) ∧
    ∀ M : ℝ, (∀ x, a x ≤ M) → ∀ ε : ℝ, 0 < ε → ε < T → ∃ C : ℝ, ∀ θ : ℝ, θ ≤ 0 →
      ∀ᶠ N : ℝ in atTop, -C - |θ| * ν * ε * M * (∫ x, φ x) ≤ E N θ

/-- NG09 (l.1691-1721). -/
def NG09_shift : Prop :=
  S01_admissible → L03_moments → S15_representation → CT02_cellLaw → ShiftBounds

/-! ### NG10: the marginal is not Gaussian (l.1647-1722) -/

/-- NG10 (l.1647-1668 and l.1691-1722): prop:nongauss, last claim. -/
def NG10_nonGaussian : Prop :=
  NoiseExists → NG05_basisTail → NG06b_deficit → NG06c_equality → Precompact → ShiftBounds →
    CoupledL2 → NonGaussian

/-! ### The derivation -/

/-- The four claims of prop:nongauss follow from these statements and from the main theorem
and statements used in its proof. -/
theorem nongauss_of_pieces (s01 : S01_admissible) (s14 : S14_coupling) (s15 : S15_representation)
    (l03 : L03_moments) (con : ConstructionExists) (law : CT02_cellLaw)
    (g01 : NG01_latticeNoise) (g02 : NG02_jointLaw) (g02b : NG02b_coupled)
    (g03 : NG03_noise) (g03b : NG03b_cells) (g04 : NG04_gradient) (g05 : NG05_basisTail)
    (g06a : NG06a_poincare) (g06b : NG06b_deficit) (g06c : NG06c_equality)
    (g07 : NG07_precompact) (g08 : NG08_identify) (g09 : NG09_shift)
    (g10 : NG10_nonGaussian) :
    NoiseExists ∧ NoiseMeasurable ∧ CoupledL2 ∧ NonGaussian := by
  have ne : NoiseExists := g03 g01 g02 s14 con
  have pc : Precompact := g07 g04 g06a law
  have h8 : CoupledL2 ∧ NoiseMeasurable := g08 g01 g02 g02b g03b law g05 pc con
  have sb : ShiftBounds := g09 s01 l03 s15 law
  exact ⟨ne, h8.2, h8.1, g10 ne g05 g06b g06c pc sb h8.1⟩

end D4
