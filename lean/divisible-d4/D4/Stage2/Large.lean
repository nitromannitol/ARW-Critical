/-
The large-time limit (prop:large, l.1779-1940): the statements Q1 to Q10, and `large_root`, which
derives the statements of this part from them. They are proved in `D4/Stage2/Proofs/`. Line numbers
`l.N` refer to the text `d4-diffusive.tex` (sha256 8a8e4ad15a65).

The joint law of `W(T)` on two spaces is `NG02_jointLaw` (NonGauss.lean), and the
law of the coupled masses is `CT02_cellLaw` (MeanTime.lean).

Each `def Qk_name : Prop` is one statement. What its proof may use is read off its
hypothesis in `large_root`.
-/
import D4.Stage2.NonGauss
import D4.Pieces.Heat
import D4.Pieces.Removal

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Q1. The potential of a test of integral zero (l.1806-1808) -/

/-- Q1 (l.1806-1808, 1812): a test of integral zero has a square integrable potential
`g_φ`, and `‖g_φ‖²` is the membrane variance with `ν = 1`. -/
def Q1_potential : Prop := ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ x, φ x = 0 →
  ∃ g : E4 → ℝ, MemLp g 2 volume ∧ IsPotential φ g ∧ ∫ x, g x ^ 2 = membraneCov4 1 φ φ

/-- Q1 (not in the text; l.1808 speaks of `g_φ`): a square integrable weakly harmonic
function vanishes, so `g_φ` is unique. -/
def Q1_unique : Prop := ∀ g : E4 → ℝ, MemLp g 2 volume →
  (∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ → ∫ x, g x * Laplacian.laplacian ψ x = 0) →
  g =ᵐ[volume] 0

/-! ### Q2. The membrane field (l.1810-1828) -/

/-- Q2 (l.1812-1820): on a test of integral zero, `𝒳 + F` is centred Gaussian with the
covariance of `𝒢_4` with `ν = ν_*`. -/
def Q2_variance : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ x, φ x = 0 →
    AEMeasurable (fun ω => Xlim φ ω + ∫ x, F x ω * φ x) P ∧
    P.map (fun ω => Xlim φ ω + ∫ x, F x ω * φ x) =
      gaussianReal 0 (membraneCov4 (nuStar ^ 2) φ φ).toNNReal

/-- Q2 (l.1819-1828): `𝒳 + F` on a test of integral zero is `-ν_*` times the noise of
its potential. -/
def Q2_noise : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
  ∀ Wn, IsNoise P F Xlim Wn →
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → ∫ x, φ x = 0 →
  ∀ g : E4 → ℝ, MemLp g 2 volume → IsPotential φ g →
    ∀ᵐ ω ∂P, Xlim φ ω + ∫ x, F x ω * φ x = -(nuStar * Wn g ω)

/-! ### Q3. The mean of `W(T)`, and `SameG` (l.1779-1794) -/

/-- Q3 (l.1779-1784, from l.1510-1523): `E W(T, x)` does not depend on `x`, on every
space. -/
def Q3_mean : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
  ∀ T : ℝ, 0 < T → ∃ Wbar : ℝ, ∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar

/-- Q3 (second half of eq:sameG, l.1791-1794): the final statement. -/
def Q3_sameG : Prop := SameG

/-! ### Q4. The lattice field at a fixed time (l.1837-1854, 1879-1892) -/

/-- Q4 (l.1837-1840): the increments `Y_N(x) - Y_N(0)` have a law independent of `N`. -/
def Q4_scenery : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N M : ℝ, 1 ≤ N → 1 ≤ M →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (h' : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ M P' h' Fl' →
    IdentDistrib (fun ω x => YN χ N h Fl ω x - YN χ N h Fl ω 0)
      (fun ω x => YN χ M h' Fl' ω x - YN χ M h' Fl' ω 0) P P'

/-- Q4 (l.1854): `S_r Y_N(x) - F_N(x)` has the law of its value at the origin. -/
def Q4_stationary : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N : ℝ, 1 ≤ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ (x : Z4) (r : ℕ),
    IdentDistrib (fun ω => Sval (YN χ N h Fl ω) r x - Fl x ω)
      (fun ω => Sval (YN χ N h Fl ω) r 0) P P

/-- `A_k = (P^k + P^{k+1}) / 2` (l.1865). -/
noncomputable def walkPair (k : ℕ) (f : Z4 → ℝ) (x : Z4) : ℝ :=
  (walkPow k f x + walkPow (k + 1) f x) / 2

/-- Q4 (l.1879-1892): the averaged kernel is Lipschitz in `ℓ¹`. -/
def Q4_kernel : Prop := ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ x y : Z4,
  let d : Z4 → ℝ := fun z =>
    |(pk k x z + pk (k + 1) x z) / 2 - (pk k y z + pk (k + 1) y z) / 2|
  Summable d ∧ ∑' z, d z ≤ C * ‖toE x - toE y‖ / Real.sqrt k

/-! ### Q5. Fourth moment of the stopping deficit (l.1855-1860) -/

/-- Q5: the stopping rule of L02 with the fourth moment. -/
def Q5_fourth : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T →
  ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x0 : Z4,
  ∃ σ : Ω → (ℕ → Z4) → ℕ, Measurable (Function.uncurry σ) ∧
    (∀ ω, Sandpile.IsWalkStopping (σ ω)) ∧ (∀ ω X, σ ω X ≤ ⌊T * N ^ 2⌋₊) ∧
    ∫⁻ p, ENNReal.ofReal
      (max (mlat (Vsc χ N) - h (Vsc χ N) (p.1 (σ p.2 p.1)) p.2) 0 ^ 4) ∂jointLaw x0 P
      ≤ ENNReal.ofReal C

/-! ### Q6. The age estimate (l.1842-1877).  Here `N = √j`. -/

/-- Q6 (l.1842-1863): `B_r(0) = S_r Y_N(0) - m` is bounded in `L⁴` for `j/2 ≤ r ≤ j`. -/
def Q6_sup : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ C : ℝ, ∀ᶠ j : ℕ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (Real.sqrt j) P h Fl →
  ∀ r : ℕ, j / 2 ≤ r → r ≤ j →
    let B : Ω → ℝ := fun ω =>
      Sval (YN χ (Real.sqrt j) h Fl ω) r 0 - mlat (Vsc χ (Real.sqrt j))
    MemLp B 4 P ∧ ∫ ω, B ω ^ 4 ∂P ≤ C

/-- Q6 (l.1865-1877): `D_{j,k} = S_j Y - A_k S_{j-k-1} Y` is small in `L²`. -/
def Q6_age : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ C : ℝ, ∀ᶠ j : ℕ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ (Real.sqrt j) P h Fl →
  ∀ k : ℕ, 1 ≤ k → 2 * k + 2 ≤ j → ∀ x : Z4,
    let D : Ω → ℝ := fun ω =>
      Sval (YN χ (Real.sqrt j) h Fl ω) j x -
        walkPair k (Sval (YN χ (Real.sqrt j) h Fl ω) (j - k - 1)) x
    MemLp D 2 P ∧ ∫ ω, D ω ^ 2 ∂P ≤ (C * ((k : ℝ) / j) ^ (1 / 3 : ℝ)) ^ 2

/-- Q6 (l.1868-1870): the increments of the pinned lattice field. -/
def Q6_pinned : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x y : Z4,
    MemLp (fun ω => Fl x ω - Fl y ω) 2 P ∧
    ∫ ω, (Fl x ω - Fl y ω) ^ 2 ∂P ≤ C * ‖toE x - toE y‖ ^ 2 / N ^ 2

/-! ### Q7. eq:largeS and eq:large (l.1894-1924) -/

/-- Q7 (eq:largeS, l.1832-1836 and 1894-1910). -/
def Q7_lattice : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ U : Set E4, IsSmoothDomain U → ∀ w : E4 → ℝ, IsAveragingDensity U w →
  ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ j : ℕ, 64 * N ^ 2 ≤ (j : ℝ) →
    let d : Ω × E4 → ℝ := fun q =>
      embed N (Sval (YN χ N h Fl q.1) j) q.2 -
        ∫ y in U, embed N (Sval (YN χ N h Fl q.1) j) y * w y
    MemLp d 2 (P.prod (volume.restrict U)) ∧
    eLpNorm d 2 (P.prod (volume.restrict U)) ≤
      ENNReal.ofReal (C * (N ^ 2 / j) ^ (1 / 5 : ℝ))

/-- Q7 (l.1912-1922): eq:large against finitely many tests orthonormal in `L²(U)`. -/
def Q7_tested : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ U : Set E4, IsSmoothDomain U → ∀ w : E4 → ℝ, IsAveragingDensity U w → ∃ C : ℝ,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W → ∀ T : ℝ, 64 < T →
  ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn U (φ i)) →
    (∀ i k, ∫ x in U, φ i x * φ k x = if i = k then 1 else 0) →
    let Z : Fin m → Ω → ℝ := fun i ω =>
      ∫ x, W T ω x * (φ i x - w x * ∫ y in U, φ i y)
    (∀ i, MemLp (Z i) 2 P) ∧
    ∑ i, ∫ ω, Z i ω ^ 2 ∂P ≤ (C * T ^ (-(1 / 5 : ℝ))) ^ 2

/-- Q7 (l.1798, the constant `C_{D,ω,ν}`; l.1531, 1558-1563): on tests of integral
zero the law of `W(T)` does not depend on the cutoff `χ`, since `𝒳 + F` and `U_T` are
both functions of the noise.  It gives one constant in eq:large for all allowed `χ`.
The text does not argue this step. -/
def Q7_cutoff : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ χ' : 𝓢(ℝ, ℝ), Admissible χ' →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (X' : ℝ≥0 → E4 → Ω' → ℝ) (F' : E4 → Ω' → ℝ), IsInput χ' P' X' F' →
  ∀ Xlim' D' v' W', IsConstruction P' X' F' Xlim' D' v' W' →
  ∀ T : ℝ, 0 < T → ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn Set.univ (φ i)) →
    (∀ i, ∫ x, φ i x = 0) →
    IdentDistrib (fun ω i => ∫ x, W T ω x * φ i x)
      (fun ω i => ∫ x, W' T ω x * φ i x) P P'

/-- Q7 (eq:large, l.1912-1924): the final statement. -/
def Q7_bound : Prop := LargeBound

/-! ### Q8. The scenery field `Y_N` (l.1918-1930) -/

/-- `proj` is `Z ↦ Z^ω` (l.1931), as in `LargeDiagonalAt`. -/
def IsOmegaProj {s : ℝ} (hs : 0 ≤ s) (U : Set E4) (w : testFnSubmodule U)
    (proj : (domainSobolevZero hs U →L[ℝ] ℝ) →L[ℝ] (domainSobolevZero hs U →L[ℝ] ℝ)) :
    Prop :=
  ∀ (Z : domainSobolevZero hs U →L[ℝ] ℝ) (φ : testFnSubmodule U),
    proj Z (domainTestMapZero hs U φ) =
      Z (domainTestMapZero hs U φ - (∫ y in U, φ.1 y) • domainTestMapZero hs U w)

/-- Q8 (l.1919-1930): the norms of `(Y_N^{(N)})^ω` in `H^{-s}(U)` are bounded in
probability.  This is asked for every `s > 0`, so tightness follows by the compactness
of the embedding of `H^{-s/2}` into `H^{-s}`.  The proof may use the tightness of the
library at `T = 1`, which is not the way of the text. -/
def Q8_tight : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U)
    (w : testFnSubmodule U), IsAveragingDensity U w.1 →
  ∀ proj, IsOmegaProj hs.le U w proj → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    P {ω | M < ‖proj (latticeDomainDual hs.le hU.1.2.1 hU.1.1.measurableSet N
      (YN χ N h Fl ω))‖} ≤ ENNReal.ofReal ε

/-- Q8 (l.1919): `Y_N^{(N)}` on tests of integral zero converges in law to `𝒳 + F`,
jointly over finitely many tests and along all `N`. -/
def Q8_tested : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
  ∀ (m : ℕ) (φ : Fin m → E4 → ℝ), (∀ i, IsTestFn Set.univ (φ i)) →
    (∀ i, ∫ x, φ i x = 0) →
  ∀ f : BoundedContinuousFunction (Fin m → ℝ) ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℝ in atTop,
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (h : ℝ → Z4 → Ω' → ℝ) (Fl : Z4 → Ω' → ℝ), IsLatticeInput χ N P' h Fl →
    |(∫ ω, f (fun i => latticePairing N (YN χ N h Fl ω) (φ i)) ∂P') -
      ∫ ω, f (fun i => Xlim (φ i) ω + ∫ x, F x ω * φ i x) ∂P| ≤ ε

/-! ### Q9. The membrane field on the given space (l.321-336, 1930) -/

/-- Q9: `𝒢_4^ω` is an element of `H^{-s}(U)`, measurable on the space carrying the
two fields. -/
def Q9_field : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
  ∀ (ν : ℝ), 0 < ν → ∀ (s : ℝ) (hs : 0 < s) (U : Set E4), IsSmoothDomain U →
  ∀ w : testFnSubmodule U, IsAveragingDensity U w.1 →
    letI : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
    ∃ Γ : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ, Measurable Γ ∧
      ∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P, Γ ω (domainTestMapZero hs.le U φ) =
        omegaRep U w.1 (fun ψ => membraneField ν F Xlim ψ ω) φ.1

/-! ### Q10. eq:diagonal (l.1931-1940) -/

/-- Q10 (l.1931-1932): the map `Z ↦ Z^ω` is continuous on the dual. -/
def Q10_proj : Prop := ∀ (s : ℝ) (hs : 0 ≤ s) (U : Set E4), IsDomain U →
  ∀ w : testFnSubmodule U, ∃ proj, IsOmegaProj hs U w proj

/-- Q10 (eq:diagonal, l.1933-1940): convergence in law to any `Γ` as in Q9. -/
def Q10_diagonal : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim →
  ∀ (ν : ℝ), 0 < ν → ∀ (s : ℝ) (hs : 0 < s) (U : Set E4) (hU : IsSmoothDomain U)
    (w : testFnSubmodule U), IsAveragingDensity U w.1 →
    letI : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
    haveI : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
    ∀ j : ℝ → ℕ, Tendsto (fun N : ℝ => (j N : ℝ) / N ^ 2) atTop atTop →
    ∀ proj, IsOmegaProj hs.le U w proj →
    ∀ Γ : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ, Measurable Γ →
    (∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P, Γ ω (domainTestMapZero hs.le U φ) =
      omegaRep U w.1 (fun ψ => membraneField ν F Xlim ψ ω) φ.1) →
    TendstoInDistribution
      (fun N : ℝ => fun σ => proj (stepField hs.le hU.1 ν N (j N) σ))
      atTop Γ (fun _ => massesLaw ν) P

/-! ### The derivation -/

/-- `MembraneIdentified` from Q1 and Q2. -/
theorem large_membrane (q1 : Q1_potential) (q2v : Q2_variance) (q2n : Q2_noise) :
    MembraneIdentified := by
  intro χ hχ Ω _ P _ X F hin Xlim D v W hc Wn hWn ν hν φ hφ h0
  have hX := hc.scaleLimit
  obtain ⟨hae, hlaw⟩ := q2v χ hχ Ω P X F hin Xlim hX φ hφ h0
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  have hmul : ∀ a : ℝ, membraneCov4 (a ^ 2) φ φ = a ^ 2 * membraneCov4 1 φ φ := by
    intro a; unfold membraneCov4; ring
  have hfun : (membraneField ν F Xlim φ) =
      fun ω => -(ν / nuStar) * (Xlim φ ω + ∫ x, F x ω * φ x) := rfl
  obtain ⟨g, hg, hpot, _⟩ := q1 φ hφ h0
  refine ⟨?_, ⟨g, hg, hpot⟩, ?_⟩
  · have hcomp : P.map (membraneField ν F Xlim φ) =
        (P.map (fun ω => Xlim φ ω + ∫ x, F x ω * φ x)).map (-(ν / nuStar) * ·) := by
      rw [hfun]
      exact (AEMeasurable.map_map_of_aemeasurable
        (measurable_const_mul (-(ν / nuStar))).aemeasurable hae).symm
    rw [hcomp, hlaw, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    have h1 : 0 ≤ membraneCov4 1 φ φ := by
      unfold membraneCov4
      refine mul_nonneg (by norm_num) (integral_nonneg fun ξ => ?_)
      simp only [Pi.zero_apply]
      rw [Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
    have hA : 0 ≤ membraneCov4 (nuStar ^ 2) φ φ := by
      rw [hmul]; exact mul_nonneg (sq_nonneg _) h1
    have hB : 0 ≤ membraneCov4 (ν ^ 2) φ φ := by
      rw [hmul]; exact mul_nonneg (sq_nonneg _) h1
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hB, hmul, hmul]
    change (-(ν / nuStar)) ^ 2 * (nuStar ^ 2 * membraneCov4 1 φ φ) = ν ^ 2 * membraneCov4 1 φ φ
    field_simp
  · intro g' hg' hpot'
    filter_upwards [q2n χ hχ Ω P X F hin Xlim hX Wn hWn φ hφ h0 g' hg' hpot'] with ω h
    rw [hfun]
    simp only
    rw [h]
    field_simp

/-- `LargeDiagonal` from Q9 and Q10. -/
theorem large_diagonal (q9 : Q9_field) (q10p : Q10_proj) (q10 : Q10_diagonal) :
    LargeDiagonal := by
  intro ν hν s hs U hU w hw χ hχ Ω _ P _ X F hin Xlim D v W hc j hj
  have hX := hc.scaleLimit
  obtain ⟨proj, hp⟩ := q10p s hs.le U hU.1 w
  obtain ⟨Γ, hΓm, hΓ⟩ := q9 χ hχ Ω P X F hin Xlim hX ν hν s hs U hU w hw
  exact ⟨proj, hp, Γ, hΓm, hΓ,
    q10 χ hχ Ω P X F hin Xlim hX ν hν s hs U hU w hw j hj proj hp Γ hΓm hΓ⟩

/-- The four statements of prop:large follow from `Q1` to `Q10`, each taken with the list of what
it may use, and from the main theorem and statements used in its proof. -/
theorem large_root
    -- the main theorem and statements used in its proof
    (hmain : MainTheorem)
    (s02 : S02_range) (s03 : S03_origin) (s06 : S06_scalebounds) (s07 : S07_kappa)
    (s08 : S08_variance) (s09 : S09_latticeInput) (s12 : S12_pinnedGrowthLattice)
    (s13 : S13_pinnedGrowth) (s14 : S14_coupling) (s15 : S15_representation)
    (m04 : M04_properties) (h07 : H07_measurable) (w07 : W07_walkmax) (l01 : L01_hit)
    (l03 : L03_moments) (r12 : R12_tested) (r13 : R13_centre)
    -- from prop:nongauss, with `NG02_jointLaw` and `CT02_cellLaw`
    (noise : NoiseExists) (coupled : CoupledL2) (ng02 : NG02_jointLaw) (ct02 : CT02_cellLaw)
    -- `Q1` to `Q10`
    (q1p : Q1_potential) (q1u : Q1_unique)
    (q2v : S07_kappa → S13_pinnedGrowth → Q2_variance)
    (q2n : Q1_potential → Q1_unique → Q2_variance → Q2_noise)
    (q3m : MainTheorem → H07_measurable → M04_properties → S14_coupling → R12_tested →
      R13_centre → NG02_jointLaw → Q3_mean)
    (q3s : Q3_mean → Q3_sameG)
    (q4y : S03_origin → S06_scalebounds → S08_variance → Q4_scenery)
    (q4s : S03_origin → S06_scalebounds → S08_variance → Q4_stationary)
    (q4k : Q4_kernel)
    (q5 : L01_hit → S02_range → S03_origin → S08_variance → S09_latticeInput → Q5_fourth)
    (q6s : Q5_fourth → W07_walkmax → S12_pinnedGrowthLattice → Q6_sup)
    (q6p : S06_scalebounds → Q6_pinned)
    (q6a : Q6_sup → Q4_stationary → Q6_pinned → S15_representation → L03_moments → Q6_age)
    (q7l : S09_latticeInput → Q4_scenery → Q4_stationary → Q4_kernel → Q6_sup → Q6_age →
      Q6_pinned → Q7_lattice)
    (q7t : MainTheorem → H07_measurable → M04_properties → S14_coupling → R12_tested →
      NG02_jointLaw → Q7_lattice → Q7_tested)
    (q7c : H07_measurable → M04_properties → NoiseExists → CoupledL2 → CT02_cellLaw →
      Q1_potential → Q2_noise → Q3_mean → Q7_cutoff)
    (q7b : MainTheorem → Q7_tested → Q7_cutoff → Q7_bound)
    (q8t : MainTheorem → S15_representation → L03_moments → Q8_tight)
    (q8d : S12_pinnedGrowthLattice → S14_coupling → Q2_variance → Q8_tested)
    (q9 : S02_range → S07_kappa → S13_pinnedGrowth → Q9_field)
    (q10p : Q10_proj)
    (q10 : S09_latticeInput → S15_representation → Q7_lattice → Q8_tight → Q8_tested →
      Q10_proj → Q10_diagonal) :
    MembraneIdentified ∧ SameG ∧ LargeBound ∧ LargeDiagonal := by
  have h2v : Q2_variance := q2v s07 s13
  have h4s : Q4_stationary := q4s s03 s06 s08
  have h6p : Q6_pinned := q6p s06
  have h6s : Q6_sup := q6s (q5 l01 s02 s03 s08 s09) w07 s12
  have h7l : Q7_lattice :=
    q7l s09 (q4y s03 s06 s08) h4s q4k h6s (q6a h6s h4s h6p s15 l03) h6p
  have h2n : Q2_noise := q2n q1p q1u h2v
  have h3m : Q3_mean := q3m hmain h07 m04 s14 r12 r13 ng02
  refine ⟨large_membrane q1p h2v h2n, q3s h3m,
    q7b hmain (q7t hmain h07 m04 s14 r12 ng02 h7l) (q7c h07 m04 noise coupled ct02 q1p h2n h3m),
    large_diagonal (q9 s02 s07 s13) q10p
      (q10 s09 s15 h7l (q8t hmain s15 l03) (q8d s12 s14 h2v) q10p)⟩

end D4

#print axioms D4.large_root
