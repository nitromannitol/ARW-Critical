import D4Audit.Vocabulary.Further

/-!
# The third stage

The definitions that the statements of the third stage use and that the earlier vocabulary
files do not have, copied word for word:

* the law of one step and the heat kernel of the walk, from
  `LatticeProb/Prob/ProductMeasuresAndResampling/IID.lean` and
  `LatticeProb/Walk/LocalLimitTheorem/LocalCLT.lean` of nitromannitol/Lattice-Probability at
  commit 4813e841be22ce80bb1ad2d24ba606a63eb98b8a;
* the Green function, the walk and the stopping supremum, from `Sandpile/Walk.lean` of
  nitromannitol/Divisible-Sandpile-Percolation at commit
  db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c;
* the lattice kernels, the lattice fields, the finite-set problem and the coefficients, from
  `D4/Objects.lean` and `D4/Pieces/Charge.lean` of the library.

Then the statements of `D4/Stage3/Statements3.lean`, with the structure `ThirdStage`, copied
word for word.  The only changes are the outer namespace `D4Audit` and the place of the
`open` and `variable` lines.

Line numbers `l.N` refer to the text `d4-diffusive.tex`.
-/

namespace D4Audit

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace LatticeProb

/-- One instruction at `y`: a uniformly chosen neighbour. -/
noncomputable def instructionLaw {d : ℕ} (y : Site d) : Measure (Site d) :=
  ((2 * (d : ℝ≥0∞))⁻¹) • Finset.univ.sum fun i : Fin d =>
    Measure.dirac (y + unit i) + Measure.dirac (y - unit i)

namespace LocalCLT

/-- The `k`-step transition probability `p_k(x, y)` of simple random walk,
recursing in the starting point `x` (the form used by the sandpile paper). -/
noncomputable def heatKernel (d : ℕ) : ℕ → Site d → Site d → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | k + 1 => fun x y =>
      (∑ i : Fin d, (heatKernel d k (x + unit i) y + heatKernel d k (x - unit i) y)) / (2 * d)

end LocalCLT

end LatticeProb

namespace Sandpile

/-- The `k`-step transition probability `p_k(x, y)` of simple random walk.
Reuses `LatticeProb.LocalCLT.heatKernel`, to which this is definitionally
equal (same recursion, `Site d` is `LatticeProb.Site d`). -/
noncomputable abbrev heatKernel (d : ℕ) : ℕ → Site d → Site d → ℝ :=
  LatticeProb.LocalCLT.heatKernel d

/-- The Green function `G(x, y) = ∑_{k≥0} p_k(x, y)`.  Transient dimensions only:
for `d ≤ 2` the series diverges and this takes the junk value zero. -/
noncomputable def green (d : ℕ) (x y : Site d) : ℝ := ∑' k : ℕ, heatKernel d k x y

/-- The law of one increment of the walk: uniform on the `2d` unit vectors. -/
noncomputable def stepLaw (d : ℕ) : Measure (Site d) := LatticeProb.instructionLaw (0 : Site d)

/-- The path started at `x` with increments `ξ`. -/
def walkPath {d : ℕ} (x : Site d) (ξ : ℕ → Site d) (k : ℕ) : Site d :=
  x + ∑ j ∈ Finset.range k, ξ j

/-- The law of simple random walk started at `x`, on path space `ℕ → Site d`. -/
noncomputable def walkLaw (d : ℕ) (x : Site d) : Measure (ℕ → Site d) :=
  (Measure.infinitePi fun _ : ℕ => stepLaw d).map (walkPath x)

/-- `τ` is a stopping time of the walk: whether it takes the value `k` is
determined by the positions up to time `k`. -/
def IsWalkStopping {d : ℕ} (τ : (ℕ → Site d) → ℕ) : Prop :=
  ∀ (k : ℕ) (X Y : ℕ → Site d), (∀ j ≤ k, X j = Y j) → τ X = k → τ Y = k

/-- The supremum of `E_x F(τ, X)` over stopping times `τ ≤ n`. -/
noncomputable def stoppingSup {d : ℕ} (n : ℕ) (x : Site d)
    (F : ℕ → (ℕ → Site d) → ℝ) : ℝ :=
  sSup {a : ℝ | ∃ τ : (ℕ → Site d) → ℕ, IsWalkStopping τ ∧ (∀ X, τ X ≤ n) ∧
    a = ∫ X, F (τ X) X ∂(walkLaw d x)}

end Sandpile

open LatticeProb.Sobolev Sandpile.Continuum

/-- `ℤ^4`. -/
abbrev Z4 : Type := Sandpile.Site 4

/-- A site as a point of `ℝ^4`. -/
noncomputable def toE (x : Z4) : E4 := WithLp.toLp 2 fun i => (x i : ℝ)

/-- `λ(ξ) = ¼ Σ cos ξ_i`. -/
noncomputable def lam (ξ : E4) : ℝ := (∑ i, Real.cos (ξ i)) / 4

/-- `θ = arccos λ`. -/
noncomputable def theta (ξ : E4) : ℝ := Real.arccos (lam ξ)

/-- The Fourier transform of `K_t` (eq:kernel). -/
noncomputable def Khat (χ : ℝ → ℝ) (t : ℝ) (ξ : E4) : ℝ :=
  4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) *
    ∑' j : ℤ, χ (t * (theta ξ + 2 * Real.pi * j))

/-- `[-π, π]^4`. -/
def torusBox : Set E4 := {ξ | ∀ i, ξ i ∈ Set.Icc (-Real.pi) Real.pi}

/-- `K_t(x)`, by Fourier inversion with the factor `(2π)^{-4}`. -/
noncomputable def Klat (χ : ℝ → ℝ) (t : ℝ) (x : Z4) : ℝ :=
  ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ in torusBox, Real.cos (inner ℝ (toE x) ξ) * Khat χ t ξ

/-- `V(t) = ∫_0^t K_q(0) dq/q` (l.264). -/
noncomputable def Vsc (χ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ q in Set.Ioc 0 t, Klat χ q 0 / q

/-- `τ = V^{-1}` (l.265). -/
noncomputable def tau (χ : ℝ → ℝ) (s : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ s ≤ Vsc χ t}

/-- `c_*`, the limit of `V(N) - log N` (l.265-267); that the limit exists is proved
separately. -/
noncomputable def cstar (χ : ℝ → ℝ) : ℝ := limUnder atTop fun N : ℝ => Vsc χ N - Real.log N

variable {Ω : Type} [MeasurableSpace Ω]

/-- The covariance of `h` (l.267-272). -/
noncomputable def covH (χ : ℝ → ℝ) (N s s' : ℝ) (x y : Z4) : ℝ :=
  ∫ t in Set.Ioc (tau χ (Vsc χ N - min s s')) N, Klat χ t (x - y) / t

/-- The covariance of `F_N` (l.273-274). -/
noncomputable def covF (χ : ℝ → ℝ) (N : ℝ) (x y : Z4) : ℝ :=
  ∫ t in Set.Ioi N, (Klat χ t (x - y) - Klat χ t x - Klat χ t y + Klat χ t 0) / t

/-- `(h_s(x))_{0 ≤ s ≤ n}`, `n = V(N)`, and `F_N`: jointly Gaussian, centred, with
the covariances above, uncorrelated with each other.  `h` is extended constantly
outside `[0, n]`. -/
structure IsLatticeInput (χ : ℝ → ℝ) (N : ℝ) (P : Measure Ω) (h : ℝ → Z4 → Ω → ℝ)
    (Fl : Z4 → Ω → ℝ) : Prop where
  measurable_h : ∀ s x, Measurable (h s x)
  measurable_F : ∀ x, Measurable (Fl x)
  continuous : ∀ x ω, Continuous fun s => h s x ω
  clamp : ∀ s x ω, h s x ω = h (max 0 (min s (Vsc χ N))) x ω
  gaussian : IsGaussianProcess (Sum.elim (fun p : ℝ × Z4 => h p.1 p.2) Fl) P
  centred_h : ∀ s x, ∫ ω, h s x ω ∂P = 0
  centred_F : ∀ x, ∫ ω, Fl x ω ∂P = 0
  cov_h : ∀ s ∈ Set.Icc 0 (Vsc χ N), ∀ s' ∈ Set.Icc 0 (Vsc χ N), ∀ x y,
    ∫ ω, h s x ω * h s' y ω ∂P = covH χ N s s' x y
  cov_F : ∀ x y, ∫ ω, Fl x ω * Fl y ω ∂P = covF χ N x y
  cov_hF : ∀ s x y, ∫ ω, h s x ω * Fl y ω ∂P = 0
  F_zero : ∀ ω, Fl 0 ω = 0

/-- `Y_N = h_n + F_N` (l.275). -/
noncomputable def YN (χ : ℝ → ℝ) (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) (ω : Ω) :
    Z4 → ℝ := fun x => h (Vsc χ N) x ω + Fl x ω

/-- `S_j H(x) = sup_{σ ≤ j} E_x H(X_σ)` (l.278-281). -/
noncomputable def Sval (H : Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  Sandpile.stoppingSup j x fun k X => H (X k)

/-- `p_i(x, y)`. -/
noncomputable abbrev pk (i : ℕ) (x y : Z4) : ℝ := Sandpile.heatKernel 4 i x y

/-- `G(x, y)`. -/
noncomputable def greenM (x y : Z4) : ℝ := Sandpile.green 4 x y

/-- `G_Q f`. -/
noncomputable def greenOn (Q : Finset Z4) (f : Z4 → ℝ) (x : Z4) : ℝ := ∑ y ∈ Q, greenM x y * f y

/-- `q` solves (eq:lcp) on `Q`; it is extended by zero. -/
def IsCharge (Q : Finset Z4) (H q : Z4 → ℝ) : Prop :=
  (∀ x, x ∉ Q → q x = 0) ∧
  ∀ x ∈ Q, 0 ≤ q x ∧ H x ≤ greenOn Q q x ∧ q x * (greenOn Q q x - H x) = 0

open scoped Classical in
/-- `q_Q(H)`.  Existence and uniqueness are proved separately; the value `0` is never used. -/
noncomputable def charge (Q : Finset Z4) (H : Z4 → ℝ) : Z4 → ℝ :=
  if h : ∃ q, IsCharge Q H q then h.choose else 0

/-- `C_Q(H)`. -/
noncomputable def total (Q : Finset Z4) (H : Z4 → ℝ) : ℝ := ∑ x ∈ Q, charge Q H x

/-- The cube `M k + {0, …, M-1}^4`. -/
def cube (M : ℕ) (k : Z4) : Finset Z4 :=
  Fintype.piFinset fun i => Finset.Ico ((M : ℤ) * k i) ((M : ℤ) * k i + M)

/-- `R^L_{u,z}` with slope `a` (l.1017-1021, l.1036-1037). -/
noncomputable def Rpay (a L u z : ℝ) (Ψ : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) : ℝ :=
  open scoped Classical in
  if ∀ s ∈ Set.Icc 0 L, u + Ψ s y ω - a * s ≤ z then max (u + Ψ L y ω - a * L) 0 else 0

/-- (eq:scalar) with a general functional `Φ` of the payoff vector.  `Ψ` is the
process of the last `L` units of variance: the field `h` of `N = τ(L)`. -/
noncomputable def Jint (χ : ℝ → ℝ) (Φ : (Z4 → ℝ) → ℝ) (L : ℝ) (P : Measure Ω)
    (Ψ : ℝ → Z4 → Ω → ℝ) (z : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.exp (-2 * cstar χ) * Real.exp (2 * L) *
    ∫ u in Set.Iio z, (z - u) * Real.exp (-2 * u) * ∫ ω, Φ (Rpay 2 L u z Ψ ω) ∂P

/-- `J_{M,L}(z)`. -/
noncomputable def JML (χ : ℝ → ℝ) (M : ℕ) (L : ℝ) (P : Measure Ω) (Ψ : ℝ → Z4 → Ω → ℝ)
    (z : ℝ) : ℝ := Jint χ (fun H => total (cube M 0) H / (M : ℝ) ^ 4) L P Ψ z

/-- A family of inputs, one for each age cutoff `L > 0` with `τ(L) ≥ 1`, at `N = τ(L)`:
the process `Ψ^L` of the last `L` units of variance (l.1012-1016).  Only `L → ∞`
matters. -/
def IsAgeFamily {Ω : Type} [MeasurableSpace Ω] (χ : ℝ → ℝ) (P : Measure Ω)
    (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → 1 ≤ tau χ L → IsLatticeInput χ (tau χ L) P (Ψ L) (Fl L)

/-- The coefficients of prop:charge (l.949-962). -/
structure IsCoeff (χ : ℝ → ℝ) (J : ℕ → ℝ → ℝ) (Jlim : ℝ → ℝ) : Prop where
  limit : ∀ M : ℕ, 1 ≤ M → ∀ z : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ),
    IsAgeFamily χ P Ψ Fl → Tendsto (fun L => JML χ M L P (Ψ L) z) atTop (𝓝 (J M z))
  continuous : ∀ M, 1 ≤ M → Continuous (J M)
  monotone : ∀ M, 1 ≤ M → Monotone (J M)
  zero : ∀ M, 1 ≤ M → ∀ z ≤ 0, J M z = 0
  nonneg : ∀ M, 1 ≤ M → ∀ z, 0 ≤ J M z
  double : ∀ M, 1 ≤ M → ∀ z, J (2 * M) z ≤ J M z
  lim_continuous : Continuous Jlim
  lim_monotone : Monotone Jlim
  lim_uniform : ∀ Z : ℝ, TendstoUniformlyOn (fun k => J (2 ^ k)) Jlim atTop (Set.Icc (-Z) Z)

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

end D4Audit
