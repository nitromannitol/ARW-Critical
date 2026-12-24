/-
The objects of the proof: the scale decomposition of the scenery, the barrier
events, the problem on a finite set of sites, and the equation with a measure as
source.  Line numbers `l.N` refer to the text `d4-diffusive.tex`.  Definitions only.
-/
import D4.Statements
import Sandpile.Walk
import Sandpile.Continuum.Sobolev
import Mathlib.Probability.BrownianMotion.Basic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-- `ℤ^4`. -/
abbrev Z4 : Type := Sandpile.Site 4

/-- A site as a point of `ℝ^4`. -/
noncomputable def toE (x : Z4) : E4 := WithLp.toLp 2 fun i => (x i : ℝ)

/-- The site `⌊N z⌋` of the cell of `z`. -/
noncomputable def cell (N : ℝ) (z : E4) : Z4 := fun i => ⌊N * z i⌋

/-! ### §2: the lattice covariance kernels (l.197-207) -/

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

/-! ### The lattice fields (l.257-276) -/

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

/-- `P^i f`. -/
noncomputable def walkPow (i : ℕ) (f : Z4 → ℝ) (x : Z4) : ℝ := ∑' y : Z4, pk i x y * f y

/-! ### §3: barrier events (l.371-398) -/

/-- `m = 2n - ¾ log n`. -/
noncomputable def mlat (n : ℝ) : ℝ := 2 * n - 3 / 4 * Real.log n

/-- `a = m / n`. -/
noncomputable def slope (n : ℝ) : ℝ := mlat n / n

/-- `M_x = max_{0 ≤ s ≤ n} (h_s(x) - a s)`. -/
noncomputable def Mx (n : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) : ℝ :=
  sSup ((fun s => h s x ω - slope n * s) '' Set.Icc 0 n)

/-- `M_x ≤ b`, written without the supremum. -/
def Below (n b : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) : Prop :=
  ∀ s ∈ Set.Icc 0 n, h s x ω - slope n * s ≤ b

/-- `E_x = {M_x ≤ b, h_n(x) ≥ m - L}`. -/
def Ev (n b L : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) : Prop :=
  Below n b h ω x ∧ mlat n - L ≤ h n x ω

open scoped Classical in
/-- `H^d(x) = 1_{M_x ≤ b} (h_n(x) - m + d)_+` (l.936). -/
noncomputable def payoff (n b d : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) : ℝ :=
  if Below n b h ω x then max (h n x ω - mlat n + d) 0 else 0

/-- `k_t(d, r)`, the density of Brownian motion killed at zero (eq:killed). -/
noncomputable def killedDensity (t d r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * t))⁻¹ *
    (Real.exp (-(d - r) ^ 2 / (2 * t)) - Real.exp (-(d + r) ^ 2 / (2 * t)))

/-- The curve `g(s) = B + 4 log (1 + min(s, n - s))` (l.549). -/
noncomputable def curve (n B s : ℝ) : ℝ := B + 4 * Real.log (1 + min s (n - s))

/-! ### §6: the problem on a finite set (l.894-911) -/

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

/-- `Q(x)`, the cube containing `x`. -/
def cubeOf (M : ℕ) (x : Z4) : Finset Z4 := cube M fun i => x i / (M : ℤ)

/-- `Λ_N^{M,d}(φ) = N^{-2} Σ_x q_{Q(x)}(H)(x) φ(x/N)` (eq:blockmeasure). -/
noncomputable def blockPairing (N : ℝ) (M : ℕ) (H : Z4 → ℝ) (φ : E4 → ℝ) : ℝ :=
  (N ^ 2)⁻¹ * ∑' x : Z4, charge (cubeOf M x) H x * φ (N⁻¹ • toE x)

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

/-! ### §5: the equation with a measure as source (l.763-800) -/

/-- Positive Radon, polynomial mass growth, finite energy in every ball. -/
def GoodMeasure (μ : Measure E4) : Prop :=
  IsLocallyFiniteMeasure μ ∧
  (∃ (C : ℝ) (k : ℕ), ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ k)) ∧
  ∀ R : ℝ, ∫⁻ x in Metric.closedBall 0 R, ∫⁻ y in Metric.closedBall 0 R,
    (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ ∂μ < ∞

/-- The source `g(y, v)`, zero where `v = ∞`. -/
noncomputable def srcVal (g : E4 → ℝ → ℝ) (y : E4) (v : ℝ≥0∞) : ℝ≥0∞ :=
  if v = ∞ then 0 else ENNReal.ofReal (g y v.toReal)

/-- `v = heat(g(y, v) dr μ(dy))` at every `t` and `x`. -/
def Solves (μ : Measure E4) (g : E4 → ℝ → ℝ) (v : ℝ → E4 → ℝ≥0∞) : Prop :=
  Measurable (Function.uncurry v) ∧
  ∀ t x, v t x = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * srcVal g y (v r y) ∂μ

/-- A source allowed in lemma `lem:heat` (l.788-790), for `v ≥ 0`. -/
structure IsSource (g : E4 → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry g)
  continuousOn : ∀ y, ContinuousOn (g y) (Set.Ici 0)
  antitoneOn : ∀ y, AntitoneOn (g y) (Set.Ici 0)
  nonneg : ∀ y v, 0 ≤ v → 0 ≤ g y v
  growth : ∃ (C : ℝ) (k : ℕ), ∀ y v, 0 ≤ v → g y v ≤ C * (1 + ‖y‖) ^ k

/-- The points of (eq:finiteheat). -/
def FinitePot (μ : Measure E4) (x : E4) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ j : ℕ, ∫⁻ r in Set.Ioo 0 T, ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 r x y * (1 + ‖y‖ ^ 2) ^ j) ∂μ < ∞

/-- The source of (eq:cutpde): `e^{2d} J(b + d)` with `d = A + f - v`. -/
noncomputable def cutSource (J : ℝ → ℝ) (b A : ℝ) (f : E4 → ℝ) (y : E4) (v : ℝ) : ℝ :=
  Real.exp (2 * (A + f y - v)) * J (b + (A + f y - v))

/-- The source of (eq:lawpde) for `v = w + A`. -/
noncomputable def lawSource (A : ℝ) (f : E4 → ℝ) (y : E4) (v : ℝ) : ℝ :=
  Real.exp (2 * (A + f y - v))

/-! ### Couplings (l.289-318, l.1166-1177) -/

/-- Lattice inputs for `N = Nk k` and the two continuum fields on one space, with
the convergences of §2: the coarse paths and the pinned field almost surely and
locally uniformly, the field `h_n` in `L²` on every test. -/
structure IsCoupling (χ : ℝ → ℝ) (Nk : ℕ → ℝ) (P : Measure Ω) (h : ℕ → ℝ → Z4 → Ω → ℝ)
    (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ)
    (Xlim : (E4 → ℝ) → Ω → ℝ) : Prop where
  large : Tendsto Nk atTop atTop
  one_le : ∀ k, 1 ≤ Nk k
  lattice : ∀ k, IsLatticeInput χ (Nk k) P (h k) (Fl k)
  input : IsInput χ P X F
  scaleLimit : IsScaleLimit P X Xlim
  coarse : ∀ᵐ ω ∂P, ∀ S R : ℝ, TendstoUniformlyOn
    (fun k (p : ℝ × E4) => h k p.1 (cell (Nk k) p.2) ω) (fun p => X p.1.toNNReal p.2 ω)
    atTop (Set.Icc 0 S ×ˢ Metric.closedBall 0 R)
  pinned : ∀ᵐ ω ∂P, ∀ R : ℝ, TendstoUniformlyOn (fun k x => Fl k (cell (Nk k) x) ω)
    (fun x => F x ω) atTop (Metric.closedBall 0 R)
  fine : ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → Tendsto (fun k => eLpNorm
    (fun ω => latticePairing (Nk k) (fun x => h k (Vsc χ (Nk k)) x ω) φ - Xlim φ ω) 2 P)
    atTop (𝓝 0)

/-- Convergence in `L¹(P)`. -/
def TendstoL1 (P : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  (∀ k, Integrable (f k) P) ∧ Integrable g P ∧
  Tendsto (fun k => eLpNorm (fun ω => f k ω - g ω) 1 P) atTop (𝓝 0)

/-- The `σ`-algebra `F_k` of the fields up to variance time `k`. -/
@[reducible]
def coarseSigma (h : ℝ → Z4 → Ω → ℝ) (k : ℝ) : MeasurableSpace Ω :=
  ⨆ s ∈ Set.Icc 0 k, ⨆ x : Z4, MeasurableSpace.comap (h s x) (borel ℝ)

end D4
