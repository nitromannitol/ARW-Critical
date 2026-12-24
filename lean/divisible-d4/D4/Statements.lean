/-
The scaling limit of the divisible sandpile in dimension four at diffusive times.

Line numbers `l.N` refer to the text `d4-diffusive.tex`.
The lattice field, its mean, the space `H^{-s}(D)` and the smooth-domain
hypothesis are those of the library of Bou-Rabee and Panagiotis on the divisible
sandpile; the objects of the right side are defined here.  No object of the right
side is defined by `limUnder` or another default value: each limit is a function
or a measure satisfying the stated convergence.
-/
import Sandpile.Law
import Sandpile.Continuum.DomainSobolev.Lattice
import Sandpile.Continuum.DomainSobolev.GraphCharts
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace D4

/-- `ℝ^4`. -/
abbrev E4 : Type := LatticeProb.Sobolev.Space 4

/-! ### The kernel `κ` (l.92-101) -/

/-- The allowed functions `χ` (l.93-95): nonzero, even, nonnegative, Schwartz,
with compactly supported Fourier transform.  The normalization of the Fourier
transform does not change the support condition. -/
structure Admissible (χ : 𝓢(ℝ, ℝ)) : Prop where
  ne_zero : χ ≠ 0
  even : ∀ t, χ (-t) = χ t
  nonneg : ∀ t, 0 ≤ χ t
  fourier_support : HasCompactSupport (𝓕 fun t : ℝ => (χ t : ℂ))

/-- `ν_* = π/√8` (l.80). -/
noncomputable def nuStar : ℝ := Real.pi / Real.sqrt 8

/-- `I_j = ∫_0^∞ t^{j-1} χ(t) dt` (l.97). -/
noncomputable def moment (χ : ℝ → ℝ) (j : ℕ) : ℝ := ∫ t in Set.Ioi 0, t ^ (j - 1) * χ t

/-- `κ` (l.98-99).  The exponential is written as a cosine: the weight
`χ(|ξ|/2)` is even in `ξ`, so the sine part vanishes. -/
noncomputable def kappa (χ : ℝ → ℝ) (x : E4) : ℝ :=
  4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4) *
    ∫ ξ : E4, Real.cos (inner ℝ x ξ) * χ (‖ξ‖ / 2)

/-! ### The two Gaussian fields (l.101-115) -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The scale field `X_l(x)` (l.101-104): a continuous centred Gaussian process
with `E X_l(x) X_k(y) = ∫_0^{l∧k} κ(e^r (x-y)) dr`. -/
structure IsScaleField (χ : ℝ → ℝ) (P : Measure Ω) (X : ℝ≥0 → E4 → Ω → ℝ) : Prop where
  measurable : ∀ l x, Measurable (X l x)
  continuous : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω
  gaussian : IsGaussianProcess (fun p : ℝ≥0 × E4 => X p.1 p.2) P
  centred : ∀ l x, ∫ ω, X l x ω ∂P = 0
  covariance : ∀ l x k y, ∫ ω, X l x ω * X k y ω ∂P =
    ∫ r in (0 : ℝ)..(min l k : ℝ≥0), kappa χ (Real.exp r • (x - y))

/-- The covariance of the pinned field (l.113-114). -/
noncomputable def pinnedCov (χ : ℝ → ℝ) (x y : E4) : ℝ :=
  ∫ t in Set.Ioi (1 : ℝ),
    (kappa χ (t⁻¹ • (x - y)) - kappa χ (t⁻¹ • x) - kappa χ (t⁻¹ • y) + 1) / t

/-- The pinned field `F` (l.110-115). -/
structure IsPinnedField (χ : ℝ → ℝ) (P : Measure Ω) (F : E4 → Ω → ℝ) : Prop where
  measurable : ∀ x, Measurable (F x)
  continuous : ∀ ω, Continuous fun x => F x ω
  gaussian : IsGaussianProcess F P
  centred : ∀ x, ∫ ω, F x ω ∂P = 0
  at_zero : ∀ ω, F 0 ω = 0
  covariance : ∀ x y, ∫ ω, F x ω * F y ω ∂P = pinnedCov χ x y

/-- The data of the right side: the two fields, independent. -/
structure IsInput (χ : ℝ → ℝ) (P : Measure Ω) (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) :
    Prop where
  scale : IsScaleField χ P X
  pinned : IsPinnedField χ P F
  indep : IndepFun (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω) (fun ω (x : E4) => F x ω) P

/-- The distribution `𝒳 = lim_l X_l`, with convergence in `L²` on every smooth
compactly supported test (l.107-108). -/
def IsScaleLimit (P : Measure Ω) (X : ℝ≥0 → E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) : Prop :=
  ∀ φ : E4 → ℝ, IsTestFn Set.univ φ → MemLp (Xlim φ) 2 P ∧
    Tendsto (fun l : ℝ≥0 => eLpNorm (fun ω => (∫ x, X l x ω * φ x) - Xlim φ ω) 2 P) atTop (𝓝 0)

/-! ### The measures `D_b` (l.118-124) -/

/-- The measure before the limit in `k`, in (eq:Db). -/
noncomputable def approxMeasure (X : ℝ≥0 → E4 → Ω → ℝ) (b k : ℕ) (ω : Ω) : Measure E4 :=
  volume.withDensity <|
    Set.indicator {x : E4 | ∀ l : ℝ≥0, l ≤ k → X l x ω - 2 * (l : ℝ) ≤ b} fun x =>
      ENNReal.ofReal (((b : ℝ) + 2 * k - X k x ω) * Real.exp (2 * X k x ω - 2 * k))

/-- `D = D_b` (eq:Db): the vague limit along integer `k`, almost surely, which
is also the limit in `L²` on every continuous compactly supported test. -/
structure IsBarrierMeasure (P : Measure Ω) (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℕ)
    (D : Ω → Measure E4) : Prop where
  measurable : Measurable D
  locallyFinite : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (D ω)
  vague : ∀ᵐ ω ∂P, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun k => ∫ x, f x ∂approxMeasure X b k ω) atTop (𝓝 (∫ x, f x ∂D ω))
  l2 : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    MemLp (fun ω => ∫ x, f x ∂D ω) 2 P ∧
    Tendsto (fun k => eLpNorm
      (fun ω => (∫ x, f x ∂approxMeasure X b k ω) - ∫ x, f x ∂D ω) 2 P) atTop (𝓝 0)

/-! ### The heat equation with a measure as source
(l.125-132; section l.761-892, lemma and proof l.787-885) -/

/-- `e^{2(f - w)}` where `w = v - A` and `v ∈ [0, ∞]`; it is `0` at `v = ∞`. -/
noncomputable def reaction (f A : ℝ) (v : ℝ≥0∞) : ℝ≥0∞ :=
  if v = ∞ then 0 else ENNReal.ofReal (Real.exp (2 * (f - (v.toReal - A))))

/-- (eq:lawpde) for `v = w + A`, at every `t` and `x`, both sides in `[0, ∞]`.
`heatKernelBM 4` is the heat kernel of `Δ/8`. -/
def HeatSolves (μ : Measure E4) (f : E4 → ℝ) (A : ℝ) (v : ℝ → E4 → ℝ≥0∞) : Prop :=
  Measurable (Function.uncurry v) ∧
  ∀ t x, v t x = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * reaction (f y) A (v r y) ∂μ

/-! ### The construction and the limits (l.133-139) -/

/-- The whole right side.  `v b A ω` is `w_{b,A} + A` for the integers `b ≥ 1`
and `A ≥ 0` (l.139: integer cutoffs suffice), and `W T ω x` is `W(T,x)`. -/
structure IsConstruction (P : Measure Ω) (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ)
    (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4)
    (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (W : ℝ → Ω → E4 → ℝ) : Prop where
  scaleLimit : IsScaleLimit P X Xlim
  barrier : ∀ b, 1 ≤ b → IsBarrierMeasure P X b (D b)
  solves : ∀ b A : ℕ, 1 ≤ b → ∀ᵐ ω ∂P,
    HeatSolves (D b ω) (fun x => F x ω) (A : ℝ) (v b A ω)
  unique : ∀ b A : ℕ, 1 ≤ b → ∀ᵐ ω ∂P, ∀ v' : ℝ → E4 → ℝ≥0∞,
    HeatSolves (D b ω) (fun x => F x ω) (A : ℝ) v' → v' = v b A ω
  finite : ∀ b A, 1 ≤ b → ∀ᵐ ω ∂P,
    (∀ᵐ x : E4, ∀ t, v b A ω t x ≠ ∞) ∧ (∀ᵐ x ∂D b ω, ∀ t, v b A ω t x ≠ ∞)
  limits : ∀ T : ℝ, 0 < T → ∃ wA : ℕ → Ω → E4 → ℝ,
    (∀ K : Set E4, IsCompact K →
      let Q := P.prod (volume.restrict K)
      (∀ b A, 1 ≤ b → MemLp (fun q : Ω × E4 => (v b A q.1 T q.2).toReal - A) 1 Q) ∧
      (∀ A, MemLp (fun q : Ω × E4 => wA A q.1 q.2) 1 Q) ∧
      MemLp (fun q : Ω × E4 => W T q.1 q.2) 1 Q ∧
      (∀ A, Tendsto (fun b => eLpNorm
        (fun q : Ω × E4 => (v b A q.1 T q.2).toReal - A - wA A q.1 q.2) 1 Q) atTop (𝓝 0)) ∧
      Tendsto (fun A => eLpNorm (fun q : Ω × E4 => wA A q.1 q.2 - W T q.1 q.2) 1 Q)
        atTop (𝓝 0)) ∧
    (∀ᵐ q ∂P.prod (volume : Measure E4),
      (∀ A, MonotoneOn (fun b => (v b A q.1 T q.2).toReal - A) (Set.Ici 1)) ∧
      Antitone (fun A => wA A q.1 q.2))

/-- The test of `W(T) - E W(T) - 𝒳 - F` against `φ` (eq:main). -/
noncomputable def limitPairing (P : Measure Ω) (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
    (W : ℝ → Ω → E4 → ℝ) (T : ℝ) (φ : E4 → ℝ) (ω : Ω) : ℝ :=
  (∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ x) - Xlim φ ω - ∫ x, F x ω * φ x

/-! ### The sandpile side (l.60-69) -/

/-- The law of the masses `σ = 1 + 8ζ`, `ζ` i.i.d. `N(0, ν²)`. -/
noncomputable def massesLaw (ν : ℝ) : Measure (Sandpile.Site 4 → ℝ) :=
  Sandpile.centeredMassLaw 4 (gaussianReal 0 (ν ^ 2).toNNReal)

instance (ν : ℝ) : IsProbabilityMeasure (massesLaw ν) := by
  unfold massesLaw; infer_instance

/-- `(u_{⌊TN²⌋} - E u_{⌊TN²⌋}(0))^{(N)}` as an element of `H^{-s}(U)`: the dual of the
closure `H_0^s(U)` of the test functions in the restriction norm. -/
noncomputable def latticeField {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : IsDomain U)
    (ν T N : ℝ) (σ : Sandpile.Site 4 → ℝ) : domainSobolevZero hs U →L[ℝ] ℝ :=
  latticeDomainDual hs hU.2.1 hU.1.measurableSet N fun x =>
    Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x - Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊

/-- A bounded smooth domain (l.75-76).  Connectedness is not asked, so the theorem
says a little more than the text. -/
def IsSmoothDomain (U : Set E4) : Prop :=
  IsDomain U ∧ ∀ p ∈ frontier U, Nonempty (SmoothBoundaryGraph (Space 3) E4 U p)

/-! ### The theorem (Theorem thm:main, l.79-89; independence of `χ`, l.141) -/

/-- The convergence in law in `H^{-s}(U)`, for one `ν, T, s, U`.  The law `μ` of
the limit is the same for every allowed `χ` and every space carrying the fields. -/
def ConvergesAt (ν T : ℝ) {s : ℝ} (hs : 0 ≤ s) (U : Set E4) (hU : IsDomain U) : Prop :=
  letI : MeasurableSpace (domainSobolevZero hs U →L[ℝ] ℝ) := borel _
  haveI : BorelSpace (domainSobolevZero hs U →L[ℝ] ℝ) := ⟨rfl⟩
  ∃ μ : Measure (domainSobolevZero hs U →L[ℝ] ℝ),
    ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
    ∃ Γ : Ω → domainSobolevZero hs U →L[ℝ] ℝ,
      Measurable Γ ∧ P.map Γ = μ ∧
      (∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P,
        Γ ω (domainTestMapZero hs U φ) = ν / nuStar * limitPairing P F Xlim W T φ.1 ω) ∧
      TendstoInDistribution (fun N : ℝ => latticeField hs hU ν T N) atTop Γ
        (fun _ => massesLaw ν) P

/-- **The main theorem.**  Its five parts: an allowed `χ` exists; for every
allowed `χ` a space carrying the two fields exists; on every such space the right
side exists; the mean odometer is finite; and the rescaled centred odometer
converges in law in `H^{-s}(U)` on every bounded smooth domain `U`. -/
structure MainTheorem : Prop where
  admissible_exists : ∃ χ : 𝓢(ℝ, ℝ), Admissible χ
  input_exists : ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F
  construction_exists : ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
    ∃ Xlim D v W, IsConstruction P X F Xlim D v W
  mean_integrable : ∀ ν : ℝ, 0 < ν → ∀ n : ℕ,
    Integrable (fun σ => Sandpile.odometer σ n 0) (massesLaw ν)
  converges : ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ (s : ℝ) (hs : 0 < s)
    (U : Set E4) (hU : IsSmoothDomain U), ConvergesAt ν T hs.le U hU.1

end D4
