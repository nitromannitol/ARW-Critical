/-
Restated from `DirectedSandpile/Statements.lean`, for the audit.
Convergence of directed sandpiles: statements and definitions only.
"l." are lines of the text `directed-limit.tex`.
-/
import Mathlib
import DirectedSandpileAudit.Vocabulary.Site

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

/-! ## The model (l. 59–82) -/

/-- A point `(t, x)` of `ℤ × ℤ^d`. -/
abbrev Pt (d : ℕ) : Type := ℤ × Site d

/-- A background `η`. -/
abbrev Config (d : ℕ) : Type := Pt d → ℤ

/-- `ℝ^d` with the Euclidean norm. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The sum of `f` over the `2d` neighbours of `x`. -/
def nbr {α : Type*} [AddCommMonoid α] {d : ℕ} (f : Site d → α) (x : Site d) : α :=
  ∑ i : Fin d, (f (x + unit i) + f (x - unit i))

/-- Translation of a background. -/
def shift {d : ℕ} (z : Pt d) (η : Config d) : Config d := fun y => η (y + z)

/-- (H1) and the two bounds of (H2), l. 64–68. The background is taken on the canonical
space, so `P` is its law. The inequality `ηmax ≤ 2d` of (H2) is assumed where the
theorem is stated. -/
structure Hyp {d : ℕ} (P : Measure (Config d)) (ηmin ηmax : ℤ) : Prop where
  prob : IsProbabilityMeasure P
  stationary : ∀ z : Pt d, MeasurePreserving (shift z) P P
  ergodic : ∀ S : Set (Config d), MeasurableSet S → (∀ z : Pt d, shift z ⁻¹' S = S) →
    P S = 0 ∨ P S = 1
  bounds : ∀ᵐ η ∂P, ∀ z : Pt d, ηmin ≤ η z ∧ η z ≤ ηmax

/-- `n δ₀`. -/
def chips {d : ℕ} (n : ℕ) (z : Pt d) : ℤ := if z = 0 then (n : ℤ) else 0

/-- `layer η n k` is the odometer at time `k - 1`; `layer η n 0 = 0` is time `-1`
(eq. odometer, l. 72–74). Integer division by a positive number is the floor. -/
def layer {d : ℕ} (η : Config d) (n : ℕ) : ℕ → Site d → ℤ
  | 0, _ => 0
  | k + 1, x =>
    max 0 (η ((k : ℤ), x) + chips n ((k : ℤ), x) + layer η n k x + nbr (layer η n k) x) /
      (2 * (d : ℤ) + 1)

/-- The odometer `v_n`, on all of `ℤ × ℤ^d`; it is `0` at negative times. -/
def odo {d : ℕ} (η : Config d) (n : ℕ) (z : Pt d) : ℤ :=
  if z.1 < 0 then 0 else layer η n (z.1.toNat + 1) z.2

/-- The operator `T` (eq. T, l. 76–78). -/
def T {α : Type*} [Ring α] {d : ℕ} (f : Pt d → α) (z : Pt d) : α :=
  -(2 * (d : α) + 1) * f z + f (z.1 - 1, z.2) + nbr (fun y => f (z.1 - 1, y)) z.2

/-- The final configuration `s_n` (eq. final, l. 79–82). The text uses it at times `≥ 0`. -/
def final {d : ℕ} (η : Config d) (n : ℕ) (z : Pt d) : ℤ :=
  T (odo η n) z + η z + chips n z

/-! ## The scaling (l. 84–105) -/

/-- `p_t(x)`, the walk with steps uniform on `{0, ±e₁, …, ±e_d}`. -/
noncomputable def walk (d : ℕ) : ℕ → Site d → ℝ
  | 0, x => if x = 0 then 1 else 0
  | t + 1, x => (walk d t x + nbr (walk d t) x) / (2 * (d : ℝ) + 1)

/-- `Φ_n` (eq. Phin, l. 85–90). -/
noncomputable def PhiN {d : ℕ} (n : ℕ) (z : Pt d) : ℝ :=
  if z.1 < 0 then 0 else (n : ℝ) / (2 * (d : ℝ) + 1) * walk d z.1.toNat z.2

/-- `R_n = n^{1/(d+2)}`. -/
noncomputable def Rn (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 2))

/-- The lattice point `(⌊R_n² t⌋, ⌊R_n x⌋)`. -/
noncomputable def latticePt (d n : ℕ) (z : ℝ × Rd d) : Pt d :=
  (⌊Rn d n ^ 2 * z.1⌋, fun i => ⌊Rn d n * z.2 i⌋)

/-- `w̄_n` (eq. rescaled, l. 93–97), with `w_n = v_n - Φ_n`. -/
noncomputable def wbar {d : ℕ} (η : Config d) (n : ℕ) (z : ℝ × Rd d) : ℝ :=
  ((odo η n (latticePt d n z) : ℝ) - PhiN n (latticePt d n z)) / Rn d n ^ 2

/-- `s̄_n` (eq. rescaled). -/
noncomputable def sbar {d : ℕ} (η : Config d) (n : ℕ) (z : ℝ × Rd d) : ℝ :=
  (final η n (latticePt d n z) : ℝ)

/-- The limit `Φ` of the rescaled `Φ_n` (eq. Phi, l. 102–105); `0` for `t ≤ 0`. -/
noncomputable def Phi {d : ℕ} (z : ℝ × Rd d) : ℝ :=
  if 0 < z.1 then
    1 / (2 * (d : ℝ) + 1) * ((2 * (d : ℝ) + 1) / (4 * Real.pi * z.1)) ^ ((d : ℝ) / 2) *
      Real.exp (-(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1))
  else 0

/-- The closed half space without the origin (l. 99–101). -/
def Dom (d : ℕ) : Set (ℝ × Rd d) := {z | 0 ≤ z.1 ∧ z ≠ 0}

/-- The open half space `(0, ∞) × ℝ^d`. -/
def Half (d : ℕ) : Set (ℝ × Rd d) := {z | 0 < z.1}

/-! ## Monotone sets and the viscosity conditions (l. 108–120) -/

/-- The real symmetric `d × d` matrices. -/
abbrev SymMat (d : ℕ) : Type := {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm}

/-- eq. monotone, l. 109–111. -/
def MonotoneConstraint {d : ℕ} (S : Set (SymMat d × ℝ)) : Prop :=
  ∀ (M M' : SymMat d) (h h' : ℝ), (M, h) ∈ S → (M.1 - M'.1).PosSemidef → h ≤ h' →
    (M', h') ∈ S

/-- `∂_t φ`. -/
noncomputable def dt {d : ℕ} (φ : ℝ × Rd d → ℝ) (z : ℝ × Rd d) : ℝ :=
  fderiv ℝ φ z (1, 0)

/-- `∂_i φ`. -/
noncomputable def dx {d : ℕ} (i : Fin d) (φ : ℝ × Rd d → ℝ) (z : ℝ × Rd d) : ℝ :=
  fderiv ℝ φ z (0, EuclideanSpace.single i 1)

/-- The matrix of second space derivatives. -/
noncomputable def hess {d : ℕ} (φ : ℝ × Rd d → ℝ) (z : ℝ × Rd d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => dx i (dx j φ) z

/-- `D²φ`, symmetrised so that it is a symmetric matrix for every `φ`; for smooth `φ`
it is the Hessian. -/
noncomputable def symHess {d : ℕ} (φ : ℝ × Rd d → ℝ) (z : ℝ × Rd d) : SymMat d :=
  ⟨(2 : ℝ)⁻¹ • (hess φ z + (hess φ z).transpose),
    (Matrix.isSymm_add_transpose_self (hess φ z)).smul _⟩

/-- `(D²v, ∂_t v) ∈ S` in `U`: tested from below (l. 112–115). -/
def InSet {d : ℕ} (S : Set (SymMat d × ℝ)) (U : Set (ℝ × Rd d)) (v : ℝ × Rd d → ℝ) : Prop :=
  ∀ φ : ℝ × Rd d → ℝ, ContDiffOn ℝ ∞ φ U → ∀ z ∈ U,
    IsLocalMin (fun y => v y - φ y) z → (symHess φ z, dt φ z) ∈ S

/-- The additional condition of `∂S`: tested from above (l. 116–119). -/
def OffInterior {d : ℕ} (S : Set (SymMat d × ℝ)) (U : Set (ℝ × Rd d))
    (v : ℝ × Rd d → ℝ) : Prop :=
  ∀ φ : ℝ × Rd d → ℝ, ContDiffOn ℝ ∞ φ U → ∀ z ∈ U,
    IsLocalMax (fun y => v y - φ y) z → (symHess φ z, dt φ z) ∉ interior S

/-- eq. obstacle, l. 127–133. The last line says `liminf_{z → 0} w(z) ≥ 0`, `z ∈ Dom`. -/
structure Obstacle {d : ℕ} (S : Set (SymMat d × ℝ)) (w : ℝ × Rd d → ℝ) : Prop where
  above : ∀ z ∈ Dom d, -Phi z ≤ w z
  inSet : InSet S (Half d) (fun z => w z + Phi z)
  origin : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[Dom d] (0 : ℝ × Rd d), -ε ≤ w z

/-- Locally uniform convergence in `Dom` of `w̄_{m k}` to `w`. -/
def ConvergesLocally {d : ℕ} (η : Config d) (m : ℕ → ℕ) (w : ℝ × Rd d → ℝ) : Prop :=
  ∀ K : Set (ℝ × Rd d), K ⊆ Dom d → IsCompact K →
    TendstoUniformlyOn (fun k => wbar η (m k)) w atTop K

/-- Weak-* convergence in `L^∞((0,∞) × ℝ^d)`. -/
def WeakStar {d : ℕ} (s : ℕ → ℝ × Rd d → ℝ) (s' : ℝ × Rd d → ℝ) : Prop :=
  ∀ f : ℝ × Rd d → ℝ, IntegrableOn f (Half d) →
    Tendsto (fun n => ∫ z in Half d, s n z * f z) atTop (𝓝 (∫ z in Half d, s' z * f z))

/-- `s = (Δ - (2d+1) ∂_t) w + m` in distributions on `(0,∞) × ℝ^d`
(eq. s-bar, l. 1367–1369). -/
def SolvesDistribution {d : ℕ} (s w : ℝ × Rd d → ℝ) (m : ℝ) : Prop :=
  ∀ φ : ℝ × Rd d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Half d →
    ∫ z, s z * φ z =
      (∫ z, w z * ((∑ i : Fin d, hess φ z i i) + (2 * (d : ℝ) + 1) * dt φ z)) +
        m * ∫ z, φ z

/-! ## Theorem 1.1 (l. 122–142) -/

/-- **Theorem 1.1.** -/
def MainTheorem : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (P : Measure (Config d)) (ηmin ηmax : ℤ), Hyp P ηmin ηmax →
    ηmax ≤ 2 * (d : ℤ) - 1 →
    ∃ (S : Set (SymMat d × ℝ)) (w s : ℝ × Rd d → ℝ),
      IsClosed S ∧ MonotoneConstraint S ∧ ContinuousOn w (Dom d) ∧
      Measurable s ∧ (∃ C : ℝ, ∀ z, |s z| ≤ C) ∧
      -- (i)
      (∀ᵐ η ∂P, ConvergesLocally η id w) ∧
      -- (ii)
      Obstacle S w ∧
      (∀ w' : ℝ × Rd d → ℝ, ContinuousOn w' (Dom d) → Obstacle S w' →
        ∀ z ∈ Dom d, w z ≤ w' z) ∧
      -- (iii)
      (InSet S {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z) ∧
        OffInterior S {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z)) ∧
      -- (iv)
      (∀ᵐ η ∂P, WeakStar (sbar η) s) ∧
      SolvesDistribution s w (∫ η, (η 0 : ℝ) ∂P)

/-! ## The quantity `μ` and the set `Σ̄` (l. 201–220, 509–566, 838–1064) -/

/-- The parents `N(z)`. -/
def parents {d : ℕ} (z : Pt d) : Finset (Pt d) :=
  insert (z.1 - 1, z.2)
    (Finset.univ.biUnion fun i : Fin d =>
      {(z.1 - 1, z.2 + unit i), (z.1 - 1, z.2 - unit i)})

/-- `Ā = A ∪ ∂_p A`. -/
def clos {d : ℕ} (A : Finset (Pt d)) : Finset (Pt d) := A ∪ A.biUnion parents

/-- Subsolution in `A` for `ζ` (Def. subsuper). -/
def Subsol {d : ℕ} (A : Finset (Pt d)) (ζ f : Pt d → ℤ) : Prop := ∀ z ∈ A, 0 ≤ T f z + ζ z

/-- Supersolution in `A` for `ζ`. -/
def Supersol {d : ℕ} (A : Finset (Pt d)) (ζ f : Pt d → ℤ) : Prop :=
  ∀ z ∈ A, T f z + ζ z ≤ 2 * (d : ℤ)

/-- A site as a point of `ℝ^d`. -/
noncomputable def toRd {d : ℕ} (x : Site d) : Rd d := WithLp.toLp 2 fun i => (x i : ℝ)

/-- `∂⁺(u, z, A)`, pairs `(p, λ)` (Def. slopes). -/
def slopeAt {d : ℕ} (u : Pt d → ℝ) (z : Pt d) (A : Finset (Pt d)) : Set (Rd d × ℝ) :=
  {q | (∀ z' ∈ clos A, z'.1 < z.1 → u z' ≤ inner ℝ q.1 (toRd z'.2) + q.2) ∧
    inner ℝ q.1 (toRd z.2) + q.2 ≤ u z ∧
    ∀ z' ∈ clos A, z'.1 = z.1 → u z' - inner ℝ q.1 (toRd z'.2) ≤ u z - inner ℝ q.1 (toRd z.2)}

/-- `∂⁺(u, A)`. The set `∂⁻(u, A)` is `-∂⁺(-u, A)` and has the same measure. -/
def slopes {d : ℕ} (u : Pt d → ℝ) (A : Finset (Pt d)) : Set (Rd d × ℝ) :=
  ⋃ z ∈ A, slopeAt u z A

/-- `Q_{M,h}`. -/
noncomputable def quadQ {d : ℕ} (M : SymMat d) (h : ℝ) (z : Pt d) : ℝ :=
  (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, (z.2 i : ℝ) * M.1 i j * (z.2 j : ℝ)) + h * (z.1 : ℝ)

/-- `P = |x|²/2 - t`. -/
noncomputable def quadP {d : ℕ} (z : Pt d) : ℝ :=
  (1 / 2) * (∑ i : Fin d, (z.2 i : ℝ) ^ 2) - (z.1 : ℝ)

/-- `μ(A, ζ; M, h, s)` (eq. mu). -/
noncomputable def mu {d : ℕ} (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d) (h s : ℝ) :
    ℝ≥0∞ :=
  ⨆ (f : Pt d → ℤ) (_ : Subsol A ζ f),
    volume (slopes (fun z => (f z : ℝ) - quadQ M h z + s * quadP z) A)

/-- `μ*(A, ζ; M, h, s)` (eq. mustar). -/
noncomputable def muStar {d : ℕ} (A : Finset (Pt d)) (ζ : Pt d → ℤ) (M : SymMat d)
    (h s : ℝ) : ℝ≥0∞ :=
  ⨆ (f : Pt d → ℤ) (_ : Supersol A ζ f),
    volume (slopes (fun z => -((f z : ℝ) - quadQ M h z + s * quadP z)) A)

/-- The box `(0, k²] × (0, k]^d`; it has `k^{d+2}` points. It is not the box
`W₀ = (0, 1] × (-1, 1]^d` of the text (l. 993); by Lemma ergodic the limit is the same
for every box. -/
def cube (d k : ℕ) : Finset (Pt d) :=
  Finset.Ioc (0 : ℤ) ((k : ℤ) ^ 2) ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Ioc (0 : ℤ) (k : ℤ)

/-- `μ̄(M, h, s)`, as the `limsup` of the means over the boxes `cube d k`. That it is a limit,
and the almost sure limit over every box, is Lemma ergodic (l. 739–836). -/
noncomputable def muBar {d : ℕ} (P : Measure (Config d)) (M : SymMat d) (h s : ℝ) : ℝ≥0∞ :=
  limsup (fun k : ℕ => (∫⁻ η, mu (cube d k) η M h s ∂P) / (k : ℝ≥0∞) ^ (d + 2)) atTop

/-- `F̄(M, h)` (l. 1027–1033). -/
noncomputable def Fbar {d : ℕ} (P : Measure (Config d)) (M : SymMat d) (h : ℝ) : ℝ :=
  sInf {s : ℝ | muBar P M h s = 0}

/-- `Σ̄ = {F̄ ≤ 0}` (eq. Sigma). -/
def SigmaBar {d : ℕ} (P : Measure (Config d)) : Set (SymMat d × ℝ) :=
  {p | Fbar P p.1 p.2 ≤ 0}

/-! ## Theorem 1.1 with the constraint set of the text (l. 122–142, set at l. 1057) -/

/-- **Theorem 1.1** with the set `S` of `MainTheorem` given: it is `SigmaBar P`. -/
def MainTheoremSigma : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (P : Measure (Config d)) (ηmin ηmax : ℤ), Hyp P ηmin ηmax →
    ηmax ≤ 2 * (d : ℤ) - 1 →
    ∃ (w s : ℝ × Rd d → ℝ),
      IsClosed (SigmaBar P) ∧ MonotoneConstraint (SigmaBar P) ∧ ContinuousOn w (Dom d) ∧
      Measurable s ∧ (∃ C : ℝ, ∀ z, |s z| ≤ C) ∧
      -- (i)
      (∀ᵐ η ∂P, ConvergesLocally η id w) ∧
      -- (ii)
      Obstacle (SigmaBar P) w ∧
      (∀ w' : ℝ × Rd d → ℝ, ContinuousOn w' (Dom d) → Obstacle (SigmaBar P) w' →
        ∀ z ∈ Dom d, w z ≤ w' z) ∧
      -- (iii)
      (InSet (SigmaBar P) {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z) ∧
        OffInterior (SigmaBar P) {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z)) ∧
      -- (iv)
      (∀ᵐ η ∂P, WeakStar (sbar η) s) ∧
      SolvesDistribution s w (∫ η, (η 0 : ℝ) ∂P)

/-- **Theorem 1.1** for a random background `η` on any probability space, with (H1) and (H2)
for its law. -/
def MainTheoremField.{u} : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (η : Ω → Config d), Measurable η →
    ∀ (ηmin ηmax : ℤ), Hyp (μ.map η) ηmin ηmax → ηmax ≤ 2 * (d : ℤ) - 1 →
    ∃ (w s : ℝ × Rd d → ℝ),
      IsClosed (SigmaBar (μ.map η)) ∧ MonotoneConstraint (SigmaBar (μ.map η)) ∧
      ContinuousOn w (Dom d) ∧ Measurable s ∧ (∃ C : ℝ, ∀ z, |s z| ≤ C) ∧
      -- (i)
      (∀ᵐ a ∂μ, ConvergesLocally (η a) id w) ∧
      -- (ii)
      Obstacle (SigmaBar (μ.map η)) w ∧
      (∀ w' : ℝ × Rd d → ℝ, ContinuousOn w' (Dom d) → Obstacle (SigmaBar (μ.map η)) w' →
        ∀ z ∈ Dom d, w z ≤ w' z) ∧
      -- (iii)
      (InSet (SigmaBar (μ.map η)) {z | 0 < z.1 ∧ 0 < w z + Phi z} (fun z => w z + Phi z) ∧
        OffInterior (SigmaBar (μ.map η)) {z | 0 < z.1 ∧ 0 < w z + Phi z}
          (fun z => w z + Phi z)) ∧
      -- (iv)
      (∀ᵐ a ∂μ, WeakStar (sbar (η a)) s) ∧
      SolvesDistribution s w (∫ a, (η a 0 : ℝ) ∂μ)

/-! ## Example 1.2 (l. 151–161, proof l. 163–199): `η_max = 2d` -/

/-- `η₀`, of period `132` in time and `8` in space. -/
def eta0 : Config 1 := fun z =>
  let t := z.1 % 132
  let x := z.2 0
  if t < 48 ∧ (8 : ℤ) ∣ x + t then 2
  else if 48 ≤ t ∧ t < 96 ∧ (8 : ℤ) ∣ x - t then 2
  else if t < 96 then 1
  else 0

/-- The law of `η₀(· + Y)` with `Y` uniform on `{0..131} × {0..7}`. -/
noncomputable def lawCritical : Measure (Config 1) :=
  ∑ Y ∈ Finset.range 132 ×ˢ Finset.range 8,
    (1056 : ℝ≥0∞)⁻¹ • Measure.dirac (shift ((Y.1 : ℤ), fun _ => (Y.2 : ℤ)) eta0)

/-- **Example 1.2.** Subsequential limits exist, each solves the obstacle problem for `Σ̄`,
and none is the least solution. -/
def CriticalExample : Prop :=
  Hyp lawCritical 0 2 ∧ (∃ p : SymMat 1 × ℝ, p ∉ SigmaBar lawCritical) ∧
    ∀ᵐ η ∂lawCritical,
      (∀ m : ℕ → ℕ, StrictMono m → ∃ (k : ℕ → ℕ) (w : ℝ × Rd 1 → ℝ),
        StrictMono k ∧ ContinuousOn w (Dom 1) ∧ ConvergesLocally η (m ∘ k) w) ∧
      ∀ (m : ℕ → ℕ) (w : ℝ × Rd 1 → ℝ), StrictMono m → ContinuousOn w (Dom 1) →
        ConvergesLocally η m w →
        Obstacle (SigmaBar lawCritical) w ∧
          ∃ w' : ℝ × Rd 1 → ℝ, ContinuousOn w' (Dom 1) ∧ Obstacle (SigmaBar lawCritical) w' ∧
            ∃ z ∈ Dom 1, w' z < w z

end DirectedSandpile
