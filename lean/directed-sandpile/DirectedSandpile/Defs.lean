/-
Definitions used by the statements of the lemmas. "l." are lines of the text
`directed-limit.tex`. Nothing here changes `Statements.lean`.
-/
import DirectedSandpile.Statements

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The bounds of (H2) for one background. -/
def Bdd (ηmin ηmax : ℤ) (η : Config d) : Prop := ∀ z, ηmin ≤ η z ∧ η z ≤ ηmax

/-- The parabolic boundary `∂_p A` (l. 213–216). -/
def pbdry (A : Finset (Pt d)) : Finset (Pt d) := clos A \ A

/-- `μ̄*`, as `muBar` with `muStar`. -/
noncomputable def muStarBar (P : Measure (Config d)) (M : SymMat d) (h s : ℝ) : ℝ≥0∞ :=
  limsup (fun k : ℕ => (∫⁻ η, muStar (cube d k) η M h s ∂P) / (k : ℝ≥0∞) ^ (d + 2)) atTop

/-- `M + s I`. -/
def addId (M : SymMat d) (s : ℝ) : SymMat d :=
  ⟨M.1 + s • 1, M.2.add (Matrix.isSymm_one.smul s)⟩

/-- The zero matrix. -/
def zeroS (d : ℕ) : SymMat d := ⟨0, Matrix.isSymm_zero⟩

/-! ### Boxes (l. 729–737) -/

/-- A box `(t0, t1] × ∏ (lo i, hi i]`. -/
structure Box (d : ℕ) where
  t0 : ℝ
  t1 : ℝ
  lo : Fin d → ℝ
  hi : Fin d → ℝ
  t_lt : t0 < t1
  lt : ∀ i, lo i < hi i

/-- `W^R` (eq. scaled-set). -/
noncomputable def Box.lattice (W : Box d) (R : ℝ) : Finset (Pt d) :=
  Finset.Ioc ⌊R ^ 2 * W.t0⌋ ⌊R ^ 2 * W.t1⌋ ×ˢ
    Fintype.piFinset fun i => Finset.Ioc ⌊R * W.lo i⌋ ⌊R * W.hi i⌋

/-- `|W|`. -/
def Box.vol (W : Box d) : ℝ := (W.t1 - W.t0) * ∏ i, (W.hi i - W.lo i)

/-- `W` as a subset of `ℝ × ℝ^d`. -/
def Box.set (W : Box d) : Set (ℝ × Rd d) :=
  {z | z.1 ∈ Set.Ioc W.t0 W.t1 ∧ ∀ i, z.2 i ∈ Set.Ioc (W.lo i) (W.hi i)}

/-- `V ⊆ W` for boxes. -/
def Box.Sub (V W : Box d) : Prop :=
  W.t0 ≤ V.t0 ∧ V.t1 ≤ W.t1 ∧ ∀ i, W.lo i ≤ V.lo i ∧ V.hi i ≤ W.hi i

/-! ### The ergodic limit (l. 739–849) -/

/-- What the proof of Lemma ergodic uses of `μ` (eq. m, l. 752–756), for a general `m`. -/
structure SubaddFn (ηmin ηmax : ℤ) (C : ℝ) (m : Finset (Pt d) → Config d → ℝ) : Prop where
  meas : ∀ A, Measurable (m A)
  nonneg : ∀ A η, 0 ≤ m A η
  le : ∀ A η, Bdd ηmin ηmax η → m A η ≤ C * A.card
  empty : ∀ η, m ∅ η = 0
  union : ∀ A B η, m (A ∪ B) η ≤ m A η + m B η
  cov : ∀ (y : Pt d) A η, m (A.image (· + y)) η = m A (shift y η)

/-- The cube `(0, k]^{1+d}` of Step 1 (l. 757). -/
def isoCube (d k : ℕ) : Finset (Pt d) :=
  Finset.Ioc (0 : ℤ) (k : ℤ) ×ˢ Fintype.piFinset fun _ : Fin d => Finset.Ioc (0 : ℤ) (k : ℤ)

/-- The cube of side `k` of the partition, with index `q` (l. 783). -/
def tile (d k : ℕ) (q : Pt d) : Finset (Pt d) := (isoCube d k).image (· + (k : ℤ) • q)

/-- The points of cubes of the partition which meet both `A` and its complement (`e'`, l. 787). -/
def straddle (d k : ℕ) (A : Finset (Pt d)) : Set (Pt d) :=
  {z | ∃ q, z ∈ tile d k q ∧ (∃ a ∈ tile d k q, a ∈ A) ∧ ∃ b ∈ tile d k q, b ∉ A}

/-- The conclusion of Lemma ergodic for one background and one `(M, h, s)`. -/
def ErgodicAt (P : Measure (Config d)) (η : Config d) (M : SymMat d) (h s : ℝ) : Prop :=
  ∀ W : Box d,
    Tendsto (fun R : ℝ => mu (W.lattice R) η M h s / ((W.lattice R).card : ℝ≥0∞)) atTop
      (𝓝 (muBar P M h s)) ∧
    Tendsto (fun R : ℝ => muStar (W.lattice R) η M h s / ((W.lattice R).card : ℝ≥0∞)) atTop
      (𝓝 (muStarBar P M h s))

/-! ### The maximum principle in the flat form (l. 979–992) -/

/-- `f - Q_{M,h} + sP + ℓ` with `ℓ = q·x + c`. -/
noncomputable def uf (f : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (q : Rd d) (c : ℝ) (z : Pt d) : ℝ :=
  (f z : ℝ) - quadQ M h z + s * quadP z + (inner ℝ q (toRd z.2) + c)

/-- eq. max-flat with error `e`. -/
def UpperFlat (A : Finset (Pt d)) (η : Config d) (M : SymMat d) (h s e : ℝ) : Prop :=
  ∀ f, Subsol A η f → ∀ q c, ∀ z ∈ clos A, ∃ z' ∈ pbdry A,
    uf f M h s q c z ≤ uf f M h s q c z' + e

/-- eq. min-flat with error `e`. -/
def LowerFlat (A : Finset (Pt d)) (η : Config d) (M : SymMat d) (h s e : ℝ) : Prop :=
  ∀ f, Supersol A η f → ∀ q c, ∀ z ∈ clos A, ∃ z' ∈ pbdry A,
    uf f M h s q c z' - e ≤ uf f M h s q c z

/-- The event of Lemma one-event, parts (i) and (ii) (l. 1068–1072). -/
structure OneEvent (P : Measure (Config d)) (η : Config d) : Prop where
  upper : ∀ (M : SymMat d) (h s : ℝ), Fbar P M h < s → ∀ (W : Box d) (ε : ℝ), 0 < ε →
    ∀ᶠ R in atTop, UpperFlat (W.lattice R) η M h s (ε * R ^ 2)
  lower : ∀ (M : SymMat d) (h s : ℝ), s < Fbar P M h → ∀ (W : Box d) (ε : ℝ), 0 < ε →
    ∀ᶠ R in atTop, LowerFlat (W.lattice R) η M h s (ε * R ^ 2)

/-! ### Objects of Lemma not-both (l. 895–976) -/

/-- The cylinder `W^R` of l. 910: `-R² < t ≤ 0`, `x ∈ (-R, R]^d`. -/
def cyl (d R : ℕ) : Finset (Pt d) :=
  Finset.Ioc (-(R : ℤ) ^ 2) 0 ×ˢ
    Fintype.piFinset fun _ : Fin d => Finset.Ioc (-(R : ℤ)) (R : ℤ)

/-- The walk from `x0` which is removed when it leaves the ball of radius `ρ` around `x0`:
`killed d x0 ρ k y` is `ν(y)` of l. 950. -/
noncomputable def killed (d : ℕ) (x0 : Site d) (ρ : ℝ) : ℕ → Site d → ℝ
  | 0, y => if y = x0 then 1 else 0
  | k + 1, y =>
    if ‖toRd (y - x0)‖ ≤ ρ then
      (killed d x0 ρ k y + nbr (killed d x0 ρ k) y) / (2 * (d : ℝ) + 1)
    else 0

/-! ### Limits (l. 1106–1116) -/

/-- `w` is the limit of a subsequence of `w̄_n`. -/
def IsLimit (η : Config d) (w : ℝ × Rd d → ℝ) : Prop :=
  ∃ m : ℕ → ℕ, StrictMono m ∧ ConvergesLocally η m w

/-- `ψ` of l. 1109, with `v0 = v̄(z0)`. -/
noncomputable def psi (v0 : ℝ) (z0 : ℝ × Rd d) (q : Rd d) (M : SymMat d) (h : ℝ)
    (z : ℝ × Rd d) : ℝ :=
  v0 + inner ℝ q (z.2 - z0.2) +
    ((1 / 2) * (∑ i, ∑ j, (z.2 - z0.2) i * M.1 i j * (z.2 - z0.2) j) + h * (z.1 - z0.1))

/-- `ρ` of l. 1109. -/
noncomputable def rho (z0 z : ℝ × Rd d) : ℝ := ‖z.2 - z0.2‖ ^ 2 + |z.1 - z0.1|

/-- The assumption of Lemma limits (i). -/
def TouchBelow (v : ℝ × Rd d → ℝ) (z0 : ℝ × Rd d) (q : Rd d) (M : SymMat d) (h : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ᶠ z in 𝓝[{z | z.1 ≤ z0.1}] z0, psi (v z0) z0 q M h z - θ * rho z0 z ≤ v z

/-- The assumption of Lemma limits (ii). -/
def TouchAbove (v : ℝ × Rd d → ℝ) (z0 : ℝ × Rd d) (q : Rd d) (M : SymMat d) (h : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ᶠ z in 𝓝[{z | z.1 ≤ z0.1}] z0, v z ≤ psi (v z0) z0 q M h z + θ * rho z0 z

/-! ### Objects of Lemma good-points (l. 1232–1270) -/

/-- The square of the Euclidean distance in `ℝ × ℝ^d`. -/
noncomputable def sqd (z z' : ℝ × Rd d) : ℝ := (z.1 - z'.1) ^ 2 + ‖z.2 - z'.2‖ ^ 2

/-- `a` of eq. convolutions. -/
noncomputable def supConv (N : Set (ℝ × Rd d)) (δ : ℝ) (v : ℝ × Rd d → ℝ) (z : ℝ × Rd d) : ℝ :=
  sSup ((fun z' => v z' - sqd z' z / (2 * δ)) '' N)

/-- `b` of eq. convolutions. -/
noncomputable def infConv (N : Set (ℝ × Rd d)) (δ : ℝ) (v : ℝ × Rd d → ℝ) (z : ℝ × Rd d) : ℝ :=
  sInf ((fun z' => v z' + sqd z' z / (2 * δ)) '' N)

/-- `χ` (l. 1239). -/
noncomputable def chi (s T r : ℝ) (z : ℝ × Rd d) : ℝ :=
  s * ((‖z.2‖ ^ 2 - r ^ 2) / 2 - z.1 - 1 / (T - z.1))

/-- `Ω_τ` (l. 1235). -/
def Omg (d : ℕ) (T r τ : ℝ) : Set (ℝ × Rd d) := {z | τ < z.1 ∧ z.1 < T - τ ∧ ‖z.2‖ < r - τ}

/-- `N`, the closure of `Ω_{τ/2}` (l. 1247). -/
def Ncl (d : ℕ) (T r τ : ℝ) : Set (ℝ × Rd d) :=
  {z | τ / 2 ≤ z.1 ∧ z.1 ≤ T - τ / 2 ∧ ‖z.2‖ ≤ r - τ / 2}

/-- What Steps 1 and 2 of Lemma good-points give (l. 1233–1258). -/
structure Regularized (vbar v : ℝ × Rd d → ℝ) where
  s : ℝ
  T : ℝ
  r : ℝ
  τ : ℝ
  δ : ℝ
  m : ℝ
  z0 : ℝ × Rd d
  s_pos : 0 < s
  τ_pos : 0 < τ
  δ_pos : 0 < δ
  m_pos : 0 < m
  z0_mem : z0 ∈ Omg d T r τ
  high : m / 2 ≤ supConv (Ncl d T r τ) δ vbar z0 - infConv (Ncl d T r τ) δ v z0 + chi s T r z0
  low : ∀ z ∈ frontier (Omg d T r τ),
    supConv (Ncl d T r τ) δ vbar z - infConv (Ncl d T r τ) δ v z + chi s T r z ≤ m / 4
  near_a : ∀ z ∈ Ncl d T r τ, ∀ z' ∈ Ncl d T r τ,
    supConv (Ncl d T r τ) δ vbar z = vbar z' - sqd z' z / (2 * δ) → sqd z' z < (τ / 2) ^ 2
  near_b : ∀ z ∈ Ncl d T r τ, ∀ z' ∈ Ncl d T r τ,
    infConv (Ncl d T r τ) δ v z = v z' + sqd z' z / (2 * δ) → sqd z' z < (τ / 2) ^ 2

/-- The conclusion of Lemma good-points (l. 1224–1229). -/
def GoodPoints (vbar v : ℝ × Rd d → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ z1 ∈ Half d, ∃ z2 ∈ Half d, ∃ φ1 φ2 : ℝ × Rd d → ℝ,
    ContDiff ℝ ∞ φ1 ∧ ContDiff ℝ ∞ φ2 ∧ 0 < vbar z1 ∧
    IsLocalMax (fun y => vbar y - φ1 y) z1 ∧ IsLocalMin (fun y => v y - φ2 y) z2 ∧
    ((symHess φ2 z2).1 - (symHess φ1 z1).1 - ε • 1).PosSemidef ∧ dt φ2 z2 + ε ≤ dt φ1 z1

/-! ### The final configuration (l. 1358–1413) -/

/-- `η̄_n` (l. 1373). -/
noncomputable def etabar (η : Config d) (n : ℕ) (z : ℝ × Rd d) : ℝ := (η (latticePt d n z) : ℝ)

/-- `Δ φ + (2d+1) ∂_t φ`, the adjoint of the limit operator. -/
noncomputable def adjOp (φ : ℝ × Rd d → ℝ) (z : ℝ × Rd d) : ℝ :=
  (∑ i : Fin d, hess φ z i i) + (2 * (d : ℝ) + 1) * dt φ z

/-- A test function on `(0, ∞) × ℝ^d`. -/
structure IsTest (φ : ℝ × Rd d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Half d

/-! ### Further notation of the lemmas -/

/-- `-M`. -/
def negS (M : SymMat d) : SymMat d := ⟨-M.1, M.2.neg⟩

/-- `w_n = v_n - Φ_n` (l. 93). -/
noncomputable def wn (η : Config d) (n : ℕ) (z : Pt d) : ℝ := (odo η n z : ℝ) - PhiN n z

/-- `C₀` of eq. C0 (l. 434). -/
noncomputable def Czero (d : ℕ) (ηmin : ℤ) : ℝ := (2 * (d : ℝ) + |(ηmin : ℝ)|) / (2 * (d : ℝ) + 1)

/-- `C₀` of the proof of Lemma not-both (l. 904). -/
noncomputable def Cnb (d : ℕ) (ηmin ηmax : ℤ) (M : SymMat d) (h s0 s1 : ℝ) : ℝ :=
  2 * (d : ℝ) + |(ηmin : ℝ)| + |(ηmax : ℝ)| + |Matrix.trace M.1| + (2 * (d : ℝ) + 1) * |h| +
    (3 * (d : ℝ) + 1) * (|s0| + |s1|)

/-- `g` of Lemma heat (ii) (l. 362). -/
noncomputable def gaussG (d : ℕ) (a : Rd d) : ℝ :=
  ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) * Real.exp (-(2 * (d : ℝ) + 1) * ‖a‖ ^ 2 / 4)

/-- A box with rational corners (l. 826). -/
def Box.IsRat (W : Box d) : Prop :=
  (∃ q : ℚ, W.t0 = q) ∧ (∃ q : ℚ, W.t1 = q) ∧ (∀ i, ∃ q : ℚ, W.lo i = q) ∧
    ∀ i, ∃ q : ℚ, W.hi i = q

/-- The Euclidean scalar product of `ℝ × ℝ^d`. -/
noncomputable def dot (p z : ℝ × Rd d) : ℝ := p.1 * z.1 + inner ℝ p.2 z.2

/-- The contact set `K` of l. 1260–1263. -/
def contactSet (H : ℝ × Rd d → ℝ) (Ω : Set (ℝ × Rd d)) (κ : ℝ) : Set (ℝ × Rd d) :=
  {z | z ∈ Ω ∧ ∃ p : ℝ × Rd d, dot p p ≤ κ ^ 2 ∧ ∀ z' ∈ closure Ω, H z' ≤ H z + dot p (z' - z)}

/-- `H = a - b + χ` (l. 1258). -/
noncomputable def Regularized.H {vbar v : ℝ × Rd d → ℝ} (R : Regularized vbar v)
    (z : ℝ × Rd d) : ℝ :=
  supConv (Ncl d R.T R.r R.τ) R.δ vbar z - infConv (Ncl d R.T R.r R.τ) R.δ v z + chi R.s R.T R.r z

end DirectedSandpile
