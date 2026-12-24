/-
Inner statements of the proof of the shape of the point source: compactness (`l:compact`), the
limit equation (`p:pde`), the absence of bounded quadratic odometers (`p:grow`), confinement in
empty regions (`p:empty_path`) and the convergence of the killed odometer (`p:killed_conv`).

Definitions and `def ... : Prop` only; the proofs, for activated random walk, are in other files.
The decoupling proposition `p:test` is `ArwStacks.TestARW`, `ArwStacks.TestSSM` of the shared part.

Line numbers "l." are those of results/06-point-source-shape/source.tex at commit 3a349ca743da.

Where the statements differ from the text:
* both models are one structure `Model`; each statement is for a model and is read for `arwModel`
  and `ssmModel`;
* the density is not named: it is a number `ρ` with a hypothesis, `0 < ρ` where the text uses
  positivity, and `Concentrates` where the text uses the stationary density;
* in `Pde` the equation holds in the distributional sense only (the text adds "and almost
  everywhere"), and the conditions `(T3)`, `(T4)`, `(T5)` are asked for the given tuples only, so
  the statement says more than the text;
* in `(T1)` any constant is allowed for a sequence, where the text has the constant `C(d, A, M)`
  of `l:dir_lp`, so `Compact` and `Pde` say more than the text;
* rational box partitions are the grids of mesh `1/n`;
* `H` in `EmptyPath` is a natural number;
* `Pde` also gives the equation with the limit density `ηb` on the right (the display `e:dist_pde`
  of the proof of `p:pde`): the proof of `p:killed_conv` needs it to know that `ηb = 0` where
  `U = 0`, which the two other conclusions do not say.
-/
import ArwPoint.PointStatements
import Mathlib.Analysis.InnerProductSpace.Laplacian

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-! ### The two models as one (l.275-297, l.691-719) -/

/-- What the statements below use of a model: independent instruction lists at the sites of `ℤ^d`,
the `k`-th jump direction of a site, stabilization of a finite set, and the law of the bits of the
stacks on finite sets. -/
structure Model (d : ℕ) where
  /-- The instruction list of one site. -/
  α : Type
  [mα : MeasurableSpace α]
  μ : Measure (Site d → α)
  /-- The direction of the `k`-th jump from `y`, counted from `0`. -/
  arrow : (Site d → α) → Site d → ℕ → Fin d × Bool
  /-- The number of jumps from `x` when `Q` is stabilized with `h` particles. -/
  jumps : Finset (Site d) → (Site d → ℕ) → (Site d → α) → Site d → ℕ∞
  /-- Whether `x` holds a particle after `Q` is stabilized. -/
  occ : Finset (Site d) → (Site d → ℕ) → (Site d → α) → Site d → Bool
  nu : ∀ V : Finset (Site d), Measure (Bits V)

attribute [instance] Model.mα

/-- Particles arriving at `x` from the sites of `F`, when `u y` jumps are made from each `y`. -/
def arrivals {d : ℕ} (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ) (F : Finset (Site d))
    (x : Site d) : ℕ :=
  ∑ y ∈ F, ((Finset.range (u y)).filter fun k => nbr y (a y k) = x).card

/-- Activated random walk. The `k`-th jump direction is read from the `k`-th instruction which is
not a sleep attempt. -/
noncomputable def arwModel (d : ℕ) [NeZero d] (lam : ℝ) : Model d where
  α := ℕ → Instr d
  μ := instrMeasure d lam
  arrow ω y k := (ω y (Nat.nth (fun j => ω y j ≠ none) k)).getD (0, true)
  jumps Q h ω x :=
    if odoV d Q (h, ω) x = ⊤ then ⊤
    else (jumpsOut d (h, ω) x (odoV d Q (h, ω) x).toNat : ℕ∞)
  occ Q h ω x := finalOcc d Q (h, ω) x
  nu _ := iidBits fun _ => lam / (1 + lam)

/-- The stochastic sandpile, all parities `0`. -/
noncomputable def ssmModel (d : ℕ) : Model d where
  α := ℕ → Fin d × Bool
  μ := arrowMeasure d
  arrow ω y k := ω y k
  jumps Q h ω x := sOdoV d Q (h, ω) x
  occ Q h ω x := decide (x ∈ Q ∧
    h x + arrivals ω (fun y => (sOdoV d Q (h, ω) y).toNat) (Finset.univ.image (nbr x)) x
      - (sOdoV d Q (h, ω) x).toNat = 1)
  nu _ := parityBits

/-! ### Tuples with (L1)-(L3) (l.695-719) -/

variable {d : ℕ}

/-- The cube of radius `L` about `x` in the maximum norm: `B_L(x)`. -/
def nbox (x : Site d) (L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (x i - L) (x i + L)

/-- A lattice cube of side length at least `1`. -/
def IsCube (Q : Finset (Site d)) : Prop :=
  ∃ (z : Site d) (m : ℕ), 1 ≤ m ∧ Q = ArwDensity.shift d z (cube d m)

/-- The data `(V, S, u, η)`. `S = ∅` stands for `q = 0`. -/
structure Tuple (d : ℕ) where
  V : Set (Site d)
  S : Finset (Site d)
  u : Site d → ℕ
  η : Site d → Bool

/-- `ν = ν₀ + 2 1_S`. -/
def input (ν0 : Site d → ℕ) (S : Finset (Site d)) (x : Site d) : ℕ :=
  ν0 x + if x ∈ S then 2 else 0

/-- `E_{y,e}(ℓ)`. -/
noncomputable def disc (a : Site d → ℕ → Fin d × Bool) (y : Site d) (e : Fin d × Bool) (l : ℕ) : ℝ :=
  (((Finset.range l).filter fun k => a y k = e).card : ℝ) - (l : ℝ) / (2 * d)

/-- `(Div E)(x)`: the sum over `y + e = x`. -/
noncomputable def divE (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ) (x : Site d) : ℝ :=
  ∑ e : Fin d × Bool, disc a (nbr x (e.1, !e.2)) e (u (nbr x (e.1, !e.2)))

/-- `L u = u - P u`. -/
noncomputable def lap (u : Site d → ℕ) (x : Site d) : ℝ :=
  (u x : ℝ) - (∑ e : Fin d × Bool, (u (nbr x e) : ℝ)) / (2 * d)

/-- (L1), (L2), (L3) on `B_N` with bound `M` at scale `R`; `N` is `⌈A R⌉`. -/
structure Stabilizes (m : Model d) (N : ℕ) (M : ℝ) (R : ℕ) (ν0 : Site d → ℕ) (ω : Site d → m.α)
    (t : Tuple d) : Prop where
  domain : (∃ Q : Finset (Site d), IsCube Q ∧ t.V = ↑Q) ∨ t.V = Set.univ
  seed : t.S = ∅ ∨ IsCube t.S
  vanish : ∀ x ∉ t.V, t.u x = 0
  cap : ∀ x ∈ nbox (0 : Site d) (N + 1), (t.u x : ℝ) ≤ M * (R : ℝ) ^ 2
  balance : ∀ x ∈ nbox (0 : Site d) (N - 1), x ∈ t.V →
    lap t.u x = (input ν0 t.S x : ℝ) - (if t.η x then 1 else 0) + divE (m.arrow ω) t.u x
  stab : ∀ Q : Finset (Site d), IsCube Q → (Q : Set (Site d)) ⊆ t.V →
    Q ⊆ nbox (0 : Site d) (N - 1) → ∀ x ∈ Q,
      let h : Site d → ℕ := fun z => input ν0 t.S z +
        arrivals (m.arrow ω) t.u ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z
      (t.u x : ℕ∞) = m.jumps Q h ω x ∧ t.η x = m.occ Q h ω x

/-! ### The conditions (T1)-(T5) (l.791-822) and rescaling -/

/-- The point `y / R`. -/
noncomputable def scaled (R : ℕ) (y : Site d) : E d := WithLp.toLp 2 fun i => (y i : ℝ) / R

/-- The open cube `(-A, A)^d`. -/
def openCube (d : ℕ) (A : ℝ) : Set (E d) := {x | ∀ i, |x i| < A}

/-- A test function on `(-A, A)^d`. -/
def IsTest (A : ℝ) (φ : E d → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ openCube d A

/-- Multilinear interpolation of `u` from `R⁻¹ ℤ^d`. -/
noncomputable def interp (u : Site d → ℝ) (R : ℕ) (x : E d) : ℝ :=
  ∑ σ : Fin d → Bool,
    (∏ i, if σ i then Int.fract ((R : ℝ) * x i) else 1 - Int.fract ((R : ℝ) * x i)) *
      u fun i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0

/-- `Φ_y`. -/
noncomputable def phiDir (a : Site d → ℕ → Fin d × Bool) (M : ℝ) (R : ℕ) (y : Site d) : ℝ :=
  (⨆ (e : Fin d × Bool) (l : Fin (⌊M * (R : ℝ) ^ 2⌋₊ + 1)), |disc a y e l|) / R

/-- (T1) with constant `C1`. -/
def T1 (a : Site d → ℕ → Fin d × Bool) (N : ℕ) (M : ℝ) (R : ℕ) (C1 : ℝ) : Prop :=
  ∑ y ∈ nbox (0 : Site d) (N + 1), phiDir a M R y ^ (2 * d) ≤ C1 * (R : ℝ) ^ d

/-- (T2) for one `δ`. -/
def T2 (N R : ℕ) (p δ : ℝ) (ν0 : Site d → ℕ) : Prop :=
  ∀ x, |pot d (nbox (0 : Site d) N) (fun z => (ν0 z : ℝ) - p) x| ≤ δ * (R : ℝ) ^ 2

/-- The step profile `m_y`: the level of the cell of side `1/n` which contains `y / R`. -/
noncomputable def stepLevel (n : ℕ) (lev : Site d → ℚ) (R : ℕ) (y : Site d) : ℕ :=
  ⌊(lev (fun i => ⌊(n : ℝ) * (y i : ℝ) / R⌋) : ℝ) * (R : ℝ) ^ 2⌋₊

/-- The sum in (T3). -/
noncomputable def stepSum (a : Site d → ℕ → Fin d × Bool) (N R : ℕ) (m : Site d → ℕ)
    (φ : E d → ℝ) : ℝ :=
  (∑ y ∈ nbox (0 : Site d) N, ∑ e : Fin d × Bool,
    disc a y e (m y) * (φ (scaled R (nbr y e)) - φ (scaled R y))) / (R : ℝ) ^ d

/-- `Ψ_{y,h}`. -/
noncomputable def psiDir (a : Site d → ℕ → Fin d × Bool) (M h : ℝ) (R m : ℕ) (y : Site d) : ℝ :=
  (⨆ (e : Fin d × Bool)
      (l : {l : ℕ // (l : ℝ) ≤ M * (R : ℝ) ^ 2 ∧ |(l : ℝ) - m| ≤ h * (R : ℝ) ^ 2}),
    |disc a y e l - disc a y e m|) / R

/-- (T5) for `b`, `γ`, `α` and the given `u`, `η`, `V`. -/
def T5 (N R : ℕ) (b γ α ρ : ℝ) (t : Tuple d) : Prop :=
  let s : ℕ := ⌊(α * R) ^ ((d : ℝ)⁻¹)⌋₊
  ∀ z : Site d,
    let Q := ArwDensity.shift d (fun i => (s : ℤ) * z i) (cube d s)
    (∀ x ∈ Q, x ∈ nbox (0 : Site d) N ∧ ∀ e, nbr x e ∈ nbox (0 : Site d) N) →
    (Q : Set (Site d)) ⊆ t.V → (∀ x ∈ Q, b * (R : ℝ) ^ 2 ≤ t.u x) →
    |(∑ x ∈ Q, (if t.η x then (1 : ℝ) else 0)) / Q.card - ρ| ≤ γ

/-! ### `l:compact` (l.825-851) -/

/-- The data of a sequence of tuples at scales `R k → ∞`. -/
structure Seq (m : Model d) where
  R : ℕ → ℕ
  ν0 : ℕ → Site d → ℕ
  ω : ℕ → Site d → m.α
  t : ℕ → Tuple d

/-- (L1)-(L3) at every index, (T1) with some constant and (T2) eventually. -/
def Seq.Basic {m : Model d} (s : Seq m) (A M p : ℝ) : Prop :=
  Tendsto s.R atTop atTop ∧ (∀ k, 1 ≤ s.R k) ∧
  (∀ k, Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) ∧
  (∃ C1 : ℝ, ∀ᶠ k in atTop, T1 (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ M (s.R k) C1) ∧
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, T2 ⌈A * s.R k⌉₊ (s.R k) p δ (s.ν0 k)

/-- `R^{-2} u_k`, interpolated. -/
noncomputable def Seq.U {m : Model d} (s : Seq m) (k : ℕ) (x : E d) : ℝ :=
  interp (fun z => ((s.t k).u z : ℝ)) (s.R k) x / (s.R k : ℝ) ^ 2

/-- Lemma `compact`: every subsequence has a further one along which the rescaled odometers
converge locally uniformly to a continuous function with values in `[0, M]` which vanishes at every
limit of points outside the domains. -/
def Compact (m : Model d) : Prop :=
  ∀ A M p : ℝ, 0 < A → 1 ≤ M → 0 ≤ p → ∀ s : Seq m, s.Basic A M p →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U : E d → ℝ,
      TendstoLocallyUniformlyOn (fun k => s.U (φ (ψ k))) U atTop (openCube d A) ∧
      ContinuousOn U (openCube d A) ∧ (∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M) ∧
      ∀ x ∈ openCube d A, (∃ z : ℕ → Site d, (∀ k, z k ∉ (s.t (φ (ψ k))).V) ∧
        Tendsto (fun k => scaled (s.R (φ (ψ k))) (z k)) atTop (𝓝 x)) → U x = 0

/-! ### `p:pde` (l.857-872) -/

/-- The scaled faces of the sets `W k` converge to `lo`, `hi`. All of `W k` are `ℤ^d`, or all of
them are cubes. -/
def FacesTo (W : ℕ → Set (Site d)) (R : ℕ → ℕ) (lo hi : Fin d → EReal) : Prop :=
  ((∀ k, W k = Set.univ) ∧ (∀ i, lo i = ⊥) ∧ ∀ i, hi i = ⊤) ∨
  ∃ (z : ℕ → Site d) (n : ℕ → ℕ),
    (∀ k, 1 ≤ n k ∧ W k = ↑(ArwDensity.shift d (z k) (cube d (n k)))) ∧
    ∀ i, Tendsto (fun k => ((((z k i : ℝ)) / R k : ℝ) : EReal)) atTop (𝓝 (lo i)) ∧
      Tendsto (fun k => ((((z k i : ℝ) + n k) / R k : ℝ) : EReal)) atTop (𝓝 (hi i))

/-- The open box with faces `lo`, `hi`. -/
def limitBox (lo hi : Fin d → EReal) : Set (E d) :=
  {x | ∀ i, lo i < ((x i : ℝ) : EReal) ∧ ((x i : ℝ) : EReal) < hi i}

/-- Proposition `pde`. `D` is the countable set of test functions of (T3): it is dense in `C^1`
with supports in one compact set, and the sequences are asked to satisfy (T3) for it. -/
def Pde (m : Model d) : Prop :=
  ∀ A M p ρ : ℝ, 0 < A → 1 ≤ M → 0 ≤ p →
  ∃ D : Set (E d → ℝ), D.Countable ∧ (∀ φ ∈ D, IsTest A φ) ∧
    (∀ φ : E d → ℝ, IsTest A φ → ∃ K : Set (E d), IsCompact K ∧ K ⊆ openCube d A ∧
      ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ D, tsupport ψ ⊆ K ∧ tsupport φ ⊆ K ∧
        ∀ x, |φ x - ψ x| ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε) ∧
  ∀ C6 : ℝ, ∀ s : Seq m, s.Basic A M p →
    -- (T3)
    (∀ n : ℕ, 1 ≤ n → ∀ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) →
      ∀ φ ∈ D, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        |stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (stepLevel n lev (s.R k)) φ| ≤ δ) →
    -- (T4)
    (∀ n : ℕ, 1 ≤ n → ∀ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) →
      ∀ h : ℚ, 0 < h → ∀ᶠ k in atTop,
        ∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
          psiDir (m.arrow (s.ω k)) M h (s.R k) (stepLevel n lev (s.R k) y) y
          ≤ C6 * Real.sqrt h * (s.R k : ℝ) ^ d) →
    -- (T5)
    (∀ b γ : ℚ, 0 < b → 0 < γ → ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop,
      T5 ⌈A * s.R k⌉₊ (s.R k) b γ (1 / (j + 1)) ρ (s.t k)) →
    -- the limits along which the statement is made
    ∀ U : E d → ℝ, TendstoLocallyUniformlyOn s.U U atTop (openCube d A) →
      ContinuousOn U (openCube d A) →
    ∀ lo hi : Fin d → EReal, FacesTo (fun k => (s.t k).V) s.R lo hi →
    ∀ qs : E d → ℝ,
      (((∀ k, (s.t k).S = ∅) ∧ qs = 0) ∨
        ∃ lo' hi' : Fin d → EReal, FacesTo (fun k => ↑(s.t k).S) s.R lo' hi' ∧
          qs = (limitBox lo' hi').indicator fun _ => 2) →
    ∀ ηb : E d → ℝ, Measurable ηb → (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) →
      (∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ openCube d A →
        Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
            (if (s.t k).η y then (1 : ℝ) else 0) * φ (scaled (s.R k) y)) / (s.R k : ℝ) ^ d)
          atTop (𝓝 (∫ x, ηb x * φ x))) →
    let Ω := openCube d A ∩ limitBox lo hi
    (∀ x ∈ openCube d A, x ∉ Ω → U x = 0) ∧
    (∀ᵐ x : E d, x ∈ openCube d A → 0 < U x → ηb x = ρ) ∧
    -- `e:dist_pde`
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p + qs x - ηb x) * φ x) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p + qs x - ρ) * (if 0 < U x then 1 else 0) * φ x

/-! ### `p:grow` (l.904-917) -/

/-- The Poisson field and the instruction lists. -/
noncomputable def poissonInput (m : Model d) (p : ℝ≥0) : Measure ((Site d → ℕ) × (Site d → m.α)) :=
  (Measure.infinitePi fun _ : Site d => poissonMeasure p).prod m.μ

/-- `E` depends only on the data in `B`. -/
def LocalOn (m : Model d) (B : Finset (Site d)) (E : Set ((Site d → ℕ) × (Site d → m.α))) : Prop :=
  ∀ ω ω' : (Site d → ℕ) × (Site d → m.α), (∀ y ∈ B, ω.1 y = ω'.1 y ∧ ω.2 y = ω'.2 y) →
    (ω ∈ E ↔ ω' ∈ E)

/-- Proposition `grow` for the density `ρ`. -/
def GrowFor (m : Model d) (ρ : ℝ) : Prop :=
  ∀ p : ℝ≥0, (p : ℝ) ≠ ρ → ∀ M : ℝ, 1 ≤ M →
    ∃ A : ℕ, 2 ≤ A ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R →
      ∃ B : Set ((Site d → ℕ) × (Site d → m.α)),
        MeasurableSet B ∧ LocalOn m (nbox (0 : Site d) (A * R + 1)) B ∧
        poissonInput m p B ≤ ENNReal.ofReal (C * Real.exp (-c * R)) ∧
        ∀ ω ∉ B, ∀ t : Tuple d, Stabilizes m (A * R) M R ω.1 ω.2 t → (R : ℝ) ^ 2 ≤ t.u 0 →
          ((p : ℝ) < ρ → t.S = ∅ → False) ∧
          (ρ < p → ↑(nbox (0 : Site d) (A * R)) ⊆ t.V → False)

def Grow [NeZero d] (m : Model d) : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates d m.nu ρ → GrowFor m ρ

/-! ### `p:empty_path` (l.1025-1034) -/

/-- The jumps from `x` when a finite or infinite set `V` is stabilized. -/
noncomputable def odoIn (m : Model d) (V : Set (Site d)) (h : Site d → ℕ) (ω : Site d → m.α)
    (x : Site d) : ℕ∞ :=
  ⨆ (Q : Finset (Site d)) (_ : (Q : Set (Site d)) ⊆ V), m.jumps Q h ω x

/-- `N_H(Γ)`. -/
def nearPath (H : ℕ) (Γ : List (Site d)) : Set (Site d) := {y | ∃ x ∈ Γ, y ∈ nbox x H}

/-- The instruction lists permit a long path of departures through an empty region with small
odometer. -/
def LongEmptyPath (m : Model d) (θ : ℝ) (H l : ℕ) (x0 : Site d) (ω : Site d → m.α) : Prop :=
  ∃ (V : Set (Site d)) (h : Site d → ℕ) (Γ : List (Site d)) (xe : Site d),
    Γ.IsChain Adj ∧ Γ.head? = some x0 ∧ Γ.getLast? = some xe ∧
    (∃ i, (l : ℤ) ≤ |xe i - x0 i|) ∧
    (∀ x ∈ Γ, 1 ≤ odoIn m V h ω x) ∧
    (∀ y ∈ nearPath H Γ, y ∈ V ∧ h y = 0) ∧
    ∀ y ∈ nearPath H Γ, odoIn m V h ω y ≤ (⌊θ * (H : ℝ) ^ 2⌋₊ : ℕ∞)

/-- Proposition `empty_path`. The probability is an outer measure. -/
def EmptyPathFor (m : Model d) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∃ c : ℝ, 0 < c ∧ ∃ H0 : ℕ, 1 ≤ H0 ∧ ∃ C : ℝ,
    ∀ H : ℕ, H0 ≤ H → ∀ l : ℕ, 1 ≤ l → ∀ x0 : Site d,
      m.μ {ω | LongEmptyPath m θ H l x0 ω} ≤ ENNReal.ofReal (C * Real.exp (-c * l))

def EmptyPath [NeZero d] (m : Model d) : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d m.nu ρ → EmptyPathFor m

/-! ### `p:killed_conv` (l.1117-1122) -/

/-- Proposition `killed_conv` for the density `ρ`: `n` particles at the origin, killed outside
`B_{K R}` with `R = ⌊n^(1/d)⌋`. -/
def KilledConvFor (m : Model d) (ρ : ℝ) : Prop :=
  ∀ K : ℕ, 2 * critRad d ρ + 4 < K →
  ∀ Ks : Set (E d), IsCompact Ks → (0 : E d) ∉ Ks → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      let R : ℕ := ⌊(n : ℝ) ^ ((d : ℝ)⁻¹)⌋₊
      m.μ {ω | ∃ x ∈ Ks, δ <
          |interp (fun z => ((m.jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ω z).toNat : ℝ)) R x
              / (R : ℝ) ^ 2 - profile d ρ x|}
        ≤ ENNReal.ofReal (C * Real.exp (-c * R))

def KilledConv [NeZero d] (m : Model d) : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d m.nu ρ → KilledConvFor m ρ

/-! ### The list, for both models -/

def InnerAll [NeZero d] (m : Model d) : Prop :=
  Compact m ∧ Pde m ∧ Grow m ∧ EmptyPath m ∧ KilledConv m

def InnerARW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → InnerAll (arwModel d lam)

def InnerSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → InnerAll (ssmModel d)

end ArwPoint
