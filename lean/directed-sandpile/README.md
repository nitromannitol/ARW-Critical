# Convergence of directed sandpiles, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/directed-sandpile-comparator.yml)

> **AI-generated text, unverified.** *Convergence of directed sandpiles.* Produced with AI agents run by A. Bou-Rabee. Version of
> 23 December 2026.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean statements
and proofs, and the Lean kernel checks every proof in this repository.

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. The text is
[in this repository](../../supplementary/abelian-sandpile/directed-limit.pdf), with its
[source](../../supplementary/abelian-sandpile/directed-limit.tex) and a
[file of AI readings](../../supplementary/abelian-sandpile/directed-limit-check.md), which is not a verification. The Lean proofs were written against the version of the source with SHA-256 starting
`d6853a2f`; the present version differs from it in one sentence of the section on provenance, which now says that
there is a Lean proof.

**The model.** Points are `(t, x)` in `ℤ × ℤ^d`. In the directed sandpile a site which holds more than `2d` chips topples: it
loses `2d + 1` chips, one goes to `(t+1, x)`, and one goes to each `(t+1, y)` with `y` a neighbour of `x`. Start from a random
background `η` and add `n` chips at the origin. The *odometer* `v_n` counts the topplings, and `s_n` is the final configuration.
Let `Φ_n` solve the same linear recursion with `n` chips and no background, `R_n = n^{1/(d+2)}`, and rescale space by `R_n` and
time by `R_n²`:

    w̄_n(t, x) = (v_n − Φ_n)(⌊R_n² t⌋, ⌊R_n x⌋) / R_n²,        s̄_n(t, x) = s_n(⌊R_n² t⌋, ⌊R_n x⌋).

`Φ` is the limit of `Φ_n / R_n²`, a multiple of the heat kernel.

## What is proved

**Hypotheses of Theorem 1.1.** `d ≥ 1`. The background is stationary and ergodic under all translations of `ℤ × ℤ^d`, and takes values in
`[ηmin, ηmax]` with `ηmax ≤ 2d − 1`. Nothing is assumed from the literature.

**Theorem 1.1.** There are a nonrandom closed monotone set `Σ̄` of pairs (symmetric matrix, number) and a nonrandom continuous
function `w̄` on `[0, ∞) × ℝ^d` without the origin, such that

1. almost surely `w̄_n → w̄` uniformly on compact subsets of this set, that is, away from the origin;
2. `w̄` is the least continuous function with `w ≥ −Φ`, with `(D²(w+Φ), ∂_t(w+Φ)) ∈ Σ̄` in the viscosity sense for `t > 0`, and
   with `liminf w ≥ 0` at the origin;
3. where `t > 0` and `w̄ + Φ > 0` the pair lies on the boundary of `Σ̄`;
4. almost surely `s̄_n → s̄` weakly-*, where `s̄ = (Δ − (2d+1)∂_t) w̄ + E η(0,0)` as distributions.

**Example 1.2** (`ηmax = 2d`). There is a periodic background in `d = 1` with values in `{0, 1, 2}`, shifted by a uniform random
vector, such that almost surely subsequential limits of `w̄_n` exist, each solves the obstacle problem of part 2, and none is the
least solution. Here part 2 is meant with the set `Σ̄` of the text, which is defined for this background too.

| Statement of the text | Lines of the source | Lean statement | Lean theorem |
|---|---|---|---|
| Theorem 1.1, with some set `Σ̄` | 122–142 | `MainTheorem` | `DirectedSandpile.mainTheorem` |
| Theorem 1.1, with the set `Σ̄` of the text | 122–142, 1057 | `MainTheoremSigma` | `DirectedSandpile.mainTheoremSigma` |
| Theorem 1.1 for a random field on any probability space | 122–142 | `MainTheoremField` | `DirectedSandpile.mainTheoremField` |
| Example 1.2 | 151–199 | `CriticalExample` | `DirectedSandpile.criticalExample` |
| The lemma on the two densities of slopes: for `s₀ < s₁`, the one at `s₁` or the dual one at `s₀` vanishes | 895–976 | (stated with the theorem) | `DirectedSandpile.notBoth` |

The statements are in [`DirectedSandpile/Statements.lean`](DirectedSandpile/Statements.lean), the theorems in
[`DirectedSandpile/Root.lean`](DirectedSandpile/Root.lean).

## The Lean statement

The main theorem, `DirectedSandpile.mainTheorem : MainTheorem`, with every definition that it uses, as in
[`DirectedSandpile/Statements.lean`](DirectedSandpile/Statements.lean). `Site d` is `Fin d → ℤ` and `unit i` is the unit vector in
direction `i`. "l." stands for lines of the source of the text. The statements with the set `Σ̄` of the text and the
example are in the same file.

```lean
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
```

## Where the Lean statements say more or less than the text

| Text | Lines | In Lean |
|---|---|---|
| The background is a random field | 62–68 | `MainTheorem` and `MainTheoremSigma` take the canonical space, so `P` is the law; `MainTheoremField` takes any space |
| (H2) has `ηmax ≤ 2d` | 67 | the bound on `ηmax` is asked where a theorem is stated, not in the structure `Hyp` |
| The sandpile lives on `t ≥ 0` | 69–82 | `v_n` and `s_n` are defined on all of `ℤ × ℤ^d`; `v_n = 0` at negative times |
| The limit `Φ` | 102–105 | `Phi` is set to 0 for `t ≤ 0` |
| Viscosity conditions | 112–119 | test functions are smooth on the open set; the matrix of second derivatives is symmetrised, which changes nothing for them |
| `s̄ ∈ L^∞` | 136–141 | `s̄` is measurable and bounded by a constant |
| The mean density `μ̄` | 739–849, 993 | `muBar` is a limsup of expected means over the boxes `(0, k²] × (0, k]^d`; the text takes the almost sure limit over any box; that the two agree is its ergodic lemma, proved in Lean (`ergodicAt_ae`) |
| The lemma on the two densities of slopes is under the standing assumptions, with `ηmax ≤ 2d` | 65–68, 895–899 | `notBoth` asks for stationarity, ergodicity and a background in `[ηmin, ηmax]`, with no upper limit on `ηmax`: it says more than the text |
| The number `F̄` | 999–1033 | `Fbar` is the infimum of the `s` with `muBar = 0`; that this is not a default value of an infimum is proved |
| Example 1.2 | 151–199 | says in addition that `Σ̄` is not everything and that convergent subsequences exist |

## Not formalized

- Convergence for `ηmax = 2d`. The text says that it is open there.
- The lemmas of the text are formalized in the forms that the theorems use. Some are narrower than in the text:
  - the contact lemma is for one box, the text allows several (lines 862–864);
  - the killed walk takes the place of the stopped walk in one estimate (about line 950);
  - the linear Dirichlet problem is shown to have a solution, and the exit estimate for the walk has `>` for `≥`;
  - one inequality of the maximum principle is stated on its own, the other forms where they are used;
  - the compactness lemmas are on compact sets away from the origin and state no modulus for the limit;
  - the lemma on good points gives smooth test functions, not polynomials;
  - in the example the comparison function is a supersolution, not a solution;
  - the event of the lemma that fixes one event of full probability keeps the flat inequalities, not the limits.
- That `(0, 0)` lies in `Σ̄` (line 1099), and the description of the boundary of `Σ̄` as `{F̄ = 0}`. Neither is used later.
- No person has compared the Lean statements with the text.

## What it rests on

Mathlib and two libraries, which Lake fetches at the commits below; this folder copies no file of them, see [`NOTICE`](NOTICE).
Theorems from the literature which the text quotes and
which are used here are proved in Lean, among them Aleksandrov's theorem on second derivatives of convex functions and the
ergodic theorem of Akcoglu and Krengel. No named hypothesis stands for any of them.

| Library | Commit |
|---|---|
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `0b1a0e62b55d` |
| [Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) | `2b5dd9ac523d` |

## Checking the proofs

- The library (75 files, 16,847 lines of Lean) has no `sorry`, and the theorems above use only the axioms
  `propext`, `Classical.choice` and `Quot.sound`.
- [`DirectedSandpileAudit/`](DirectedSandpileAudit/README.md) restates Theorem 1.1, in its three forms, and Example 1.2 with Mathlib only and proves
  them from the library; the comparator checks that the two agree.
- `python3 -I scripts/check_axioms.py` checks the axioms of every theorem and lemma of the library.
- The file [`DirectedSandpile/Tests.lean`](DirectedSandpile/Tests.lean) checks extreme cases: the hypotheses hold for every constant
  background, and no continuous function satisfies the empty constraint in the viscosity sense.
- To read what is claimed it is enough to read `Statements.lean` and the definitions it uses; it imports only Mathlib and
  the file of lattice sites of Lattice-Probability. The last theorem of the table also uses `muStarBar` of
  [`DirectedSandpile/Defs.lean`](DirectedSandpile/Defs.lean).

## Building

The toolchain is Lean `leanprover/lean4:v4.35.0-rc2` with Mathlib at commit `065356127b1d`. Lake fetches
Mathlib, Lattice-Probability and Random-Abelian-Sandpile at the commits recorded in `lake-manifest.json`.

```
lake exe cache get
lake build
./scripts/run_comparators.sh
```

## Reuse

The definitions of the model (`odo`, `T`, `final`), the walk and its estimates, the slopes and their volume, and the ergodic
lemma over parabolic boxes are stated for every `d` and can be imported on their own.

## Licence

Apache 2.0, see `LICENSE`.
