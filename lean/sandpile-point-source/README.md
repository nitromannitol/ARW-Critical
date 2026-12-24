# The point-source ball and odometer for the stochastic sandpile, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/sandpile-point-source-comparator.yml)

> **AI-generated text, unverified.** *The point-source ball and odometer for activated random walk and the stochastic
> sandpile.* [PDF](../../results/06-point-source-shape/source.pdf),
> [source](../../results/06-point-source-shape/source.tex). Produced with AI agents run by A. Bou-Rabee. Version of
> 23 December 2026.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Put `n` particles at the origin of `ℤ^d`, `d ≥ 2`. As long as some site holds at least two particles, let such a site
send two of them to random neighbours. This library proves that the set of visited sites is close to a Euclidean ball,
and that the number of jumps made from each site, after rescaling, is close to an explicit radial function. The
probability of an exception is exponentially small in `n^(1/d)`. The theorem assumes nothing beyond `d ≥ 2`.

This is one half of the main theorem of the text. The other half, on activated random walk, is proved in
[`arw-point-source`](../arw-point-source). For that model L. Levine and V. Silvestri conjectured the ball; the text
proves the same shape for the sandpile.

## The theorem

**The model.** In the stochastic sandpile on `ℤ^d`, a site with at least two particles topples. Two of its particles then
jump, each independently, to a uniformly chosen nearest neighbour. A site with at most one particle is stable.

**Directions.** The Lean statement reads the system through stacks: every site has its own independent sequence of
uniform directions, and each jump from the site uses the next one. Continuous time is not formalized.

**The critical density.** Start with independent Poisson numbers of particles, of mean `ρ`, at all sites of `ℤ^d`. The
critical density `ρ_c` is the supremum of the means `ρ` for which, almost surely, only finitely many jumps are made from
the origin.

**The point source.** Start `n` particles at the origin and let the system settle.

* `V_n` is the set made of the origin and of every site to which a particle jumps.
* `u_n(x)`, the odometer, is the number of jumps made from `x`, two for each toppling.
* `ω_d` is the volume of the unit ball of `ℝ^d`, `r = (ω_d ρ_c)^(−1/d)`, and `a_n = n^(1/d)`.

A ball of radius `a_n r` has volume `n/ρ_c`. The limit of the odometer is the function

```
F(x) = (2/ω_d) ∫_{|x|}^{r} (t^(1−d) − t r^(−d)) dt   for 0 < |x| < r,        F(x) = 0   for |x| ≥ r.
```

**Theorem 1.1 of the text, for the stochastic sandpile.** Let `d ≥ 2`. Then `0 < ρ_c ≤ 1`, and for every `n`, also
`n = 0`, almost surely `V_n` is finite and `u_n` is finite everywhere. Moreover:

* *The ball.* For every `ε` in `(0, 1)` there are `c > 0` and `C` such that for every `n ≥ 1`, with probability at least
  `1 − C e^(−c a_n)`, `V_n` contains the lattice ball of radius `a_n r (1−ε)^(1/d)` and lies in the lattice ball of
  radius `a_n r (1+ε)^(1/d)`.
* *The odometer.* For every compact `K ⊂ ℝ^d` which does not contain `0` and every `δ > 0` there are `c > 0` and `C`
  such that for every `n ≥ 1`, with probability at least `1 − C e^(−c a_n)`,
  `|n^(−2/d) u_n(⌊a_n x⌋) − F(x)| ≤ δ` for all `x` in `K`.

The two balls have volumes `(1−ε) n/ρ_c` and `(1+ε) n/ρ_c`.

## The main theorems in Lean

| Text | Lean declaration | File |
| --- | --- | --- |
| Theorem 1.1, stochastic sandpile | `SandpilePoint.mainSandpile_holds : MainSandpile` | [`SandpilePoint/Main.lean`](SandpilePoint/Main.lean) |

The statement is in [`SandpilePoint/Defs.lean`](SandpilePoint/Defs.lean):

```lean
def MainSandpile : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) (rhoCS d)
```

The definitions it uses are those of
[`ArwPoint/PointStatements.lean`](../arw-point-source/ArwPoint/PointStatements.lean) in `arw-point-source`. The model
and its critical density are:

```lean
def sTopple (ins : Site d → ℕ → Fin d × Bool) (s : (Site d → ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → ℕ) × (Site d → ℕ) :=
  let a := nbr x (ins x (s.2 x))
  let b := nbr x (ins x (s.2 x + 1))
  let η₁ := Function.update s.1 x (s.1 x - 2)
  let η₂ := Function.update η₁ a (η₁ a + 1)
  (Function.update η₂ b (η₂ b + 1), Function.update s.2 x (s.2 x + 2))

def sRun (ω : SStacks d) (l : List (Site d)) : (Site d → ℕ) × (Site d → ℕ) :=
  l.foldl (sTopple d ω.2) (ω.1, fun _ => 0)

def SLegal (V : Finset (Site d)) (ω : SStacks d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), l[k] ∈ V ∧ 2 ≤ (sRun d ω (l.take k)).1 l[k]

noncomputable def sOdoV (V : Finset (Site d)) (ω : SStacks d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : SLegal d V ω l), 2 * (l.count x : ℕ∞)

noncomputable def sOdometer (ω : SStacks d) (x : Site d) : ℕ∞ :=
  ⨆ V : Finset (Site d), sOdoV d V ω x

def sSource (n : ℕ) (ins : Site d → ℕ → Fin d × Bool) : SStacks d := (Pi.single 0 n, ins)

def sVisited (n : ℕ) (ins : Site d → ℕ → Fin d × Bool) : Set (Site d) :=
  {x | x = 0 ∨ ∃ y, ∃ k : ℕ, (k : ℕ∞) < sOdometer d (sSource d n ins) y ∧ nbr y (ins y k) = x}

def SFixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂((Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d)),
    sOdometer d ω 0 ≠ ⊤

noncomputable def rhoCS : ℝ≥0 := sSup {r | SFixates d r}
```

The two conclusions, for a visited set `V`, an odometer `u` and a density `ρ`, are:

```lean
def latticeBall (s : ℝ) : Set (Site d) := {y | ‖toE d y‖ ≤ s}

noncomputable def critRad (ρ : ℝ) : ℝ := (ballVol d * ρ) ^ (-(d : ℝ)⁻¹)

noncomputable def profile (ρ : ℝ) (x : E d) : ℝ :=
  if ‖x‖ < critRad d ρ then
    2 / ballVol d *
      ∫ t in ‖x‖..critRad d ρ, (t ^ ((1 : ℤ) - d) - t * (critRad d ρ ^ d)⁻¹)
  else 0

noncomputable def latticePt (n : ℕ) (x : E d) : Site d := fun i => ⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋

def MainFor {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (V : ℕ → Ω → Set (Site d))
    (u : ℕ → Ω → Site d → ℕ∞) (ρ : ℝ) : Prop :=
  (∀ n : ℕ, ∀ᵐ ω ∂μ, (V n ω).Finite ∧ ∀ x, u n ω x ≠ ⊤) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    μ {ω | ¬ (latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 - ε) ^ ((d : ℝ)⁻¹)) ⊆ V n ω ∧
        V n ω ⊆ latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹)))}
      ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹)))) ∧
  (∀ K : Set (E d), IsCompact K → (0 : E d) ∉ K → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      μ {ω | ∃ x ∈ K, δ < |((u n ω (latticePt d n x)).toNat : ℝ) / (n : ℝ) ^ ((2 : ℝ) / d)
          - profile d ρ x|}
        ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹))))
```

**How to read the statement.** The constants `c` and `C` may depend on everything chosen before them. The bad events are
bounded in outer measure, and no measurability is claimed. The value of `profile` at `0` has no meaning and is not used.
In Lean the supremum of an unbounded set of numbers is `0`; the conclusion `0 < rhoCS d` excludes this case.

`mainSSM_holds`, in the same file, proves the statement `MainSSM` of `arw-point-source`. That statement has the
positivity of `ρ_c` as a premise, which the proof does not use.

## All numbered results

The proof replaces the sandpile by activated random walk on special lists of instructions:

1. At every site, write a list in which the entries number 0, 3, 6, … are sleep instructions and the other entries are
   the directions of the sandpile in order. Activated random walk on these *woven lists* has the same numbers of jumps
   as the sandpile and, for `n ≥ 1`, the same visited sites.
2. The proof for activated random walk in [`arw-point-source`](../arw-point-source) is then repeated for the law of these
   lists. Their entries are independent but do not all have the same law. Where a statement of that proof asks for a
   sleep rate, it is taken equal to 1.
3. Some steps have no counterpart in that folder: a bound for a pair of neighbouring sites, and the fact that the
   directions left after the first stage of the process are fresh.

The table lists what this folder proves for the woven lists. The files have the names of the theorems, without
`_holds`.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1, stochastic sandpile | `mainSandpile_holds` | the ball and the odometer of the point source |
| Proposition 5.1 | `HighWPiece_holds` | domination by the stationary law where the odometer is large |
| used for Proposition 5.6 | `ModelFactsPiece_holds` | the facts about the model that give the growth of the odometer |
| Lemma 7.1 | `CapBalancePiece_holds`, `CapPairPiece_holds` | the mass balance before the lemma, and the bound for a pair of neighbouring sites |
| Proposition 7.2 | `DKProbPiece_holds`, `CoverPiece_holds`, `PeierlsPiece_holds`, `EmptyPathPiece_holds` | paths through empty regions |
| Lemma 8.1 | `GlobalBoundPiece_holds` | the global bound for the odometer |
| Section 8 | `ReadAzumaPiece_holds`, `GlobalNoisePiece_holds` | the noise of the jump directions |
| used for Proposition 8.2 | `BoxFinitePiece_holds` | finite sets are stabilized |
| Proposition 8.2 | `KilledBoxPiece_holds`, `KilledCompactPiece_holds`, `KilledPiece_holds` | convergence of the odometer killed outside a large box |
| finite range | `FinitePiece_holds` | the point source settles after finitely many jumps |
| Section 9 | `SmallBallPiece_holds`, `NoCrossPiece_holds`, `MainPiece_holds` | the proof of the theorem |
| not in the text in this form | `WovenMapPiece_holds`, `WovenLawPiece_holds`, `ReadBackPiece_holds`, `MainBackPiece_holds` | the sandpile as activated random walk on woven lists |
| not in the text in this form | `EntryIndepPiece_holds`, `FillFreshPiece_holds` | the law of the entries |

**Hypotheses in the table.** Each statement says that a conclusion follows from named inputs. The statements are in
[`SandpilePoint/Pieces.lean`](SandpilePoint/Pieces.lean), and [`SandpilePoint/Root.lean`](SandpilePoint/Root.lean)
supplies the inputs. `mainSandpile_holds` has no hypothesis.

**Closeness to the text.** The statements are those for the woven lists and are not those of the text word for word. For
example, Lemma 7.1 is stated here for every positive truncation, and in the text for even ones.

**Results used from other folders.** The other statements which the proof uses are theorems of the required libraries.
Among them are the concentration of the density of the driven sandpile, and its identity with `ρ_c`.

## Scope

* **Activity above `ρ_c` is not proved here.** `ρ_c` is defined as a supremum. The statement does not say that for
  Poisson means above it the sandpile makes infinitely many jumps from the origin.
* **No process in continuous time.** That `rhoCS` is the threshold of fixation of the continuous-time sandpile is not
  formalized.
* **The identity of `ρ_c` with the density of the driven sandpile** is not part of the statement here. It is
  `identSSM_holds` of [`critical-densities`](../critical-densities).
* **The positivity of `ρ_c`** is taken from the literature in the text. Here it follows from the lower bound
  `strictTwo_holds` of [`critical-densities`](../critical-densities).
* **Dimension one** is not covered.
* **No rate** better than `exp(−c n^(1/d))` is proved, and no values of `c` and `C` are given.
* **No person has checked the text**, and no person has compared the Lean statements with the text or with the
  literature.

The literature for the theorem, and for the facts used about it, is given in the README of
[`arw-point-source`](../arw-point-source#literature) and in the text.

## Checking the proofs

* The library has no `sorry`, and its theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
* The CI workflow scans the sources for forbidden tokens, builds the library, and checks the axioms of every theorem.
* [`SandpilePointAudit/`](SandpilePointAudit/README.md) restates the theorem using only Mathlib. Its `Challenge.lean`
  contains the one intentional `sorry`. The second workflow checks with
  [leanprover/comparator](https://github.com/leanprover/comparator) that the library proves the restated theorem.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build SandpilePoint
python3 -I scripts/check_axioms.py
python3 -I scripts/check_pair.py
lake build SandpilePointAudit
./scripts/run_comparators.sh
```

The folder requires [`critical-densities`](../critical-densities) by path. That library requires
[`arw-point-source`](../arw-point-source), [`arw-thermodynamic`](../arw-thermodynamic), [`arw-stacks`](../arw-stacks),
[`arw-density`](../arw-density), [`arw-monotonicity`](../arw-monotonicity) and [`arw-paired-d1`](../arw-paired-d1).

## Repository layout

| Path | Contents |
| --- | --- |
| `SandpilePoint/Defs.lean` | the woven lists and the statement of the theorem |
| `SandpilePoint/Pieces.lean` | the statements of the steps |
| `SandpilePoint/Root.lean` | how the steps give the theorem |
| `SandpilePoint/Main.lean` | the theorem |
| `SandpilePoint/` | the proofs of the steps |
| `SandpilePointAudit/` | the theorem restated using only Mathlib |
| `scripts/` | the checks that the workflows run |

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel. No person has read the argument. Details are in
[`formalization.yaml`](formalization.yaml).

## Authors and citation

The author of the Lean formalization is Ahmed Bou-Rabee; see [`CITATION.cff`](CITATION.cff). The text it follows is
AI-generated and is cited as in the notice at the top.

## License

Apache 2.0, see [`LICENSE`](LICENSE). [`NOTICE`](NOTICE) says what is taken from other folders.
