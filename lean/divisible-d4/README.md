# The divisible sandpile in dimension four at diffusive times

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4.yml) [![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4-comparator.yml)

A formalization in Lean 4 with Mathlib. Author of the Lean code: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *The diffusive limit of the divisible sandpile in dimension four.*
> Produced with AI agents run by A. Bou-Rabee. Version of 20 December 2026.
> [PDF](../../supplementary/abelian-sandpile/d4-diffusive.pdf) ·
> [source](../../supplementary/abelian-sandpile/d4-diffusive.tex) ·
> [reports of AI readers](../../supplementary/abelian-sandpile/d4-diffusive-check.md)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Line numbers below are lines of the source. The Lean was written against the version with SHA-256
`8a8e4ad15a65011bf6880c4229e3d60afc8a1bb9ea6ba1d72546bbb58c1ee5e3`. The present source differs from it only in line
2028, in the last section, which now says that Theorem 1 has a Lean proof and that the further conclusions have none.

## The model

Each site of `ℤ⁴` holds a mass `σ(x) = 1 + 8ζ(x)`, where the `ζ(x)` are independent Gaussian variables `N(0, ν²)`. In
one step of *parallel toppling* every site with mass above 1 keeps 1 and sends the excess in equal parts to its eight
neighbours. The *odometer* `u_j(x)` is the total that `x` has sent to each neighbour in the first `j` steps. With `P`
the average over the eight neighbours, `u_0 = 0` and `u_{j+1} = (ζ + P u_j)₊`.

## The question

A. Bou-Rabee and C. Panagiotis, *Quantitative explosion and percolation of the divisible sandpile*
([arXiv:2609.02829](https://arxiv.org/abs/2609.02829), numbering of version 1), Problem 1.5, asks about the
fluctuations of the odometer at diffusive times in dimension four. The text, and the theorem here, treat Gaussian
masses.

## The theorem

Look at the odometer after `⌊TN²⌋` steps, subtract its mean, and view it on the lattice of mesh `1/N`. As `N → ∞` this
random function converges in law to a random distribution. The limit is built from a log-correlated Gaussian field, an
independent continuous Gaussian field and a heat equation whose source is a random measure made from them.

In the notation of Theorem 1 of the text (lines 79–141): put `ν_* = π/√8`. For every `ν > 0`, `T > 0`, `s > 0` and every
bounded smooth domain `U` of `ℝ⁴`, as `N → ∞` through the real numbers,

```
(u_{⌊TN²⌋} − E u_{⌊TN²⌋}(0))^{(N)}   →   (ν/ν_*) (W(T) − E W(T) − 𝒳 − F)     in law in H^{-s}(U).
```

Here `g^{(N)}(z) = g(⌊Nz⌋)`; `𝒳` is the limit of a family of Gaussian fields `X_l`; `F` is an independent continuous
Gaussian field with `F(0) = 0`; and `W(T)` is the limit, first in `b → ∞` and then in `A → ∞`, of solutions of heat
equations with an exponential reaction against measures `D_b` built from the fields `X_l`. The law of the limit does not
depend on the function `χ` that is used to build the fields.

## The statement in Lean

It is `D4.main_theorem : MainTheorem`, proved in [`D4/Main.lean`](D4/Main.lean). Nothing is assumed from the
literature. From [`D4/Statements.lean`](D4/Statements.lean):

```lean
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
```

The names in these two blocks mean the following.

| Name | Meaning |
| --- | --- |
| `Admissible χ` | `χ` is a nonzero, even, nonnegative Schwartz function on `ℝ` whose Fourier transform has compact support (lines 93–96) |
| `IsInput χ P X F` | on the probability space `(Ω, P)`, `X` and `F` are independent continuous centred Gaussian fields with the covariances of lines 101–115, and `F(0) = 0` |
| `IsConstruction P X F Xlim D v W` | `Xlim` is the limit of `X_l` in `L²` on every test function; `D b` is the measure `D_b`; `v b A` is the unique solution `w_{b,A} + A` of the heat equation, with values in `[0, ∞]`; and `W` is the limit of lines 133–139, increasing in `b`, decreasing in `A`, in `L¹` on compact sets |
| `limitPairing P F Xlim W T φ` | `W(T) − E W(T) − 𝒳 − F` tested against `φ` |
| `massesLaw ν` | the law of the masses `σ = 1 + 8ζ` |
| `latticeField hs hU ν T N` | the centred odometer at time `⌊TN²⌋` on the mesh `1/N`, as an element of the dual of `H_0^s(U)` |
| `IsSmoothDomain U` | `U` is a nonempty bounded open set whose boundary is locally the graph of a smooth function |

There are such domains: that the open unit ball is one is `D4.isSmoothDomain_ball`, in [`D4/Examples/Ball.lean`](D4/Examples/Ball.lean).

The odometer, its mean, the space `H^{-s}(U)`, the heat kernel and the notion of a domain are those of the library
[Divisible-Sandpile-Percolation](https://github.com/nitromannitol/Divisible-Sandpile-Percolation) and of
Lattice-Probability, which it uses. The theorem is stated again with Mathlib alone in [`D4Audit/Challenge.lean`](D4Audit/Challenge.lean); see [`D4Audit/`](D4Audit/README.md).

## Where the Lean statements say more or less than the text

| Text | Lines | In Lean |
| --- | --- | --- |
| A bounded smooth domain | 75–76 | the domain is not asked to be connected, which says a little more |
| The space which carries the fields | 101–116 | any probability space whose underlying type is in the lowest universe of Lean |
| The cutoffs `b` and `A` | 133–140 | only integers `b ≥ 1` and `A ≥ 0`; the text notes that these suffice |
| `κ`, defined with `e^{ix·ξ}` | 98–100 | the integral is written with `cos`; the weight is even, so it is the same function |
| The measures `D_b` | 118–124 | `IsBarrierMeasure` asks also that `D_b` be a measurable function on the whole probability space |

## How the proof differs from the text

The proof follows the sections of the text: the Gaussian representation by scales, the sites below a barrier, the
rewards seen by a walk, the heat equation with a measure as source, the charge of a finite group of sites, the passage
to the heat equation and the removal of the cutoffs. Several lemmas and propositions are proved in other forms than the
text states, in general narrower ones.

* Intermediate limits are taken in `L¹` on a coupling, not in law.
* The evolution under a default (the proposition at line 1133) is stated for a default that may be random.
* The law is carried from one probability space to another before the limits in `b` and `A`, so that the right side can
  be built on every space.
* The measures `D_b` and their properties are stated for integer `b` only.
* The logarithmic growth of the pinned field is shown almost surely.
* The representation of the odometer by the scale fields is stated at one time.
* The limits of the tagged charges are not stated, and no minimizer is stated for the finite charge problem.
* The formula for `J_1` (lines 1076–1083) is not stated; nothing uses it.

No person has compared the Lean statements with the text.

## What is not proved here

The further conclusions of the text, stated after Theorem 1 (lines 143–157), and their proofs:

* the expansion of the mean, `E u_j(0) = (ν/ν_*)(log j − ¾ log log j + C_lat + o(1))`, with the formula for `C_lat`
  (lines 1537–1539), the increment of the mean (lines 1540–1545) and the scaling of `E W(T)` in `T` (lines 1546–1547);
* that the limit is a function of the white noise `(8ν_*)^{-1} Δ(𝒳 + F)` and is not Gaussian on any nonzero
  nonnegative test function;
* the convergence in mean square in the coupling given by that white noise, uniformly on compact intervals of positive
  times, after linear interpolation in time;
* the regimes `j/N² → ∞`, the membrane limit modulo constants, the fluctuations at one point and on shrinking test
  functions, the concentration bound for `u_j(x)` and the convergence of `u_j(0)/E u_j(0)` to one (lines 1774–2019).

Only Gaussian masses are treated.

## Where to read

| File | Contents |
| --- | --- |
| [`D4/Statements.lean`](D4/Statements.lean) | the objects of the theorem and `MainTheorem` |
| [`D4/Main.lean`](D4/Main.lean) | `D4.main_theorem` |
| [`D4/Root.lean`](D4/Root.lean), [`D4/Construction.lean`](D4/Construction.lean) | how it follows from the intermediate statements |
| [`D4/Pieces/`](D4/Pieces) | the intermediate statements |
| [`D4/Proofs/`](D4/Proofs) | their proofs |
| [`D4Audit/`](D4Audit/README.md) | the statement restated on Mathlib alone, and the comparator setup |

The libraries used are Mathlib and
[Divisible-Sandpile-Percolation](https://github.com/nitromannitol/Divisible-Sandpile-Percolation) at commit
`db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c`, which itself uses
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability). See [`NOTICE`](NOTICE.md).

## How this was made

AI agents directed by Ahmed Bou-Rabee wrote the text, the Lean statements and the Lean proofs, using models from
OpenAI (the text) and from Anthropic (the Lean code). The statements were written from a fixed version of the source and
compared with it by other AI agents before the proofs were begun. The Lean kernel checks the proofs; it does not check
that the statements say what the text says.

## Build

The toolchain is Lean `leanprover/lean4:v4.35.0-rc2` with Mathlib at commit `065356127b1d`.

```
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

`D4/` has no `sorry`, and every declaration in it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
`lake build D4Audit.Axioms` prints the axioms of `D4.main_theorem`. The only `sorry` of the folder is the intentional one in
`D4Audit/Challenge.lean`.

## Licence

Apache 2.0, see [`LICENSE`](LICENSE).
