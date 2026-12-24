# The divisible sandpile in dimension four at diffusive times

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/divisible-d4-comparator.yml)

A formalization in Lean 4 with Mathlib. Author of the Lean code: Ahmed Bou-Rabee.

> **AI-generated text, unverified.** *The diffusive limit of the divisible sandpile in dimension four.*
> Produced with AI agents run by A. Bou-Rabee. Version of 20 December 2026.
> [PDF](../../supplementary/abelian-sandpile/d4-diffusive.pdf) ·
> [source](../../supplementary/abelian-sandpile/d4-diffusive.tex) ·
> [reports of AI readers](../../supplementary/abelian-sandpile/d4-diffusive-check.md)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

In the divisible sandpile on `ℤ⁴`, every site with mass above one keeps one and shares the excess equally among its
eight neighbours. We start from independent Gaussian masses of mean one and let all sites do this together, for a number
of steps of order `N²`. Centre the amount which each site has sent to each neighbour, and view it on the mesh `1/N`.
As `N → ∞` it converges in law to a random distribution, which is described below, and nothing is assumed in the Lean
proof of this.

A. Bou-Rabee and C. Panagiotis, *Quantitative explosion and percolation of the divisible sandpile*
([arXiv:2609.02829](https://arxiv.org/abs/2609.02829), numbering of version 1), Problem 1.5, asks about the
fluctuations of the odometer at diffusive times in dimension four. The text, and the theorem here, treat Gaussian
masses.

## The theorem

Each site `x` of `ℤ⁴` holds a mass `σ(x) = 1 + 8ζ(x)`, where the `ζ(x)` are independent Gaussian variables `N(0, ν²)`.
In one step of *parallel toppling* every site with mass above 1 keeps 1 and sends the excess in equal parts to its eight
neighbours. The *odometer* `u_j(x)` is the total that `x` has sent to each neighbour in the first `j` steps. With `P`
the average over the eight neighbours, `u_0 = 0` and `u_{j+1} = (ζ + P u_j)₊`.

The limit is built from continuum objects, with the help of a cutoff function `χ`.

* `𝒳` is a log-correlated Gaussian field, the limit of a family of Gaussian fields `X_l`.
* `F` is an independent continuous Gaussian field with `F(0) = 0`.
* `D_b`, for integers `b ≥ 1`, is a random measure built from the fields `X_l`.
* `W(T)` is the limit, first in `b → ∞` and then in `A → ∞`, of solutions `w_{b,A}` of heat equations with an
  exponential reaction against the measures `D_b`. Each `w_{b,A}` starts from `−A`.

For a function `g` on the lattice, `g^{(N)}(z) = g(⌊Nz⌋)` is its view on the mesh `1/N`. The space `H^{-s}(U)` is the
dual of the Sobolev space `H_0^s(U)`.

**Theorem 1.** Put `ν_* = π/√8`. For every `ν > 0`, `T > 0`, `s > 0` and every bounded smooth domain `U` of `ℝ⁴`, as
`N → ∞` through the real numbers,

```
(u_{⌊TN²⌋} − E u_{⌊TN²⌋}(0))^{(N)}   →   (ν/ν_*) (W(T) − E W(T) − 𝒳 − F)     in law in H^{-s}(U).
```

The law of the limit does not depend on `χ`.

## The main theorems in Lean

| Text | Lean declaration | File |
| --- | --- | --- |
| Theorem 1 | `D4.main_theorem` | [`D4/Main.lean`](D4/Main.lean) |
| The mean, white noise, time and large times (Sections 8 to 10.1) | `D4.further_conclusions` | [`D4/Stage2/Further.lean`](D4/Stage2/Further.lean) |
| The constant, one point, small tests, concentration (Sections 8 and 10.2) | `D4.thirdStage_proved` | [`D4/Stage3/All3.lean`](D4/Stage3/All3.lean) |

### Theorem 1

`D4.main_theorem` has type `MainTheorem`. From [`D4/Statements.lean`](D4/Statements.lean):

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
| `Admissible χ` | `χ` is a nonzero, even, nonnegative Schwartz function on `ℝ` whose Fourier transform has compact support (Section 1) |
| `IsInput χ P X F` | on the probability space `(Ω, P)`, `X` and `F` are independent continuous centred Gaussian fields with the covariances of Section 1, and `F(0) = 0` |
| `IsConstruction P X F Xlim D v W` | `Xlim` is the limit of `X_l` in `L²` on every test function; `D b` is the measure `D_b` of (1.2); `v b A` is the unique solution `w_{b,A} + A` of the heat equation (1.3), with values in `[0, ∞]`; and `W` is the limit (1.4) in `L¹` on compact sets; the solutions increase in `b`, and their limits in `b` decrease in `A` |
| `limitPairing P F Xlim W T φ` | `W(T) − E W(T) − 𝒳 − F` tested against `φ` |
| `massesLaw ν` | the law of the masses `σ = 1 + 8ζ` |
| `latticeField hs hU ν T N` | the centred odometer at time `⌊TN²⌋` on the mesh `1/N`, as an element of the dual of `H_0^s(U)` |
| `IsSmoothDomain U` | `U` is a nonempty bounded open set whose boundary is locally the graph of a smooth function |

There are such domains: that the open unit ball is one is `D4.isSmoothDomain_ball`, in
[`D4/Examples/Ball.lean`](D4/Examples/Ball.lean). The odometer, its mean, the space `H^{-s}(U)`, the heat kernel and the
notion of a domain are those of the library
[Divisible-Sandpile-Percolation](https://github.com/nitromannitol/Divisible-Sandpile-Percolation) and of
Lattice-Probability, which it uses.

### The mean, white noise and large times

Eleven further conclusions of the text are stated in [`D4/Stage2/Statements2.lean`](D4/Stage2/Statements2.lean) and
proved without any hypothesis: for each name `X` below there is `D4.X_proved : X`. All statements which involve `ν` are
for every `ν > 0`. All statements from `NoiseExists` on are for all data: every admissible `χ`, every probability space
which carries the two fields, and every construction of `W`.

Here `U_T` is the limit field on the right side of Theorem 1, and `𝒲 = (8ν_*)^{-1} Δ(𝒳 + F)` is the white noise. The
membrane field of the paper of Bou-Rabee and Panagiotis is written `𝒢_4`. An averaging density `ω` is a smooth
nonnegative function with compact support in `U` and integral one. A superscript `ω`, as in `U_T^ω`, marks the representative
modulo constants which `ω` fixes.

| Statement | In the text | What it says | More or less than the text |
| --- | --- | --- | --- |
| `MeanIntro` | (1.5) | `E u_j(0) = (ν/ν_*)(log j − ¾ log log j + C + o(1))` | one constant `C` for all `ν`; its formula is `LatticeConstant`, below |
| `MeanIncrement` | Section 8 | `j (E u_{j+1}(0) − E u_j(0)) → ν/ν_*` | as in the text |
| `NoiseExists` | Proposition 9 | `𝒲` is standard white noise | the identity with `Δ(𝒳 + F)/(8ν_*)` is stated on each test |
| `NoiseMeasurable` | Proposition 9 | `U_T` is measurable with respect to `𝒲` | said for each tested value `U_T(φ)`, not for the field as one variable |
| `CoupledL2` | Proposition 9 | in the coupling given by `𝒲` the centred odometers converge to `U_T` in mean square on every test | cell-constant embedding, all real `N → ∞`, tests on `ℝ⁴`; also states square integrability for `N ≥ 1` |
| `NonGaussian` | Proposition 9 | `U_T(φ)` is not Gaussian, nor constant, for a nonnegative test `φ` with positive integral | also states almost everywhere measurability |
| `CorTime` | Corollary 10 | in the coupling given by `𝒲`, the fields, interpolated linearly in time, converge in mean square in `H^{-s}(U)` to a continuous version of `U_T`, uniformly on compact intervals of positive times | one continuous version on `(0, ∞)` for all intervals; `U` need not be connected |
| `MembraneIdentified` | Proposition 11 | the field `−(ν/ν_*)(𝒳 + F)` is `𝒢_4` | on tests of integral zero: identified by its Gaussian law, with the covariance of the library, and as `ν 𝒲(g_φ)` with `−Δ g_φ = 8φ`; the heat integral which defines `𝒢_4` in the paper is not built |
| `SameG` | Proposition 11 | `U_T^ω − 𝒢_4^ω = (ν/ν_*) W(T)^ω` | test by test |
| `LargeBound` | Proposition 11 | for `T > 64` this difference has norm at most `C T^{-1/5}` in `L²(P × U)` | `C` depends on `ν`, `U`, `ω` only, and is the same for all `χ` |
| `LargeDiagonal` | Proposition 11 | modulo constants the odometer at times `j_N` with `j_N/N² → ∞` converges in law in `H^{-s}(U)` to `𝒢_4` | along every such integer sequence |

As in the main theorem, `U` is a smooth domain in `CorTime`, `SameG`, `LargeBound` and `LargeDiagonal`.

### The constant, one point, small tests and concentration

Fourteen more statements of the text are in [`D4/Stage3/Statements3.lean`](D4/Stage3/Statements3.lean). They are
collected in the structure `ThirdStage` and proved without any hypothesis by `D4.thirdStage_proved : ThirdStage`.

Here `E u_j(0)` is the mean odometer at the origin and `h_n` is the lattice Gaussian field at the variance time `n`.
`V(N)` is the variance at one site of the lattice field built from the scales up to `N`,
and `c_* = lim (V(N) − log N)`. The `p_k` are the transition probabilities of the walk.
`W̄(T) = E W(T, x)` is the expected heat mass, and `φ_ε^x(z) = ε^{-4} φ((z − x)/ε)` for a smooth compactly supported
`φ`. `U_T` and "for all data" are as above.

| Statement | In the text | What it says | More or less than the text |
| --- | --- | --- | --- |
| `LatticeConstant` | Section 8 | the constant of `MeanIntro` is `C_lat = 2c_* + ¾ log 2 + c_0 + W̄(1)`, with `c_0 = ½ log J_∞` | `J_∞` is asserted to exist, as the limit of a family of coefficients of Proposition 7; also states `V(N) − log N → c_*` |
| `MeanShift` | Section 8 | `W̄(T) = W̄(1) + log T` | the same constant for almost every `x` |
| `PointRepresentation` | (10.5) | `u_j(0) − E u_j(0) = −(ν/ν_*) h_n(0) + O(1)` in `L²`, where `h_n(0)` is `N(0, n)` and `n = V(√j) = ½ log j + c_* + o(1)` | said of a variable with the law of `u_j(0)` on a space which carries the lattice fields, for large `j`; the bound is `Cν`, with `C` depending on the cutoff only; also states that such spaces exist |
| `PointGaussian` | Section 10.2 | `(u_j(0) − E u_j(0))/√(log j)` converges in law to `N(0, 4ν²/π²)`, and the variances converge | as in the text |
| `SmallTestVariance` | Section 10.2 | for `φ` of integral one, `𝒳(φ_ε^x)` is a centred Gaussian variable and `Var 𝒳(φ_ε^x) = log(1/ε) + O(1)`, uniformly in `x` and `0 < ε ≤ 1` | the variance as an integral over `r`, which the text displays, is not part of the statement; it is proved only on the way ([`SH1a_scaleLaw.lean`](D4/Stage3/Proofs/SH1a_scaleLaw.lean)) |
| `SmallTests` | (10.6) | for `φ` of integral one, `T > 0` and every `x`, `U_T(φ_ε^x)/√(2 log(1/ε))` converges in law to `N(0, 4ν²/π²)` as `ε → 0`, and the variances converge | the limit runs along every sequence of positive `ε` which tends to 0 |
| `TimeScaling` | Section 10.2 | `U_T(φ)` has the law of `U_1(φ_{1/√T}^0)` | the identity of the lattice fields from which the text derives it is not stated |
| `LargeTimeGaussian` | Section 10.2 | for `φ` of integral one, `U_T(φ)/√(log T)` converges in law to `N(0, 4ν²/π²)` as `T → ∞`, and the variances converge | the limit runs along every sequence of positive `T` which tends to infinity |
| `UniformMeanBounds` | Section 10.2 | if `ν₀ ≤ ν` and `E exp(θ₀\|ζ\|) ≤ K₀` for `ζ` with law `N(0, ν²)`, then `ν² ≤ 2K₀/θ₀²`. Under the same conditions, `c log j ≤ E u_j(0) ≤ C log j` for `j ≥ 2`, where `c, C` depend on `ν₀, θ₀, K₀` only | compared with the text only, not with the printed Theorem 5.1 of the paper of Bou-Rabee and Panagiotis |
| `OdometerLipschitz` | Section 10.2 | with masses `1 + 8νξ`, `u_j(x)` is Lipschitz in `ξ` with constant `K = ν (Σ_{a,b<j} p_{a+b}(0,0))^{1/2} ≤ Cν √(log(j+2))` | for any two `ξ` with square summable difference |
| `ExponentialMoment` | Section 10.2 | `E exp(λ(u_j(x) − E u_j(0))) ≤ exp(π²λ²K²/8)` for every real `λ` | also states integrability; proved in another way, see Scope |
| `GaussianTail` | Section 10.2 | `P(\|u_j(x) − E u_j(0)\| ≥ u) ≤ 2 exp(−cu²/(ν² log j))` for `j ≥ 2` and `u ≥ 0` | one constant `c` for all `ν`, `j`, `x` |
| `TwoRegimeBound` | Section 10.2 | if `E exp(θ₀\|ζ\|) ≤ K₀`, then `P(\|u_j(x) − E u_j(0)\| ≥ u) ≤ C exp(−c min(u²/log j, u))` for `j ≥ 2`, where `c, C` depend on `θ₀, K₀` only | no lower bound on `ν` is asked; compared with the text only, not with the printed Theorem 5.1 |
| `RatioToOne` | Section 10.2 | `u_j(x)/E u_j(0)` tends to one in `L²` and almost surely | also states `u_j(x) ∈ L²` |

## All numbered results

The rows for Lemmas 2 to 6 and Propositions 7 and 8 are steps of the proof. They are proved in the forms which the proofs
use, in general narrower than the text states, and the comparator does not restate them.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1 | `D4.main_theorem` | convergence in law of the centred odometer |
| Lemma 2, range | `D4.S02_range_proved` | the lattice kernels `K_t` and their limit `κ` have finite range |
| Lemma 2, (2.2) | `D4.S05_decomp_proved` | the integral over all scales of the Fourier transform of `K_t` |
| Lemma 2, origin | `D4.S03_origin_proved` | `0 < K_t(0)`, `\|K_t(x)\| ≤ K_t(0)`, and `K_t(0) = O(t)` near zero |
| Lemma 2, (2.3) | `D4.S06_scalebounds_proved` | bounds for `K_t(x) − κ(x/t)` and `K_t(0) − K_t(x)` when `t ≥ 1` |
| Lemma 3, one point | `D4.P04_onePoint_proved` | the barrier event at one site has probability of order `N^{-2}`, and the strip bound (3.3) |
| Lemma 3, pairs | `D4.P06_meso_proved` | the bounds (3.4) on sums over pairs of sites, and a bound with a Gaussian weight on the whole lattice |
| Lemma 4, (4.1) | `D4.W07_walkmax_proved` | exponential tail of the excess of the field over its centring along the walk |
| Lemma 4, (4.2) | `D4.W09_walkcut_proved` | for large `b`, the walk rarely meets a high site outside the barrier |
| Lemma 5, stopping rule | `D4.L02_rule_proved` | a stopping rule with a bounded second moment of the shortfall of the field |
| Lemma 5, (4.10) | `D4.L03_moments_proved` | at sites `\|x\| ≤ C₀N` the optimal stopping value has a bounded second moment about its centring; this gives the mean up to `O(1)` when `ν = ν_*` |
| Lemma 6, existence | `D4.H05_exists_proved` | the heat equation (5.2) with a measure as source has a solution |
| Lemma 6, uniqueness | `D4.H04_unique_proved` | it has only one |
| Lemma 6, order | `D4.H03_comparison_proved` | ordered data give ordered solutions |
| Lemma 6, stability | `D4.H06_stable_proved` | solutions converge when the sources converge, under a polynomial bound; only at points where the potential of the measure is finite |
| Proposition 7, coefficients | `D4.C21_coefficients_proved` | the functions `J_M` and their dyadic limit `J` exist |
| Proposition 7, (6.4) | `D4.C26_chargeLimit_proved` | the charge measures converge, on a coupling |
| Proposition 8 | `D4.E12_evolutionLimit_proved` | the discrete evolution converges to the solution of (7.1), on a coupling, given Proposition 7, which the rows above prove |
| Proposition 9, white noise | `D4.NoiseExists_proved` | `𝒲` is standard white noise |
| Proposition 9, measurability | `D4.NoiseMeasurable_proved` | the tested limit is measurable with respect to `𝒲` |
| Proposition 9, coupling | `D4.CoupledL2_proved` | mean square convergence in the coupling (9.1) |
| Proposition 9, law | `D4.NonGaussian_proved` | tested against a nonnegative function with positive integral, the limit is not Gaussian |
| Corollary 10 | `D4.CorTime_proved` | uniform convergence on compact time intervals |
| Proposition 11, membrane field | `D4.MembraneIdentified_proved` | the field `−(ν/ν_*)(𝒳 + F)` is the membrane field `𝒢_4` |
| Proposition 11, (10.1) | `D4.SameG_proved` | the difference of the limit and `𝒢_4` |
| Proposition 11, (10.2) | `D4.LargeBound_proved` | this difference is small at large times |
| Proposition 11, (10.3) | `D4.LargeDiagonal_proved` | modulo constants, the odometer at times much larger than `N²` converges to `𝒢_4` |

## Scope

* Only Gaussian masses are treated.
* Not proved: the remark that the normalization of the small tests matches `√(log⌊TN²⌋)` at `ε = 1/N` (Section 10.2).
* Not proved: the remark that the subtraction in the large-time limit removes the fluctuation of a fixed average
  (Section 10.2).
* The domain of Theorem 1 is not asked to be connected, which says a little more than the text.
* The space which carries the fields is any probability space whose underlying type is in the lowest universe of Lean.
* The cutoffs `b` and `A` are only integers `b ≥ 1` and `A ≥ 0`; the text notes that these suffice.
* The kernel `κ` of the covariances, defined with `e^{ix·ξ}`, is written with `cos`; the weight is even, so it is the same function.
* `IsBarrierMeasure` asks also that `D_b` be a measurable function on the whole probability space.
* No person has compared the Lean statements with the text.

The proof follows the sections of the text. Several lemmas and propositions are proved in other forms, in general
narrower ones.

* Intermediate limits are taken in `L¹` on a coupling, not in law.
* Proposition 8, on the evolution under a default, is stated for a default which may be random.
* The law is carried from one probability space to another before the limits in `b` and `A`, so that the right side can
  be built on every space.
* The measures `D_b` and their properties are stated for integer `b` only.
* The logarithmic growth of the field `F` is shown almost surely.
* The representation of the odometer by the scale fields is stated at one time.
* The limits of the tagged charges are not stated, and no minimizer is stated for the finite charge problem.
* The formula for `J_1` in Section 6.2 is not stated; nothing uses it.
* In the proof of Proposition 11, equality of the laws of the increments is used in place of the one coupling of the text.
* The concentration of Section 10.2 does not use the rotation of the text. It uses
  `LatticeProb.GaussConc.mgf_le_of_lipschitz` of Lattice-Probability, with the better constant 1/2 in place of `π²/8`.
  The statement has the constant of the text.

## Checking the proofs

* `D4/` has no `sorry`, and every declaration in it uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
  [`scripts/check_axioms.py`](scripts/check_axioms.py) checks the axioms of the compiled declarations.
* `lake build D4Audit.Axioms` prints the axioms of `D4.main_theorem`, `D4.further_conclusions` and
  `D4.thirdStage_proved`.
* [`D4Audit/Challenge.lean`](D4Audit/Challenge.lean) restates these three theorems with Mathlib alone. The third is
  called `D4Audit.remaining_conclusions` there.
* The only `sorry`s of the folder are the three intentional ones in `D4Audit/Challenge.lean`.
* [leanprover/comparator](https://github.com/leanprover/comparator) checks that the restated theorems are the ones proved
  from the library. See [`D4Audit/`](D4Audit/README.md).
* The [CI workflow](../../.github/workflows/divisible-d4.yml) builds without warnings, scans for forbidden tokens,
  checks the axioms and compares challenge with solution. A
  [second workflow](../../.github/workflows/divisible-d4-comparator.yml) runs the comparator.

## Building

The toolchain is Lean `leanprover/lean4:v4.35.0-rc2` with Mathlib at commit `065356127b1d`. The other library is
[Divisible-Sandpile-Percolation](https://github.com/nitromannitol/Divisible-Sandpile-Percolation) at commit
`db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c`, which itself uses
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability).

```
lake exe cache get
lake build
python3 -I scripts/check_axioms.py
```

## Repository layout

| File | Contents |
| --- | --- |
| [`D4/Statements.lean`](D4/Statements.lean) | the objects of the theorem and `MainTheorem` |
| [`D4/Main.lean`](D4/Main.lean) | `D4.main_theorem` |
| [`D4/Root.lean`](D4/Root.lean), [`D4/Construction.lean`](D4/Construction.lean) | how it follows from the intermediate statements |
| [`D4/Pieces/`](D4/Pieces) | the intermediate statements |
| [`D4/Proofs/`](D4/Proofs) | their proofs |
| [`D4/Stage2/`](D4/Stage2) | the eleven further conclusions |
| [`D4/Stage3/`](D4/Stage3) | the fourteen further statements |
| [`D4Audit/`](D4Audit/README.md) | the statements restated on Mathlib alone, and the comparator setup |
| [`scripts/`](scripts) | the checks which CI runs |

In file and folder names, `Stage2` marks the eleven further conclusions and `Stage3` the fourteen further statements.

## How this was built

AI agents directed by Ahmed Bou-Rabee wrote the text, the Lean statements and the Lean proofs, using models from OpenAI
(the text) and from Anthropic (the Lean code). The statements were written from a fixed version of the source. Other AI
agents compared them with it before the proofs were begun. The Lean kernel checks the proofs; it does not check that the
statements say what the text says.

## Authors and citation

Author of the Lean code: Ahmed Bou-Rabee. To cite the code, see [`CITATION.cff`](CITATION.cff). The text which it follows
is AI-generated and unverified.

## License

Apache 2.0, see [`LICENSE`](LICENSE). See also [`NOTICE`](NOTICE.md).
