# Check of the proof in `below-one.tex`

This file was written by an AI model. No person has checked the proof. The readings below were made by
AI models, by hand, with nothing compiled by the reader.

The checked source is a plain-text file. `below-one.tex` differs from it in form: the text was typeset,
and the title, the notice, the section on the statement and definitions and the provenance section were
added; and in the notation listed in the next section. SHA-256 of the two:

- source, version 3: `4c1b62d3bc542d3abc107319bf7134049d787b14011c9ccfc2f27552aa02f0a0`
- `below-one.tex`: `537cb32085e40c00398f0733095ab06945d2a7731af442d918b5e7d64bf94bf4`

## Changes of the text since readings 5 and 6

Readings 5 and 6 read the typeset file with SHA-256
`771f9b26ebcbe405643bfe9e3515733489aaedac70dcd10af3b117346a842602`. The file here has
SHA-256 `537cb32085e40c00398f0733095ab06945d2a7731af442d918b5e7d64bf94bf4`. The changes, none of which alters a statement or a step
of a proof:

- the set `loc` is written `loc_n` in Lemma 2 and `loc_m` in the section on the marks;
- the number of entries used by the root box is written `J'_n` (it was `J_n`, which also names a mark);
- `e_1` is said to be the first unit vector;
- the law of the model is set in typewriter;
- in the provenance section one sentence on these changes was added, and the paragraph on what has been
  checked now points to this file;
- later, the first paragraph of the section on the statement and definitions, which compared the statement
  with a theorem stated elsewhere, was replaced by one sentence that says what is proved; the third comment
  line at the top now reads `cites-repo: none`; and one sentence on this was added to the provenance section.

No line was added or removed, so the line numbers in readings 5 and 6 still apply. Those two readings are
of the file before these changes.

## What each reading read

Readings 1, 2 and 3 read version 1 of the plain-text proof (SHA-256 beginning 3b79cd6cc8c5), reading 4
version 2 (beginning 2b3ea25c17a9), readings 5 and 6 the typeset file named above, which was made from
version 3. Version 2 differs from version 1 in the five points that the readings asked for: the bound in
Lemma 7(a) is for every tried box; in the first trial the number counted is that of distinct processed
sites; the stopped walks in Lemmas 12 and 13 are continued by independent variables; Lemma 8 is proved
by induction; the arrival bit in Lemma 6 is called gamma, a sleeper means x != 0 and a(x), and the null
set is discarded. Version 3 differs from version 2 only in Lemma 2: the inequality p_n + omega_n < 1 is
strict, with one more sentence of proof (compared line by line).

## The proof in Lean

Readings 1 to 4 speak of the Lean proof as it stood when they were written. The statement now has a
complete proof in Lean: `BelowOne_holds : BelowOneStatement` in
`lean/arw-longrange/LongRange/ShortClose.lean` (the files in `lean/arw-longrange`), with the
axioms `propext`, `Classical.choice`, `Quot.sound`. It proves the statement, not the text, and it differs
from the text in these steps:

- **Lemma 1(c), the tail of the step law.** The text sums over dyadic shells. `WalkTailPiece.lean`
  splits the lattice into the cosets of `m Z^d`, with `m` comparable to the radius.
- **Lemma 1(a), (b).** `WalkMassPiece.lean` cuts the lattice sum into the shells of constant largest
  coordinate and compares with the sum of `(k+1)^(-1-alpha)`.
- **Range of alpha in Lemma 1.** The text has `(0, 1]`; Lean proves it on `(0, 1/4]` and takes
  `alpha_0` there, which is enough for the theorem.
- **Lemmas 5, 10, 11** are one lemma on a potential (`PotentialPiece.lean`).
- **Lemma 8** is not formalized as stated: the induction carries a lower bound on the success
  probability for every central entrance.

A reader of the text should not take the Lean proof as a check of these steps as they are written.

## Quotations

Longer parts of the readings about a second route to the theorem, which is not in the text, and of the advice
for the formalization are left out; short remarks of both kinds remain in readings 2 and 3. File names that are not in this folder were replaced by plain words, in
square brackets; so were names of readers and paths of files. In the readings of version 1 the arrival bit of Lemma 6 is called alpha.

## Reading 1 (version 1; Claude Opus 5.6). First line: TRUE

The claim is right, and the lemmas prove it. At r = (1+s)/2 it gives θ_α(r) ≥ a = u(1-e^{-g/2})/2 > 0 for all α ∈ (0, α₀(d,λ)], so ρ_* ≤ r < 1. I read it line by line and recomputed every constant.

- **Lemmas 1-15:** all TRUE as stated, none UNCLEAR. This covers d = 1, and the recursion for fixed α and all n.
- **Repairs:** five places in the proofs need a small one (section C). No statement changes. Version 2 already has four of them, correctly.

I read by hand and compiled nothing. [A compile of 07:21 UTC shows that] `ShortRoot.lean` compiled with only the three standard axioms. So `BelowOneStatement` follows from the 20 pieces of `ShortPieces.lean` and `WalkMassPiece`; I found no proof of any of these 21 yet. [The two other readings] also say TRUE; I opened them only after my own first pass.

### (B) The lemmas

1. **Lemma 1: TRUE.** For real R ≥ 1 the shell {R<|y|≤2R} has between cR^d and CR^d points (d = 1: 2(⌊2R⌋-⌊R⌋) ≥ R), and α/2 ≤ 1-2^{-α} ≤ α on (0,1]. So the constants depend on d only. The order is c₀, C₀; then a, q, k, κ, η; then α₀. It is not circular, since (i)-(vi) need only α → 0, ε → 0 and ε^α ≥ (c₀α)^α → 1.
2. **Lemmas 2-4: TRUE.**
   - **2:** ω_nR_{n,w}(Δ) ≤ (1+√d)^{-d-1}ε(M_n|J|)^{-d-α} ≤ P(Δ) ≤ D_{n-1}(Δ), as α ≤ 1. The supports are disjoint, so all weights lie in [0,1]. Also 1-p_n ≤ g/8 ≤ 1/16, and K_nω_n is even ≥ 2Θ2^{(n-1)/2}.
   - **3:** downward induction gives J_m ~ D_m, also for w_m(x) ∉ W_m. Different (x,j) use different marks, so the law is exactly `law`.
   - **4:** the digits are unique since M_i/8 ≤ (M_i-1)/2. The landing depends only on the box index of x, v_m and z_1..z_{m-1}, not on a, σ or marks of other jumps.
3. **Lemmas 5-8: TRUE.**
   - **5:** all marks are discrete, so the sum over histories is countable.
   - **6:** an untoppled site that was hit holds at least 1+(old bit) active particles, by `arrive none = some 2`. Extra particles do no harm, and the deciding bit (index 0 or τ+1) is unread.
   - **7:** a site is processed once and a box is tried once; a second arrival reads nothing there. A listed jump is either used (index ≤ h_n) or counted (index > h_n). The bit a(e) of an entrance is never read, which fits `seedInit` at the origin.
   - **8:** an untried box has no mark read, and its success depends only on laws that are the same at every site.
4. **Lemmas 9-14: TRUE.**
   - **9:** K_{n+1}ω_{n+1} ≥ Θ ≥ 8 gives m_{n+1} ≥ 2m_n, and h_n ≥ k+1.
   - **10, 11:** a supermartingale, and Chernoff at t = log 2 (0.153 ≥ 1/8).
   - **12:** collisions have probability ≤ 2η ≤ g/8, and E X* ≥ (1-g/8)²(1+g) ≥ 1+5g/8. Survival is ≥ 2ap₁ ≥ 15a/8 and the count fails with probability ≤ 3a/8, so π₁ ≥ 3a/2.
   - **13:** at most (k+2)2ⁿK tried boxes, times atoms ≤ (ε/c₀)2^{-n}/p_{n+1}, is ≤ 2/15 for every n. Each use queues a new box with probability ≥ 45a/64 ≥ q. The queue factor is e^{1-2(1-1/e)} < 0.77. Each of the three errors is ≤ e^{-qJ*2^{n-1}/8}.
   - **14:** strong induction, since π_n ≥ a is needed at each step. Then 2^{n-1} ≥ n, Σδ_n ≤ 1/3 and (3a/2)(2/3) = a.
5. **Lemma 15: TRUE.** β_n(0) = w_n(0) = 0, so the origin is central and lies in the root box at every level. For N ≥ 2, success gives K_N distinct boxes, each with a toppled site. {R ≥ K_N} decreases to {R = ⊤}, so θ ≥ a.

### (C) Repairs, in the proofs only

1. **Lemma 7(a):** bound every *tried* box, at most K_{n+1} steps from the root box. M/8+M/100 < M/4 still holds.
2. **Lemma 8:** the map is not a translation, since the offsets z are absolute. Use induction on n.
3. **Lemma 6:** "sleeper" must mean x ≠ 0 and a(x).
4. **Lemmas 10, 11:** the runs stop, so continue them by independent copies, or use induction on the steps left.
5. **Lemma 2, for Lean only (not in version 2):** `resLaw` divides by 1-p_n-ω_n, so p_n+ω_n < 1 must be strict. Take y = (⌊cut_n⌋+1)e₁. Then cut_n < |y| ≤ 2cut_n ≤ M_n/50 < 5M_n/8, so D_{n-1}(y) > 0 and R_{n,w}(y) = 0.

### Not checked

- The sha256 values (I have no tool for them).
- The nested-cube estimate in l.169-175; in l.161-175 I checked only how a_* and δ enter.
- The text after l.215, and the table of sizes.
- The Lean statement below is not compiled.

## Reading 2 (version 1)

### (B) The lemmas of [version 1]: **all fifteen TRUE**. I found no step that fails.
Checked against `Statements.lean` (`topple`, `Legal`, `range`, `seedInit`, `law`); every inequality redone by hand. What was tried:

**1. TRUE.** `1-2^{-α}` lies in `[α/2, α]` on `(0,1]`; the dyadic shells are nonempty for every radius `>= 1`, `d = 1` included,
so `c₀, C₀` depend on `d` only. Order `c₀,C₀; a,q,k,κ,η; α₀` has no circle; (i)-(vi) hold for small `α` since `ε ≍ α`, `α^α -> 1`.
**2. TRUE.** `|Δ|_∞ >= M_n - M_n/8 - M_n/4`; `(J,z) -> M_nJ+z` injective; `|Z_n| >= (M_n/8)^d`; `κ` is just small enough for
(b) as `α <= 1`; hence `p_n+ω_n <= 1`. (c), (d) for `n = 1` and `n >= 2`; (e) holds with a factor 2 to spare.
**3. TRUE.** For each `(x,j)` downward induction gives `J_m ~ D_m`, also when `w_m(x) ∉ W_m`; no mark serves two `(x,j)`.
**4. TRUE.** A jump with `C..C L` at level `m` lands at box displacement `v_m` with inner offsets `z_i`, whatever `w_i(x) ∈ W_i`.
**5. TRUE.** All marks are discrete.
**6. TRUE.** An untoppled sleeper that was hit holds at least 2, so sleeps before the first jump are void; the instruction after
it is fresh; jumps have `y != 0` surely on the supports of the marks. Root entrances with `α = 0` on a sleeper are legal too.
**7. TRUE.** (c): `χ_{m}` is read either at a use (index `<= h_n`) or in the final count (index `> h_n`), never both; a site is
processed once, the seed's site first of all; a box is tried once. (a): the proof speaks of processed boxes; a box that is only
tried is one step further, at most `K_{n+1}` steps, and `M_{n+1}/8 + M_{n+1}/100` still covers it.
**8. TRUE.** The line "translating" is not a translation of sites (offsets `z` in new boxes are absolute). Say it as induction on
`n`: after the root box, the run depends on a box trial only through success and the box index of its list; each use reads fresh
`χ, v, z`, each new box succeeds with probability `π_n` whatever `z` is. So `π_{n+1}` is a function of `π_n`, `k`, `J_n`, `K_{n+1}`,
`m_n`, `m_{n+1}`, `p_{n+1}`, `ω_{n+1}` and the law of `v_{n+1}`: no `e`, no `N`. This is also the easier form to type.
**9. TRUE.** `K_{n+1}ω_{n+1} >= Θ 2^{n/2} >= 8`.
**10, 11. TRUE.**
**12. TRUE.** Collision `<= Kε/p₁ <= g/8`; `(1-g/8)^2 (1+g) >= 1+g/2` for `g <= 1/2`; `θ = g/2` gives exactly `<= 1`;
`m₁ - 1 < (K-1)ω₁/2` as `K >= 2`. The count of `C` is over indicators read at emission, i.i.d. without conditioning.
**13. TRUE.** Tried boxes `<= (k+2)K_{n+1}`, and `K_{n+1}` times the atom `(ε/c₀)2^{-n}` is `Kε/c₀`: no growth in `n`. Success per
use `>= (15/16)(3/4)a >= q`. `e^{1-kq(1-1/e)} < 1` as `kq >= 2`. Each of the three errors is at most `e^{-qJ*2^{n-1}/8}`.
**14. TRUE.**
**15. TRUE.** `T_N(0)` topples a legal list: the origin is toppled first, with `α = 0`, and never again, so `α = a(x)` is used only
at `x != 0`. (Trials from other entrances may meet the origin with `α = a(0)`; they are used only for their law, never toppled.)
`K_N` distinct boxes give `R >= K_N`; `{R >= K_N}` decreases to `{R = ∞}`. So `θ >= a` at `r = (1+s)/2`: `BelowOneStatement`.

### (C) Repairs: none is needed for truth. To fix in the typed statements
1. `T_1`: say what "arrival" counts (jumps taken from the queue plus `e`, or distinct sites). Both work; with distinct sites
   `R >= K_N` holds for `N = 1` too.
2. Lemmas 12, 13 use Lemma 10 on a walk that stops at the `K`-th step: continue it by independent copies of the lower variable.
   In 12, the real queue cannot run for ever with fewer than `K` sites (finitely many jumps), so "never empty" implies success.
3. Lemma 7(a): state it for all sites processed, tried boxes included.
4. Lemma 8: the induction above. Lemma 6: "`x` sleeper" means `x != 0` and `a(x)`.
5. Null sets: `τ = ∞`.

The proof also needs no abelian property and no monotonicity, as claimed. Part A (above) is a valid second route.
The table of plan rows at the end of [the file] is an estimate; I did not judge it.

## Reading 3 (version 1)

### Verdict

Part A: TRUE. Lemmas 1-15: TRUE. I found no step that fails. One sentence in the proof of Lemma 7(a) covers too few boxes; the repair is below and the statement stands. So BelowOneStatement follows, as far as this reading goes.

### (B) Lemma by lemma

| Lemma | Verdict | What I checked |
|---|---|---|
| 1 | TRUE | Shells for R >= 1, also d = 1; `alpha/2 <= 1-2^{-alpha} <= alpha` on (0,1]; constants depend on d only. |
| Constants | TRUE | No circle: c0, C0; then a, q, k, kappa, eta; then alpha_0. (i)-(vi) each hold for all small alpha. |
| 2 | TRUE | (a) `J != 0` gives sup norm >= 5M/8. (b) `kappa 8^d / c0 = (1+sqrt d)^{-d-1} <= (1+sqrt d)^{-d-alpha}`; the residual mass is positive. (c), (d) direct. (e) recomputed: `(M_n rho_n)^{-alpha} >= eps^{1/2} 2^{-(n-1)/2}/4`, then `K >= eta/(2 eps)`; a factor 2 is spare. |
| 3 | TRUE | Downward induction; for `w` in `W_m` the mixture is the decomposition of Lemma 2, for other `w` it is `loc` plus not `loc`. `y` is independent of `sigma`, so `ins` has the law of `instrLawP`. |
| 4 | TRUE | Upward induction on i; `abs(z_i) <= M_i/8` makes the digits unique. |
| 5 | TRUE | All marks are discrete; sum over histories. |
| 6 | TRUE | `alpha = 1`: a sleeper with an active particle holds at least 2 (`arrive none = some 2`), so sleeps do nothing until the first jump. Jumps `1+alpha-b` with a fresh bit. `alpha = 0` is one instruction. |
| 7 | TRUE | See the repair below. (b)-(c): a listed jump of level n has only `chi_1..chi_n` read; used indices are `<= h_n`, reserved ones `> h_n`. (d) from (a). |
| 8 | TRUE | Every read has a law depending only on its type, and coincidences of sites or boxes depend only on the values of `v`, `z`, relative to the box of `e`. |
| 9 | TRUE | `K_{n+1} omega_{n+1} >= Theta >= 8(k+1)`; `m_1 >= Theta/4 >= 2k+2`. |
| 10 | TRUE | `e^{-theta Q}` stopped at 0. |
| 11 | TRUE | Chernoff with conditional lower bounds. |
| 12 | TRUE | `K eps / p_1 <= 2 eta <= g/8`; `E X* >= (1-g/8)^2 (1+g) >= 1+g/2`; `E e^{-theta(X*-1)} <= 1 - g^2/4 + g^2/4 = 1` at `theta = g/2`; survival `>= 2 a p_1 >= 15a/8`; failure of the count `<= e^{-Theta/16} <= 3a/8`. |
| 13 | TRUE | Details below. |
| 14 | TRUE | Strong induction; `2^{n-1} >= n`, so the sum of `delta_n` is at most 1/3 by (vi), and `(3a/2)(2/3) = a`. |
| 15 | TRUE | The entrance is always processed with `alpha = 0`, so the origin (never a sleeper) is like every entrance, and it is central at every level. For N >= 2 the `K_N` processed boxes are distinct, so `R >= K_N`. |
| Conclusion | TRUE | `{R >= K_N}` decreases with intersection `{R = top}`; no nesting of the success events is needed. `r = (1+s)/2 < 1`, so `rhoStar <= r`. |

#### Lemma 7(a), repair of one sentence

The proof bounds the offset of a *processed* box (at most `K_{n+1}-1` steps from the root box). Sites are also processed in boxes that are *tried* and then fail, or are queued and never processed. Such a box is one step further: at most `K_{n+1}` steps. Its offset is still at most `M_{n+1}/8 + K_{n+1} cut_{n+1} = M_{n+1}/8 + M_{n+1}/100 < M_{n+1}/4`. Replace "a processed box is at most `K_{n+1}-1` steps" by "a tried box is at most `K_{n+1}` steps".

#### d = 1 and the recursion for fixed alpha (Lemmas 1, 9, 12-14)

- d = 1: `c0 = 1/4`, `C0 = 2` serve: `eps = 1/(2 zeta(1+alpha)) <= alpha/2`, and for `alpha <= 1` one has `eps >= alpha/4` and `T(rho) >= rho^{-alpha}/4` for `rho >= 1`. Condition (iii) is `3 alpha <= 1/2`.
- Nothing in alpha_0 depends on n. The three places where n enters are uniform: lost mass `1-p_{n+1} <= g/8`, because `cut_{n+1}/rho_n >= Lambda`; chance of a tried box, because the number of trials is at most `(k+2) 2^n K` and the atom at most `(eps/c0) 2^{-n}/p_{n+1}`, product at most `(k+2) eta/(c0 p_{n+1}) <= 1/4`; growth, because `K_{n+1} omega_{n+1} >= Theta 2^{n/2}`.
- Lemma 13 in order: root box succeeds (`pi_n`); at each use `chi_{n+1}, v, z` are unread; a use gives a new open box with probability `>= (15/16)(3/4) a >= a/2 = q`; root queues more than `q J_n/2` boxes (Lemma 11); the queue with `Bin(k,q)`, `kq >= 2`, dies with probability `<= e^{-q J_n/2}` (`theta = 1`: `e(1-q(1-1/e))^k <= e^{1-2(0.632)} < 1`); reserved entries `>= K_{n+1} m_n/2`, fewer than `m_{n+1}` marked C with probability `<= e^{-K_{n+1} m_n omega_{n+1}/16}`. Sizes: `J_n >= 2^{n-1} J*` and `K_{n+1} m_n omega_{n+1}/16 >= m_n/2 >= 2^{n-1} J*`. So `delta_n` as stated.
- Numbers, d = 1, lambda = 1: `a = 0.02938`, `q = 0.01469`, `k = 137`, `kappa = 1/128`, `eta = 2.25e-4`. At `alpha = 1e-22` (`eps = 5e-23`): `K = 4.5e18`, `Theta = 1.55e4`, `J* = 1941`, all of (i)-(vi) hold (the sum in (vi) is 0.087), and Lemma 2(e) holds with room for n up to 2000. Computed with logarithms, since `M_n` is astronomically large.

### (C) Repairs

Only the sentence in Lemma 7(a). The lemmas also repair three points of the sketch [of the route] that would not stand as written there: the origin has no sleeper (now every entrance is processed with `alpha = 0`); the level-1 component goes to `J ~ D_1`, not `J ~ P`; the drift at level 1 is computed with the factor for a used site on the whole offspring.

### For whoever formalizes it (no error, but say it in the plan)

- Lemma 6 writes `alpha` for the arrival bit; rename it.
- Lemmas 10 and 11 are applied to walks and counts that stop: extend by independent copies after the stop.
- Lemma 8 is not one translation of `Z^d`. It is cleanest to define the run relative to the box of `e`, so that `e` does not occur in its law.
- The weight is in Lemmas 5, 7 and 8 (adaptive reading over marks). Lemmas 1-4 and 9-14 look routine by comparison.

## Reading 4 (version 2, one reader's note)

T_1 with gamma = a(x') needs x' != 0. This holds because only the level-1 box of the root chain contains 0; the text does not say it.

## Reading 5 (the typeset file; Claude Sonnet 5.6, the same model as the stated author of the proof). First line: TRUE

below-one.tex: TRUE. All 42 rows of part 1 are TRUE. The deciding row is 37 (Lemma 13: each use of a listed jump queues a new box with probability at least q).

Reader: [an AI model], 24 Dec 2026, about 09:49 to 10:00 UTC.
File: `below-one.tex`, sha256 771f9b26ebcb (checked; [the copy beside the PDF] has the same sum). Typeset file: `below-one.pdf`, sha256 a358b98f9023, all six pages looked at.
Earlier versions: I neither wrote nor read any. I had read the Lean statement BelowOneStatement against the source text and several sections of the source text. **The text says its proof was written by Claude Sonnet 5.6; this reader is the same model in another session, so this is not a reading by a different model.**
Not opened: [the earlier readings], [this file as it then stood], the other reader's table. The Lean proof was not used. Nothing was built. This is a reading by hand.

#### Part 1: the proof

| # | tex line | claim | uses | verdict | reason, with the numbers |
|---|---|---|---|---|---|
| 1 | 62 | Claim: θ_α(r) > 0 for α ≤ α0 gives BelowOneStatement | definition of ρ⋆ | TRUE | r = (1+s)/2 is in [0,1), so ρ⋆ ≤ r < 1, and the same r is the witness. |
| 2 | 66-68 | Lemma 1(a): c0 α ≤ ε ≤ C0 α, ε ≤ 1 | dyadic shells | TRUE | The shell R < \|y\| ≤ 2R has order R^d points for every R ≥ 1 (also d = 1). 1-2^{-α} lies in [α/2, α] on [0,1]. The full sum is of order 1/α and at least 2d, so ε ≤ 1/(2d). |
| 3 | 66-68 | Lemma 1(b): P(y) ≤ ε | \|y\| ≥ 1 | TRUE | Immediate. |
| 4 | 66-68 | Lemma 1(c): T(ρ) of order ρ^{-α}, ρ ≥ 1 | (a), tail sum | TRUE | The tail sum is of order ρ^{-α}/α and ε of order α. Constants depend on d only, uniformly for α ≤ 1. |
| 5 | 72-73 | a, q, k, κ, η | c0, d, λ | TRUE | They depend on d and λ only. g = u/2 ≤ 1/2, η ≤ g/16. |
| 6 | 76 | (i) η/ε ≥ max(2,k) can be met | Lemma 1(a) | TRUE | ε → 0. It gives K ≥ η/(2ε) and Kε ≤ η. |
| 7 | 76 | (ii) C0(1+1/c0)ε^{1/2} ≤ g/8 | Lemma 1(a) | TRUE | ε → 0. It covers both C0 ε^{1/2} and (C0/c0)ε^{1/2}. |
| 8 | 76 | (iii) ε^α ≥ 1/2, α(1+2/d) ≤ 1/2, (204·2^{1/d})^{-α} ≥ 1/2 | Lemma 1(a) | TRUE | ε ≥ c0 α and ε ≤ 1 give ε^α → 1. The other two are small α (α ≤ 1/6 at d = 1). |
| 9 | 78 | (iv) Θ ≥ 8(k+1) | Θ = κηε^{-1/2}/16 | TRUE | Θ → ∞. |
| 10 | 78 | (v) e^{-Θ/16} ≤ 3a/8 | (iv) | TRUE | Θ → ∞. |
| 11 | 78 | (vi) 3 Σ e^{-qJ*n/8} ≤ 1/3 | J* = min(⌊⌈Θ/4⌉/2⌋, K) | TRUE | Θ, K → ∞, so J* → ∞ and the geometric sum tends to 0. |
| 12 | 74-83 | One α0 meets (i)-(vi); no circle; nothing depends on the level | rows 5-11 | TRUE | Every condition holds in the limit α → 0 and involves only α, ε(α), d, λ. |
| 13 | 85-87 | Parameters and boxes | - | TRUE | ρ*_0 = 1, ρ*_n = ρ_n for n ≥ 1, cut_n ≥ ρ*_{n-1}Λ ≥ 1. M_n is odd, so β_n, w_n are unique, and M_n/4 ≤ (M_n-1)/2. The origin has β = w = 0. |
| 14 | 91, 97 | Lemma 2(a): R_{n,w} lives on \|Δ\| ≥ 5M_n/8 | J ≠ 0 | TRUE | \|J\| > ρ_n ≥ 1; M - M/8 - M/4 = 5M/8. cut_n ≤ M/100, and M ≥ 100 ρ*_{n-1} gives \|Δ\| > ρ_{n-1}. |
| 15 | 99 | Lemma 2(b): ω_n R_{n,w} ≤ D_{n-1} | (a), Lemma 1(c) | TRUE | \|Z_n\| ≥ (M/8)^d (also d = 1). \|Δ\| ≤ (1+3√d/8)M\|J\| ≤ (1+√d)M\|J\|. So ω R ≤ ε(1+√d)^{-d-1}(M\|J\|)^{-d-α} ≤ D_{n-1}(Δ), because α ≤ 1 and D_{n-1} ≥ P off \|Δ\| ≤ ρ_{n-1}. |
| 16 | 93, 99 | Decomposition; p_n + ω_n < 1; Res is a probability law | (a), (b) | TRUE | R is carried off loc. With y = (⌊cut⌋+1)e1: cut < \|y\| ≤ 2cut ≤ M/50 < 5M/8 and \|y\| > cut ≥ ρ_{n-1}, so D_{n-1}(y) > 0 and R(y) = 0. This also gives 1-p_n > 0, used at line 109. p_n > 0 follows from (c). |
| 17 | 101 | Lemma 2(c): p_n ≥ 1-g/8 ≥ 15/16 | Lemma 1(c), (ii) | TRUE | n = 1: T(cut_1) ≤ C0 Λ^{-α} ≤ C0 ε^{1/2}. n ≥ 2: cut_n ≥ ρ_{n-1}, ratio ≤ (C0/c0)Λ^{-α}. g/8 ≤ 1/16. |
| 18 | 103 | Lemma 2(d): atoms ≤ ε/p_1, resp. (ε/c0)2^{-(n-1)}/p_n | Lemma 1(b),(c) | TRUE | For n ≥ 2 the atom is at most (ε/c0)ρ_{n-1}^{-d}/p_n and ρ_{n-1}^d = 2^{n-1}. |
| 19 | 105 | Lemma 2(e): K_n ω_n ≥ Θ 2^{(n-1)/2} | (i), (iii) | TRUE | M ≤ 102 K_nρ*Λ, Λ ≤ 2ε^{-1/(2α)}, K^{-α} ≥ 1/2; the exponent identity is exact. The bound obtained is κηε^{-1/2}2^{(n-1)/2}/8 = 2Θ2^{(n-1)/2}, a factor 2 to spare. |
| 20 | 109-111 | Marks and the definition of y(x,j) | Lemma 2 | TRUE | All the laws used exist by rows 16-17. J_N, J_{N-1}, ..., J_0 is well defined. |
| 21 | 113 | Lemma 3: (a, ins) has the law of the model | Lemma 2 | TRUE | J_m depends only on levels above m. w ∈ W_m: the mixture of row 16. w ∉ W_m: p_m D(·\|loc) + (1-p_m) D(·\|not loc). So J_0 has law P, independent of σ and across (x,j). |
| 22 | 115-117 | Lemma 4: a jump with χ = C..C L lands at β_{m-1} + v_m with offsets z_i | boxes | TRUE | β_{i-1}(x') = M_i(β_i(x)+J_i) + z_i with \|z_i\| ≤ M_i/8, then uniqueness. |
| 23 | 119 | Lemma 5: adaptive reading | independence | TRUE | Standard; all marks are discrete. |
| 24 | 123-125 | Lemma 6: the extended list is legal, 1+γ-b jumps, targets stay active | arrive, sleepTry | TRUE | x untoppled holds ≥ 1+γ active particles (a woken sleeper holds ≥ 2) with counter 0. γ = 1: the sleeps before τ do nothing, then come the jump at τ and one more instruction, whose bit b = σ(x,τ+1) is fresh. y ≠ 0 a.s., so targets receive a particle. |
| 25 | 131-133 | m_1, m_{n+1}, h_n; what a trial returns | - | TRUE | Definitions; the property is proved in row 29. |
| 26 | 135 | T_1(e) | Lemmas 4, 6 | TRUE | x' = x + v_1 is the target of the jump (Lemma 4, m = 1). On success at least K_1-1 jumps were emitted. For x' = 0 see remark R1. |
| 27 | 137-141 | T_{n+1}(e); k ≤ h_n | Lemmas 4, 2(e), 9, (iv) | TRUE | e' is exactly x + y(x,j). m_n ≥ m_1 ≥ Θ/4 ≥ 2k+2, so h_n ≥ k+1. J_n ≤ h_n by definition. Lemma 9 does not use the trials, so no circle. |
| 28 | 143-145 | Lemma 7(a): all sites stay in the box of e with w_i ∈ W_i | induction | TRUE | n = 1: at most K_1-1 steps ≤ cut_1, K cut_1 = M_1/100. Level n+1: at most K_{n+1} box steps ≤ cut_{n+1}, total M/100; M/8 + M/100 ≤ M/4. Failed and only-queued boxes are covered. |
| 29 | 143, 147 | Lemma 7(b): returned jumps as stated, nothing beyond χ_1..χ_n read | induction | TRUE | Returned entries have index > h_n; used entries have index ≤ h_n, so no returned jump was ever used at its level. |
| 30 | 143, 147 | Lemma 7(c): no mark read twice | (b), (d) | TRUE | A site is processed once (a, σ, χ_1 read then), a queued jump is taken once, a box is tried once, χ_{n+1}, v, z of a jump are read at its single use. The success test reads χ_{n+1} only of unused entries. |
| 31 | 143, 147 | Lemma 7(d): distinct boxes use disjoint marks | (a) | TRUE | Marks are indexed by sites and jumps from those sites. |
| 32 | 149-151 | Lemma 8: π_n independent of e and N; same conditional probability on unread boxes | Lemmas 5, 7 | TRUE | n = 1: the laws of a, σ, χ_1, v_1 do not depend on the site; coincidences depend on relative steps. n+1: the outer run sees an inner trial only through success and the box index; entries are fresh; inner probability π_n whatever z is; laws of χ_{n+1}, v_{n+1} do not involve N. |
| 33 | 153 | Lemma 9: m_{n+1} ≥ 2m_n, m_1 ≥ Θ/4 | 2(e), Θ ≥ 8 | TRUE | K_{n+1}ω_{n+1} ≥ Θ2^{n/2} ≥ 8. |
| 34 | 157 | Lemma 10: queue supermartingale | - | TRUE | e^{-θQ} stopped at 0, then the maximal inequality. |
| 35 | 159 | Lemma 11: lower tail | Chernoff | TRUE | (1/2)^2/2 = 1/8, with domination. |
| 36 | 161-165 | Lemma 12: π_1 ≥ 3a/2 | 2(c),(d), 5, 6, 10, 11 | TRUE | Hit probability ≤ Kε/p_1 ≤ (16/15)η ≤ 2η ≤ g/8. EX* ≥ (1-g/8)^2(1+g) ≥ 1+g/2 for g ≤ 1. θ = g/2: 1-θg/2+θ^2 = 1. up_1(1-e^{-g/2}) = 2ap_1 ≥ 15a/8. m_1-1 < Kω_1/4 ≤ (K-1)ω_1/2 as K ≥ 2; e^{-Θ/16} ≤ 3a/8. 15a/8 - 3a/8 = 3a/2. The walk is continued by independent copies after K sites and compared correctly. |
| 37 | 169 | Lemma 13: each use queues a new box with probability ≥ q | 2(c),(d), 7, 8 | TRUE | Tried ≤ 1+J_n+k(K_{n+1}-1) ≤ (k+2)K_{n+1}, K_{n+1} = 2^nK, atoms of level n+1 are ≤ (ε/c0)2^{-n}/p. Product ≤ (k+2)η/(c0 p) ≤ 1/(8p) ≤ 2/15 ≤ 1/4. (15/16)(3/4)a ≥ a/2 = q. The bound on the number tried is deterministic, so it holds at every use. An untried box is unread, so Lemma 8 applies. |
| 38 | 171 | Root queues > qJ_n/2 boxes; walk reaches K_{n+1} | 10, 11 | TRUE | E e^{-(X-1)} ≤ e^{1-kq(1-1/e)} with kq ≥ 2: exponent ≤ -0.26. Errors e^{-qJ_n/8} and e^{-qJ_n/2}. |
| 39 | 173-175 | m_{n+1} of the unused entries are C; sizes of the three errors | 9, 11 | TRUE | At least K_{n+1}m_n/2 unread entries; m_{n+1}-1 < Kmω/4 ≤ ⌈Km/2⌉ω/2, error e^{-K_{n+1}m_nω_{n+1}/16}. J_n ≥ min(⌊2^{n-1}m_1/2⌋, 2^nK) ≥ 2^{n-1}J* since m_1 ≥ ⌈Θ/4⌉. Kmω/16 ≥ m_n/2 ≥ 2^{n-1}J*, and q/8 ≤ 1. |
| 40 | 179 | Lemma 14: π_N ≥ a | 8, 12, 13, (vi) | TRUE | Strong induction; π_n for n < N is the same at top level N (row 32). Σδ_n ≤ 3Σe^{-qJ*n/8} ≤ 1/3; (3a/2)(2/3) = a. Uniform in N and α ≤ α0. |
| 41 | 181-183 | Lemma 15: law{R ≥ K_N} ≥ a | 3, 6, 7, 14 | TRUE | The origin is processed first with γ = 0. Every later processed site is the target of a jump just made and has not been toppled, so Lemma 6 applies; a sleeper e' processed with γ = 0 is allowed. K_N = K_{(N-1)+1} distinct level-(N-1) boxes give K_N distinct sites. |
| 42 | 185 | Conclusion | 15 | TRUE | {R ≥ K_N} is measurable, decreasing, K_N = 2^{N-1}K → ∞ with K ≥ 2; continuity from above gives θ ≥ a > 0; ρ⋆ ≤ r < 1. |

#### Part 2: statement and definitions against Lean

`LongRange/Statements.lean` of the files in `lean/arw-longrange` (sha256 ecb74edf1de7) and, for `arrive`, `sleepTry`, `actives`, `ArwMonotonicity/Statements.lean` lines 52-67 in [the copy of that library which the build uses].

| definition | verdict |
|---|---|
| arrive | SAME |
| sleepTry | SAME |
| topple (with useStep) | SAME |
| Legal (with run) | SAME |
| range (R) | SAME |
| seedInit | SAME |
| law (with coin, instrLawP, stepLaw, stepP, eps) | SAME |
| theta | SAME |
| rhoStar | SAME. The text does not fix inf of the empty set (Lean: 0). The second clause of the theorem makes the set non-empty, so nothing depends on it. |
| BelowOneStatement | SAME |

The theorem number cited on page 1 (Theorem 1.1) agrees with the numbering of the source file (`t:main`, first theorem of section 1). The path `results/11-long-range/longrange.pdf` in the public repository was not checked. (Note added later: the paragraph which this remark is about is no longer in the file.)

#### Part 3: misprints and notation

No wrong index or sign and no reference to a lemma that says something else was found. The typeset pages show no broken formula. Optional changes; none affects a step:

| # | line | what | suggestion |
|---|---|---|---|
| R1 | 135, 183 | "process x' with γ = a(x')" would not meet the condition of Lemma 6 at x' = 0. In the run T_N(0) this does not occur: the origin is processed first, and no later box contains it (Lemma 7(a); a box is tried once). The text leaves this to the reader. | In Lemma 15 add: "the origin is processed first and lies in no box tried later". |
| R2 | 109 | "loc" was defined in Lemma 2 at level n and depends on the level. | "loc_m = {\|y\| ≤ cut_m}". |
| R3 | 109-111, 139 | J_m is a random displacement in section 2; J_n = min(h_n, K_{n+1}) is a number of entries in section 4. Lemma 8 lists "J_n" among parameters. | Rename the number, for example H_n. |
| R4 | 99 | e1 is not defined (first unit vector); e also names a site. | "where e1 is the first unit vector". |
| R5 | 113 | Typeset as "has the law law d λ α r". | Set "law" (the measure) in typewriter, or write "has the law of the environment". |
| R6 | 194 | "none is of this typeset file" will be out of date once readings of this file are entered. | Update when the readings are listed. |

Not checked, outside the three parts: the Provenance claims about the plain-text source (its SHA-256 and that the typesetting changed no statement).

## Reading 6 (the typeset file; Claude Opus 5.5). First line: TRUE

below-one.tex: TRUE (deciding row 1.44, the conclusion; no row of Part 1 is FALSE or UNCLEAR)

### Reading of below-one.tex

Read: the whole .tex file (208 lines), `LongRange/Statements.lean`, `LongRange/ArrivalPiece.lean` lines 50-90, `NOTICE.md`.
The sha256 of the .tex file could not be checked (no shell). Line numbers are those of the .tex file.
Every estimate below was done again by me from the text; the Lean proof (`LongRange/ShortClose.lean`) was not used as an argument.
Notation of the text: s = λ/(1+λ), u = 1-s, r = (1+s)/2, g = u/2 ≤ 1/2 (line 56).

#### Part 1: lemmas, constants, trials, conclusion

| # | Line | Claim | Uses | Verdict | Reason |
|---|---|---|---|---|---|
| 1.1 | 66, 68 | Lemma 1(a): c_0 α ≤ ε ≤ C_0 α and ε ≤ 1, for α ∈ (0,1], with c_0 ∈ (0,1], C_0 ≥ 1 depending on d only | number of lattice points in the shells {R<\|y\|≤2R}, the bound α/2 ≤ 1-2^{-α} ≤ α | TRUE | Sum over dyadic shells: S = Σ_{x≠0}\|x\|^{-d-α} is between c2^{-d-1}/α and 2d + 2C/α ≤ (2d+2C)/α. The bound 1-2^{-α} ≥ α/2 holds on [0,1] because the function is concave with values 0 at α = 0 and 1/2 at α = 1. S ≥ 2d gives ε ≤ 1/(2d) ≤ 1. The proof is a sketch with unnamed constants c, C (row 1.47). |
| 1.2 | 66, 68 | Lemma 1(b): P(y) ≤ ε | \|y\| ≥ 1 for y ≠ 0 | TRUE | \|y\|^{-d-α} ≤ 1. |
| 1.3 | 66, 68 | Lemma 1(c): c_0 ρ^{-α} ≤ T(ρ) ≤ C_0 ρ^{-α}, ρ ≥ 1 | shells around ρ, (a) | TRUE | Σ_{\|y\|>ρ} is between c2^{-d-α}ρ^{-α}/(1-2^{-α}) and Cρ^{-α}/(1-2^{-α}); multiply by ε ∈ [c_0α, C_0α] and use α/2 ≤ 1-2^{-α} ≤ α. The shell lower count cR^d holds for every R ≥ 1 (even for small R the shell contains a point). |
| 1.4 | 73 | Constants a = u(1-e^{-g/2})/2, q = a/2, k = ⌈2/q⌉, κ = c_0 8^{-d}(1+√d)^{-d-1}, η = min(g/16, c_0/(8(k+2))) | c_0 | TRUE | Each depends only on d (through c_0) and λ (through u, g); none uses α or n. Order 1 → 2 has no circle. |
| 1.5 | 76 | (i) η/ε ≥ max(2,k) | ε → 0 | TRUE | ε ≤ C_0α → 0. I find no use of the part "≥ k"; only η/ε ≥ 2 (so K ≥ η/(2ε), K ≥ 2) is used, in 2(e) and Lemma 12. |
| 1.6 | 76 | (ii) C_0(1+1/c_0)ε^{1/2} ≤ g/8 | ε → 0 | TRUE | Possible for small α. Used in 2(c) both for n = 1 (C_0 ε^{1/2}) and for n ≥ 2 ((C_0/c_0)ε^{1/2}). |
| 1.7 | 76 | (iii) ε^α ≥ 1/2; α(1+2/d) ≤ 1/2; 102^{-α}2^{-α}2^{-α/d} ≥ 1/2 | Lemma 1(a) | TRUE | ε^α ≥ (c_0α)^α → 1 because α log α → 0. The limit is enough to get one α_0 below which all of them hold, without monotonicity. For d = 1 the second condition reads 3α ≤ 1/2. |
| 1.8 | 78 | (iv) Θ ≥ 8(k+1), Θ = κηε^{-1/2}/16 | ε → 0 | TRUE | Θ → ∞ because κ, η are fixed. |
| 1.9 | 78 | (v) e^{-Θ/16} ≤ 3a/8 | Θ → ∞ | TRUE | a > 0 is fixed. |
| 1.10 | 78 | (vi) J* = min(⌊⌈Θ/4⌉/2⌋, K), with 3Σ_{n≥1}e^{-qJ*n/8} ≤ 1/3 | Θ, K → ∞ | TRUE | The sum is 3/(e^{qJ*/8}-1), which tends to 0. |
| 1.11 | 80, 83 | α_0 ∈ (0,1] exists; nothing depends on n; question (a) | Lemma 1(a) | TRUE | (a) Order 1 → 2 → 3 has no circle: α_0 depends on d, λ only (through c_0, C_0, g, a, k, κ, η). α ≤ α_0 ≤ 1 keeps Lemma 1 valid and gives (1+√d)^{-d-1} ≤ (1+√d)^{-d-α}, which 2(b) needs. d = 1 needs no separate treatment. The text does not say that η ≤ 1 (used in 2(e)), but it follows from η ≤ g/16. |
| 1.12 | 85, 87 | Parameters and boxes: K_n, ρ_n, ρ*_n, Λ, M_n odd, cut_n, D_n, Z_n, W_n, p_n, ω_n; the digits β_n, w_n are unique; the origin has w_n(0) = 0 | — | TRUE | The digits are unique because M_n is odd (balanced residues). cut_n ≥ ρ*_{n-1}Λ ≥ 1 and M_n ≥ 100. ρ*_0 = 1 and ρ*_n = ρ_n for n ≥ 1. 0 = M_n·0 + 0 at every level. |
| 1.13 | 91, 97 | Lemma 2(a): R_{n,w} lives on \|Δ\| ≥ 5M_n/8, hence on \|Δ\| > cut_n and \|Δ\| > ρ_{n-1} | J ≠ 0, w ∈ W_n | TRUE | \|Δ\|_∞ ≥ M_n − M_n/8 − M_n/4 = 5M_n/8. cut_n ≤ M_n/100 because K_n ≥ 1. 5M_n/8 ≥ 62.5ρ*_{n-1} > ρ_{n-1}. |
| 1.14 | 91, 99 | Lemma 2(b): ω_n R_{n,w} ≤ D_{n-1} pointwise | 1(b)(c), \|Z_n\| ≥ (M_n/8)^d, \|Δ\| ≤ (1+√d)M_n\|J\| | TRUE | The map (J,z) ↦ M_nJ+z is injective since \|z\|_∞ < M_n/2. Comparing ω_n ε\|J\|^{-d-α}8^dM_n^{-d}ρ_n^α/c_0 with ε((1+√d)M_n\|J\|)^{-d-α} requires ω_n ≤ c_0 8^{-d}(1+√d)^{-d-α}M_n^{-α}ρ_n^{-α}. This holds by the choice of κ and α ≤ 1. Also \|z−w\| ≤ √d·3M_n/8 ≤ √d M_n\|J\|, and D_{n-1}(Δ) = P(Δ)/T(ρ_{n-1}) ≥ P(Δ) because T ≤ 1. |
| 1.15 | 93, 99 | Decomposition of D_{n-1}; p_n + ω_n < 1 strictly; Res_{n,w} a probability law. Question (b) | (a), (b) | TRUE | (b) The point y = (⌊cut_n⌋+1)e_1 has cut_n < \|y\| ≤ cut_n+1 ≤ 2cut_n ≤ M_n/50 < 5M_n/8, so y ∉ loc and R_{n,w}(y) = 0. P(y) > 0 and \|y\| > cut_n ≥ ρ_{n-1}, so D_{n-1}(y) > 0. Every term of D_{n-1} − ω_nR on {not loc} is ≥ 0 by (b), hence the remaining mass 1−p_n−ω_n ≥ D_{n-1}(y) > 0. This also covers n = 1 (ρ_0 = 0, D_0 = P). |
| 1.16 | 95, 101 | Lemma 2(c): p_n ≥ 1−g/8 ≥ 15/16 | 1(c), (ii) | TRUE | n = 1: 1−p_1 = T(cut_1) ≤ C_0Λ^{-α} ≤ C_0ε^{1/2}, since Λ ≥ ε^{-1/(2α)}. n ≥ 2: 1−p_n = T(cut_n)/T(ρ_{n-1}) ≤ (C_0/c_0)(cut_n/ρ_{n-1})^{-α} ≤ (C_0/c_0)ε^{1/2}, since cut_n/ρ_{n-1} ≥ Λ and ρ_{n-1} ≥ 1. g ≤ 1/2 gives 15/16. |
| 1.17 | 95, 103 | Lemma 2(d): atoms of D_{n-1}(·\|loc) are ≤ ε/p_1 (n = 1) and ≤ (ε/c_0)2^{-(n-1)}/p_n (n ≥ 2) | 1(b)(c) | TRUE | (b) n ≥ 2: for \|y\| > ρ_{n-1}, P(y)/T(ρ_{n-1}) ≤ ερ_{n-1}^{-d-α}/(c_0ρ_{n-1}^{-α}) = (ε/c_0)ρ_{n-1}^{-d} = (ε/c_0)2^{-(n-1)}. Conditioning on loc divides by p_n. n = 1: P(y) ≤ ε. Both cases are right. |
| 1.18 | 95, 105 | Lemma 2(e): K_nω_n ≥ Θ2^{(n-1)/2}. Factor asked in (b) | (i), (iii), M_n ≤ 102K_nρ*_{n-1}Λ, Λ ≤ 2ε^{-1/(2α)} | TRUE | (b) I get M_n^{-α}ρ_n^{-α} = (102·2·2^{1/d})^{-α}K^{-α}ε^{1/2}2^{-(n-1)α(1+2/d)} ≥ ε^{1/2}2^{-(n-1)/2}/4 (using K^{-α} ≥ (ε/η)^α ≥ ε^α ≥ 1/2, which needs η ≤ 1). With K ≥ η/(2ε) this gives K_nω_n ≥ κηε^{-1/2}2^{(n-1)/2}/8 = 2Θ2^{(n-1)/2}. The factor holds with a margin of 2. |
| 1.19 | 109, 111 | Marks and the definition of J_{m-1} and y(x,j) | Lemma 2 | TRUE | The marks take countably many values, and different (x,j) have different marks. For w ∉ W_m both C and O use o_m(w) ~ D_{m-1}(·\|not loc) with total weight 1−p_m. Together with L this gives D_{m-1} again. |
| 1.20 | 113 | Lemma 3: (a, ins) has law `law d λ α r` | Lemma 2 | TRUE | J_{m-1} is a function of J_N and the marks of levels ≥ m, so J_m is independent of the level-m marks; Lemma 2 (or, for w ∉ W_m, the direct mixture of row 1.19) gives J_{m-1} ~ D_{m-1}. σ, a, and J_0 for different (x,j) are independent. |
| 1.21 | 115, 117 | Lemma 4: if χ_1..χ_{m-1} = C, χ_m = L and w_i(x) ∈ W_i (i < m), then β_{m-1}(x') = β_{m-1}(x)+v_m and w_i(x') = z_i | uniqueness of the digits | TRUE | Upward induction from x' = x+J_0: β_{i-1}(x)+J_{i-1} = M_i(β_i(x)+J_i)+z_i with \|z_i\|_∞ ≤ M_i/8 ≤ (M_i−1)/2. J_{m-1} = v_m whatever J_m is, so the levels above m do not matter. |
| 1.22 | 119 | Lemma 5: adaptive reading of independent coordinates | — | TRUE | Standard. The marks are discrete, so summing over the countably many histories is legitimate. |
| 1.23 | 123, 125 | Lemma 6: one arrival. Legality, number of jumps 1+γ−b, b fresh Bernoulli(s), targets keep a particle | `arrive none = some 2`, `sleepTry` on ≥ 2 particles | TRUE | γ = 1 needs x ≠ 0 and a(x): the state is none before l, so it is ≥ some 2 after an arrival. The sleeps before τ do nothing, and after the jump at τ at least one particle is left for τ+1. The jumps made are determined by σ(x,0) or σ(x,τ+1) and not by the true number of particles. y ≠ 0 a.s., and other topplings never lower a count (cf. `useStep_other`, `LongRange/ArrivalPiece.lean:79`). |
| 1.24 | 131 | m_1, m_{n+1}, h_n | 2(e) | TRUE | Definitions only; they are positive integers by 2(e). |
| 1.25 | 133, 135 | Definition of T_1(e); success = K_1 sites processed and ≥ m_1 C among the first K_1−1 emitted jumps | Lemma 6 | TRUE | There are always at least K_1−1 emitted jumps on {K_1 processed}: each processed site other than e consumed a distinct emitted L-jump. Queued jumps have χ_1 = L, so y = v_1 and x' is the true target. |
| 1.26 | 137, 139 | Definition of T_{n+1}(e): tried boxes, use of an entry, root uses 1..J_n, other boxes 1..k, success | Lemma 4 | TRUE | By Lemma 4 with m = n+1, e' is the target of the used jump. Its digits z_i make it central up to n. "J_n" here clashes with the mark J_n of line 111 (row 3.2). |
| 1.27 | 141 | k ≤ h_n | 2(e), (iv), Lemma 9 | TRUE | m_n ≥ m_1 ≥ Θ/4 ≥ 2k+2, so h_n ≥ k+1. J_n ≤ h_n by definition, so used indices ≤ h_n < listed indices. Lemma 9 is a forward reference but does not depend on line 141. |
| 1.28 | 143, 145 | Lemma 7(a): all processed sites, including those of tried boxes, lie in the level-n box of e with w_i ∈ W_i | cut_n, Lemma 4 | TRUE | n = 1: depth ≤ K_1−1 in the processing tree, so the displacement is ≤ (K_1−1)cut_1 < M_1/100, and \|w_1\|_∞ ≤ M_1/8+M_1/100 ≤ M_1/4 < (M_1−1)/2. Level n+1: processed boxes have depth ≤ K_{n+1}−1 and tried boxes ≤ K_{n+1}, with steps \|v_{n+1}\| ≤ cut_{n+1}. This gives \|w_{n+1}\| ≤ M_{n+1}/8+M_{n+1}/100 for a box that fails, succeeds, is queued or is processed. |
| 1.29 | 143, 147 | Lemma 7(b): returned jumps are as stated; nothing beyond χ_1..χ_n read | definitions | TRUE | Listed entries have index > h_n and are never used. Their z_1..z_n, v_m are read only at a use, and a jump is used at most once and then never listed again. At level n+1, χ_{n+1} of the returned entries is read in the success test, so "beyond χ_1..χ_{n+1}" is meant there. |
| 1.30 | 143, 147 | Lemma 7(c): no mark read twice. Question (c) | (a) | TRUE | (c) a, σ are read only when a site is processed, which happens once; χ_1 when a jump is emitted; v_1 when it is taken from the queue; χ_{n+1}, v_{n+1}, z_{1..n} at the one use, or χ_{n+1} in the success test for indices in (h_n, m_n]. A box that is tried and fails stays marked, is not tried again, and its sites are not processed again. I found no mark read before the text says so. |
| 1.31 | 143, 147 | Lemma 7(d): distinct processed level-n boxes use disjoint marks | (a) | TRUE | The marks of (x,j) belong to the box of x. |
| 1.32 | 149, 151 | Lemma 8: π_n does not depend on e or N; the conditional success probability is π_n if no mark of the box was read | Lemmas 5, 7, translation invariance of the marks | TRUE | (c) n = 1: the marks are i.i.d. over (x,j), so the run of T_1(e) relative to e has a law that does not depend on e. n+1: the run depends on the T_n(e') only through success and box index; the entries' level-(n+1) marks are fresh (Lemma 5); induction gives π_n for every untried box whatever z is. The site x = 0 is a central site like any other: the root is processed with γ = 0 and a(e) is not read. N enters only through J_N, which no trial reads. |
| 1.33 | 153 | Lemma 9: m_{n+1} ≥ (K_{n+1}ω_{n+1}/4)m_n ≥ 2m_n, m_1 ≥ Θ/4, m_n ≥ 2^{n-1}m_1 | 2(e), Θ ≥ 8 | TRUE | K_{n+1}ω_{n+1} ≥ Θ2^{n/2} ≥ 8. |
| 1.34 | 157 | Lemma 10: queue with E[e^{-θ(X_t−1)}\|F_{t−1}] ≤ 1 dies with probability ≤ e^{-θQ_0} | — | TRUE | e^{-θQ_{t∧τ}} is a nonnegative supermartingale equal to 1 at τ. Optional stopping at τ∧T and T → ∞ gives the bound. The proof leaves optional stopping implicit. |
| 1.35 | 159 | Lemma 11: P(ΣI_t ≤ q'J/2) ≤ e^{-q'J/8} if P(I_t = 1\|past) ≥ q' | Chernoff | TRUE | Multiplicative Chernoff with δ = 1/2: e^{-δ²μ/2} = e^{-q'J/8}. Conditional domination gives the same exponential-moment bound. |
| 1.36 | 161, 163 | Lemma 12, first part: the queue reaches K processed sites with probability ≥ up_1(1−e^{-g/2}) = 2ap_1 ≥ 15a/8. Question (d) | 2(c)(d), Lemmas 5, 6, 10 | TRUE | (d) Hit probability ≤ Kε/p_1 ≤ η·16/15 ≤ 2η ≤ g/8. X dominates X* = 0 w.p. g/8, else Bin(1+γ−b, p_1); E X* ≥ (1−g/8)²(1+g) ≥ (1−g/4)(1+g) ≥ 1+g/2 for g ≤ 1. With θ = g/2, \|t\| ≤ 1/4 and E e^{-θ(X*−1)} ≤ 1−g²/4+g²/4 = 1. The stopped walk is continued by copies of X*. The real process ends because ≤ 2K jumps are queued, so if the continued walk never hits 0 then K sites are processed. "K arrivals" in line 163 means K processed sites (row 3.7). |
| 1.37 | 165 | Lemma 12, second part, and π_1 ≥ 3a/2 | Lemma 11, 2(e), (v) | TRUE | The indicators [χ_1 = C] in order of emission are i.i.d. Bernoulli(ω_1) after continuation; the union bound does not need independence from the survival event. m_1−1 < Kω_1/4 ≤ (K−1)ω_1/2 because K ≥ 2. e^{-(K−1)ω_1/8} ≤ e^{-Kω_1/16} ≤ e^{-Θ/16} ≤ 3a/8. 15a/8 − 3a/8 = 3a/2. |
| 1.38 | 167, 169 | Lemma 13: each use queues a new box with conditional probability ≥ q | 2(c)(d), Lemmas 7, 8, π_n ≥ a | TRUE | Tried boxes ≤ 1+J_n+k(K_{n+1}−1) ≤ (k+2)K_{n+1}. Hit probability ≤ (k+2)2^nK(ε/c_0)2^{-n}/p_{n+1} ≤ (k+2)η/(c_0p_{n+1}) ≤ (1/8)(16/15) = 2/15 ≤ 1/4. (15/16)(3/4)a = 45a/64 ≥ a/2 = q. |
| 1.39 | 171 | Lemma 13: the root queues > qJ_n/2 boxes except w.p. e^{-qJ_n/8}; the queue then dies before K_{n+1} processed boxes w.p. ≤ e^{-qJ_n/2} | Lemmas 10, 11 | TRUE | (d) X dominates Bin(k,q). E e^{-(X−1)} ≤ e(1−q(1−1/e))^k ≤ e^{1−kq(1−1/e)} ≤ e^{1−1.26} < 1 because kq ≥ 2. The continuation is as in Lemma 12, and the real process is finite. |
| 1.40 | 173 | Lemma 13: fewer than m_{n+1} C among the first ⌈K_{n+1}m_n/2⌉ entries has probability ≤ e^{-K_{n+1}m_nω_{n+1}/16} | Lemma 11 | TRUE | Each box has m_n−h_n ≥ m_n/2 unread entries. m_{n+1}−1 < K_{n+1}m_nω_{n+1}/4 ≤ ω_{n+1}⌈K_{n+1}m_n/2⌉/2. |
| 1.41 | 175 | Lemma 13 sizes: J_n ≥ 2^{n-1}J*, K_{n+1}m_nω_{n+1}/16 ≥ 2^{n-1}J*, so each error ≤ e^{-qJ*2^{n-1}/8}. Question (d) | Lemma 9, 2(e) | TRUE | (d) ⌊2^{n-1}m_1/2⌋ ≥ 2^{n-1}⌊m_1/2⌋ and m_1 ≥ ⌈Θ/4⌉ (m_1 is an integer), so ⌊m_1/2⌋ ≥ J*. K_{n+1}ω_{n+1}/16 ≥ 1/2. The three exponents qJ_n/8, qJ_n/2 and 2^{n-1}J* are all ≥ q2^{n-1}J*/8 (q ≤ 1). Every bound uses only k, q, η, c_0, Θ, K, so it is uniform in n and in α ∈ (0, α_0]. The errors are conditional on root success, so π_{n+1} ≥ π_n(1−δ_n). |
| 1.42 | 179 | Lemma 14: π_N ≥ a for every N. Question (e) | Lemmas 12, 13, (vi) | TRUE | (e) Strong induction: π_n ≥ (3a/2)∏_{m<n}(1−δ_m) ≥ (3a/2)(1−Σδ_m) ≥ a keeps the hypothesis of Lemma 13 at every level. Σ_n δ_n ≤ 3Σ_n e^{-qJ*n/8} ≤ 1/3 because 2^{n-1} ≥ n. |
| 1.43 | 181, 183 | Lemma 15: law{R ≥ K_N} ≥ a for N ≥ 2 | Lemmas 3, 6, 7, 14 | TRUE | The run of T_N(0) is finite (≤ K_1 sites per T_1, ≤ (k+2)K_{n+1} tried boxes per level, τ < ∞ a.s.). Each processed site is a jump target not yet toppled, so Lemma 6 applies along the run, including in boxes that fail. Each processed site is active just before it is toppled, by a legal prefix, so R counts it. K_N distinct processed level-(N−1) boxes give K_N distinct sites. Why x' = 0 never occurs with γ = 1 is not written (row 1.45). |
| 1.44 | 185 | Conclusion: θ_α(r) ≥ a > 0, ρ_⋆ ≤ r < 1, r ∈ [0,1). Question (e) | Lemma 15 | TRUE | (e) {R ≥ K_N} is measurable (countable union of cylinder events), decreases in N, and K_N → ∞, so law{R = ∞} = lim law{R ≥ K_N} ≥ a. R = ∞ means infinitely many distinct sites carry an active particle after some legal list, which is θ_α as defined on line 46. r = (1+s)/2 < 1 lies in the set whose infimum is ρ_⋆. |
| 1.45 | 135, 183 | Remark (unstated step, not a flaw): the site x = 0 in T_1 | Lemma 6 hypothesis "γ = 1 only if x ≠ 0 and a(x)" | TRUE | T_1 processes x' with γ = a(x'), which for x' = 0 with a(0) true would violate Lemma 6's hypothesis. In T_N(0) this cannot happen: the level-1 box of 0 is tried only as the root of T_1(0), where 0 is processed first, and by Lemma 7(a) every other trial stays in boxes not containing 0. The missing sentence, as a repair: "in T_N(0) the origin is processed first, and every other trial stays in boxes not containing 0". For Lemma 8, legality plays no role. |
| 1.46 | 113 | Remark: Lemma 3 cites Lemma 2 also for w_m(x) ∉ W_m | — | TRUE | That case is the direct mixture p_mD(·\|loc)+(1−p_m)D(·\|not loc) = D_{m-1}, not Lemma 2. Exposition only. |
| 1.47 | 68 | Remark: the proof of Lemma 1 is a sketch | — | TRUE | "comparable to" hides the constants c, C of the shell count and the passage from the dyadic sum to the bounds. I filled these in (row 1.1); no gap. |

No step was found that is wrong or incomplete in a way that affects the result. Rows 1.45-1.47 are the only places where something is not written.

#### Part 2: "Statement and definitions" (lines 34-50) against `LongRange/Statements.lean`

| Definition | Text line | Lean (file:line) | Verdict |
|---|---|---|---|
| walk ε, P, \|·\| (extra row) | 38 | `euclNorm` Statements.lean:18, `weight` :21, `eps` :25, `stepP` :28, `stepLaw` :34 | SAME for α > 0. Lean also defines them for α ≤ 0, where the tsum is not summable and is set to 0; the text does not cover that case. |
| arrive | 40 | not defined in the folder: `ArwMonotonicity` (source M of NOTICE.md:56) is not among [the files the reader had] (searched for "sleepTry" and "namespace ArwMonotonicity": nothing found) | No definition to compare. The lemmas that use it agree: `two_le_arrive` (ArrivalPiece.lean:58) closes the none case by `le_rfl` (actives (arrive none) = 2) and the some k case by `change 2 ≤ k + 1`, i.e. arrive (some k) = some (k+1); `actives_arrive` :54. |
| sleepTry | 40 | definition not found (same search) | No definition to compare. `sleepTry_of_two` (ArrivalPiece.lean:69) shows sleepTry (some (k+2)) = some (k+2) by `rfl`. The values at some 1, some 0, none (text: none, some 0, none) are not visible in the folder. |
| topple | 42 | `useStep` Statements.lean:72, `topple` :80, `run` :85 | SAME for legal topplings (next instruction at index = counter, counter +1, counters start at 0 in `run`). First difference: Lean also defines a jump from a site in state none. It sets x to `some (actives none - 1)` = some 0 (truncated subtraction, so the sleeper disappears); the text ("removes one active particle") leaves this case undefined. It occurs only in topplings that are not legal. |
| Legal | 42 | `Legal` Statements.lean:90 | SAME: for every k < length, 0 < actives of the state of l[k] after the first k topplings. |
| range (R) | 46 | `range` Statements.lean:102, `R` :117 | SAME: encard (in ℕ∞) of the sites x with some legal list l and 0 < actives at x after l, from `seedInit ω.1`. |
| seedInit | 44 | `seedInit` Statements.lean:106 | SAME: some 1 at 0, otherwise none if a x, else some 0. |
| law | 44 | `law` Statements.lean:67, `coin` :44, `instrLawP` :59 | SAME for r ∈ [0,1], α > 0, λ > 0: product of Bernoulli(r) bits and i.i.d. instructions (none with mass s, some y with mass u·P(y)). Lean takes `ENNReal.ofReal` of every weight and so accepts any real r, λ, α; the text does not cover these. |
| theta | 46 | `theta` Statements.lean:120 | SAME: `(law d lam α r).real {ω \| R ω = ⊤}`. |
| rhoStar | 46 | `rhoStar` Statements.lean:123 | SAME on a nonempty set: sInf of {r ∈ [0,1] : 0 < theta}. First difference: on the empty set Lean gives sInf ∅ = 0, while the text's inf is not defined there. Irrelevant here, since the theorem makes the set nonempty. |
| BelowOneStatement | 48-50 | `BelowOneStatement` Statements.lean:199 | SAME: ∀ d ≥ 1, ∀ λ > 0, ∃ α₀ > 0, ∀ α ∈ (0, α₀], rhoStar < 1 ∧ ∃ r ∈ [0,1), 0 < theta. The text names the Lean declaration `BelowOne_holds` (line 194). It exists at `LongRange/ShortClose.lean:43` with type `BelowOneStatement`; its proof was not read. |

#### Part 3: misprints of the typeset text

| # | Line | Misprint | Correction |
|---|---|---|---|
| 3.1 | 73 vs 44, 60, 109, 135 | The letter a is both the sleeper bits a(x) and the constant a = u(1−e^{-g/2})/2 (e.g. "γ = a(x')" at 135 and "π_N ≥ a" at 179). | Rename the constant, e.g. a ↦ a_*. |
| 3.2 | 139 vs 109, 111, 113 | J_n = min(h_n, K_{n+1}) clashes with the mark variables J_m (J_N ~ D_N, J_{m-1}) of the section Marks. | Rename the number of root entries, e.g. J'_n. |
| 3.3 | 68, 89 vs 46 | R is the range (46), the shell radius in the proof of Lemma 1 (68), and R_{n,w} (89). | Use another letter for the radius. |
| 3.4 | 58 vs 133 | T(ρ) (tail) and T_n(e) (trial) use the same letter. | Rename one of them. |
| 3.5 | 149, 157, 159 vs 38, 58 | P is the step law and also probability ("π_n = P(T_n(e) succeeds)", Lemmas 10, 11). | Write ℙ for probability. |
| 3.6 | 40, 42 vs 73, 139 | k is the number of particles in `some k` and the constant k = ⌈2/q⌉ ("entries 1..k"). | Different letters. |
| 3.7 | 163 | "the queue survives to K arrivals": the root is not an arrival, and arrivals at processed sites do not count. | "until K sites are processed". |
| 3.8 | 147 | Lemma 7(b) at level n+1: χ_{n+1} of the returned entries has been read (success test, line 139), so "beyond χ_1..χ_n" must be read with n+1. | "nothing of them beyond χ_1..χ_n has been read", for the trial of level n. |
| 3.9 | 183 | "(For N = 1 the count of distinct sites gives it too.)" but Lemma 15 is stated for N ≥ 2 (line 181). | State Lemma 15 for N ≥ 1, or drop the remark. |
| 3.10 | 113 | Lemma 3 cites Lemma 2 also for the case w_m(x) ∉ W_m. | "by Lemma 2, or directly when w_m(x) ∉ W_m". |

No undefined symbol and no wrong sign or index was found in the formulas themselves. Each reference to a lemma (2(a)-(e), 4, 5, 6, 7(a)(d), 8, 9, 10, 11, 12, 13, (i)-(vi)) was checked against what that lemma says and matches.

## Remarks that were not carried into the text

Neither reading 5 nor reading 6 found a step wrong. These remarks are left as remarks. Line numbers are
those of `below-one.tex`.

**The origin in the first trial** (remark R1 of reading 5, row 1.45 of reading 6). Adding the sentence to
the proof of Lemma 15 would add to a step of a proof, which would then need another reading.

| # | line | what | suggestion |
|---|---|---|---|
| R1 | 135, 183 | "process x' with γ = a(x')" would not meet the condition of Lemma 6 at x' = 0. In the run T_N(0) this does not occur: the origin is processed first, and no later box contains it (Lemma 7(a); a box is tried once). The text leaves this to the reader. | In Lemma 15 add: "the origin is processed first and lies in no box tried later". |

| # | Line | Claim | Uses | Verdict | Reason |
|---|---|---|---|---|---|
| 1.45 | 135, 183 | Remark (unstated step, not a flaw): the site x = 0 in T_1 | Lemma 6 hypothesis "γ = 1 only if x ≠ 0 and a(x)" | TRUE | T_1 processes x' with γ = a(x'), which for x' = 0 with a(0) true would violate Lemma 6's hypothesis. In T_N(0) this cannot happen: the level-1 box of 0 is tried only as the root of T_1(0), where 0 is processed first, and by Lemma 7(a) every other trial stays in boxes not containing 0. The missing sentence, as a repair: "in T_N(0) the origin is processed first, and every other trial stays in boxes not containing 0". For Lemma 8, legality plays no role. |

**Letters with two meanings and wordings** (reading 6, part 3, rows 3.1 and 3.3 to 3.10; row 3.2 is the
renaming of `J_n`, done above).

| # | Line | Misprint | Correction |
|---|---|---|---|
| 3.1 | 73 vs 44, 60, 109, 135 | The letter a is both the sleeper bits a(x) and the constant a = u(1−e^{-g/2})/2 (e.g. "γ = a(x')" at 135 and "π_N ≥ a" at 179). | Rename the constant, e.g. a ↦ a_*. |
| 3.3 | 68, 89 vs 46 | R is the range (46), the shell radius in the proof of Lemma 1 (68), and R_{n,w} (89). | Use another letter for the radius. |
| 3.4 | 58 vs 133 | T(ρ) (tail) and T_n(e) (trial) use the same letter. | Rename one of them. |
| 3.5 | 149, 157, 159 vs 38, 58 | P is the step law and also probability ("π_n = P(T_n(e) succeeds)", Lemmas 10, 11). | Write ℙ for probability. |
| 3.6 | 40, 42 vs 73, 139 | k is the number of particles in `some k` and the constant k = ⌈2/q⌉ ("entries 1..k"). | Different letters. |
| 3.7 | 163 | "the queue survives to K arrivals": the root is not an arrival, and arrivals at processed sites do not count. | "until K sites are processed". |
| 3.8 | 147 | Lemma 7(b) at level n+1: χ_{n+1} of the returned entries has been read (success test, line 139), so "beyond χ_1..χ_n" must be read with n+1. | "nothing of them beyond χ_1..χ_n has been read", for the trial of level n. |
| 3.9 | 183 | "(For N = 1 the count of distinct sites gives it too.)" but Lemma 15 is stated for N ≥ 2 (line 181). | State Lemma 15 for N ≥ 1, or drop the remark. |
| 3.10 | 113 | Lemma 3 cites Lemma 2 also for the case w_m(x) ∉ W_m. | "by Lemma 2, or directly when w_m(x) ∉ W_m". |

**A limit of reading 6:** it did not have the file with the definitions of `arrive` and `sleepTry`
(part 2 of that reading). Reading 5 had it and compared them.
