# The statements with Mathlib only

The theorems of this folder are restated here using nothing but Mathlib and proved from the library.
[leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved from the library is what is
restated. The vocabulary restates the definitions that the statements use, under their library names. To read what is
claimed, the challenge and the vocabulary are enough.

A site of `ℤ^d` with at least `q a` chips sends `a` groups of `q` chips to independent uniform nearest neighbours. The
driven chain on a finite set `V` adds one chip at a uniform site and stabilizes. The cyclic rule of `a` is the same model
with `q = 1`.

| Theorem | Claim |
| --- | --- |
| `density` | every `a ≥ 2` and `d ≥ 1`, with one `ρ` for all `q ≥ 1`: exactly one stationary law on every nonempty finite set; it is the law of `q η + ξ` with `η` stationary for the cyclic rule and independent uniform remainders `ξ`; the variance of the number of chips in a set `I` is `q²` times that of `η` plus `(q² − 1)/12` times the number of sites of `I`; on large cubes the mean number of chips per site is close to `q ρ + (q − 1)/2` |
| `line` | intervals of `m` sites of `{1, ..., n}`: a bound `C m^(2β)` for the variance under the cyclic rule passes to the groups, after `(q² − 1) m/12` is taken away; for `a = 2` there is such a bound with `β < 1/2` |

The first half of `line` has the bound for the cyclic rule as a hypothesis. `ρ` is the stationary density of the cyclic
rule; that it is a Poisson threshold is not part of the statement.

| File | Role |
| --- | --- |
| [`Challenge.lean`](Challenge.lean) | The theorems, with the intentional `sorry`s of a challenge. **Read this file**, with the vocabulary. |
| [`Vocabulary/Statements.lean`](Vocabulary/Statements.lean) | The rule and its driven chain, the groups and their driven chain, the cyclic rule, means and variances. The rule and its chain are those of [`stored-chips`](../../stored-chips/StoredChips/Statements.lean). |
| [`Solution.lean`](Solution.lean) | The same statements, proved from the library. |
| [`comparator.json`](comparator.json) | The modules, the theorem names and the permitted axioms. |
| [`Axioms.lean`](Axioms.lean) | The axiom report of the theorems. |

Run `./scripts/run_comparators.sh` from the folder `stored-chips-groups`.
