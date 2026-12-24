# The statement with Mathlib only

The main theorem of the library, the further conclusions about the limit and the remaining
conclusions are restated here using nothing but Mathlib and proved from the library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that what is
proved from the library is what is restated. To read what is claimed, the challenge and the
vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorems `D4Audit.main_theorem`, `D4Audit.further_conclusions` and `D4Audit.remaining_conclusions`, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Setting.lean` | The objects of the main theorem and the statement `D4Audit.MainTheorem`, as in `D4/Statements.lean`. |
| `Vocabulary/Further.lean` | The statement `D4Audit.FurtherConclusions` and what it names: the eleven statements and their definitions, as in `D4/Stage2/Statements2.lean` and `D4/Stage2/Further.lean`, with four definitions of the required libraries. |
| `Vocabulary/Third.lean` | The statement `D4Audit.ThirdStage` and what it names: the fourteen statements and their definitions, as in `D4/Stage3/Statements3.lean`, the definitions they use from `D4/Objects.lean` and `D4/Pieces/Charge.lean`, and the walk, its heat kernel and the stopping supremum of the required libraries. |
| `Vocabulary/Lattice.lean`, `Sobolev.lean`, `Fourier.lean`, `Domain.lean` | The definitions under them, copied word for word from the required libraries. Each file names its sources and their commits. |
| `Solution.lean` | The same three statements, proved by `D4.main_theorem`, `D4.further_conclusions` and `D4.thirdStage_proved`. |
| `Bridge.lean` | Each definition of the vocabulary equals the definition of the library; where the two sides are the same term up to names, the kernel checks the equality, proved by `Eq.refl`. A structure and its copy are different types: for the structures that are propositions the two predicates are equal, and a boundary graph of one kind exists if and only if one of the other kind does; the equalities of the statements that name a structure are proved from these. The last results are `D4Audit.MainTheorem ↔ D4.MainTheorem`, `D4Audit.FurtherConclusions ↔ D4.FurtherConclusions` and `D4Audit.ThirdStage ↔ D4.ThirdStage`, so the statements here are neither weaker nor stronger. |
| `comparator.json` | The modules, the three theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report. |

The vocabulary lives in the namespace `D4Audit` and not under the names of the library, because
the theorems use private declarations of the library, whose names contain the name of their
module and so cannot be declared again elsewhere.

The vocabulary also carries the few lemmas of the libraries that its definitions need in order
to be defined.

With the pinned tools, run `./scripts/run_comparators.sh` from the folder `lean/divisible-d4`.
