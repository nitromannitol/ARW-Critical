# The statement with Mathlib only

The main theorem of the library is restated here using nothing but Mathlib and proved from the
library. [leanprover/comparator](https://github.com/leanprover/comparator) checks that what is
proved from the library is what is restated. To read what is claimed, the challenge and the
vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The theorem `D4Audit.main_theorem`, with the intentional `sorry` of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/Setting.lean` | The objects of the theorem and the statement `D4Audit.MainTheorem`, as in `D4/Statements.lean`. |
| `Vocabulary/Lattice.lean`, `Sobolev.lean`, `Fourier.lean`, `Domain.lean` | The definitions under them, copied word for word from the required libraries. Each file names its sources and their commits. |
| `Solution.lean` | The same statement, proved by `D4.main_theorem`. |
| `Bridge.lean` | Each definition of the vocabulary equals the definition of the library; the kernel checks each equality, proved by `Eq.refl`. A structure and its copy are different types: for the structures that are propositions the two predicates are equal, and a boundary graph of one kind exists if and only if one of the other kind does. The last theorem is `D4Audit.MainTheorem ↔ D4.MainTheorem`, so the statement here is neither weaker nor stronger. |
| `comparator.json` | The modules, the theorem name and the permitted axioms. |
| `Axioms.lean` | The axiom report. |

The vocabulary lives in the namespace `D4Audit` and not under the names of the library, because
the theorem uses private declarations of the library, whose names contain the name of their
module and so cannot be declared again elsewhere.

The vocabulary also carries the few lemmas of the libraries that its definitions need in order
to be defined.

With the pinned tools, run `./scripts/run_comparators.sh` from the folder `lean/divisible-d4`.
