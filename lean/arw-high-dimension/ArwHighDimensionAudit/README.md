# The statements with Mathlib only

Three theorems of this folder are restated here using nothing but Mathlib and proved from the library: the upper half
(`upper_arw`), the walk reading with the tail laws (`tail_arw`) and the rational form of the means
(`rationalModel_arw`). [leanprover/comparator](https://github.com/leanprover/comparator) checks that what is proved
from the library is what is restated. The vocabulary has one file for each module of the libraries that it copies from,
because Lean names some parts of a definition after the module that holds it. To read what is claimed, the challenge
and the vocabulary are enough.

| File | Role |
| --- | --- |
| `Challenge.lean` | The three theorems, with the intentional `sorry`s of a challenge. **Read this file**, with the vocabulary. |
| `Vocabulary/ArwDensity/Defs.lean` | Definitions of [`ArwDensity/Defs.lean`](../../arw-density/ArwDensity/Defs.lean). |
| `Vocabulary/ArwMonotonicity/Grid.lean` | Definitions of [`ArwMonotonicity/Grid.lean`](../../arw-monotonicity/ArwMonotonicity/Grid.lean). |
| `Vocabulary/ArwMonotonicity/Statements.lean` | Definitions of [`ArwMonotonicity/Statements.lean`](../../arw-monotonicity/ArwMonotonicity/Statements.lean). |
| `Vocabulary/HighDimSeeded/Interface.lean` | Definitions of [`HighDimSeeded/Interface.lean`](../HighDimSeeded/Interface.lean). |
| `Vocabulary/HighDimSeeded/Model.lean` | Definitions of [`HighDimSeeded/Model.lean`](../HighDimSeeded/Model.lean). |
| `Vocabulary/HighDimSeeded/Shared.lean` | Definitions of [`HighDimSeeded/Shared.lean`](../HighDimSeeded/Shared.lean). |
| `Vocabulary/HighDimSeeded/Statements.lean` | Definitions of [`HighDimSeeded/Statements.lean`](../HighDimSeeded/Statements.lean). |
| `Vocabulary/Threshold/Statements.lean` | Definitions of [`Threshold/Statements.lean`](../../arw-threshold/Threshold/Statements.lean). |
| `Solution.lean` | The same statements, proved from the library. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the three theorems. |

Run `./scripts/run_comparators.sh` from the folder `arw-high-dimension`.
