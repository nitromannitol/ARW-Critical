# Independent statement comparison

The main theorems of the library are restated here using nothing but Mathlib, proved from the library, and
[leanprover/comparator](https://github.com/leanprover/comparator) checks that the statements proved from the library are
the restated ones. A reader who wants to know what the results say needs only the two challenges and the two vocabulary
files, not the library.

| File | Role |
| --- | --- |
| `BallChallenge.lean` | The ball limit, with the intentional `sorry` of a challenge. **Read it**, with its vocabulary. |
| `Vocabulary/Ball.lean` | The graph, the sandpile and the scaling, restated under their library names. |
| `BallSolution.lean` | The same statement, proved from `Sphere.counterexample`. |
| `ball-comparator.json` | The modules, the theorem name and the permitted axioms. |
| `GrowthChallenge.lean` | Three statements on growth matrices, each with the `sorry` of a challenge. **Read it.** |
| `Vocabulary/Growth.lean` | The definitions and the three statements. |
| `GrowthSolution.lean` | The same three statements, proved from the library. |
| `growth-comparator.json` | The modules, the theorem names and the permitted axioms of the second pair. |
| `Axioms.lean` | The axiom reports of the library theorems, checked by `scripts/check_axioms.py`. |

The three statements on growth matrices are: the main statement for every unit vector `n` whose line has no nonzero
integer point; that the matrix is on the boundary for every unit vector `n`; and the example `n = (1, √2)/√3`,
`r = 1/2` with its segment. These are checked by the comparator. Weights and the integer cap `c` are in the library but
NOT checked by the comparator.

## Running the comparator

The tools are built from pinned commits of comparator, lean4export, nanoda_lib and landrun. This needs Linux with
Landlock, git, elan, cargo and go.

```bash
lake exe cache get
lake build
./scripts/build_comparator_tools.sh /some/new/directory   # prints the four export lines to run
./scripts/run_comparators.sh
```
