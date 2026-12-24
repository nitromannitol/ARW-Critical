# Independent statement comparison

The two main theorems of the library are restated here using nothing but Mathlib, proved from the library, and
[leanprover/comparator](https://github.com/leanprover/comparator) checks that the statements proved from the library are
the restated ones. A reader who wants to know what the results say needs only the challenge and the vocabulary file, not
the library.

| File | Role |
| --- | --- |
| `BallChallenge.lean` | The two statements, each with the intentional `sorry` of a challenge. **Read it**, with its vocabulary. |
| `Vocabulary/Ball.lean` | The graph, the sandpile, the scaling and the two statements, restated under their library names. |
| `BallSolution.lean` | The same statements, proved from `mainTheorem_holds` and `cellBounds_holds`. |
| `ball-comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom reports of the two library theorems. |

## Running the comparator

The tools are built from pinned commits of comparator, lean4export, nanoda_lib and landrun. This needs Linux with
Landlock, git, elan, cargo and go.

```bash
lake exe cache get
lake build PeriodicBall Audit
./scripts/build_comparator_tools.sh /some/new/directory   # prints the four export lines to run
./scripts/run_comparators.sh
```
