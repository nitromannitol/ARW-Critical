# Comparing the seven statements

Build Challenge and Solution as separate modules. Vocabulary imports only Mathlib and repeats the model, routing definitions, reversal convention and seven propositions. Challenge imports only Vocabulary. Its seven intentional placeholders specify the targets. Solution imports RotorReversal and applies each corresponding proof from Statements.

From the package directory run the commands in the main README. The Python pair check compares headers, names and imports. The comparator checks the declarations and their dependencies, with Lean replay and nanoda enabled. Only propext, Quot.sound and Classical.choice are permitted. Neither check compares mathematical prose with Lean.
