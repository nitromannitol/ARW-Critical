import ArwHighDimensionAudit.Vocabulary.ArwMonotonicity.Grid
import ArwHighDimensionAudit.Vocabulary.ArwMonotonicity.Statements

/-
The definitions of the module `ArwDensity/Defs.lean` (the library of `arw-density`) that the
statements of the challenge use, restated under their library names. The code is copied from that
module, and the comparator rejects the solution if a definition used by a statement differs.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- One instruction: `none` is a sleep attempt, `some p` a jump in direction `p`. -/
abbrev Instr (d : ℕ) := Option (Fin d × Bool)

instance instMeasurableSpaceInstr (d : ℕ) : MeasurableSpace (Instr d) := ⊤

/-- Sleep with probability `lam / (1 + lam)`, otherwise a uniform neighbour. -/
noncomputable def instrLaw (d : ℕ) (lam : ℝ) : Measure (Instr d) :=
  ENNReal.ofReal (lam / (1 + lam)) • Measure.dirac (none : Instr d)
    + ∑ p : Fin d × Bool,
        ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) • Measure.dirac (some p : Instr d)

/-- The numbers of particles and the instructions at every site. -/
abbrev Stacks (d : ℕ) := (Site d → ℕ) × (Site d → ℕ → Instr d)

/-- Use one instruction at `x`. -/
def useInstr (d : ℕ) (x : Site d) (ins : Instr d) (η : Site d → Option ℕ) : Site d → Option ℕ :=
  match ins with
  | none => Function.update η x (sleepTry (η x))
  | some p =>
    let η' := Function.update η x (some (actives (η x) - 1))
    Function.update η' (nbr x p) (arrive (η' (nbr x p)))

/-- Topple `x`: use its next instruction. The state is the configuration together with the
number of instructions used at each site. -/
def toppleAt (d : ℕ) (ω : Stacks d) (s : (Site d → Option ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  (useInstr d x (ω.2 x (s.2 x)) s.1, Function.update s.2 x (s.2 x + 1))

/-- Number of jumps among the first `k` instructions of `x`. -/
def jumpsOut (d : ℕ) (ω : Stacks d) (x : Site d) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun j => ω.2 x j ≠ none).card

end ArwDensity
