import ArwHighDimensionAudit.Vocabulary.ArwMonotonicity.Absorption
import ArwHighDimensionAudit.Vocabulary.ArwMonotonicity.BStatements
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

/-- `{-n, ..., n}^d`. -/
def box (d n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- The origin, as a site of a box. -/
def origin (d n : ℕ) : box d n :=
  ⟨0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨by simp, by simp⟩⟩

/-- Independent Poisson(`r`) numbers of active particles. -/
noncomputable def input {V : Type} [Fintype V] (r : ℝ≥0) : Measure (V → ℕ) :=
  Measure.pi fun _ => ProbabilityTheory.poissonMeasure r

/-- Probability that at least `K` instructions are used at the origin when the box is
stabilized from Poisson(`r`) input. -/
noncomputable def reachProb (d : ℕ) (lam : ℝ) (r : ℝ≥0) (n K : ℕ) : ℝ :=
  ∫ h, reachX (grid d lam (box d n)) (origin d n) (Finset.univ.erase (origin d n)) K
    (fun v => some (h v)) ∂input r

/-- Fixation at Poisson mean `r`: the number of instructions used at the origin of the boxes is
tight.

In words, `reachX N x U K` of the library, for `U` all sites of `N` but `x`, is the probability
that at least `K` instructions are used at `x` when `N` is stabilized: it stabilizes `U`, then, if
`x` has an active particle, uses one instruction at `x` and asks for `K - 1` more, and otherwise
gives `0`. So `reachProb d lam r n K` is the probability, over Poisson(`r`) input and the
instructions, that at least `K` instructions are used at the origin when `[-n, n]^d` is
stabilized, and `Fixates` says that this is small for large `K`, uniformly in `n`. That this is
fixation of the continuous-time system is not formalized. -/
def Fixates (d : ℕ) (lam : ℝ) (r : ℝ≥0) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n : ℕ, reachProb d lam r n K < ε

/-- The threshold: the supremum of the fixating Poisson means.

In Lean the supremum of an unbounded set is `0`. This does no harm: if the set were unbounded,
`rhoC` would be `0`, `MissAbove` would then apply to every `r > 0`, and the upper bound
`DensLeOfMiss` would give every limit density at most `0`, although it is at least
`lam / (1 + lam)`. So `MissAbove` together with these facts (and the existence of the limit)
implies that the set is bounded, and boundedness is not a separate hypothesis of any statement.
The conclusion `0 < rhoC` of `DensityConjectureOfRolla` says the same. -/
noncomputable def rhoC (d : ℕ) (lam : ℝ) : ℝ≥0 := sSup {r | Fixates d lam r}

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
