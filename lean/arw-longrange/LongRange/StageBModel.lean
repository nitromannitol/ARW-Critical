/-
The model of the expansion: the gap representation of a stack, initial configurations on any set
of sites, and the model on the torus (lines 93 and 95 of the text). Definitions only.
-/
import LongRange.Model
import LongRange.Walk

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

/-! ## The gap representation -/

/-- The direction of jump `j` of a stack (counted from `0`). It has no meaning when the stack has at
most `j` jumps. -/
noncomputable def gapDir {G : Type*} [Zero G] (a : ℕ → Option G) (j : ℕ) : G :=
  (a (Nat.nth (fun i => a i ≠ none) j)).getD 0

/-- Whether the first instruction after `j` jumps is a sleep. It applies to step instructions and to
moves, in both of which `none` is a sleep. -/
noncomputable def gapBit {α : Type*} (a : ℕ → Option α) (j : ℕ) : Bool :=
  (a (if j = 0 then 0 else Nat.nth (fun i => a i ≠ none) (j - 1) + 1)).isNone

/-- The retention mark which jump `j` reads. -/
noncomputable def gapKeep {α : Type*} (a : ℕ → Option α) (keep : ℕ → Bool) (j : ℕ) : Bool :=
  keep (Nat.nth (fun i => a i ≠ none) j)

/-- The number of jumps a site has made after `n` arrivals in total, when it starts with the stored
bit `a` and has the bits `b`. -/
def gapCount (b : ℕ → Bool) (a : Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else n + a.toNat - (b (n + a.toNat - 1)).toNat

/-! ## Initial configurations and instructions on any set of sites -/

/-- `β x` active particles added at `x`, and a sleeper where `a` says; a sleeper at a site which
receives a particle is reactivated. -/
def initConf {V : Type} (β : V → ℕ) (a : V → Bool) : Conf V :=
  fun x => if β x = 0 then (if a x then none else some 0) else some (β x + if a x then 1 else 0)

/-- One instruction: a sleep with probability `s`, otherwise a jump with law `P`. -/
noncomputable def sleepLaw {G : Type*} [MeasurableSpace G] [MeasurableSpace (Option G)]
    (P : Measure G) (lam : ℝ) : Measure (Option G) :=
  ENNReal.ofReal (sOf lam) • Measure.dirac none + ENNReal.ofReal (uOf lam) • P.map some

/-! ## Retention on the lattice -/

/-- The sleepers, the instructions and independent retention marks. -/
noncomputable def keptLaw (d : ℕ) (lam α r p : ℝ) : Measure (Env d × (Site d → ℕ → Bool)) :=
  (law d lam α r).prod (keepLaw (Site d) p)

/-- The moves of the lattice with the discarded jumps sent to the sink. -/
def keptMoves {d : ℕ} (ω : Env d × (Site d → ℕ → Bool)) : MStacks (Site d) :=
  thin ω.2 (ofSteps ω.1.2)

/-- The sites of `Λ` which are visited when the sites outside `Λ` are never toppled. -/
def boxVisited {d : ℕ} (Λ : Finset (Site d)) (β : Site d →₀ ℕ)
    (ω : Env d × (Site d → ℕ → Bool)) : Set (Site d) :=
  visitedSites (inside (↑Λ) fun _ => 1) (keptMoves ω) (initConf (⇑β) ω.1.1) ∩ ↑Λ

/-! ## The torus -/

/-- One instruction on the torus. -/
abbrev TorusInstr (d N : ℕ) := Option (Torus d N)

instance instMeasurableSpaceTorusInstr (d N : ℕ) : MeasurableSpace (TorusInstr d N) := ⊤

/-- The law of one step on the torus. It is a probability when `1 ≤ d` and `1 < N`. -/
noncomputable def torusStepLaw (d N : ℕ) [NeZero N] (α : ℝ) : Measure (Torus d N) :=
  ∑ x : Torus d N, ENNReal.ofReal (torusStep α x) • Measure.dirac x

/-- The initial sleepers, the instructions and the retention marks on the torus. -/
abbrev TorusEnv (d N : ℕ) :=
  (Torus d N → Bool) × (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool)

/-- Independent sleepers of density `r`, instructions, and marks kept with probability `p`. -/
noncomputable def torusLaw (d N : ℕ) [NeZero N] (lam α r p : ℝ) : Measure (TorusEnv d N) :=
  (Measure.infinitePi fun _ : Torus d N => coin r).prod
    ((Measure.infinitePi fun _ : Torus d N =>
        Measure.infinitePi fun _ : ℕ => sleepLaw (torusStepLaw d N α) lam).prod
      (keepLaw (Torus d N) p))

/-- The moves on the torus with the discarded jumps sent to the sink. -/
def torusMoves {d N : ℕ} (ω : TorusEnv d N) : MStacks (Torus d N) :=
  thin ω.2.2 (ofSteps ω.2.1)

/-- Added particles given on the lattice, read at the shortest representative. -/
def torusArrivals {d N : ℕ} (β : Site d →₀ ℕ) : Torus d N → ℕ := fun t => β (torusLift t)

/-- The sites of the torus which are visited. -/
def torusVisited {d N : ℕ} (β : Site d →₀ ℕ) (ω : TorusEnv d N) : Set (Torus d N) :=
  visitedSites (fun _ => 1) (torusMoves ω) (initConf (torusArrivals β) ω.1)

end ArwLongrange
