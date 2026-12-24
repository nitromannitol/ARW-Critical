import ArwHighDimensionAudit.Vocabulary.ArwDensity.Defs

/-
The definitions of the module `Threshold/Statements.lean` (the library of `arw-threshold`) that the
statements of the challenge use, restated under their library names. The code is copied from that
module, and the comparator rejects the solution if a definition used by a statement differs.
-/

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-- A coin showing `true` with probability `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- The initial sleepers and the instructions at every site. The entry of the first component
at the origin is not used. -/
abbrev Env (d : ℕ) := (Site d → Bool) × (Site d → ℕ → Instr d)

/-- Independent sleepers of density `ρ` and independent instructions. -/
noncomputable def law (d : ℕ) (lam ρ : ℝ) : Measure (Env d) :=
  (Measure.infinitePi fun _ : Site d => coin ρ).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)

/-- One active particle at the origin, sleepers where `a` says. -/
def initState (a : Site d → Bool) : Site d → Option ℕ :=
  fun x => if x = 0 then some 1 else if a x then none else some 0

/-- The instructions of `ω`, in the form used by `ArwDensity`; its numbers of particles are not
read. -/
def stk (ω : Env d) : Stacks d := (fun _ => 0, ω.2)

/-- Topple the sites of `l` in order. -/
def runList (ω : Env d) (l : List (Site d)) : (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (toppleAt d (stk ω)) (initState ω.1, fun _ => 0)

/-- Every site of `l` has an active particle when its turn comes. -/
def Legal (ω : Env d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runList ω (l.take k)).1 l[k])

/-- The number of jumps in the topplings `l`. -/
def jumpCount (ω : Env d) (l : List (Site d)) : ℕ :=
  ∑ x ∈ l.toFinset, jumpsOut d (stk ω) x (l.count x)

/-- The total number `J` of jumps. -/
noncomputable def J (ω : Env d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : Legal ω l), (jumpCount ω l : ℕ∞)

/-- The sites which hold an active particle at some time. -/
def Visited (ω : Env d) : Set (Site d) :=
  {x | ∃ l : List (Site d), Legal ω l ∧ 0 < actives ((runList ω l).1 x)}

/-- The number `R` of distinct sites visited by an active particle. -/
noncomputable def R (ω : Env d) : ℕ∞ := (Visited ω).encard

/-- The survival probability `θ(ρ)`. -/
noncomputable def theta (d : ℕ) (lam ρ : ℝ) : ℝ := (law d lam ρ).real {ω | R ω = ⊤}

/-- The survival threshold `ρ_⋆`. -/
noncomputable def rhoStar (d : ℕ) (lam : ℝ) : ℝ :=
  sInf {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam ρ}

/-- `s = λ / (1 + λ)`. -/
noncomputable def sOf (lam : ℝ) : ℝ := lam / (1 + lam)

/-- `u = 1 - s`. -/
noncomputable def uOf (lam : ℝ) : ℝ := 1 - sOf lam

end ArwThreshold
