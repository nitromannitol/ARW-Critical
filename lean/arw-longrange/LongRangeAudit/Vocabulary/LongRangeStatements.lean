/-
The definitions of the module `LongRange/Statements.lean` of this folder that the statement of the
challenge uses, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by the statement differs.
-/
import LongRangeAudit.Vocabulary.Statements

open MeasureTheory Filter ArwMonotonicity
open scoped ENNReal Topology

namespace ArwLongrange

variable {d : ℕ}

/-- The Euclidean norm on the lattice. -/
noncomputable def euclNorm (x : Site d) : ℝ := Real.sqrt (∑ i, ((x i : ℝ)) ^ 2)

/-- `|x| ^ (-d - α)` away from the origin, and `0` at the origin. -/
noncomputable def weight (α : ℝ) (x : Site d) : ℝ :=
  open Classical in if x = 0 then 0 else euclNorm x ^ (-((d : ℝ) + α))

/-- The normalizing constant `ε`. -/
noncomputable def eps (d : ℕ) (α : ℝ) : ℝ := (∑' x : Site d, weight α x)⁻¹

/-- The step distribution `P`. -/
noncomputable def stepP (α : ℝ) (x : Site d) : ℝ := eps d α * weight α x

/-- The law of one step. -/
noncomputable def stepLaw (d : ℕ) (α : ℝ) : Measure (Site d) :=
  Measure.sum fun x : Site d => ENNReal.ofReal (stepP α x) • Measure.dirac x

/-- `s = λ / (1 + λ)`. -/
noncomputable def sOf (lam : ℝ) : ℝ := lam / (1 + lam)

/-- `u = 1 - s`. -/
noncomputable def uOf (lam : ℝ) : ℝ := 1 - sOf lam

/-- A coin showing `true` with probability `p`. -/
noncomputable def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- One instruction. -/
abbrev Step (d : ℕ) := Option (Site d)

instance instMeasurableSpaceStep (d : ℕ) : MeasurableSpace (Step d) := ⊤

/-- Sleep with probability `s`, otherwise a jump with law `P`. -/
noncomputable def instrLawP (d : ℕ) (lam α : ℝ) : Measure (Step d) :=
  ENNReal.ofReal (sOf lam) • Measure.dirac none
    + ENNReal.ofReal (uOf lam) • (stepLaw d α).map some

/-- The initial sleepers and the instructions at every site. -/
abbrev Env (d : ℕ) := (Site d → Bool) × (Site d → ℕ → Step d)

/-- Independent sleepers of density `r` and independent instructions. -/
noncomputable def law (d : ℕ) (lam α r : ℝ) : Measure (Env d) :=
  (Measure.infinitePi fun _ : Site d => coin r).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLawP d lam α)

/-- Use one instruction at `x`. -/
def useStep (x : Site d) (ins : Step d) (η : Site d → Option ℕ) : Site d → Option ℕ :=
  match ins with
  | none => Function.update η x (sleepTry (η x))
  | some y =>
    let η' := Function.update η x (some (actives (η x) - 1))
    Function.update η' (x + y) (arrive (η' (x + y)))

/-- Topple `x`: use its next instruction. -/
def topple (ins : Site d → ℕ → Step d) (c : (Site d → Option ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  (useStep x (ins x (c.2 x)) c.1, Function.update c.2 x (c.2 x + 1))

/-- Topple the sites of `l` in order, from the configuration `η`. -/
def run (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d)) :
    (Site d → Option ℕ) × (Site d → ℕ) :=
  l.foldl (topple ins) (η, fun _ => 0)

/-- Every site of `l` has an active particle when its turn comes. -/
def Legal (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((run η ins (l.take k)).1 l[k])

/-- The number of distinct sites which hold an active particle at some time. -/
noncomputable def range (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) : ℕ∞ :=
  {x : Site d | ∃ l : List (Site d), Legal η ins l ∧ 0 < actives ((run η ins l).1 x)}.encard

/-- One active particle at the origin, with no sleeper there, and sleepers where `a` says. -/
def seedInit (a : Site d → Bool) : Site d → Option ℕ :=
  fun x => if x = 0 then some 1 else if a x then none else some 0

/-- The number `R` of visited sites from the single seed. -/
noncomputable def R (ω : Env d) : ℕ∞ := range (seedInit ω.1) ω.2

/-- The survival probability `θ_α(r)`. -/
noncomputable def theta (d : ℕ) (lam α r : ℝ) : ℝ := (law d lam α r).real {ω | R ω = ⊤}

/-- The survival threshold `ρ_⋆(α)`. -/
noncomputable def rhoStar (d : ℕ) (lam α : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam α r}

/-- The threshold is less than one, and some density below one has survival. -/
def BelowOneStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    rhoStar d lam α < 1 ∧ ∃ r ∈ Set.Ico (0 : ℝ) 1, 0 < theta d lam α r

end ArwLongrange
