/-
The definitions of the module `Threshold/Statements.lean` (this library) that the statements of the challenge use,
restated under their library names. The code is copied from that module, and the comparator rejects the solution if
a definition used by a statement differs.
-/
import ArwThresholdAudit.Vocabulary.Defs

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

/-! The lattice `Site d`, the neighbour `nbr`, the instructions `Instr d` with their law `instrLaw`,
and the use of one instruction, `useInstr`, are those of the library `ArwDensity`. A state of a site
is `none` (one sleeping particle) or `some k` (`k` active particles). -/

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

/-! ## Topplings -/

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

/-! ## The observables -/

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

/-! ## The statements -/

/-- The bounds on the threshold and on the survival probability. -/
def ThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    (sOf lam + sOf lam * uOf lam / (2 * d)
        - C' * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) ≤ rhoStar d lam ∧
      rhoStar d lam ≤ sOf lam + C / d ∧ sOf lam + C / d < 1) ∧
    ∀ ρ ∈ Set.Icc (sOf lam + C / d) 1,
      c * (ρ - sOf lam) ≤ theta d lam ρ ∧ theta d lam ρ ≤ C' * (ρ - sOf lam)

/-- The two tails across the critical window. -/
def CriticalStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ ρ ∈ Set.Icc (sOf lam) (sOf lam + B / d), ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (law d lam ρ).real {ω | (n : ℕ∞) ≤ R ω} ∧
          (law d lam ρ).real {ω | (n : ℕ∞) ≤ R ω} ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ (law d lam ρ).real {ω | (n : ℕ∞) ≤ J ω} ∧
          (law d lam ρ).real {ω | (n : ℕ∞) ≤ J ω} ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ))

end ArwThreshold
