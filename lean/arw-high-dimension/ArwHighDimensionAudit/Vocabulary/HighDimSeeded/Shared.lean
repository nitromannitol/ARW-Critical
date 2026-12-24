import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Statements

/-
The definitions of the module `HighDimSeeded/Shared.lean` (this library) that the statements of the
challenge use, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by a statement differs.
-/

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-- Sleepers, instructions, and for every vertex and every index whether that instruction, if it
is a jump, is retained. -/
abbrev KEnvV (V : Type) (d : ℕ) := ((V → Bool) × (V → ℕ → Instr d)) × (V → ℕ → Bool)

/-- Sleepers of density `r`, instructions, and independent retention with probability `p`. -/
noncomputable def lawKV (V : Type) (d : ℕ) (lam r p : ℝ) : Measure (KEnvV V d) :=
  ((Measure.infinitePi fun _ : V => coin r).prod
      (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => instrLaw d lam)).prod
    (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => coin01 p)

/-- The environment on `ℤ^d`. -/
abbrev KEnv (d : ℕ) := KEnvV (Site d) d

/-- Its law. -/
noncomputable abbrev lawK (d : ℕ) (lam r p : ℝ) : Measure (KEnv d) := lawKV (Site d) d lam r p

section Walk
variable {V : Type} [DecidableEq V] {d : ℕ}

/-- Use one instruction at `x`; a jump which is not retained removes the particle. -/
def useK (nxt : V → Fin d × Bool → V) (x : V) (ins : Instr d) (keep : Bool)
    (η : V → Option ℕ) : V → Option ℕ :=
  match ins with
  | none => Function.update η x (sleepTry (η x))
  | some e =>
    let η' := Function.update η x (some (actives (η x) - 1))
    if keep then Function.update η' (nxt x e) (arrive (η' (nxt x e))) else η'

/-- Topple `x`. The state is the configuration and the number of instructions used. -/
def toppleK (nxt : V → Fin d × Bool → V) (κ : KEnvV V d) (s : (V → Option ℕ) × (V → ℕ))
    (x : V) : (V → Option ℕ) × (V → ℕ) :=
  (useK nxt x (κ.1.2 x (s.2 x)) (κ.2 x (s.2 x)) s.1, Function.update s.2 x (s.2 x + 1))

/-- Sleepers where `a` says and `α x` active particles arriving at `x`. -/
def initK (α : V →₀ ℕ) (a : V → Bool) : V → Option ℕ :=
  fun x => arrive^[α x] (if a x then none else some 0)

/-- Topple the vertices of `l` in order. -/
def runListK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) (l : List V) :
    (V → Option ℕ) × (V → ℕ) :=
  l.foldl (toppleK nxt κ) (initK α κ.1.1, fun _ => 0)

/-- Every vertex of `l` has an active particle when its turn comes. -/
def LegalK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) (l : List V) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runListK nxt α κ (l.take k)).1 l[k])

/-- The vertices which hold an active particle at some time. -/
def VisitedK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) : Set V :=
  {x | ∃ l : List V, LegalK nxt α κ l ∧ 0 < actives ((runListK nxt α κ l).1 x)}

/-- The number of distinct visited vertices. -/
noncomputable def RK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) : ℕ∞ :=
  (VisitedK nxt α κ).encard

/-- The number of jump instructions among those used by the topplings `l`, killed ones
included. -/
def jumpCountK (κ : KEnvV V d) (l : List V) : ℕ :=
  ∑ x ∈ l.toFinset, ((Finset.range (l.count x)).filter fun j => κ.1.2 x j ≠ none).card

/-- The number of jumps. -/
noncomputable def JK (nxt : V → Fin d × Bool → V) (α : V →₀ ℕ) (κ : KEnvV V d) : ℕ∞ :=
  ⨆ (l : List V) (_ : LegalK nxt α κ l), (jumpCountK κ l : ℕ∞)

end Walk

/-- With `seed = true` the sleeper at the origin is removed: the single seed. -/
def seedEnv {d : ℕ} (seed : Bool) (κ : KEnv d) : KEnv d :=
  if seed then ((Function.update κ.1.1 0 false, κ.1.2), κ.2) else κ

/-- On `ℤ^d`, one particle arrives at the origin. The range and the number of jumps of the walk
with retention have the joint law of the number of new visits and the number of emitted jumps of
the tree with full history, with the same `seed`. -/
def WalkReadingStmt : Prop :=
  ∀ (d : ℕ) (lam r p : ℝ) (seed : Bool), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Icc (0 : ℝ) 1 →
    (∀ α : Site d →₀ ℕ, Measurable (RK nbr α : KEnv d → ℕ∞) ∧
      Measurable (JK nbr α : KEnv d → ℕ∞)) ∧
    (lawK d lam r p).map (fun κ =>
        ((RK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞),
          (JK nbr (Finsupp.single 0 1) (seedEnv seed κ) : ℝ≥0∞)))
      = (marksLaw d lam r p).map (fun ω => (newCount seed ⊤ ω, jumpTotal seed ⊤ ω))

end ArwHighDim.Seeded
