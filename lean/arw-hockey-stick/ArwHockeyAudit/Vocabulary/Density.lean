/-
The definitions of the folder `arw-density` that the statements of the challenge use, restated under their library names.
The code is copied from `ArwDensity/Defs.lean`, and the comparator rejects the solution if a definition used by a
statement differs.
-/
import ArwHockeyAudit.Vocabulary.Network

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

/-- The terminal law from Poisson(`r`) input plus the fixed particles `a`. -/
noncomputable def muAdd (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (r : ℝ≥0) (a : V → ℕ)
    (y : V → Bool) : ℝ :=
  ∫ ξ, law (grid d lam V) (ξ + a) y ∂input r

/-- The terminal law from Poisson(`r`) input. -/
noncomputable def mu (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (r : ℝ≥0) : (V → Bool) → ℝ :=
  muAdd d lam V r 0

/-- Number of occupied sites of a pattern. -/
def occ {V : Type} [Fintype V] (y : V → Bool) : ℕ :=
  (Finset.univ.filter fun v => y v = true).card

/-- One step of the driven-dissipative chain acting on laws `p` of stable
patterns: one active particle is added at a uniform site of `V`, then `V` is stabilized.
On the empty set the value is `0`. -/
noncomputable def driven (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (p : (V → Bool) → ℝ) :
    (V → Bool) → ℝ :=
  fun y => (∑ i : V, addAt (grid d lam V) i p y) / (V.card : ℝ)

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

In Lean the supremum of an unbounded set is `0`. `density_conjecture_holds` of `arw-density` proves
`0 < rhoC`, which rules that case out. -/
noncomputable def rhoC (d : ℕ) (lam : ℝ) : ℝ≥0 := sSup {r | Fixates d lam r}

end ArwDensity
