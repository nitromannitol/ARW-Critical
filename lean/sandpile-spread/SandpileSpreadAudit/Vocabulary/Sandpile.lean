/-
The definitions of the module `Thermodynamic/Sandpile/Statements.lean` of arw-thermodynamic that the statement of the
challenge uses, restated under their library names: the driven chain of the stochastic sandpile on a finite set. The code
is copied from that module, and the comparator rejects the solution if a definition used by the statement differs.
-/
import SandpileSpreadAudit.Vocabulary.Defs

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} {V : Finset (Site d)}

/-- One more particle at the neighbour of `i` in the direction `a`; it is removed if that
neighbour lies outside `V`. -/
def send (i : V) (a : Fin d × Bool) (m : V → ℕ) : V → ℕ :=
  fun j => m j + if (j : Site d) = nbr (i : Site d) a then 1 else 0

/-- The toppling of `i`: two particles leave `i`, in the directions `a` and `b`. -/
def topple (i : V) (a b : Fin d × Bool) (m : V → ℕ) : V → ℕ :=
  send i b (send i a (Function.update m i (m i - 2)))

/-- One step of stabilization: a site holding at least two particles topples, the two directions
being independent and uniform; a stable configuration stays. -/
noncomputable def step [NeZero d] (m : V → ℕ) : PMF (V → ℕ) :=
  if h : ∃ i, 2 ≤ m i then
    (PMF.uniformOfFintype ((Fin d × Bool) × (Fin d × Bool))).map
      fun ab => topple h.choose ab.1 ab.2 m
  else PMF.pure m

/-- The configuration after `k` steps of stabilization. -/
noncomputable def run [NeZero d] : ℕ → (V → ℕ) → PMF (V → ℕ)
  | 0, m => PMF.pure m
  | k + 1, m => (step m).bind (run k)

/-- The stable configuration with occupation pattern `x`. -/
def conf (x : V → Bool) : V → ℕ := fun i => if x i then 1 else 0

/-- The probability that the stabilization of `m` ends with the pattern `y`. The probabilities
under the supremum increase with `k`. -/
noncomputable def ends [NeZero d] (m : V → ℕ) (y : V → Bool) : ℝ :=
  ⨆ k, (run k m (conf y)).toReal

/-- One step of the driven chain: one particle is added at a uniform site of `V`, then `V` is
stabilized. On the empty set the value is `0`. -/
noncomputable def driven [NeZero d] (p : (V → Bool) → ℝ) : (V → Bool) → ℝ :=
  fun y => (∑ i : V, ∑ x, p x * ends (conf x + Pi.single i 1) y) / (V.card : ℝ)

/-- `p` is a stationary law of the driven chain on `V`. -/
def IsStationary [NeZero d] (p : (V → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven p = p

end ArwThermodynamic.Sandpile
