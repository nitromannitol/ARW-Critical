import ArwExtremalIntervalAudit.Vocabulary.Extremal

/-!
# Extremal inputs for activated random walk on an interval, sleep rates at least `1/2` (statements over Mathlib only)

Activated random walk on `ℤ` with sleep rate `lam`, run on one fixed set of instruction stacks. `Xn n I` is the least
number of particles of an input on `{0, …, n-1}` which visits every site, and `Yn n I` is the greatest number of an
input which visits neither end. `rho lam` is the critical density `rhoC 1 lam` defined from finite boxes. The
challenge also states that the law of the stacks is a probability measure, and that some input visits every site. To read
this file one needs `Vocabulary/`, which imports only Mathlib. Each proof is the one intentional `sorry` of the
challenge; `Solution.lean` proves the same theorems from the library, and the comparator checks that the statements and
the definitions they depend on are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. Nothing is
said here about sleep rates below `1/2`. No person has read the argument.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal
open ArwDensity ArwMonotonicity ArwExtremal

namespace ArwExtremalIntervalAudit

/-- For every sleep rate at least `1/2` the two limits exist, the second is `1` and the first is smaller than `1`. So
they are not both equal to the density. -/
theorem answer_no :
  ∀ lam : ℝ, 1 / 2 ≤ lam → ∃ x y : ℝ, IsLimits lam x y ∧ x < 1 ∧ y = 1 ∧
    ¬ (x = rho lam ∧ y = rho lam) := by
  sorry

/-- The law of the instruction stacks is a probability measure. So "almost surely" in the statement above is not
empty. -/
theorem instr_probability :
  ∀ lam : ℝ, 0 < lam → IsProbabilityMeasure (ArwExtremal.instrMeasure lam) := by
  sorry

/-- One particle on every site visits every site. So the infimum which defines `Xn` is over a nonempty set and is not
the value `0` which Lean gives to the infimum of the empty set. -/
theorem covering_exists :
  ∀ (n : ℕ) (I : Instrs),
    ∃ z, Supported (cube 1 n) z ∧ ArwExtremal.mass (cube 1 n) z = n ∧ Covers (cube 1 n) I z := by
  sorry

end ArwExtremalIntervalAudit
