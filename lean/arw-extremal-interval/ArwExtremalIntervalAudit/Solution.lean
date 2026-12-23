import ExtremalInterval.Main

/-!
The statements of `Challenge.lean`, proved by the library.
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
  exact ArwExtremal.answerNoAtRateHalf_holds

/-- The law of the instruction stacks is a probability measure. So "almost surely" in the statement above is not
empty. -/
theorem instr_probability :
  ∀ lam : ℝ, 0 < lam → IsProbabilityMeasure (ArwExtremal.instrMeasure lam) := by
  exact fun lam h => (ArwExtremal.pLaw_holds lam h).1

/-- One particle on every site visits every site. So the infimum which defines `Xn` is over a nonempty set and is not
the value `0` which Lean gives to the infimum of the empty set. -/
theorem covering_exists :
  ∀ (n : ℕ) (I : Instrs),
    ∃ z, Supported (cube 1 n) z ∧ ArwExtremal.mass (cube 1 n) z = n ∧ Covers (cube 1 n) I z := by
  intro n I
  refine ⟨fun x => if x ∈ cube 1 n then 1 else 0, fun x hx => ite_eq_right hx, ?_, fun x hx => ⟨[], ?_, ?_⟩⟩
  · unfold ArwExtremal.mass
    rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx]
    simp [cube, Fintype.card_piFinset]
  · intro j hj
    simp at hj
  · simp [runList, actives, hx]

end ArwExtremalIntervalAudit
