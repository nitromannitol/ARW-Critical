/-
The minimality event of the stacks with alternating bits is increasing in the phases, for every
net (l.173 uses it).
-/
import PairedD1.Pile.Statements
import ArwStacks.LeastSolves

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

private def par {V : Type} (h : V → Bool) : V → ℤ → Bool := fun i k => xor (h i) (decide (Odd k))

/-- The same inequality at one site, for plain Booleans: `a`, `b` are the two phases, `o` says
that the number of particles removed is odd, and `o₀` is the parity of `0`. -/
private lemma step_bool (a b o o₀ : Bool) (h₀ : o₀ = false) (hab : a = true → b = true)
    (t : ℤ) :
    t - (if xor a o then 1 else 0) - (0 - (if xor a o₀ then 1 else 0))
      ≤ t - (if xor b o then 1 else 0) - (0 - (if xor b o₀ then 1 else 0)) := by
  subst h₀
  revert hab
  cases a <;> cases b <;> cases o <;> simp
  all_goals omega

/-- With alternating bits, the number of jumps taken back from a site after removing `z`
particles grows with the phase of that site: raising the phase from empty to occupied changes it
by `0` or by `2`. -/
private lemma step {V : Type} (h h' : V → Bool) (hh : ∀ i, h i = true → h' i = true)
    (z : V → ℤ) (i : V) :
    (dep (par h) z - dep (par h) 0) i ≤ (dep (par h') z - dep (par h') 0) i := by
  simp only [Pi.sub_apply, dep, bit, par, Pi.zero_apply]
  exact step_bool (h i) (h' i) _ _ (decide_eq_false (by simp)) (hh i) (z i)

/-- **The minimality event is increasing in the phases.** The jumps taken back are larger for
the larger phases, so the arrivals they cause are larger, and no nonzero vector can be taken
back for `h'` if none can for `h`. -/
theorem RisingGo_holds : RisingGo := by
  intro V _ _ A net e h h' hh hG
  change (e, par h) ∈ net.Gev at hG
  change (e, par h') ∈ net.Gev
  simp only [Net.Gev, Set.mem_ofPred_eq] at hG ⊢
  intro w hw
  obtain ⟨j, hj⟩ := hG w hw
  refine ⟨j, lt_of_le_of_lt ?_ hj⟩
  rw [neg_le_neg_iff]
  unfold Net.arr
  exact Finset.sum_le_sum fun i _ => Least.count_mono _ _ (step h h' hh _ i)

end ArwPaired

#print axioms ArwPaired.RisingGo_holds
