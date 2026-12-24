/-
One oriented square, degree four, for the sandpile: the part of the coefficient which uses all
four edges is `2`.
-/
import HighDim.SSMPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The five probabilities of the square add up to twice the probability of a coin `false`. -/
private lemma parity_site_sum (t : ℝ) :
    ∑ k : Fin 5, (ssmSite t {c | (k.val : ℤ) < cycleR c}).toReal =
      2 * (1 - tilt (1 / 2) t) := by
  have hq := tilt_mem (s := 1 / 2) (by norm_num) (by norm_num) t
  have h : ∀ k : Fin 5, (ssmSite t {c | (k.val : ℤ) < cycleR c}).toReal =
      if k.val < 2 then 1 - tilt (1 / 2) t else 0 := by
    intro k
    have hm : MeasurableSet {c : ℤ → Bool | (k.val : ℤ) < cycleR c} := by
      have : Measurable fun c : ℤ → Bool => (c (-1), c 0) :=
        (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact this (MeasurableSet.of_discrete (s := {p : Bool × Bool |
        (k.val : ℤ) < 1 + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}))
    have h1 : Odd (-1 : ℤ) := ⟨-1, by ring⟩
    have h0 : ¬ Odd (0 : ℤ) := by simp
    have hpre : (fun (b : Bool) (j : ℤ) => xor b (decide (Odd j))) ⁻¹'
        {c : ℤ → Bool | (k.val : ℤ) < cycleR c} = if k.val < 2 then {false} else ∅ := by
      ext b
      cases b <;> split_ifs <;> simp [cycleR, h1, h0] <;> omega
    unfold ssmSite
    rw [Measure.map_apply Measurable.of_discrete hm, hpre]
    split_ifs
    · rw [coin_toReal hq.1 hq.2]
      simp
    · simp
  simp only [h, Fin.sum_univ_five]
  norm_num
  ring

/-- **The oriented square** in degree four. -/
theorem CycleSSM_holds : CycleSSM := by
  change kappaS 4 cycleE = 2
  unfold kappaS
  rw [Finset.sum_eq_single_of_mem cycleE (Finset.mem_powerset_self _)]
  · have h : (fun t => coef (fun y => Real.log (Phic ssmSite 4 (ind cycleE y) t)) 4)
        = fun t => -(2 * (1 - tilt (1 / 2) t)) ^ 4 := by
      funext t
      rw [cycle_square ssmSite t, parity_site_sum]
    rw [Nat.sub_self, pow_zero, one_mul, h]
    have hd := (((cycle_tilt_hasDerivAt (1 / 2)).const_sub 1).const_mul 2).pow 4
    refine hd.neg.deriv.trans ?_
    rw [tilt_zero]
    norm_num
  · intro E' hE' hne
    have h : (fun t => coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4) = fun _ => 0 :=
      funext fun t => cycle_proper ssmSite E' (Finset.mem_powerset.1 hE') hne t
    rw [h, deriv_const, mul_zero]

end ArwHighDim
