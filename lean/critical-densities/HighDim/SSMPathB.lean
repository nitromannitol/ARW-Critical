import HighDim.SSMPieces
import HighDim.PathCoeff

/-! The two-edge path of the stochastic sandpile, degree four. -/

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The bit part of a family on the path is differentiable in the tilt: it is a finite sum over
the three coins. -/
private theorem pathB_bitP_differentiable (F : Finset (Spec (Fin 3) 4)) :
    DifferentiableAt ℝ (fun t => bitP ssmSite F t) 0 := by
  set g : Bool → ℤ → Bool := fun h j => xor h (decide (Odd j)) with hg
  set A : Set (Bits (Fin 3)) :=
    {b | ∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)} with hA
  have hAm : MeasurableSet A := by
    have e : A = ⋂ S ∈ F, ⋂ a ∈ S.1,
        {b : Bits (Fin 3) | (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)} := by
      ext b
      simp [hA]
    rw [e]
    refine Finset.measurableSet_biInter _ fun S _ => Finset.measurableSet_biInter _ fun a _ => ?_
    have hm : Measurable fun b : Bits (Fin 3) => (b a.1 (-(nin S.1 a.1 : ℤ)), b a.1 0) := by
      fun_prop
    exact hm (MeasurableSet.of_discrete (s := {p : Bool × Bool |
      (a.2.1.val : ℤ) < (nin S.1 a.1 : ℤ) + (if p.1 then 1 else 0) - (if p.2 then 1 else 0)}))
  clear_value A
  have hGm : Measurable fun (h : Fin 3 → Bool) i => g (h i) := Measurable.of_discrete
  have hq : DifferentiableAt ℝ (tilt (1 / 2)) 0 := (cycle_tilt_hasDerivAt (1 / 2)).differentiableAt
  have hform : (fun t => bitP ssmSite F t) = fun t =>
      ∑ h : Fin 3 → Bool, if (fun i => g (h i)) ∈ A
        then ∏ i, (if h i then tilt (1 / 2) t else 1 - tilt (1 / 2) t) else 0 := by
    funext t
    have hqm := tilt_mem (s := 1 / 2) (by norm_num) (by norm_num) t
    have hlaw : bitsT (V := Fin 3) ssmSite t
        = (Measure.pi fun _ : Fin 3 => (coin (tilt (1 / 2) t)).toMeasure).map
          (fun h i => g (h i)) := by
      rw [← Measure.infinitePi_eq_pi]
      exact (Measure.infinitePi_map_pi (fun _ : Fin 3 => (coin (tilt (1 / 2) t)).toMeasure)
        (f := fun _ => g) (fun _ => Measurable.of_discrete)).symm
    have hpre : (fun (h : Fin 3 → Bool) i => g (h i)) ⁻¹' A
        = ↑(Finset.univ.filter fun h : Fin 3 → Bool => (fun i => g (h i)) ∈ A) := by
      ext h
      simp
    have hbit : bitP ssmSite F t = (bitsT (V := Fin 3) ssmSite t).real A := by
      rw [hA]
      exact rfl
    rw [hbit, hlaw, map_measureReal_apply hGm hAm, hpre, ← sum_measureReal_singleton, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine if_congr Iff.rfl ?_ rfl
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => coin_toReal hqm.1 hqm.2 (h i)
  rw [hform]
  refine DifferentiableAt.fun_sum fun h _ => ?_
  by_cases hh : (fun i => g (h i)) ∈ A
  · simp only [hh, ite_true]
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    by_cases hi : h i = true
    · simpa only [hi, ite_true] using hq
    · simpa only [hi, Bool.false_eq_true, ite_false] using hq.const_sub 1
  · simp only [hh, ite_false]
    exact differentiableAt_const _

private theorem pathB_sum_differentiable (E : Finset (Fin 3 × Fin 3)) (n : ℕ) :
    DifferentiableAt ℝ (fun t => pathSum t E n) 0 := by
  unfold pathSum
  refine DifferentiableAt.fun_sum fun F _ => ?_
  unfold cycleCo edgeWt
  refine DifferentiableAt.const_mul ?_ _
  by_cases h : Consistent F ∧ usedEdges F ⊆ E
  · simp only [ite_eq_left h]
    exact pathB_bitP_differentiable F
  · simp only [ite_eq_right h]
    exact differentiableAt_const _

/-- B11c (l.370-373). The two-edge path, degree four. -/
theorem PathB_holds : PathB := by
  intro hT hF
  show kappaS 4 pathS = 1
  have hcoef : ∀ E' ∈ pathS.powerset, ∀ t : ℝ,
      coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4
        = pathSum t E' 4 - pathSum t E' 2 ^ 2 / 2 := by
    intro E' hE' t
    have hE : E' ⊆ pathE := Finset.mem_powerset.mp hE'
    have hres : ∀ n, pathSum t E' n = pathA ssmSite t pathE E' n 4 := fun n =>
      Finset.sum_congr rfl fun F _ => path_restrict ssmSite t hE F
    rw [hres 4, hres 2]
    exact path_coef ssmSite pathE E' hE t (path_low ssmSite t)
  have hd : ∀ E' ∈ pathS.powerset, DifferentiableAt ℝ
      (fun t => coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4) 0 := by
    intro E' hE'
    rw [show (fun t => coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4)
        = fun t => pathSum t E' 4 - pathSum t E' 2 ^ 2 / 2 from funext (hcoef E' hE')]
    exact (pathB_sum_differentiable E' 4).sub
      (((pathB_sum_differentiable E' 2).pow 2).div_const 2)
  have hsum : (fun t => ∑ E' ∈ pathS.powerset, (-1 : ℝ) ^ (pathS.card - E'.card) *
        coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4)
      = fun t => (2 * (1 - tilt (1 / 2) t)) ^ 2 * (2 - 4 * tilt (1 / 2) t)
          - (2 * (1 - tilt (1 / 2) t)) ^ 4 := by
    funext t
    set a := 2 * (1 - tilt (1 / 2) t) with ha
    set i : Finset (Fin 3 × Fin 3) → ℤ := fun E' =>
      (if ({(0, 1), (1, 0)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0)
        + (if ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)) ⊆ E' then 1 else 0) with hi
    have h1 : ∀ E' ∈ pathS.powerset, (-1 : ℝ) ^ (pathS.card - E'.card) *
          coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4
        = (-1 : ℝ) ^ (pathS.card - E'.card) * pathSum t E' 4
          - a ^ 4 / 2 * (((-1 : ℤ) ^ (pathS.card - E'.card) * i E' ^ 2 : ℤ) : ℝ) := by
      intro E' hE'
      have h2 : pathSum t E' 2 = -a ^ 2 * ((i E' : ℤ) : ℝ) := by
        rw [hT t E' (Finset.mem_powerset.mp hE')]
        simp only [hi, ← ha]
        push_cast
        ring
      rw [hcoef E' hE' t, h2]
      push_cast
      ring
    have hsq : ∑ E' ∈ pathS.powerset, (-1 : ℤ) ^ (pathS.card - E'.card) * i E' ^ 2 = 2 :=
      path_sign_sq
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hF t, ← Finset.mul_sum, ← Int.cast_sum,
      hsq, ← ha]
    push_cast
    ring
  unfold kappaS
  have hder : ∑ E' ∈ pathS.powerset, (-1 : ℝ) ^ (pathS.card - E'.card) *
        deriv (fun t => coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4) 0
      = deriv (fun t => ∑ E' ∈ pathS.powerset, (-1 : ℝ) ^ (pathS.card - E'.card) *
          coef (fun y => Real.log (Phic ssmSite 4 (ind E' y) t)) 4) 0 := by
    rw [deriv_fun_sum fun E' hE' => (hd E' hE').const_mul _]
    exact Finset.sum_congr rfl fun E' _ => (deriv_const_mul_field _).symm
  refine hder.trans ?_
  rw [hsum]
  have h0 := cycle_tilt_hasDerivAt (1 / 2)
  have ha := (h0.const_sub 1).const_mul 2
  have hd' := ((ha.pow 2).mul ((h0.const_mul 4).const_sub 2)).sub (ha.pow 4)
  refine hd'.deriv.trans ?_
  simp only [Pi.pow_apply]
  rw [tilt_zero]
  norm_num

end ArwHighDim
