/-
Tools for cubes of level `0`: the size of a cube, a Chernoff bound for the number of open sites,
and the probability that none of the first coarse steps from one site leads to another.

Text: line 169.
-/
import LongRange.StageBSeed
import LongRange.StepLaw
import LongRange.MarkLaws

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace BaseCube

variable {d : ℕ}

lemma cube_card (z : Site d) (n : ℕ) : (cube z n).card = n ^ d := by
  simp [cube, Fintype.card_piFinset]

/-- Chernoff: at most half the mean number of open sites. -/
lemma few_open {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : Finset (Site d)) :
    (Measure.infinitePi fun _ : Site d => coin a).real
        {η | ∑ v ∈ s, (if η v then (1 : ℝ) else 0) ≤ a * s.card / 2}
      ≤ Real.exp (-(a * s.card / 8)) := by
  have := Short.MarkLaws.coin_prob ha0 ha1
  set μ : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin a with hμ
  set X : Site d → (Site d → Bool) → ℝ := fun v η => if η v then 1 else 0 with hX
  have hg : Measurable fun b : Bool => if b then (1 : ℝ) else 0 := Measurable.of_discrete
  have hXm : ∀ v, Measurable (X v) := fun v => hg.comp (measurable_pi_apply v)
  have hind : iIndepFun X μ := iIndepFun_infinitePi (P := fun _ : Site d => coin a)
    (X := fun _ (b : Bool) => if b then (1 : ℝ) else 0) fun _ => hg
  have hmgf : ∀ v, mgf (X v) μ (-1) ≤ Real.exp (-(a * (1 - Real.exp (-1)))) := by
    intro v
    have h1 : mgf (X v) μ (-1)
        = ∫ b, Real.exp (-1 * (if b then (1 : ℝ) else 0)) ∂coin a := by
      have hp := measurePreserving_eval_infinitePi (fun _ : Site d => coin a) v
      rw [← hp.map_eq, integral_map (hp.measurable.aemeasurable)
        (Measurable.of_discrete (f := fun b : Bool =>
          Real.exp (-1 * (if b then (1 : ℝ) else 0)))).aestronglyMeasurable]
      rfl
    have h2 : ∫ b, Real.exp (-1 * (if b then (1 : ℝ) else 0)) ∂coin a
        = a * Real.exp (-1) + (1 - a) := by
      unfold coin
      rw [integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
        (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal ha0,
        ENNReal.toReal_ofReal (by linarith)]
      simp
    rw [h1, h2]
    have := Real.add_one_le_exp (-(a * (1 - Real.exp (-1))))
    linarith
  have hsum : mgf (∑ v ∈ s, X v) μ (-1)
      ≤ Real.exp (-(a * (1 - Real.exp (-1)))) ^ s.card := by
    rw [hind.mgf_sum hXm, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun v _ => mgf_nonneg) fun v _ => hmgf v
  have hint : Integrable (fun η => Real.exp (-1 * (∑ v ∈ s, X v) η)) μ := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun η => ?_)
    · simp only [Finset.sum_apply]
      exact (Real.measurable_exp.comp
        ((Finset.measurable_sum s fun v _ => hXm v).const_mul _)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, Finset.sum_apply]
      have : 0 ≤ ∑ v ∈ s, X v η := Finset.sum_nonneg fun v _ => by
        simp only [hX]
        split_ifs <;> norm_num
      linarith
  have h := measure_le_le_exp_mul_mgf (X := ∑ v ∈ s, X v) (μ := μ) (t := -1)
    (a * s.card / 2) (by norm_num) hint
  have hset : {η : Site d → Bool | (∑ v ∈ s, X v) η ≤ a * s.card / 2}
      = {η | ∑ v ∈ s, (if η v then (1 : ℝ) else 0) ≤ a * s.card / 2} := by
    ext η
    simp only [Finset.sum_apply, hX]
  rw [hset] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have he : Real.exp (-1) ≤ 3 / 8 := Real.exp_neg_one_lt_d9.le.trans (by norm_num)
  have h0 : 0 ≤ a * (s.card : ℝ) := mul_nonneg ha0 (Nat.cast_nonneg _)
  nlinarith

/-- None of the first `n` coarse steps from `v` leads to `w`. -/
lemma no_step {α : ℝ} (h0 : ∀ y : Site d, 0 ≤ stepP α y)
    (h1 : HasSum (fun x : Site d => stepP α x) 1) (v w : Site d) (n : ℕ) :
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α).real
        {s | ∀ j < n, v + s v j ≠ w}
      ≤ Real.exp (-(stepP α (w - v) * n)) := by
  have := Short.StepLawFacts.prob α h0 h1
  have hset : {s : Site d → ℕ → Site d | ∀ j < n, v + s v j ≠ w}
      = Function.eval v ⁻¹' Set.pi (Finset.range n) (fun _ => ({w - v}ᶜ : Set (Site d))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.eval, Set.mem_pi, Finset.coe_range,
      Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine forall₂_congr fun j _ => not_congr ?_
    rw [eq_sub_iff_add_eq, add_comm]
  have hm : MeasurableSet (Set.pi (Finset.range n : Set ℕ)
      (fun _ => ({w - v}ᶜ : Set (Site d)))) :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete
  have hp := measurePreserving_eval_infinitePi
    (fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α) v
  have hq : (stepLaw d α).real ({w - v}ᶜ : Set (Site d)) = 1 - stepP α (w - v) := by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_def,
      Short.StepLawFacts.single, ENNReal.toReal_ofReal (h0 _)]
  have hq0 : 0 ≤ 1 - stepP α (w - v) := hq ▸ measureReal_nonneg
  rw [hset, measureReal_def, hp.measure_preimage hm.nullMeasurableSet,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), Finset.prod_const,
    Finset.card_range, ENNReal.toReal_pow, ← measureReal_def, hq,
    show -(stepP α (w - v) * n) = (n : ℝ) * -(stepP α (w - v)) by ring, Real.exp_nat_mul]
  refine pow_le_pow_left₀ hq0 ?_ n
  have := Real.add_one_le_exp (-(stepP α (w - v)))
  linarith

end BaseCube
end StageB
end ArwLongrange
