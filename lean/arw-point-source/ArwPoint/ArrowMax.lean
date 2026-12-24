/-
The maximal Hoeffding inequality for the number of times one direction is used at one site, forward
and backward from a fixed index.
-/
import ArwPoint.PiecesA
import LatticeProb.Prob.BrownianExcursions.SubGaussianMaximal

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal NNReal

namespace ArwPoint

variable (d : ℕ) [NeZero d]

private lemma arrowLaw_prob : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < 2 * d := by
    have : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    positivity
  refine ⟨?_⟩
  rw [arrowLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp

omit [NeZero d] in
private lemma arrowLaw_single (e : Fin d × Bool) : (arrowLaw d).real {e} = 1 / (2 * d) := by
  have h : arrowLaw d {e} = ENNReal.ofReal (1 / (2 * d)) := by
    rw [arrowLaw, Measure.finsetSum_apply, Finset.sum_eq_single e]
    · simp
    · intro p _ hp
      simp [hp]
    · simp
  rw [measureReal_def, h, ENNReal.toReal_ofReal (by positivity)]

/-- The centred indicator of the direction `e`. -/
private noncomputable def step (e p : Fin d × Bool) : ℝ := (if p = e then 1 else 0) - 1 / (2 * d)

/-- The law of the directions used at one site. -/
private noncomputable def siteLaw : Measure (ℕ → Fin d × Bool) :=
  Measure.infinitePi fun _ : ℕ => arrowLaw d

private lemma siteLaw_prob : IsProbabilityMeasure (siteLaw d) := by
  have := arrowLaw_prob d
  unfold siteLaw
  infer_instance

omit [NeZero d] in
private lemma measurable_step (e : Fin d × Bool) (j : ℕ) :
    Measurable fun b : ℕ → Fin d × Bool => step d e (b j) :=
  (measurable_of_finite (step d e)).comp (measurable_pi_apply j)

private lemma subg_step (e : Fin d × Bool) (j : ℕ) :
    HasSubgaussianMGF (fun b : ℕ → Fin d × Bool => step d e (b j)) (1 / 4) (siteLaw d) := by
  have := arrowLaw_prob d
  have := siteLaw_prob d
  set X : (ℕ → Fin d × Bool) → ℝ := fun b => if b j = e then 1 else 0 with hX
  have hXm : Measurable X :=
    (measurable_of_finite fun p : Fin d × Bool => if p = e then (1 : ℝ) else 0).comp
      (measurable_pi_apply j)
  have hmean : ∫ b, X b ∂siteLaw d = 1 / (2 * d) := by
    have h1 : MeasurePreserving (Function.eval j) (siteLaw d) (arrowLaw d) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => arrowLaw d) j
    have h2 : X = ((fun b : ℕ → Fin d × Bool => b j) ⁻¹' {e}).indicator 1 := by
      funext b
      by_cases h : b j = e <;> simp [hX, h]
    rw [h2, integral_indicator_one (h1.measurable (measurableSet_singleton e)), measureReal_def,
      h1.measure_preimage (measurableSet_singleton e).nullMeasurableSet, ← measureReal_def,
      arrowLaw_single]
  have h := hasSubgaussianMGF_of_mem_Icc (μ := siteLaw d) (a := 0) (b := 1) hXm.aemeasurable
    (ae_of_all _ fun b => by
      simp only [hX]
      split <;> simp)
  rw [hmean] at h
  have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    rw [sub_zero, nnnorm_one]
    norm_num
  rw [hc] at h
  exact h

/-- Some partial sum of at most `n` steps, read along `g`, reaches `t`. -/
private def reach (f : Fin d × Bool → ℝ) (g : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    Set (ℕ → Fin d × Bool) :=
  {b | ∃ k ≤ n, t ≤ ∑ i ∈ Finset.range k, f (b (g i))}

omit [NeZero d] in
private lemma measurableSet_reach (f : Fin d × Bool → ℝ) (g : ℕ → ℕ) (n : ℕ) (t : ℝ) :
    MeasurableSet (reach d f g n t) := by
  have h : reach d f g n t
      = ⋃ k ∈ Finset.range (n + 1), {b | t ≤ ∑ i ∈ Finset.range k, f (b (g i))} := by
    ext b
    simp [reach]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => (measurable_of_finite f).comp (measurable_pi_apply (g i)))

private lemma measure_reach (f : Fin d × Bool → ℝ)
    (hf : ∀ j, HasSubgaussianMGF (fun b : ℕ → Fin d × Bool => f (b j)) (1 / 4) (siteLaw d))
    (g : ℕ → ℕ) (hg : Function.Injective g) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    siteLaw d (reach d f g n t) ≤ ENNReal.ofReal (Real.exp (-2 * t ^ 2 / n)) := by
  have := arrowLaw_prob d
  have := siteLaw_prob d
  have hind : iIndepFun (fun j (b : ℕ → Fin d × Bool) => f (b j)) (siteLaw d) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => arrowLaw d) (X := fun _ => f)
      fun _ => measurable_of_finite f
  have h := LatticeProb.measure_exists_partialSum_ge_le (P := siteLaw d)
    (fun i b => f (b (g i))) (hind.precomp hg)
    (fun i => (measurable_of_finite f).comp (measurable_pi_apply (g i))) (1 / 4)
    (fun i => hf (g i)) n (by omega) ht
  have he : -(t ^ 2) / (2 * (n : ℝ) * ((1 / 4 : ℝ≥0) : ℝ)) = -2 * t ^ 2 / n := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    ring
  rw [he] at h
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

omit [NeZero d] in
/-- The sum of the first `l` centred indicators is `E_{y,e}(l)`. -/
private lemma disc_eq_sum (a : Site d → ℕ → Fin d × Bool) (y : Site d) (e : Fin d × Bool)
    (l : ℕ) : disc a y e l = ∑ k ∈ Finset.range l, step d e (a y k) := by
  simp only [disc, step, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one_div]

theorem ArrowMax_holds : ArrowMax := by
  intro d _ y e m n t hn ht
  have := arrowLaw_prob d
  have := siteLaw_prob d
  set back : ℕ → ℕ := fun i => if i < m then m - 1 - i else i with hback
  have hb : Function.Injective back := by
    intro i j h
    simp only [hback] at h
    split at h <;> split at h <;> omega
  have hf : Function.Injective fun i => m + i := add_right_injective m
  set f := step d e with hfdef
  have sf : ∀ j, HasSubgaussianMGF (fun b : ℕ → Fin d × Bool => f (b j)) (1 / 4) (siteLaw d) :=
    subg_step d e
  have sn : ∀ j, HasSubgaussianMGF (fun b : ℕ → Fin d × Bool => (-f) (b j)) (1 / 4) (siteLaw d) :=
    fun j => (sf j).neg
  set U := reach d f (fun i => m + i) n t ∪ reach d (-f) (fun i => m + i) n t ∪
    reach d f back n t ∪ reach d (-f) back n t with hU
  have hUm : MeasurableSet U :=
    (((measurableSet_reach d _ _ _ _).union (measurableSet_reach d _ _ _ _)).union
      (measurableSet_reach d _ _ _ _)).union (measurableSet_reach d _ _ _ _)
  have sub : {a : Site d → ℕ → Fin d × Bool | ∃ l : ℕ, l ≤ m + n ∧ m ≤ l + n ∧
      t ≤ |disc a y e l - disc a y e m|} ⊆ Function.eval y ⁻¹' U := by
    rintro a ⟨l, hl, hl', h⟩
    rw [disc_eq_sum, disc_eq_sum, ← hfdef] at h
    change a y ∈ U
    simp only [hU, Set.mem_union, reach, Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib]
    rcases le_total m l with hml | hlm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hml
      rw [Finset.sum_range_add, add_sub_cancel_left] at h
      have hk : k ≤ n := by omega
      rcases le_abs.1 h with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨k, hk, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨k, hk, h⟩))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlm
      have hk : k ≤ n := by omega
      have hr : ∑ i ∈ Finset.range k, f (a y (back i))
          = ∑ i ∈ Finset.range k, f (a y (l + i)) := by
        rw [← Finset.sum_range_reflect (fun i => f (a y (l + i))) k]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        have hbi : back i = l + (k - 1 - i) := by
          simp only [hback, ite_eq_left (show i < l + k by omega)]
          omega
        rw [hbi]
      rw [Finset.sum_range_add, sub_add_cancel_left, abs_neg, ← hr] at h
      rcases le_abs.1 h with h | h
      · exact Or.inl (Or.inr ⟨k, hk, h⟩)
      · exact Or.inr ⟨k, hk, h⟩
  have h1 : MeasurePreserving (Function.eval y) (arrowMeasure d) (siteLaw d) := by
    have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => arrowLaw d) := siteLaw_prob d
    exact measurePreserving_eval_infinitePi
      (fun _ : Site d => Measure.infinitePi fun _ : ℕ => arrowLaw d) y
  refine (measure_mono sub).trans ?_
  rw [h1.measure_preimage hUm.nullMeasurableSet]
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add
      (measure_reach d f sf _ hf n hn t ht.le) (measure_reach d (-f) sn _ hf n hn t ht.le)))
      (measure_reach d f sf _ hb n hn t ht.le)))
    (measure_reach d (-f) sn _ hb n hn t ht.le)).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)

end ArwPoint
