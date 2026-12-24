/-
The nested cubes (lines 173-175): a lower bound for a step inside a cube, and the probability that
the second halves of many lists miss a large set.
-/
import LongRange.Seed.CubeBounds
import LongRange.StepLaw

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Cube

variable {d : ℕ}

lemma stepP_ge {α R : ℝ} (hα : 0 ≤ α) (heps : 0 ≤ eps d α) (hR : 0 ≤ R) {y : Site d} (hy : y ≠ 0)
    (h : ∀ i, |(y i : ℝ)| ≤ R) :
    eps d α * (Real.sqrt d * R) ^ (-((d : ℝ) + α)) ≤ stepP α y := by
  classical
  unfold stepP weight
  rw [ite_eq_right hy]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ?_ ?_ ?_) heps
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero ?_⟩)
    exact_mod_cast hi
  · have hsum : ∑ i, ((y i : ℝ)) ^ 2 ≤ (d : ℝ) * R ^ 2 := by
      calc ∑ i, ((y i : ℝ)) ^ 2 ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        _ = (d : ℝ) * R ^ 2 := by simp
    calc euclNorm y ≤ Real.sqrt ((d : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * R := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR]
  · have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith

/-- The steps of the vertices of `F` at the times of `J` avoid `S` with small probability. -/
lemma steps_avoid {α : ℝ} [IsProbabilityMeasure (stepLaw d α)] (h0 : ∀ y : Site d, 0 ≤ stepP α y)
    {p : ℝ} (F S : Finset (Site d)) (J : Finset ℕ)
    (hp : ∀ v ∈ F, ∀ w ∈ S, p ≤ stepP α (w - v)) :
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α).real
        {σ | ∀ v ∈ F, ∀ j ∈ J, v + σ v j ∉ S}
      ≤ Real.exp (-(p * S.card * J.card * F.card)) := by
  set Av : Site d → Set (Site d) := fun v => {y | v + y ∉ S} with hAv
  have hm : ∀ v, MeasurableSet (Av v) := fun v => .of_discrete
  have hset : {σ : Site d → ℕ → Site d | ∀ v ∈ F, ∀ j ∈ J, v + σ v j ∉ S}
      = Set.pi F (fun v => Set.pi J (fun _ => Av v)) := by
    ext σ
    simp [Set.mem_pi, hAv]
  have one : ∀ v ∈ F, (stepLaw d α).real (Av v) ≤ Real.exp (-(p * S.card)) := by
    intro v hv
    have e : Av v = ((S.image (fun w => w - v) : Finset (Site d)) : Set (Site d))ᶜ := by
      ext y
      simp only [hAv, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.coe_image, Set.mem_image,
        SetLike.mem_coe]
      constructor
      · rintro h ⟨w, hw, rfl⟩
        exact h (by rwa [add_sub_cancel])
      · intro h hmem
        exact h ⟨_, hmem, add_sub_cancel_left v y⟩
    have hfin : (stepLaw d α).real ((S.image (fun w => w - v) : Finset (Site d)) : Set (Site d))
        = ∑ w ∈ S, stepP α (w - v) := by
      rw [← sum_measureReal_singleton, Finset.sum_image sub_left_injective.injOn]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [measureReal_def, Short.StepLawFacts.single, ENNReal.toReal_ofReal (h0 _)]
    have hsum : p * S.card ≤ ∑ w ∈ S, stepP α (w - v) := by
      have := Finset.card_nsmul_le_sum S (fun w => stepP α (w - v)) p (hp v hv)
      rwa [nsmul_eq_mul, mul_comm] at this
    rw [e, probReal_compl_eq_one_sub (.of_discrete), hfin]
    linarith [Real.add_one_le_exp (-(p * S.card))]
  have hprod : (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
        stepLaw d α).real (Set.pi F (fun v => Set.pi J (fun _ => Av v)))
      = ∏ v ∈ F, ∏ _j ∈ J, (stepLaw d α).real (Av v) := by
    rw [measureReal_def, Measure.infinitePi_pi _ (fun v _ => .pi J.countable_toSet fun _ _ => hm v),
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Measure.infinitePi_pi _ (fun _ _ => hm v), ENNReal.toReal_prod]
    rfl
  rw [hset, hprod]
  calc ∏ v ∈ F, ∏ _j ∈ J, (stepLaw d α).real (Av v)
      ≤ ∏ _v ∈ F, ∏ _j ∈ J, Real.exp (-(p * S.card)) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => measureReal_nonneg)
          fun v hv => Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun _ _ => one v hv
    _ = Real.exp (-(p * S.card * J.card * F.card)) := by
        rw [Finset.prod_const, Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        ring

/-- The first half of `W` is large and none of its second-half lists enters `S`. -/
def Missed (T n : ℕ) (W S : Finset (Site d)) : Set (Om d) :=
  {x | W.card ≤ 3 * (half (x.2 n) W true).card ∧ ¬ Edge T x.1 (half (x.2 n) W true) S}

section Law

variable {α a : ℝ} [IsProbabilityMeasure (coin a)] [IsProbabilityMeasure (stepLaw d α)]
  [IsProbabilityMeasure (coin (1 / 2))]

lemma missed_bound (h0 : ∀ y : Site d, 0 ≤ stepP α y) {p : ℝ} (hp0 : 0 ≤ p) (T n : ℕ)
    (W S : Finset (Site d)) (hp : ∀ v ∈ W, ∀ w ∈ S, p ≤ stepP α (w - v)) :
    MeasurableSet (Missed T n W S) ∧
      (law d α a).real (Missed T n W S) ≤ Real.exp (-(p * S.card * T * W.card / 6)) := by
  set M : Set ((Site d → ℕ → Site d) × (Site d → Bool)) :=
    {q | W.card ≤ 3 * (half q.2 W true).card ∧
      ∀ v ∈ half q.2 W true, ∀ j ∈ Finset.Ico (T / 2) T, v + q.1 v j ∉ S} with hM
  have hMm : MeasurableSet M := by
    have hc : Measurable fun q : (Site d → ℕ → Site d) × (Site d → Bool) =>
        (half q.2 W true).card := by
      simp only [half, Finset.card_filter]
      refine Finset.measurable_sum _ fun v _ => Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_eq_fun ((measurable_pi_apply v).comp measurable_snd) measurable_const
    have e : M = {q | W.card ≤ 3 * (half q.2 W true).card} ∩ ⋂ v ∈ W, ({q | q.2 v = true}ᶜ ∪
        ⋂ j ∈ Finset.Ico (T / 2) T, (fun q => q.1 v j) ⁻¹' {y | v + y ∉ S}) := by
      ext q
      simp only [hM, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff, Set.mem_preimage]
      refine and_congr_right fun _ => forall_congr' fun v => ?_
      simp only [half, Finset.mem_filter]
      tauto
    rw [e]
    refine (measurableSet_le measurable_const (hc.const_mul 3)).inter
      (Finset.measurableSet_biInter _ fun v _ => (MeasurableSet.compl ?_).union
        (Finset.measurableSet_biInter _ fun j _ => ?_))
    · exact measurableSet_eq_fun ((measurable_pi_apply v).comp measurable_snd) measurable_const
    · have hm : Measurable fun q : (Site d → ℕ → Site d) × (Site d → Bool) => q.1 v j := by
        fun_prop
      exact hm .of_discrete
  have hπ : MeasurePreserving (Prod.map (fun c : Coarse d => c.2)
      (fun b : ℕ → Site d → Bool => b n)) (law d α a)
      ((Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
        (Measure.infinitePi fun _ : Site d => coin (1 / 2))) := by
    refine MeasurePreserving.prod ?_ ?_
    · unfold coarseLaw
      exact measurePreserving_snd
    · exact measurePreserving_eval_infinitePi
        (fun _ : ℕ => Measure.infinitePi fun _ : Site d => coin (1 / 2)) n
  have e : Missed T n W S = Prod.map (fun c : Coarse d => c.2)
      (fun b : ℕ → Site d → Bool => b n) ⁻¹' M := by
    ext x
    simp only [Missed, Edge, hM, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_fst, Prod.map_snd,
      Finset.mem_Ico, not_exists, not_and, and_imp]
  refine ⟨e ▸ hπ.measurable hMm, ?_⟩
  rw [e, measureReal_def, hπ.measure_preimage hMm.nullMeasurableSet]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ?_
  rw [Measure.prod_apply_symm hMm]
  refine le_trans (lintegral_mono fun β => ?_) (by rw [lintegral_const, measure_univ, mul_one])
  by_cases hβ : W.card ≤ 3 * (half β W true).card
  swap
  · have : (fun σ => (σ, β)) ⁻¹' M = ∅ := Set.eq_empty_of_forall_notMem fun σ hσ => hβ hσ.1
    simp [this]
  have hsec : (fun σ => (σ, β)) ⁻¹' M
      = {σ | ∀ v ∈ half β W true, ∀ j ∈ Finset.Ico (T / 2) T, v + σ v j ∉ S} := by
    ext σ
    exact and_iff_right hβ
  rw [hsec, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((steps_avoid h0 (p := p) _ S _ fun v hv =>
    hp v (Finset.mem_filter.1 hv).1).trans (Real.exp_le_exp.2 (neg_le_neg ?_)))
  have hJ : (T : ℝ) / 2 ≤ (Finset.Ico (T / 2) T).card := by
    rw [Nat.card_Ico]
    have h2 : T ≤ 2 * (T - T / 2) := by omega
    have h3 : (T : ℝ) ≤ 2 * ((T - T / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hF : (W.card : ℝ) / 3 ≤ (half β W true).card := by
    have h3 : (W.card : ℝ) ≤ 3 * ((half β W true).card : ℝ) := by exact_mod_cast hβ
    linarith
  have hb : 0 ≤ p * S.card := mul_nonneg hp0 (Nat.cast_nonneg _)
  calc p * S.card * T * W.card / 6 = p * S.card * ((T : ℝ) / 2) * ((W.card : ℝ) / 3) := by ring
    _ ≤ p * S.card * (Finset.Ico (T / 2) T).card * (half β W true).card :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ hb) hF (by positivity)
          (mul_nonneg hb (Nat.cast_nonneg _))

end Law

end Cube
end StageB
end ArwLongrange
