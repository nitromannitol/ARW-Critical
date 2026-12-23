/-
The allowance dominates the reflected walk, so the probability that a site is lost tends to zero.
-/
import ExtremalInterval.Pieces

open MeasureTheory Filter
open scoped Topology

namespace ArwExtremal

private lemma isProb_geoLaw {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (geoLaw p) := by
  constructor
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  have hs : Summable fun n : ℕ => p * (1 - p) ^ n :=
    (summable_geometric_of_lt_one h0 h1).mul_left p
  have e : ∑' n : ℕ, p * (1 - p) ^ n = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, sub_sub_cancel,
      mul_inv_cancel₀ hp.ne']
  simp only [geoLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hp.le (pow_nonneg h0 n)) hs, e,
    ENNReal.ofReal_one]

private lemma refw_le_chain (g : ℕ → ℕ) (k : ℕ) : refw g k ≤ chain g k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    show refw g k + 1 - g k ≤ step (chain g k) (g k)
    unfold step
    split <;> omega

private lemma measurable_chain (k : ℕ) : Measurable fun g : ℕ → ℕ => chain g k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h : Measurable fun q : ℕ × ℕ => step q.1 q.2 := measurable_of_countable _
    exact h.comp (ih.prodMk (measurable_pi_apply k))

private lemma measurable_maxw (k : ℕ) : Measurable fun g : ℕ → ℕ => maxw g k := by
  have hm : ∀ j, Measurable fun g : ℕ → ℕ => walk g j := fun j =>
    Finset.measurable_sum _ fun i _ =>
      (measurable_of_countable fun n : ℕ => 1 - (n : ℤ)).comp (measurable_pi_apply i)
  induction k with
  | zero =>
    have e : (fun g : ℕ → ℕ => maxw g 0) = fun _ => 0 := by
      funext g
      simp [maxw, walk]
    rw [e]
    exact measurable_const
  | succ k ih =>
    have e : (fun g : ℕ → ℕ => maxw g (k + 1))
        = fun g => max (walk g (k + 1)).toNat (maxw g k) := by
      funext g
      unfold maxw
      rw [Finset.range_add_one (n := k + 1), Finset.sup_insert]
    rw [e]
    exact ((measurable_of_countable Int.toNat).comp (hm (k + 1))).max ih

theorem pChain_holds : pChain := by
  intro hrev hunb lam hlam
  have hl : 0 < 1 + 2 * lam := by linarith
  set p := pG lam with hp
  have hp2 : 1 / 2 ≤ p := by
    rw [hp, pG, le_div_iff₀ hl]
    linarith
  have hp1 : p < 1 := by
    rw [hp, pG, div_lt_one hl]
    linarith
  have hp0 : 0 < p := by linarith
  have := isProb_geoLaw hp0 hp1.le
  have : IsProbabilityMeasure (geoSeq p) := by unfold geoSeq; infer_instance
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hint : ∀ X : (ℕ → ℕ) → ℕ, Measurable X →
      Integrable (fun g => (1 - p) ^ (X g + 1)) (geoSeq p) := by
    intro X hX
    refine Integrable.of_bound ((measurable_of_countable fun n : ℕ => (1 - p) ^ (n + 1)).comp
      hX).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hr0 _)]
    exact pow_le_one₀ hr0 (by linarith)
  have hle : ∀ j L : ℕ, ∫ g, (1 - p) ^ (chain g j + 1) ∂geoSeq p
      ≤ (geoSeq p).real {g | maxw g j < L} + (1 - p) ^ L := by
    intro j L
    have hS : MeasurableSet {g : ℕ → ℕ | maxw g j < L} :=
      measurableSet_lt (measurable_maxw j) measurable_const
    have h1 : ∫ g, (1 - p) ^ (chain g j + 1) ∂geoSeq p
        ≤ ∫ g, (1 - p) ^ (refw g j + 1) ∂geoSeq p := by
      refine integral_mono_of_nonneg (ae_of_all _ fun g => pow_nonneg hr0 _) ?_
        (ae_of_all _ fun g => ?_)
      · refine hint (fun g => refw g j) ?_
        induction j with
        | zero => exact measurable_const
        | succ k ih =>
          have h : Measurable fun q : ℕ × ℕ => q.1 + 1 - q.2 := measurable_of_countable _
          exact h.comp ((ih (measurableSet_lt (measurable_maxw k) measurable_const)).prodMk
            (measurable_pi_apply k))
      · exact pow_le_pow_of_le_one hr0 (by linarith)
          (Nat.add_le_add_right (refw_le_chain g j) 1)
    rw [hrev p hp0 hp1.le j (fun n => (1 - p) ^ (n + 1))] at h1
    refine h1.trans ?_
    rw [← integral_indicator_one hS]
    have hi : Integrable ({g : ℕ → ℕ | maxw g j < L}.indicator (1 : (ℕ → ℕ) → ℝ)) (geoSeq p) :=
      (integrable_const (1 : ℝ)).indicator hS
    have hc : ∫ _ : ℕ → ℕ, (1 - p) ^ L ∂geoSeq p = (1 - p) ^ L := by simp
    rw [← hc, ← integral_add hi (integrable_const _)]
    refine integral_mono (hint _ (measurable_maxw j)) (hi.add (integrable_const _)) fun g => ?_
    by_cases h : maxw g j < L
    · have h2 : (1 - p) ^ (maxw g j + 1) ≤ 1 := pow_le_one₀ hr0 (by linarith)
      have h3 := pow_nonneg hr0 L
      rw [Set.indicator_of_mem (show g ∈ {g : ℕ → ℕ | maxw g j < L} from h), Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem (show g ∉ {g : ℕ → ℕ | maxw g j < L} from h), zero_add]
      exact pow_le_pow_of_le_one hr0 (by linarith) (by omega)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
    lt_of_lt_of_le ha (integral_nonneg fun g => pow_nonneg hr0 _), fun a ha => ?_⟩
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (half_pos ha) hr1
  filter_upwards [(hunb p hp2 hp1 L).eventually_lt_const (half_pos ha)] with j hj
  linarith [hle j L]

end ArwExtremal
