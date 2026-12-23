/-
Time reversal: the walk reflected at zero and the maximum of the walk have the same law.
-/
import ExtremalInterval.Pieces

open MeasureTheory
open scoped ENNReal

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

/-- The indices `0, ..., k - 1` in reverse order; the others stay. -/
private def rev (k i : ℕ) : ℕ := if i < k then k - 1 - i else i

private lemma rev_rev (k i : ℕ) : rev k (rev k i) = i := by
  unfold rev
  by_cases h : i < k
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right h, ite_eq_right h]

private def revEquiv (k : ℕ) : ℕ ≃ ℕ := ⟨rev k, rev k, rev_rev k, rev_rev k⟩

private lemma walk_rev (g : ℕ → ℕ) {k j : ℕ} (hj : j ≤ k) :
    walk (fun i => g (rev k i)) j = walk g k - walk g (k - j) := by
  have h := Finset.sum_range_add (fun i => (1 - (g i : ℤ))) (k - j) j
  rw [Nat.sub_add_cancel hj] at h
  unfold walk
  rw [h, add_sub_cancel_left, ← Finset.sum_range_reflect (fun i => 1 - (g (k - j + i) : ℤ)) j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have e : rev k i = k - j + (j - 1 - i) := by
    rw [rev, ite_eq_left (by omega)]
    omega
  beta_reduce
  rw [e]

private lemma refw_spec (g : ℕ → ℕ) (k : ℕ) :
    (∀ j ≤ k, walk g k - walk g j ≤ refw g k) ∧ ∃ j ≤ k, (refw g k : ℤ) = walk g k - walk g j := by
  induction k with
  | zero =>
    refine ⟨fun j hj => ?_, 0, le_rfl, by simp [refw]⟩
    rw [Nat.le_zero.1 hj]
    simp [refw]
  | succ k ih =>
    obtain ⟨h1, j, hj, h2⟩ := ih
    have hw : walk g (k + 1) = walk g k + (1 - (g k : ℤ)) := Finset.sum_range_succ _ _
    have hr : refw g (k + 1) = refw g k + 1 - g k := rfl
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.of_le_succ hi with h | h
      · have := h1 i h
        omega
      · rw [h, sub_self]
        positivity
    · by_cases h : g k ≤ refw g k + 1
      · exact ⟨j, by omega, by omega⟩
      · exact ⟨k + 1, le_rfl, by rw [sub_self]; omega⟩

private lemma refw_eq_maxw_rev (g : ℕ → ℕ) (k : ℕ) :
    refw g k = maxw (fun i => g (rev k i)) k := by
  obtain ⟨h1, j, hj, h2⟩ := refw_spec g k
  apply le_antisymm
  · have e : (walk (fun i => g (rev k i)) (k - j)).toNat = refw g k := by
      rw [walk_rev g (Nat.sub_le k j), Nat.sub_sub_self hj, ← h2, Int.toNat_natCast]
    rw [← e]
    exact Finset.le_sup (f := fun m => (walk (fun i => g (rev k i)) m).toNat)
      (Finset.mem_range.2 (by omega))
  · refine Finset.sup_le fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [walk_rev g (by omega : m ≤ k), Int.toNat_le]
    exact h1 _ (Nat.sub_le k m)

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

theorem pReverse_holds : pReverse := by
  intro p hp hp1 k f
  have := isProb_geoLaw hp hp1
  have hmp : MeasurePreserving (fun (g : ℕ → ℕ) i => g (rev k i)) (geoSeq p) (geoSeq p) := by
    refine ⟨Measurable.of_eval fun i => measurable_pi_apply _, ?_⟩
    have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℕ => ℕ)
      (fun _ : ℕ => geoLaw p) (revEquiv k)
    have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℕ) (revEquiv k))
        = fun (g : ℕ → ℕ) i => g (rev k i) := by
      funext g i
      have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℕ) (revEquiv k) g
        (rev k i)
      simpa [revEquiv, rev_rev] using this
    rw [e] at h
    exact h
  have hmax : Measurable fun g : ℕ → ℕ => maxw g k := measurable_maxw k
  have hf : AEStronglyMeasurable (fun g : ℕ → ℕ => f (maxw g k)) (geoSeq p) :=
    ((measurable_of_countable f).comp hmax).aestronglyMeasurable
  have h2 : ∫ g, f (maxw (fun i => g (rev k i)) k) ∂geoSeq p = ∫ g, f (maxw g k) ∂geoSeq p := by
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf)]
  rw [← h2]
  simp only [← refw_eq_maxw_rev]

end ArwExtremal
