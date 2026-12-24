/-
The seed and the tree: from the identity at finitely many iterations of the map to the survival
probability and to the Laplace transform of the size of the tree.
-/
import LongRange.Seed.LinkLimitSize
import LongRange.Seed.LinkLimitIter
import LongRange.MarkLaws
import LongRange.StepLaw
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB
namespace LinkLimit

/-! ## The limits on the side of the tree -/

variable {d : ℕ} {K : Set (Site d)} {μ : Measure (List (Fin 2) → Mark d)}

lemma measurable_count (m : ℕ) :
    Measurable fun ω : List (Fin 2) → Mark d => levelCount K h (rootZero ω) m :=
  (measurable_levelCount m).comp measurable_rootZero

/-- The probability that depth `n` is reached tends to the probability of survival. -/
lemma tendsto_reach [IsProbabilityMeasure μ] :
    Tendsto (fun n => μ.real {ω | levelCount K h (rootZero ω) n ≠ 0}) atTop
      (𝓝 (μ.real {ω | ∀ n, (after K h n (rootZero ω)).2 ≠ []})) := by
  have e : {ω : List (Fin 2) → Mark d | ∀ n, (after K h n (rootZero ω)).2 ≠ []}
      = ⋂ n, {ω | levelCount K h (rootZero ω) n ≠ 0} := by
    ext ω
    rw [Set.mem_iInter]
    exact queue_forever_iff
  rw [e]
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => ?_) (fun j m hjm ω hω => ?_) ⟨0, measure_ne_top _ _⟩)
  · exact (measurable_count n (measurableSet_singleton 0).compl).nullMeasurableSet
  · exact levelCount_ne_mono hjm hω

/-- The transform of the counts at depths `h` to `h + n - 1` tends to a limit within `2 ^ h z` of
the transform of the size of the tree. -/
lemma tendsto_transform (ω : List (Fin 2) → Mark d) (hz : 0 < z) :
    ∃ L : ℝ, Tendsto (fun n => 1 - Real.exp (-(z * ∑ j ∈ Finset.range n,
        (levelCount K h ω (h + j) : ℝ)))) atTop (𝓝 L) ∧
      |L - (1 - lapl z (treeJ K h ω))| ≤ 2 ^ h * z := by
  rcases tree_dichotomy (K := K) (h := h) (ω := ω) with ⟨hJ, hall⟩ | ⟨s, N, hs, hJ, hsum⟩
  · refine ⟨1, ?_, ?_⟩
    · have lim : Tendsto (fun n : ℕ => z * ∑ j ∈ Finset.range n,
          (levelCount K h ω (h + j) : ℝ)) atTop atTop := by
        refine Tendsto.const_mul_atTop hz
          (tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop)
        have : ∑ _j ∈ Finset.range n, (1 : ℝ)
            ≤ ∑ j ∈ Finset.range n, (levelCount K h ω (h + j) : ℝ) :=
          Finset.sum_le_sum fun j _ => by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (hall (h + j))
        simpa using this
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp lim).const_sub 1
    · rw [hJ]
      simpa [lapl] using mul_nonneg (pow_nonneg zero_le_two h) hz.le
  · set C : ℕ := ∑ m ∈ Finset.range h, levelCount K h ω m with hC
    have hCs : C ≤ s := by
      rw [← hsum (N + h) (Nat.le_add_right _ _)]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left _ _))
    have tail : ∀ n, N ≤ n → ∑ j ∈ Finset.range n, (levelCount K h ω (h + j) : ℝ)
        = (s : ℝ) - C := by
      intro n hn
      have := hsum (h + n) (hn.trans (Nat.le_add_left _ _))
      rw [Finset.sum_range_add, ← hC] at this
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast this
    refine ⟨1 - Real.exp (-(z * ((s : ℝ) - C))), ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [tail n hn]
    · have el : lapl z (treeJ K h ω) = Real.exp (-(z * ((s : ℝ) - 1))) := by
        rw [hJ, ENat.toENNReal_coe, lapl, ite_eq_right (ENNReal.natCast_ne_top _),
          ENNReal.toReal_natCast, Nat.cast_sub hs, Nat.cast_one]
      have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have sC : (C : ℝ) ≤ s := by exact_mod_cast hCs
      have C2 : (C : ℝ) ≤ 2 ^ h := by exact_mod_cast sum_levelCount_le (K := K) (h := h) (ω := ω) h
      have one : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ one_le_two
      have C0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      rw [el, sub_sub_sub_cancel_left]
      refine (exp_neg_sub_le (mul_nonneg hz.le (by linarith))
        (mul_nonneg hz.le (by linarith))).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hz, mul_comm]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hz.le

/-- The limit of the transforms under the law of the marks. -/
lemma transform_limit [IsProbabilityMeasure μ] (hz : 0 < z) {a : ℕ → ℝ} {l : ℝ}
    (ha : ∀ n, a n = ∫ ω, (1 - Real.exp (-(z * ∑ j ∈ Finset.range n,
      (levelCount K h (rootZero ω) (h + j) : ℝ)))) ∂μ)
    (hl : Tendsto a atTop (𝓝 l)) :
    |l - ∫ ω, (1 - lapl z (treeJ K h (rootZero ω))) ∂μ| ≤ 2 ^ h * z := by
  set F : ℕ → (List (Fin 2) → Mark d) → ℝ := fun n ω => 1 - Real.exp (-(z *
    ∑ j ∈ Finset.range n, (levelCount K h (rootZero ω) (h + j) : ℝ))) with hF
  have mF : ∀ n, Measurable (F n) := fun n =>
    measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ =>
        measurable_from_nat.comp (measurable_count (h + j)))).neg)
  have bF : ∀ n ω, ‖F n ω‖ ≤ 1 := by
    intro n ω
    have e1 : Real.exp (-(z * ∑ j ∈ Finset.range n,
        (levelCount K h (rootZero ω) (h + j) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz.le
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    have e0 := Real.exp_pos (-(z * ∑ j ∈ Finset.range n,
      (levelCount K h (rootZero ω) (h + j) : ℝ)))
    rw [hF, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  choose L hL hbound using fun ω : List (Fin 2) → Mark d =>
    tendsto_transform (K := K) (h := h) (rootZero ω) hz
  have mL : Measurable L := measurable_of_tendsto_metrizable mF (tendsto_pi_nhds.2 hL)
  have bL : ∀ ω, ‖L ω‖ ≤ 1 := fun ω =>
    le_of_tendsto (hL ω).norm (Eventually.of_forall fun n => bF n ω)
  have lim : Tendsto a atTop (𝓝 (∫ ω, L ω ∂μ)) := by
    rw [show a = fun n => ∫ ω, F n ω ∂μ from funext ha]
    exact tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (mF n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (bF n)) (Eventually.of_forall hL)
  have iL : Integrable L μ :=
    Integrable.of_bound mL.aestronglyMeasurable 1 (Eventually.of_forall bL)
  have iR : Integrable (fun ω => 1 - lapl z (treeJ K h (rootZero ω))) μ := by
    refine Integrable.of_bound (measurable_const.sub ((measurable_lapl z).comp
      (measurable_treeJ_ennreal.comp measurable_rootZero))).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => ?_)
    unfold lapl
    split_ifs
    · simp
    · have e1 : Real.exp (-(z * (treeJ K h (rootZero ω) : ℝ≥0∞).toReal)) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hz.le ENNReal.toReal_nonneg))
      have e0 := Real.exp_pos (-(z * (treeJ K h (rootZero ω) : ℝ≥0∞).toReal))
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
  rw [tendsto_nhds_unique hl lim, ← integral_sub iL iR, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 2 ^ h * z)
    (Eventually.of_forall fun ω => ?_)).trans_eq (by simp)
  exact hbound ω

end LinkLimit

open LinkLimit in
/-- The seed and the tree. -/
theorem LinkLimitPiece_holds : LinkLimitPiece := by
  intro hI hO _ d hd lam hlam h hh
  refine ⟨1 / 4, 2 ^ h, by norm_num, by positivity, fun α hα r hr K hK => ?_⟩
  obtain ⟨_, _, _, _, _, H⟩ := WalkMassPiece_holds d hd
  obtain ⟨_, _, h3, h4⟩ := H α hα
  have hW : IsStepLaw (fun x : Site d => stepP α x) _ :=
    ⟨fun x => (h3 x).1, h4, fun x => (h3 x).2.1⟩
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hlam.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hK0 : 0 < (stepLaw d α).real K := lt_of_lt_of_le (by norm_num) hK
  obtain ⟨hP, hK1⟩ := condStep_isStepLaw hW hK0
  have hp : (stepLaw d α).real K ∈ Set.Icc (0 : ℝ) 1 := ⟨hK0.le, hK1⟩
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have := Short.MarkLaws.coin_prob hs.1 hs.2
  have := Short.StepLawFacts.prob (d := d) α hW.1 hW.2.1
  have : IsProbabilityMeasure (markLaw d lam α r) := by
    unfold markLaw
    infer_instance
  have link := fun (z a : ℝ) (hz : 0 ≤ z) (ha : a ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) =>
    hI d hd h hh lam α r _ z a hlam hr hW K hK0 hz ha n
  constructor
  · refine tendsto_nhds_unique (tendsto_from_one hO hh hP hs hr hp) ?_
    refine (tendsto_reach (μ := markLaw d lam α r) (K := K) (h := h)).congr fun n => ?_
    have m : MeasurableSet {ω : List (Fin 2) → Mark d | levelCount K h (rootZero ω) n ≠ 0} :=
      measurable_count n (measurableSet_singleton 0).compl
    rw [link 0 1 le_rfl ⟨zero_le_one, le_rfl⟩ n, ← integral_indicator_one m]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases hc : levelCount K h (rootZero ω) n = 0
    · rw [Set.indicator_of_notMem (by simpa using hc)]
      simp [hc]
    · rw [Set.indicator_of_mem (by simpa using hc)]
      simp [zero_pow hc]
  · intro z hz
    refine transform_limit (μ := markLaw d lam α r) hz.1 (fun n => ?_)
      (tendsto_from_zero hO hh hP hs hr hp hz.1)
    rw [link z 0 hz.1.le ⟨le_rfl, zero_le_one⟩ n]
    simp

end StageB
end ArwLongrange
