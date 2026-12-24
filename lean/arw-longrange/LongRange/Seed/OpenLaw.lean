/-
The reduced marks have the same law under the local trial and under the box trial. Hence both
process `L` vertices with the same probability.

Text: line 165.
-/
import LongRange.Seed.OpenReduce
import LongRange.MarkLaws
import LongRange.Seed.BoxReadKind

open MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped ENNReal

namespace ArwLongrange.StageB.Open

variable {d : ℕ}

/-- The kind of a jump takes the value `0` with the mass of the short steps, `1` with `w`. -/
lemma kind_int (α : ℝ) (K : Set (Site d)) (w : ℝ) (G : Fin 3 → ℝ≥0∞) :
    ∫⁻ q, G q.1 ∂kindLaw d α K w
      = stepLaw d α K * G 0 + ENNReal.ofReal w * G 1
        + ENNReal.ofReal (1 - (stepLaw d α).real K - w) * G 2 := by
  classical
  have e : stepLaw d α K = ∑' y, ENNReal.ofReal (if y ∈ K then stepP α y else 0) := by
    rw [Short.StepLawFacts.eq_tsum]
    refine tsum_congr fun y => ?_
    by_cases h : y ∈ K <;> simp [h]
  rw [kindLaw, lintegral_add_measure, lintegral_add_measure, lintegral_sum_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac, e,
    ← ENNReal.tsum_mul_right]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (tsum_congr fun y => ?_) rfl) rfl
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

section

variable {α w : ℝ} {K : Set (Site d)} [IsProbabilityMeasure (stepLaw d α)]

lemma law_eq (hw : 0 ≤ w) (hm : (stepLaw d α).real K + w ≤ 1) :
    (stepLaw d α).map (redShort K) = (kindLaw d α K w).map redKind := by
  classical
  have := BoxRead.kindLaw_prob α w K hw hm
  have h1 : Measurable (redShort K) := .of_discrete
  have h2 : Measurable (redKind (d := d)) := .of_discrete
  have := (Measure.isProbabilityMeasure_map_iff (μ := stepLaw d α) h1.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := kindLaw d α K w) h2.aemeasurable).2 inferInstance
  have key : ∀ z : Bool × Site d, z ≠ (false, 0) →
      (stepLaw d α).map (redShort K) {z} = (kindLaw d α K w).map redKind {z} := by
    rintro ⟨b, y⟩ hz
    rw [Measure.map_apply h1 .of_discrete, Measure.map_apply h2 .of_discrete]
    cases b
    · have hy : y ≠ 0 := fun h => hz (by rw [h])
      have e1 : redShort K ⁻¹' {(false, y)} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun a ha => ?_
        simp only [redShort, Set.mem_preimage, Set.mem_singleton_iff] at ha
        split_ifs at ha <;> simp_all [eq_comm]
      have e2 : redKind ⁻¹' {(false, y)} = (∅ : Set (Fin 3 × Site d)) := by
        refine Set.eq_empty_of_forall_notMem fun a ha => ?_
        simp only [redKind, Set.mem_preimage, Set.mem_singleton_iff] at ha
        split_ifs at ha <;> simp_all [eq_comm]
      rw [e1, e2, measure_empty, measure_empty]
    · have e1 : redShort K ⁻¹' {(true, y)} = K ∩ {y} := by
        ext a
        simp only [redShort, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
        split_ifs with h <;> simp [h]
      have e2 : redKind ⁻¹' {(true, y)} = {((0 : Fin 3), y)} := by
        ext ⟨j, a⟩
        simp only [redKind, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        split_ifs with h <;> simp [h]
      have e3 : kindLaw d α K w {((0 : Fin 3), y)}
          = ENNReal.ofReal (if y ∈ K then stepP α y else 0) := by
        rw [kindLaw, Measure.add_apply, Measure.add_apply, Measure.sum_apply _ .of_discrete,
          tsum_eq_single y]
        · simp
        · intro a ha; simp [ha]
      rw [e1, e2, e3]
      by_cases h : y ∈ K
      · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h), Short.StepLawFacts.single,
          ite_eq_left h]
      · rw [Set.inter_singleton_eq_empty.2 h, measure_empty, ite_eq_right h, ENNReal.ofReal_zero]
  refine Measure.ext_of_singleton fun z => ?_
  by_cases hz : z = (false, 0)
  swap
  · exact key z hz
  subst hz
  have hc : ∀ μ : Measure (Bool × Site d), IsProbabilityMeasure μ →
      μ {(false, 0)} = 1 - μ {(false, (0 : Site d))}ᶜ := fun μ _ => by
    rw [← prob_compl_eq_one_sub MeasurableSet.of_discrete, compl_compl]
  have hr : (stepLaw d α).map (redShort K) {(false, (0 : Site d))}ᶜ
      = (kindLaw d α K w).map redKind {(false, (0 : Site d))}ᶜ := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ .of_discrete,
      ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete]
    exact tsum_congr fun z => congrFun (Set.indicator_congr fun y hy => key y hy) z
  rw [hc _ inferInstance, hr, ← hc _ inferInstance]

/-- **The local trial and the box trial process `L` vertices with the same probability.** -/
lemma reduce {lam r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlam : 0 < lam) (hw : 0 ≤ w)
    (hm : (stepLaw d α).real K + w ≤ 1) (L : ℕ) :
    (markLaw d lam α r).real {ω | L ≤ (after K L L (rootZero ω)).1.length}
      = (boxLaw d lam α r K w).real {ω | L ≤ (state ω L).1.1.length} := by
  have := Short.MarkLaws.coin_prob hr0 hr1
  have := Short.MarkLaws.coin_prob (Short.MarkLaws.sOf_nonneg hlam)
    (Short.MarkLaws.sOf_lt_one hlam).le
  have := BoxRead.kindLaw_prob α w K hw hm
  set E := {ρ : List (Fin 2) → Red d | L ≤ (redState ρ L).1.length} with hE
  set f : Mark d → Red d := Prod.map id (Prod.map id (redShort K)) with hf
  set g : BoxMark d → Red d := Prod.map id (Prod.map id redKind) with hg
  have hfm : Measurable f := .of_discrete
  have hgm : Measurable g := .of_discrete
  have e1 : {ω | L ≤ (after K L L (rootZero ω)).1.length} = (fun ω a => f (ω a)) ⁻¹' E := by
    ext ω
    rw [Set.mem_preimage, hE]
    exact iff_of_eq (by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, tree_eq K L ω L le_rfl])
  have e2 : {ω | L ≤ (state ω L).1.1.length} = (fun ω a => g (ω a)) ⁻¹' E := by
    ext ω
    rw [Set.mem_preimage, hE]
    exact iff_of_eq (by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, box_eq ω L])
  have hco : ((coin r).prod ((coin (sOf lam)).prod (stepLaw d α))).map f
      = ((coin r).prod ((coin (sOf lam)).prod (kindLaw d α K w))).map g := by
    have h1 : Measurable (redShort K) := .of_discrete
    have h2 : Measurable (redKind (d := d)) := .of_discrete
    rw [hf, hg, ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap h1),
      ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap h2),
      ← Measure.map_prod_map _ _ measurable_id h1, ← Measure.map_prod_map _ _ measurable_id h2,
      law_eq hw hm]
  have hmf : Measurable fun (ω : List (Fin 2) → Mark d) a => f (ω a) :=
    Measurable.of_eval fun a => hfm.comp (measurable_pi_apply a)
  have hmg : Measurable fun (ω : List (Fin 2) → BoxMark d) a => g (ω a) :=
    Measurable.of_eval fun a => hgm.comp (measurable_pi_apply a)
  rw [e1, e2, ← map_measureReal_apply hmf (measurableSet_processed L),
    ← map_measureReal_apply hmg (measurableSet_processed L), markLaw, boxLaw,
    Measure.infinitePi_map_pi _ fun _ => hfm, Measure.infinitePi_map_pi _ fun _ => hgm, hco]

end

end ArwLongrange.StageB.Open
