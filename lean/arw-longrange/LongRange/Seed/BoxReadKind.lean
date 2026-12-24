import LongRange.Seed.BoxReadDefs
import LongRange.StepLaw
import LongRange.WalkShells
import LongRange.WalkMassPiece

/-!
The step law, the law of the kind of a jump and of its mark.
-/

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxRead

variable {d : ℕ}

/-! ## The step law -/

lemma stepP_nonneg (α : ℝ) (y : Site d) : 0 ≤ stepP α y :=
  mul_nonneg (inv_nonneg.2 (tsum_nonneg fun x => WalkShells.weight_nonneg α x)) (WalkShells.weight_nonneg α y)

lemma stepLaw_prob (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) : IsProbabilityMeasure (stepLaw d α) := by
  have hsum : Summable fun x : Site d => weight α x := (WalkMassPiece_holds d hd).1 α hα
  set x₁ : Site d := Pi.single ⟨0, hd⟩ 1 with hx₁
  have hne : x₁ ≠ 0 := fun h => by
    have := congrFun h ⟨0, hd⟩
    simp [hx₁] at this
  have hnorm : 0 < euclNorm x₁ := by
    refine Real.sqrt_pos.2 (Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩)
    simp [hx₁]
  have hw : 0 < weight α x₁ := by
    rw [weight, ite_eq_right hne]
    exact Real.rpow_pos_of_pos hnorm _
  have hpos : 0 < ∑' x : Site d, weight α x :=
    hsum.tsum_pos (fun x => WalkShells.weight_nonneg α x) x₁ hw
  refine Short.StepLawFacts.prob α (stepP_nonneg α) ?_
  have h := hsum.hasSum.mul_left (eps d α)
  have e : eps d α * ∑' x : Site d, weight α x = 1 := inv_mul_cancel₀ hpos.ne'
  rwa [e] at h

/-! ## The law of the kind and step -/

theorem kindLaw_prob (α w : ℝ) (K : Set (Site d)) [IsProbabilityMeasure (stepLaw d α)]
    (hw : 0 ≤ w) (h : (stepLaw d α).real K + w ≤ 1) :
    IsProbabilityMeasure (kindLaw d α K w) := by
  classical
  have hK : ∑' y : Site d, ENNReal.ofReal (if y ∈ K then stepP α y else 0)
      = ENNReal.ofReal ((stepLaw d α).real K) := by
    rw [ofReal_measureReal, Short.StepLawFacts.eq_tsum]
    congr 1
    funext y
    by_cases hy : y ∈ K <;> simp [hy]
  refine ⟨?_⟩
  rw [kindLaw, Measure.add_apply, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h0 : 0 ≤ (stepLaw d α).real K := measureReal_nonneg
  rw [hK, ← ENNReal.ofReal_add h0 hw, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_one]
  congr 1
  ring

lemma kindLaw_zero (α w : ℝ) (K : Set (Site d)) [DecidablePred (· ∈ K)] (y : Site d) :
    kindLaw d α K w {(0, y)} = ENNReal.ofReal (if y ∈ K then stepP α y else 0) := by
  rw [kindLaw, Measure.add_apply, Measure.add_apply, Measure.sum_apply _ .of_discrete,
    tsum_eq_single y]
  · simp
    split_ifs <;> rfl
  · intro x hx
    simp [hx]

lemma kindLaw_one (α w : ℝ) (K : Set (Site d)) (z : Site d) :
    kindLaw d α K w {(1, z)} = if z = 0 then ENNReal.ofReal w else 0 := by
  rw [kindLaw, Measure.add_apply, Measure.add_apply, Measure.sum_apply _ .of_discrete]
  by_cases hz : z = 0 <;> simp [hz, Ne.symm]

lemma kindLaw_two (α w : ℝ) (K : Set (Site d)) (z : Site d) (hz : z ≠ 0) :
    kindLaw d α K w {(2, z)} = 0 := by
  rw [kindLaw, Measure.add_apply, Measure.add_apply, Measure.sum_apply _ .of_discrete]
  simp [Ne.symm hz]

/-! ## The mark of one jump -/

/-- Two probabilities which agree on all points but one are equal. -/
lemma prob_ext_but_one {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m₀ : X)
    (h : ∀ m, m ≠ m₀ → μ {m} = ν {m}) : μ = ν := by
  refine Measure.ext_of_singleton fun m => ?_
  by_cases hm : m = m₀
  swap
  · exact h m hm
  subst hm
  have hr : μ.restrict {m}ᶜ = ν.restrict {m}ᶜ := by
    refine Measure.ext_of_singleton fun a => ?_
    rw [Measure.restrict_apply (measurableSet_singleton a),
      Measure.restrict_apply (measurableSet_singleton a)]
    by_cases ha : a = m
    · subst ha
      simp
    · have e : ({a} : Set X) ∩ {m}ᶜ = {a} := by simp [ha]
      rw [e]
      exact h a ha
  have hc : μ {m}ᶜ = ν {m}ᶜ := by
    simpa using congrArg (fun ρ : Measure X => ρ Set.univ) hr
  have key : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] → ρ {m} = 1 - ρ {m}ᶜ := by
    intro ρ _
    rw [← prob_compl_eq_one_sub (measurableSet_singleton m).compl, compl_compl]
  rw [key μ, key ν, hc]

lemma oneMark_eq (d k : ℕ) (α c : ℝ) (o y : Site d) (u : ℝ)
    [Decidable (y ∈ shortSteps d k α)]
    [Decidable (boxIndex (boxSide d k α) (o + y) ≠ 0 ∧
      o + y - (boxSide d k α : ℤ) • boxIndex (boxSide d k α) (o + y) ∈ central d (boxSide d k α) ∧
      u * stepP α y ≤ c * (boxSide d k α : ℝ) ^ (-α)
        * stepP α (boxIndex (boxSide d k α) (o + y)) / ((central d (boxSide d k α)).card : ℝ))] :
    oneMark d k α c o y u =
      if y ∈ shortSteps d k α then ((0, y), 0)
      else if boxIndex (boxSide d k α) (o + y) ≠ 0 ∧
          o + y - (boxSide d k α : ℤ) • boxIndex (boxSide d k α) (o + y)
            ∈ central d (boxSide d k α) ∧
          u * stepP α y ≤ c * (boxSide d k α : ℝ) ^ (-α)
            * stepP α (boxIndex (boxSide d k α) (o + y)) / ((central d (boxSide d k α)).card : ℝ)
        then ((1, 0), boxIndex (boxSide d k α) (o + y))
        else ((2, 0), 0) := by
  unfold oneMark stepKind
  dsimp only
  by_cases hy : y ∈ shortSteps d k α
  · simp only [ite_eq_left hy]
    simp
  by_cases hC : boxIndex (boxSide d k α) (o + y) ≠ 0 ∧
      o + y - (boxSide d k α : ℤ) • boxIndex (boxSide d k α) (o + y) ∈ central d (boxSide d k α) ∧
        u * stepP α y ≤ c * (boxSide d k α : ℝ) ^ (-α)
          * stepP α (boxIndex (boxSide d k α) (o + y)) / ((central d (boxSide d k α)).card : ℝ)
  · simp only [ite_eq_right hy, ite_eq_left hC]
    simp
  · simp only [ite_eq_right hy, ite_eq_right hC]
    simp

lemma markLaw_singleton (d k : ℕ) (α c : ℝ) [IsProbabilityMeasure (stepLaw d α)]
    [IsProbabilityMeasure (kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)))]
    (m : TrialMark d) :
    markLaw d k α c {m} =
      if m.1.1 = 1 then
        kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)) {m.1} * stepLaw d α {m.2}
      else if m.2 = 0 then
        kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)) {m.1}
      else 0 := by
  rw [markLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m)]
  obtain ⟨a, b⟩ := m
  split_ifs with h1 h2
  · have e : tidy ⁻¹' {(a, b)} = ({a} : Set (Fin 3 × Site d)) ×ˢ ({b} : Set (Site d)) := by
      ext ⟨q, s⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, tidy, Prod.mk.injEq, Set.mem_prod]
      refine and_congr_right fun hq => ?_
      rw [hq, ite_eq_left h1]
    rw [e, Measure.prod_prod]
  · have e : tidy ⁻¹' {(a, b)} = ({a} : Set (Fin 3 × Site d)) ×ˢ Set.univ := by
      ext ⟨q, s⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, tidy, Prod.mk.injEq, Set.mem_prod,
        Set.mem_univ, and_true]
      refine ⟨fun h => h.1, fun hq => ⟨hq, ?_⟩⟩
      rw [hq, ite_eq_right h1]
      exact h2.symm
    rw [e, Measure.prod_prod, measure_univ, mul_one]
  · have e : tidy ⁻¹' {(a, b)} = (∅ : Set ((Fin 3 × Site d) × Site d)) := by
      ext ⟨q, s⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, tidy, Prod.mk.injEq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hq
      rw [hq, ite_eq_right h1]
      exact fun h => h2 h.symm
    rw [e, measure_empty]

lemma boxIndex_central (M : ℕ) (hM : 0 < M) (j b : Site d) (hb : b ∈ central d M) :
    boxIndex M ((M : ℤ) • j + b) = j := by
  funext i
  have h := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hb i)
  unfold boxIndex
  have e : ((M : ℤ) • j + b) i + ((M / 2 : ℕ) : ℤ)
      = (b i + ((M / 2 : ℕ) : ℤ)) + (M : ℤ) * j i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h8 : M / 8 ≤ M / 2 := by omega
  have h9 : M / 8 + M / 2 < M := by omega
  rw [e, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

lemma measurable_oneMark (d k : ℕ) (α c : ℝ) (o : Site d) :
    Measurable fun q : Site d × ℝ => oneMark d k α c o q.1 q.2 := by
  classical
  refine measurable_from_prod_countable_right fun y => ?_
  change Measurable fun u => oneMark d k α c o y u
  simp only [oneMark_eq]
  refine Measurable.ite (MeasurableSet.const _) measurable_const
    (Measurable.ite ?_ measurable_const measurable_const)
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  exact measurableSet_le (measurable_id.mul_const _) measurable_const

end ArwLongrange.StageB.BoxRead
