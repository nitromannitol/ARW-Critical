import LongRange.Seed.BoxReadKind

/-!
The mark of one jump of a box trial, read from its step and a uniform number, has the mark law.
-/

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxRead

variable {d : ℕ}

/-- The volume of the uniform numbers which keep a jump of mass `p` with mass `t`. -/
lemma vol_keep (p t : ℝ) (ht : 0 ≤ t) (htp : t ≤ p) :
    volume.restrict (Set.Icc (0 : ℝ) 1) {u | u * p ≤ t} * ENNReal.ofReal p = ENNReal.ofReal t := by
  rcases eq_or_lt_of_le (ht.trans htp) with hp | hp
  · have h0 : t = 0 := le_antisymm (hp ▸ htp) ht
    rw [← hp, h0, ENNReal.ofReal_zero, mul_zero]
  have e : {u : ℝ | u * p ≤ t} ∩ Set.Icc 0 1 = Set.Icc 0 (t / p) := by
    ext u
    have h1 : t / p ≤ 1 := (div_le_one hp).2 htp
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, ← le_div_iff₀ hp]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans h1⟩⟩
  rw [Measure.restrict_apply' measurableSet_Icc, e, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (div_nonneg ht hp.le), div_mul_cancel₀ _ hp.ne']

theorem oneMark_law (d k : ℕ) (α c : ℝ) (hc : 0 < c) [IsProbabilityMeasure (stepLaw d α)]
    (o : Site d)
    (h1 : (stepLaw d α).real (shortSteps d k α) + c * (boxSide d k α : ℝ) ^ (-α) ≤ 1)
    (h2 : (stepLaw d α).restrict (shortSteps d k α)
        + ENNReal.ofReal (c * (boxSide d k α : ℝ) ^ (-α)) • longLaw d α (boxSide d k α) o
      ≤ stepLaw d α) :
    ((stepLaw d α).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
      (fun q => oneMark d k α c o q.1 q.2) = markLaw d k α c := by
  classical
  set M := boxSide d k α with hMdef
  set w := c * (M : ℝ) ^ (-α) with hwdef
  have hM : 0 < M := by rw [hMdef]; unfold boxSide; omega
  have hw : 0 < w := mul_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hM) _)
  have hkind : IsProbabilityMeasure (kindLaw d α (shortSteps d k α) w) :=
    kindLaw_prob α w _ hw.le h1
  have hmark : IsProbabilityMeasure (markLaw d k α c) := by
    rw [markLaw]
    infer_instance
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hf := measurable_oneMark d k α c o
  refine prob_ext_but_one _ _ (((2, 0), 0) : TrialMark d) fun m hm => ?_
  have hL : ((stepLaw d α).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun q => oneMark d k α c o q.1 q.2) {m}
      = ∑' y : Site d, volume.restrict (Set.Icc (0 : ℝ) 1) {u | oneMark d k α c o y u = m}
          * ENNReal.ofReal (stepP α y) := by
    rw [Measure.map_apply hf (measurableSet_singleton m),
      Measure.prod_apply (hf (measurableSet_singleton m)), lintegral_countable']
    refine tsum_congr fun y => ?_
    rw [Short.StepLawFacts.single]
    rfl
  have hU : volume.restrict (Set.Icc (0 : ℝ) 1) Set.univ = 1 := measure_univ
  rw [hL, markLaw_singleton]
  obtain ⟨⟨κ, z⟩, j⟩ := m
  dsimp only
  obtain rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 := by omega
  · rw [ite_eq_right (show ((0 : Fin 3) ≠ 1) by decide)]
    have hset : ∀ y, {u : ℝ | oneMark d k α c o y u = ((0, z), j)}
        = if y ∈ shortSteps d k α ∧ y = z ∧ j = 0 then Set.univ else ∅ := by
      intro y
      ext u
      rw [Set.mem_ofPred_eq, oneMark_eq]
      by_cases hy : y ∈ shortSteps d k α
      · by_cases h : y = z ∧ j = 0
        · simp [h.1, h.2, h.1 ▸ hy]
        · simp only [hy, true_and, ite_eq_right h, Set.mem_empty_iff_false,
            iff_false]
          intro e
          exact h (by simpa [Prod.ext_iff, eq_comm] using e)
      · have h' : ¬(y ∈ shortSteps d k α ∧ y = z ∧ j = 0) := fun h => hy h.1
        rw [ite_eq_right hy, ite_eq_right h', Set.mem_empty_iff_false, iff_false]
        split_ifs <;> simp
    change ∑' y, _ * _ = if j = 0 then kindLaw d α (shortSteps d k α) w {(0, z)} else 0
    rw [tsum_eq_single z]
    · rw [hset]
      by_cases hj : j = 0
      · rw [ite_eq_left hj, kindLaw_zero]
        by_cases hz : z ∈ shortSteps d k α
        · rw [ite_eq_left ⟨hz, rfl, hj⟩, hU, one_mul, ite_eq_left hz]
        · rw [ite_eq_right (fun h => hz h.1), measure_empty, zero_mul, ite_eq_right hz,
            ENNReal.ofReal_zero]
      · rw [ite_eq_right (fun h => hj h.2.2), ite_eq_right hj, measure_empty, zero_mul]
    · intro y hy
      rw [hset, ite_eq_right (fun h => hy h.2.1), measure_empty, zero_mul]
  · change ∑' y, volume.restrict (Set.Icc (0 : ℝ) 1) {u | oneMark d k α c o y u = ((1, z), j)} * _
        = if (1 : Fin 3) = 1 then
            kindLaw d α (shortSteps d k α) w {(1, z)} * stepLaw d α {j}
          else _
    rw [ite_eq_left rfl, kindLaw_one, Short.StepLawFacts.single]
    have hmem : ∀ y u, oneMark d k α c o y u = ((1, z), j) → z = 0 ∧ y ∉ shortSteps d k α ∧
        boxIndex M (o + y) = j ∧ j ≠ 0 ∧ o + y - (M : ℤ) • j ∈ central d M := by
      intro y u h
      rw [oneMark_eq] at h
      split_ifs at h with hy hC
      · simp at h
      · simp only [Prod.mk.injEq, true_and] at h
        obtain ⟨h0, rfl⟩ := h
        exact ⟨h0.symm, hy, rfl, hC.1, hC.2.1⟩
      · simp only [Prod.mk.injEq] at h
        exact absurd h.1.1 (by decide)
    have hzero : ¬(z = 0 ∧ j ≠ 0) →
        ∑' y : Site d, volume.restrict (Set.Icc (0 : ℝ) 1) {u | oneMark d k α c o y u = ((1, z), j)}
          * ENNReal.ofReal (stepP α y) = 0 := by
      intro h
      refine ENNReal.tsum_eq_zero.2 fun y => ?_
      have e : {u : ℝ | oneMark d k α c o y u = ((1, z), j)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun u hu => h ⟨(hmem y u hu).1, (hmem y u hu).2.2.2.1⟩
      rw [e, measure_empty, zero_mul]
    by_cases hz : z = 0
    swap
    · rw [hzero (fun h => hz h.1), ite_eq_right hz, zero_mul]
    by_cases hj : j = 0
    · have e : stepP α j = 0 := by rw [hj]; simp [stepP, weight]
      rw [hzero (fun h => h.2 hj), e, ENNReal.ofReal_zero, mul_zero]
    rw [ite_eq_left hz]
    set C := central d M with hCdef
    set t := w * stepP α j / (C.card : ℝ) with htdef
    have hC : 0 < C.card := Finset.card_pos.2
      ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨by simp; omega, by simp; omega⟩⟩
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hw.le (stepP_nonneg α j)) (Nat.cast_nonneg _)
    set Y : Site d → Site d := fun b => (M : ℤ) • j + b - o with hY
    have hoY : ∀ b, o + Y b = (M : ℤ) • j + b := fun b => by simp only [hY]; abel
    have hsplit : ∀ b ∈ C, (Y b ∈ shortSteps d k α → t = 0) ∧
        (Y b ∉ shortSteps d k α → t ≤ stepP α (Y b)) := by
      intro b hb
      have hlong : ENNReal.ofReal (stepP α j) * (C.card : ℝ≥0∞)⁻¹ ≤ longLaw d α M o {Y b} := by
        have hm : Measurable fun p : Site d × Site d => (M : ℤ) • p.1 + p.2 - o :=
          measurable_of_countable _
        rw [longLaw, Measure.map_apply hm (measurableSet_singleton _)]
        refine le_trans (le_of_eq ?_) (measure_mono (show ({j} : Set (Site d)) ×ˢ ({b} : Set (Site d))
            ⊆ (fun p : Site d × Site d => (M : ℤ) • p.1 + p.2 - o) ⁻¹' {Y b} by
          rintro ⟨p, q⟩ ⟨hp, hq⟩
          rw [Set.mem_singleton_iff] at hp hq
          subst hp hq
          rfl))
        have hcount : Measure.count.restrict (↑C : Set (Site d)) {b} = 1 := by
          rw [Measure.restrict_apply (measurableSet_singleton b),
            Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (Finset.mem_coe.2 hb)),
            Measure.count_singleton]
        rw [Measure.prod_prod, Short.StepLawFacts.single, ← hCdef, Measure.smul_apply, hcount,
          smul_eq_mul, mul_one]
      have hle : (stepLaw d α).restrict (shortSteps d k α) {Y b} + ENNReal.ofReal t
          ≤ ENNReal.ofReal (stepP α (Y b)) := by
        have h := h2 {Y b}
        rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Short.StepLawFacts.single] at h
        refine le_trans (add_le_add le_rfl ?_) h
        have e : ENNReal.ofReal t
            = ENNReal.ofReal w * (ENNReal.ofReal (stepP α j) * (C.card : ℝ≥0∞)⁻¹) := by
          rw [htdef, ENNReal.ofReal_div_of_pos (by exact_mod_cast hC), ENNReal.ofReal_mul hw.le,
            ENNReal.ofReal_natCast, div_eq_mul_inv, mul_assoc]
        rw [e]
        exact mul_le_mul_right hlong _
      rw [Measure.restrict_apply (measurableSet_singleton _)] at hle
      constructor
      · intro hy
        rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hy), Short.StepLawFacts.single] at hle
        have h0 : ENNReal.ofReal t ≤ 0 :=
          (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (by rwa [add_zero])
        exact le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm h0 zero_le)) ht
      · intro hy
        rw [Set.singleton_inter_eq_empty.2 hy, measure_empty, zero_add] at hle
        exact (ENNReal.ofReal_le_ofReal_iff (stepP_nonneg α _)).1 hle
    have hterm : ∀ b ∈ C, volume.restrict (Set.Icc (0 : ℝ) 1)
        {u | oneMark d k α c o (Y b) u = ((1, z), j)} * ENNReal.ofReal (stepP α (Y b))
          = ENNReal.ofReal t := by
      intro b hb
      have hidx : boxIndex M (o + Y b) = j := by rw [hoY]; exact boxIndex_central M hM j b hb
      have hoff : o + Y b - (M : ℤ) • j = b := by rw [hoY]; abel
      by_cases hy : Y b ∈ shortSteps d k α
      · have e : {u : ℝ | oneMark d k α c o (Y b) u = ((1, z), j)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun u hu => (hmem _ u hu).2.1 hy
        rw [e, measure_empty, zero_mul, (hsplit b hb).1 hy, ENNReal.ofReal_zero]
      have e : {u : ℝ | oneMark d k α c o (Y b) u = ((1, z), j)}
          = {u | u * stepP α (Y b) ≤ t} := by
        ext u
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, oneMark_eq, ite_eq_right hy, ← hMdef, hidx, hoff,
          ← hCdef, ← hwdef, ← htdef]
        by_cases hu : u * stepP α (Y b) ≤ t
        · rw [ite_eq_left ⟨hj, hb, hu⟩, hz]
          exact iff_of_true rfl hu
        · rw [ite_eq_right (fun h => hu h.2.2)]
          refine iff_of_false (fun h => ?_) hu
          simp only [Prod.mk.injEq] at h
          exact absurd h.1.1 (by decide)
      rw [e, vol_keep _ _ ht ((hsplit b hb).2 hy)]
    have hinj : Set.InjOn Y C := fun a _ b _ h => by
      have := congrArg (fun s => o + s) h
      simpa only [hoY, add_right_inj] using this
    rw [tsum_eq_sum (s := C.image Y), Finset.sum_image hinj, Finset.sum_congr rfl hterm,
      Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hw.le, htdef,
      mul_div_cancel₀ _ (by exact_mod_cast hC.ne')]
    intro y hy
    have e : {u : ℝ | oneMark d k α c o y u = ((1, z), j)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun u hu => hy ?_
      obtain ⟨-, -, -, -, hb⟩ := hmem y u hu
      refine Finset.mem_image.2 ⟨_, hb, ?_⟩
      simp only [hY]
      abel
    rw [e, measure_empty, zero_mul]
  · change ∑' y, volume.restrict (Set.Icc (0 : ℝ) 1) {u | oneMark d k α c o y u = ((2, z), j)} * _
        = if (2 : Fin 3) = 1 then _ else if j = 0 then
            kindLaw d α (shortSteps d k α) w {(2, z)} else 0
    rw [ite_eq_right (show ((2 : Fin 3) ≠ 1) by decide)]
    have hne : ¬(z = 0 ∧ j = 0) := fun h => hm (by rw [h.1, h.2])
    have hz : ∀ y u, oneMark d k α c o y u ≠ ((2, z), j) := by
      intro y u h
      rw [oneMark_eq] at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h
      · exact absurd h.1.1 (by decide)
      · exact absurd h.1.1 (by decide)
      · exact hne ⟨h.1.2.symm, h.2.symm⟩
    have e : ∀ y, {u : ℝ | oneMark d k α c o y u = ((2, z), j)} = ∅ := fun y =>
      Set.eq_empty_of_forall_notMem fun u hu => hz y u hu
    simp only [e, measure_empty, zero_mul, tsum_zero]
    split_ifs with hj
    · rw [kindLaw_two _ _ _ _ (fun h => hne ⟨h, hj⟩)]
    · rfl

end ArwLongrange.StageB.BoxRead
