/-
The first two jumps at distinct sites are uniform and independent, also of the sleepers; and the
maps which pick out the jumps are measurable.
-/
import Threshold.Gap
import Threshold.Measure
import Threshold.NoSleep

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace EdgeJumps

variable {d : ℕ}

/-! ## Measurability -/

private lemma nth_eq_iff (p : ℕ → Prop) [DecidablePred p] (j k : ℕ) :
    Nat.nth p j = k ↔
      (p k ∧ Nat.count p k = j) ∨ (k = 0 ∧ ¬∃ m, p m ∧ Nat.count p m = j) := by
  by_cases h : ∃ m, p m ∧ Nat.count p m = j
  · obtain ⟨m, hm, hc⟩ := h
    have hn : Nat.nth p j = m := hc ▸ Nat.nth_count hm
    constructor
    · intro e
      exact Or.inl (by rw [← e, hn]; exact ⟨hm, hc⟩)
    · rintro (⟨hk, hkc⟩ | ⟨_, hno⟩)
      · exact hkc ▸ Nat.nth_count hk
      · exact absurd ⟨m, hm, hc⟩ hno
  · have h0 : Nat.nth p j = 0 := by
      by_cases hf : {i | p i}.Finite
      · by_cases hj : j < hf.toFinset.card
        · exact absurd ⟨_, Nat.nth_mem_of_lt_card hf hj, Nat.count_nth fun _ => hj⟩ h
        · exact Nat.nth_of_card_le hf (not_lt.1 hj)
      · exact absurd ⟨_, Nat.nth_mem_of_infinite hf j, Nat.count_nth_of_infinite hf j⟩ h
    constructor
    · intro e
      exact Or.inr ⟨by rw [← e, h0], h⟩
    · rintro (⟨hk, hkc⟩ | ⟨hk, _⟩)
      · exact absurd ⟨k, hk, hkc⟩ h
      · rw [h0, hk]

private lemma measurableSet_instr (x : Site d) (j : ℕ) (P : Instr d → Prop) :
    MeasurableSet {ω : Env d | P (ω.2 x j)} := by
  have h : Measurable fun ω : Env d => ω.2 x j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
  exact h (MeasurableSpace.measurableSet_top (s := {i | P i}))

/-- The position of the `j`-th jump at `x`. -/
private lemma measurable_position (x : Site d) (j : ℕ) [DecidableEq (Instr d)] :
    Measurable fun ω : Env d => Nat.nth (fun i => ω.2 x i ≠ none) j := by
  have hcount : ∀ m, Measurable fun ω : Env d => Nat.count (fun i => ω.2 x i ≠ none) m := by
    intro m
    simp_rw [Nat.count_eq_card_filter_range, Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_instr x i (· ≠ none)) measurable_const measurable_const
  have hat : ∀ m, MeasurableSet
      {ω : Env d | ω.2 x m ≠ none ∧ Nat.count (fun i => ω.2 x i ≠ none) m = j} := fun m =>
    (measurableSet_instr x m (· ≠ none)).inter (hcount m (measurableSet_singleton j))
  refine measurable_to_countable' fun k => ?_
  have e : (fun ω : Env d => Nat.nth (fun i => ω.2 x i ≠ none) j) ⁻¹' {k}
      = {ω : Env d | ω.2 x k ≠ none ∧ Nat.count (fun i => ω.2 x i ≠ none) k = j}
        ∪ ({_ω : Env d | k = 0} ∩ (⋃ m,
          {ω : Env d | ω.2 x m ≠ none ∧ Nat.count (fun i => ω.2 x i ≠ none) m = j})ᶜ) := by
    ext ω
    simp [nth_eq_iff]
  rw [e]
  exact (hat k).union ((MeasurableSet.const (k = 0)).inter (MeasurableSet.iUnion hat).compl)

private lemma measurable_afterJump (x : Site d) (c : ℕ) :
    Measurable fun ω : Env d => afterJump ω x c := by
  classical
  unfold afterJump
  split_ifs
  · exact (measurable_pi_apply 0).comp ((measurable_pi_apply x).comp measurable_snd)
  · have h2 : Measurable fun q : ℕ × Env d => q.2.2 x q.1 :=
      measurable_from_prod_countable_right fun n =>
        (measurable_pi_apply n).comp ((measurable_pi_apply x).comp measurable_snd)
    exact h2.comp (((measurable_position x (c - 1)).add_const 1).prodMk measurable_id)

private lemma measurable_firstK (x : Site d) : Measurable fun ω : Env d => firstK ω x := by
  unfold firstK
  split_ifs
  · exact Measurable.ite (measurableSet_instr x 0 (· = none)) measurable_const measurable_const
  · have hfst : Measurable fun ω : Env d => ω.1 x :=
      (measurable_pi_apply x).comp measurable_fst
    have hbit : MeasurableSet {ω : Env d | ω.1 x = true} := hfst (measurableSet_singleton true)
    have hA : Measurable fun ω : Env d => afterJump ω x (if ω.1 x then 1 else 0) := by
      have e : (fun ω : Env d => afterJump ω x (if ω.1 x then 1 else 0))
          = fun ω => if ω.1 x = true then afterJump ω x 1 else afterJump ω x 0 := by
        funext ω
        split_ifs <;> rfl
      rw [e]
      exact Measurable.ite hbit (measurable_afterJump x 1) (measurable_afterJump x 0)
    exact (measurable_const.add (Measurable.ite hbit measurable_const measurable_const)).sub
      (Measurable.ite (hA (MeasurableSpace.measurableSet_top (s := {none})))
        measurable_const measurable_const)

/-! ## Deleting sleeps keeps the jumps -/

private lemma nthJump_noSleep (hd : 1 ≤ d) (W : Finset (Site d)) (ω : Env d) (hω : Good ω)
    (x : Site d) (j : ℕ) : nthJump (noSleep W ω) x j = nthJump ω x j := by
  classical
  by_cases h : x ∈ W
  · have hinf : {i : ℕ | ω.2 x i ≠ none}.Infinite :=
      (hω x (⟨0, hd⟩, true)).mono fun i (hi : ω.2 x i = _) => by simp [hi]
    have e : (noSleep W ω).2 x = fun i => nthJump ω x i := by
      funext i
      simp [noSleep, h]
    have hall : ∀ i, nthJump ω x i ≠ none := fun i => Nat.nth_mem_of_infinite hinf i
    have hj : Nat.nth (fun i => (noSleep W ω).2 x i ≠ none) j = j := by
      have : (fun i => (noSleep W ω).2 x i ≠ none) = fun _ => True := by
        funext i
        rw [e]
        exact eq_true (hall i)
      rw [this]
      exact Nat.nth_of_forall (p := fun _ : ℕ => True) fun _ _ => trivial
    change (noSleep W ω).2 x (Nat.nth (fun i => (noSleep W ω).2 x i ≠ none) j) = _
    rw [hj, e]
  · have e : (noSleep W ω).2 x = ω.2 x := by
      funext i
      simp [noSleep, h]
    unfold nthJump
    rw [e]

/-! ## The law of the first two jumps of one stack -/

private lemma measurableSet_letter (j : ℕ) (r : Fin d × Bool) :
    MeasurableSet {b : ℕ → Instr d | b j = some r} := by
  have h : Measurable fun b : ℕ → Instr d => b j := measurable_pi_apply j
  exact h (MeasurableSpace.measurableSet_top (s := {some r}))

/-- The first letter of a stack of independent letters splits off. -/
private lemma first_step (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (S : Set (ℕ → Instr d))
    (hS : MeasurableSet S) :
    (stackLaw d lam).real S
      = sOf lam * (stackLaw d lam).real (consSeq none ⁻¹' S)
        + ∑ p : Fin d × Bool,
          uOf lam / (2 * d) * (stackLaw d lam).real (consSeq (some p) ⁻¹' S) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam) := by unfold stackLaw; infer_instance
  have hsing : ∀ s : Set (Instr d), MeasurableSet s := fun _ => trivial
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 ≤ sOf lam := by unfold sOf; positivity
  have hu : uOf lam = 1 / (1 + lam) := by
    have : (1 + lam) ≠ 0 := by positivity
    unfold uOf sOf
    field_simp
    ring
  have ht : uOf lam / (2 * d) = 1 / ((1 + lam) * (2 * d)) := by rw [hu, div_div]
  have h0 : (instrLaw d lam).real {none} = sOf lam := by
    have e : instrLaw d lam {none} = ENNReal.ofReal (sOf lam) := by
      unfold instrLaw sOf
      simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (hsing _)]
      simp
    rw [measureReal_def, e, ENNReal.toReal_ofReal hs]
  have h1 : ∀ p : Fin d × Bool, (instrLaw d lam).real {some p} = uOf lam / (2 * d) := by
    intro p
    have e : instrLaw d lam {some p} = ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) := by
      unfold instrLaw
      simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply' _ (hsing _)]
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq]
      · simp
    rw [measureReal_def, e, ht, ENNReal.toReal_ofReal (by positivity)]
  have hm : Measurable fun q : Instr d × (ℕ → Instr d) => consSeq q.1 q.2 := measurable_consSeq
  have hmap : ((instrLaw d lam).prod (stackLaw d lam)).map (fun q => consSeq q.1 q.2)
      = stackLaw d lam := map_consSeq (instrLaw d lam)
  have e : stackLaw d lam S
      = ∑ x : Instr d, stackLaw d lam (consSeq x ⁻¹' S) * instrLaw d lam {x} := by
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), lintegral_fintype]
    rfl
  rw [measureReal_def, e,
    ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
    Fintype.sum_option]
  simp only [ENNReal.toReal_mul, ← measureReal_def, h0, h1, mul_comm]

/-- The first jump is uniform, and what follows it is a fresh stack. -/
private lemma jump_step (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (B : Set (ℕ → Instr d))
    (hB : MeasurableSet B) :
    (stackLaw d lam).real (stackJumps ⁻¹' B)
      = ∑ p : Fin d × Bool,
        1 / (2 * d) * (stackLaw d lam).real (stackJumps ⁻¹' (consSeq (some p) ⁻¹' B)) := by
  have hu : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hsu : sOf lam = 1 - uOf lam := by unfold uOf; ring
  have hinf := StackJumpsPiece_holds d lam hd hlam
  have h0 : (stackLaw d lam).real (consSeq none ⁻¹' (stackJumps ⁻¹' B))
      = (stackLaw d lam).real (stackJumps ⁻¹' B) := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
    simp only [Set.mem_preimage, (StackConsPiece_holds d w hw).1.1]
  have h1 : ∀ p : Fin d × Bool,
      (stackLaw d lam).real (consSeq (some p) ⁻¹' (stackJumps ⁻¹' B))
        = (stackLaw d lam).real (stackJumps ⁻¹' (consSeq (some p) ⁻¹' B)) := by
    intro p
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hinf.mono fun w hw => ?_))
    simp only [Set.mem_preimage, ((StackConsPiece_holds d w hw).2 p).1]
  have h := first_step lam hd hlam _ (measurable_stackJumps hB)
  simp only [h0, h1, ← Finset.mul_sum, hsu] at h
  rw [← Finset.mul_sum]
  refine mul_left_cancel₀ hu.ne' ?_
  rw [div_eq_mul_one_div] at h
  linear_combination h

private lemma two_jumps_law (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (p q : Fin d × Bool) :
    (stackLaw d lam).real
        (stackJumps ⁻¹' {b : ℕ → Instr d | b 0 = some p ∧ b 1 = some q})
      = 1 / (2 * d) * (1 / (2 * d)) := by
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (stackLaw d lam) := by unfold stackLaw; infer_instance
  have h1 : (stackLaw d lam).real (stackJumps ⁻¹' {b : ℕ → Instr d | b 0 = some q})
      = 1 / (2 * d) := by
    rw [jump_step lam hd hlam _ (measurableSet_letter 0 q), Finset.sum_eq_single q]
    · have e : consSeq (some q) ⁻¹' {b : ℕ → Instr d | b 0 = some q} = Set.univ :=
        Set.eq_univ_of_forall fun _ => rfl
      rw [e, Set.preimage_univ, probReal_univ, mul_one]
    · intro r _ hr
      have e : consSeq (some r) ⁻¹' {b : ℕ → Instr d | b 0 = some q} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => hr (Option.some_injective _ h)
      rw [e, Set.preimage_empty, measureReal_empty, mul_zero]
    · exact fun h => absurd (Finset.mem_univ q) h
  have hB : MeasurableSet {b : ℕ → Instr d | b 0 = some p ∧ b 1 = some q} :=
    (measurableSet_letter 0 p).inter (measurableSet_letter 1 q)
  rw [jump_step lam hd hlam _ hB, Finset.sum_eq_single p]
  · have e : consSeq (some p) ⁻¹' {b : ℕ → Instr d | b 0 = some p ∧ b 1 = some q}
        = {b : ℕ → Instr d | b 0 = some q} :=
      Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    rw [e, h1]
  · intro r _ hr
    have e : consSeq (some r) ⁻¹' {b : ℕ → Instr d | b 0 = some p ∧ b 1 = some q} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hr (Option.some_injective _ h.1)
    rw [e, Set.preimage_empty, measureReal_empty, mul_zero]
  · exact fun h => absurd (Finset.mem_univ p) h

/-! ## The product over the sites -/

private lemma jumps_and_bits (lam ρ : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (T : Finset (Site d)) (bit : Site d → Bool)
    (p q : Site d → Fin d × Bool) :
    Pr d lam ρ {ω | ∀ x ∈ T, ω.1 x = bit x ∧ nthJump ω x 0 = some (p x) ∧
        nthJump ω x 1 = some (q x)}
      = ∏ x ∈ T, (if bit x then ρ else 1 - ρ) / (2 * d) ^ 2 := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := isProbabilityMeasure_coin hρ
  have : IsProbabilityMeasure (stackLaw d lam) := by unfold stackLaw; infer_instance
  set E : Site d → Set (ℕ → Instr d) := fun x =>
    stackJumps ⁻¹' {b : ℕ → Instr d | b 0 = some (p x) ∧ b 1 = some (q x)} with hE
  have hEm : ∀ x, MeasurableSet (E x) := fun x =>
    measurable_stackJumps
      ((measurableSet_letter 0 (p x)).inter (measurableSet_letter 1 (q x)))
  have e : {ω : Env d | ∀ x ∈ T, ω.1 x = bit x ∧ nthJump ω x 0 = some (p x) ∧
        nthJump ω x 1 = some (q x)}
      = (Set.pi (T : Set (Site d)) fun x => {bit x}) ×ˢ (Set.pi (T : Set (Site d)) E) := by
    ext ω
    constructor
    · exact fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩
    · exact fun h x hx => ⟨h.1 x hx, h.2 x hx⟩
  have hc : ∀ x, coin ρ {bit x} = ENNReal.ofReal (if bit x then ρ else 1 - ρ) := by
    intro x
    unfold coin
    cases bit x <;> simp
  have hlaw : law d lam ρ = (Measure.infinitePi fun _ : Site d => coin ρ).prod
      (Measure.infinitePi fun _ : Site d => stackLaw d lam) := rfl
  unfold Pr
  rw [e, hlaw, measureReal_prod_prod, measureReal_def, measureReal_def,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Measure.infinitePi_pi _ (fun x _ => hEm x), ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h0 : 0 ≤ if bit x then ρ else 1 - ρ := by
    split_ifs
    · exact hρ.1
    · linarith [hρ.2]
  rw [hc, ENNReal.toReal_ofReal h0, ← measureReal_def, hE]
  dsimp only
  rw [two_jumps_law lam hd hlam]
  ring

end EdgeJumps

open EdgeJumps in
theorem EdgeJumpsPiece_holds : EdgeJumpsPiece := by
  intro d lam ρ hd hlam hρ
  have hm := NoSleepMeasurable_holds d
  exact ⟨hm.1, measurable_afterJump, measurable_firstK, hm.2,
    fun W ω hω x j => nthJump_noSleep hd W ω hω x j,
    fun T bit p q => jumps_and_bits lam ρ hd hlam hρ T bit p q⟩

end ArwThreshold
