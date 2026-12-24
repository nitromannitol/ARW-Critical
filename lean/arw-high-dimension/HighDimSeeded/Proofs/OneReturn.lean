import HighDimSeeded.Proofs.Shared.RetReduce
import HighDimSeeded.Proofs.Shared.RetPast
import HighDimSeeded.Proofs.InitLaw
import ArwPoint.CapStab

/-!
Each release comes back with probability `O(1/D)` (`d4:lem:expansion`, l.266). A return from the
state reached is a live vertex of the walk tree at the starting position, of generation at least
two, and the stacks which it reads are unused.
-/

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace OneReturnProof

variable {d : ℕ}

lemma stepLaw_zero (hd : 0 < d) : stepLaw d {(0 : Site d)} = 0 := by
  refine measure_mono_null (Set.singleton_subset_iff.2 ?_) (Init.stepLaw_compl hd)
  rintro ⟨e, he⟩
  have := congrFun he e.1
  simp only [nbr, Function.update_self] at this
  split_ifs at this <;> simp at this

private lemma probs {lam r p : ℝ} (hd : 0 < d) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (lawK d lam r p) ∧ IsProbabilityMeasure (stackLaw d lam p) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hc : coin r = coin01 r := by
    unfold coin01
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have : IsProbabilityMeasure (coin r) := by rw [hc]; infer_instance
  unfold lawK lawKV stackLaw
  exact ⟨inferInstance, inferInstance⟩

/-- A step of the tree is not zero. -/
lemma marks_step_zero (hd : 0 < d) (lam r p : ℝ) (k : ℕ) :
    marksLaw d lam r p {ω | (ω k).1 = 0} = 0 := by
  have hm : MeasurePreserving (fun ω : Marks d => ω k) (marksLaw d lam r p) (markLaw d lam r p) := by
    unfold marksLaw
    exact measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) k
  have h1 : markLaw d lam r p (Prod.fst ⁻¹' {(0 : Site d)}) = 0 := by
    rw [← Set.prod_univ]
    unfold markLaw
    rw [Measure.prod_prod, stepLaw_zero hd, zero_mul]
  exact (hm.measure_preimage
    ((measurableSet_singleton (0 : Site d)).preimage measurable_fst).nullMeasurableSet).trans h1

/-- From a state with `v` held, a return on new stacks has probability `O(1/D)`. -/
lemma return_le (hseen : ReturnSeenGoal) (hlaw : ReturnLawGoal) (hlong : ReturnLongGoal)
    (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 8) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ) (lam : ℝ), 0 < d → 0 < lam →
      ∀ (v : Site d) (η : Site d → Option ℕ), HeldState v η →
        (stackLaw d lam p).real {ξ | RetFrom η ξ v Set.univ} ≤ C * tauOf d := by
  obtain ⟨C, hC⟩ := hlong p hp0 hp 1
  refine ⟨max C 0, le_max_right _ _, fun d lam hd hlam v η hη => ?_⟩
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have htau : 0 ≤ tauOf d := by unfold tauOf; positivity
  have hcoin : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
    unfold sOf
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  obtain ⟨-, hst⟩ := probs (d := d) (p := p) (r := 0) hd hlam ⟨le_refl 0, zero_le_one⟩
  have hmk : IsProbabilityMeasure (marksLaw d lam 0 p) := by unfold marksLaw; infer_instance
  -- the walk tree from the state
  set Ω := (stackLaw d lam p).prod (marksLaw d lam 0 p) with hΩ
  set W := fun z : ((Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) × Marks d =>
    walkMarks false (envFrom η v z.1) z.2 with hW
  -- its steps are not zero
  have hsk : Measurable (skel : Marks d → ℕ → Site d × Bool) :=
    Measurable.of_eval fun k =>
      (measurable_pi_apply k).fst.prodMk (measurable_pi_apply k).snd.snd.snd
  have h0 : ∀ k, Ω {z | (W z k).1 = 0} = 0 := by
    intro k
    obtain ⟨hm, hmap⟩ := hlaw d lam p hd hlam hp1 v η
    have hS : MeasurableSet {σ : ℕ → Site d × Bool | (σ k).1 = 0} :=
      (measurableSet_singleton (0 : Site d)).preimage (measurable_pi_apply k).fst
    have h1 := Measure.map_apply_of_aemeasurable hm hS
    rw [hmap, Measure.map_apply hsk hS] at h1
    exact h1.symm.trans (marks_step_zero hd lam 0 p k)
  -- the stacks jump infinitely often at every site
  have hbad : stackLaw d lam p {ξ | ¬∀ x, {i | ξ.1 x i ≠ none}.Infinite} = 0 := by
    have h := ArwPoint.ae_infinite_jumps (d := d) (lam := lam) hd hlam
    have h' : ∀ᵐ ξ ∂stackLaw d lam p, ∀ x, {i | ξ.1 x i ≠ none}.Infinite := by
      have : IsProbabilityMeasure
          (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p) := by
        infer_instance
      exact Measure.quasiMeasurePreserving_fst.ae h
    exact ae_iff.1 h'
  have key : Ω ({ξ | RetFrom η ξ v Set.univ} ×ˢ Set.univ) ≤ ENNReal.ofReal (C * tauOf d ^ 1) := by
    have hsub : {ξ | RetFrom η ξ v Set.univ} ×ˢ (Set.univ : Set (Marks d)) ⊆
        ({ξ | ¬∀ x, {i | ξ.1 x i ≠ none}.Infinite} ×ˢ Set.univ) ∪
        (({z | (W z 1).1 = 0} ∪ {z | (W z 2).1 = 0}) ∪
          {z | ∃ k, 2 * 1 ≤ gen k ∧ Alive false ⊤ (W z) k ∧ pos (W z) k = 0}) := by
      rintro ⟨ξ, ω'⟩ ⟨hret, -⟩
      by_cases hgood : ∀ x, {i | ξ.1 x i ≠ none}.Infinite
      · refine Or.inr ?_
        obtain ⟨k, hk0, hal, hpos⟩ := hseen d v η ξ ω' hd hη hgood _ hret
        by_cases hg : 2 ≤ gen k
        · exact Or.inr ⟨k, by simpa using hg, hal, hpos⟩
        · refine Or.inl ?_
          have hk : k = 1 ∨ k = 2 := by
            have : k < 3 := by
              by_contra h3
              refine hg ?_
              unfold gen
              exact (Nat.le_log2 (by omega)).2 (by omega)
            omega
          have hstep : (W (ξ, ω') k).1 = 0 := by
            have hpar : parent k = 0 := by unfold parent; omega
            have h1 := hpos
            rw [show pos (walkMarks false (envFrom η v ξ) ω') k
                = pos (walkMarks false (envFrom η v ξ) ω') (parent k)
                  + (walkMarks false (envFrom η v ξ) ω' k).1 from by
              rcases hk with rfl | rfl <;> rw [pos]] at h1
            rw [hpar] at h1
            simpa [pos] using h1
          rcases hk with rfl | rfl
          · exact Or.inl hstep
          · exact Or.inr hstep
      · exact Or.inl ⟨hgood, Set.mem_univ _⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have e1 : Ω ({ξ | ¬∀ x, {i | ξ.1 x i ≠ none}.Infinite} ×ˢ Set.univ) = 0 := by
      rw [hΩ, Measure.prod_prod, hbad, zero_mul]
    rw [e1, zero_add]
    refine (measure_union_le _ _).trans ?_
    rw [measure_union_null (h0 1) (h0 2), zero_add]
    exact hC d lam hd hlam v η
  have e : Ω ({ξ | RetFrom η ξ v Set.univ} ×ˢ Set.univ)
      = stackLaw d lam p {ξ | RetFrom η ξ v Set.univ} := by
    rw [hΩ, Measure.prod_prod, measure_univ, mul_one]
  rw [e, pow_one] at key
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) htau) (key.trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) htau)

/-- Both inequalities, with one constant for all `r` and large and small `d` alike. -/
lemma both (hfin : WalkFiniteGoal) (F : FreshGoal) (hseen : ReturnSeenGoal)
    (hlaw : ReturnLawGoal) (hlong : ReturnLongGoal) (lam : ℝ) (hlam : 0 < lam)
    (p : ℝ) (hp0 : 0 < p) (hp : p < 1 / 8) :
    ∃ C : ℝ, ∀ (d : ℕ) (r : ℝ), 0 < d → r ∈ Set.Icc (0 : ℝ) 1 → ∀ (v : Site d) (j : ℕ),
      pRel d lam r p v (j + 1) ≤ C * tauOf d * pRel d lam r p v j ∧
      (1 ≤ j → (lawK d lam r p).real {κ | Held v (j + 1) κ ∧ ¬TwoRet v 0 κ}
        ≤ C * tauOf d * (lawK d lam r p).real {κ | Held v j κ ∧ ¬TwoRet v 0 κ}) := by
  obtain ⟨C, hC0, hC⟩ := return_le hseen hlaw hlong p hp0 hp
  obtain ⟨_, hw⟩ := hfin lam hlam p hp0 hp 0
  refine ⟨C, fun d r hd hr v j => ?_⟩
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hb := (hw d r hd hr).1
  have hc : 0 ≤ C * tauOf d := mul_nonneg hC0 (by unfold tauOf; positivity)
  obtain ⟨hprob, -⟩ := probs (p := p) hd hlam hr
  have hE := RetReduce.measurableSet_retFrom v Set.univ
  have hret := fun η hη => hC d lam hd hlam v η hη
  constructor
  · have h := RetReduce.real_held_fresh_le F hd hlam hr hp1 hb v j
      {z | RetFrom z.1 z.2 v Set.univ} hE _ hc hret
    refine le_trans ?_ h
    unfold pRel
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hb] with κ hκ
    intro hheld
    exact RetReduce.retFrom_of_held_succ hκ hheld
  · intro hj
    have h := RetPast.real_held_notTwo_fresh_le F hd hlam hr hp1 hb v hj
      {z | RetFrom z.1 z.2 v Set.univ} hE _ hc hret
    refine le_trans ?_ h
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hb] with κ hκ
    intro hheld
    exact ⟨⟨(RetReduce.retFrom_of_held_succ hκ hheld.1).1, hheld.2⟩,
      (RetReduce.retFrom_of_held_succ hκ hheld.1).2⟩

end OneReturnProof

theorem OneReturnStmt_holds : OneReturnStmt := by
  intro _ hfin _ _ F hR lam hlam p hp0 hp
  obtain ⟨hseen, -, hlaw, hlong⟩ := hR
  obtain ⟨C, hC⟩ := OneReturnProof.both hfin F hseen hlaw hlong lam hlam p hp0 hp
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨C, min (sOf lam) (1 - sOf lam), 1, lt_min hs0 (by linarith), fun d hd r hr => ?_⟩
  have h1 := (abs_le.1 (hr.trans (min_le_left _ _))).1
  have h2 := (abs_le.1 (hr.trans (min_le_right _ _))).2
  exact hC d r (by omega) ⟨by linarith, by linarith⟩

end ArwHighDim.Seeded
