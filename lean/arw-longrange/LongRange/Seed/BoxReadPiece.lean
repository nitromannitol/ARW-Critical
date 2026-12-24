import LongRange.Seed.BoxReadLaw
import LongRange.Seed.BoxReadTrial
import LongRange.Seed.BoxReadPick
import LongRange.Seed.BoxReadBox
import LongRange.Seed.BoxReadOnce
import LongRange.Forest.AdaptReadPiece

/-!
**The trial of a box.** Its success and its coarse steps are independent: success has probability
`openProb`, and the coarse steps are independent with the law of one long-range step.
-/

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxRead

open ArwLongrange.Forest (readOut)

variable {d : ℕ}

/-- The success of the trial and the coarse steps, from the fields and the spare steps. -/
noncomputable def fieldOut (d k : ℕ) (α : ℝ) (x₀ : Site d)
    (q : ((Site d → Bool) × (Site d → ℕ → Bool) × (Site d → ℕ → TrialMark d)) × (ℕ → Site d)) :
    Bool × (ℕ → Site d) :=
  let F := (fieldStep x₀ q.1.1 q.1.2.1 q.1.2.2)^[seedL d k α] (([], [([], x₀)]), [])
  (decide (seedL d k α ≤ F.1.1.length ∧ seedEmit d k α ≤ F.2.length),
    fun n => if (seedL d k α ≤ F.1.1.length ∧ seedEmit d k α ≤ F.2.length) ∧ n < seedEmit d k α
      then F.2.getD n 0 else q.2 n)

/-- The box exploration with the addresses of its long jumps. -/
noncomputable def boxRun (d k : ℕ) (α : ℝ) (ω : List (Fin 2) → BoxMark d) :
    Exploration d × List (List (Fin 2)) :=
  (boxStepL ω)^[seedL d k α] (([], [([], (0 : Site d))]), [])

/-- The same output, from the box marks, the long jumps over addresses and the spare steps. -/
noncomputable def addrOut (d k : ℕ) (α : ℝ)
    (q : ((List (Fin 2) → BoxMark d) × (List (Fin 2) → Site d)) × (ℕ → Site d)) :
    Bool × (ℕ → Site d) :=
  open Classical in
  (decide (q.1.1 ∈ boxOpen d k α), fun n =>
    if decide (q.1.1 ∈ boxOpen d k α) = true ∧ n < seedEmit d k α
      then q.1.2 ((boxRun d k α q.1.1).2.getD n []) else q.2 n)

lemma mem_boxOpen_iff (d k : ℕ) (α : ℝ) (ω : List (Fin 2) → BoxMark d) :
    ω ∈ boxOpen d k α ↔
      seedL d k α ≤ (boxRun d k α ω).1.1.length ∧ seedEmit d k α ≤ (boxRun d k α ω).2.length := by
  have h := (boxStepL_spec ω (seedL d k α)).1
  simp only [boxOpen, boxRun, Set.mem_ofPred_eq, h]

/-- Reading the fields in the order of the box exploration. -/
lemma fieldOut_eq_addrOut (d k : ℕ) (α : ℝ) (x₀ : Site d) (ξ : Place d → ReadVal d)
    (η₀ : Spot → ReadVal d) (sp : ℕ → Site d) :
    fieldOut d k α x₀ (fieldsOf ξ, sp)
      = addrOut d k α ((boxMarksOf (readOut (boxSched x₀) (ξ, η₀)),
          jumpsOf (readOut (boxSched x₀) (ξ, η₀))), sp) := by
  classical
  have h := fieldStep_eq_box x₀ ξ η₀ (seedL d k α)
  set η := readOut (boxSched x₀) (ξ, η₀)
  obtain ⟨h1, h2⟩ := h
  have hiff : (seedL d k α
        ≤ ((fieldStep x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (fieldsOf ξ).2.2)^[seedL d k α]
          (([], [([], x₀)]), [])).1.1.length ∧
      seedEmit d k α
        ≤ ((fieldStep x₀ (fieldsOf ξ).1 (fieldsOf ξ).2.1 (fieldsOf ξ).2.2)^[seedL d k α]
          (([], [([], x₀)]), [])).2.length)
      ↔ boxMarksOf η ∈ boxOpen d k α := by
    rw [mem_boxOpen_iff, h1, h2, List.length_map]
    rfl
  unfold fieldOut addrOut
  refine Prod.ext ?_ (funext fun n => ?_)
  · exact Bool.decide_congr hiff
  · dsimp only
    simp only [decide_eq_true_eq]
    refine ite_congr (propext (and_congr_left' hiff)) (fun hc => ?_) fun _ => rfl
    have hn : n < (boxRun d k α (boxMarksOf η)).2.length :=
      lt_of_lt_of_le hc.2 ((mem_boxOpen_iff d k α _).1 hc.1).2
    have hn' : n < ((boxRun d k α (boxMarksOf η)).2.map (jumpsOf η)).length := by
      rwa [List.length_map]
    rw [h2]
    change (List.map (jumpsOf η) (boxRun d k α (boxMarksOf η)).2).getD n 0 = _
    rw [List.getD_eq_getElem _ _ hn', List.getD_eq_getElem _ _ hn, List.getElem_map]

/-- The success and the coarse steps of a trial are a function of the fields of its box. -/
lemma trial_eq_fieldOut (d k : ℕ) (α c : ℝ) (i e : Site d)
    (he : e ∈ central d (boxSide d k α)) (ζ : Source d) :
    (open Classical in decide (trialOpen d k α c i e ζ), trialSteps d k α c i e ζ)
      = fieldOut d k α ((boxSide d k α : ℤ) • i + e) (srcFields d k α c i ζ) := by
  classical
  obtain ⟨h1, h2⟩ := trial_eq_field d k α c i e he ζ
  have hiff : trialOpen d k α c i e ζ ↔
      (seedL d k α ≤ ((fieldStep ((boxSide d k α : ℤ) • i + e) (srcFields d k α c i ζ).1.1
          (srcFields d k α c i ζ).1.2.1 (srcFields d k α c i ζ).1.2.2)^[seedL d k α]
          (([], [([], (boxSide d k α : ℤ) • i + e)]), [])).1.1.length ∧
        seedEmit d k α ≤ ((fieldStep ((boxSide d k α : ℤ) • i + e) (srcFields d k α c i ζ).1.1
          (srcFields d k α c i ζ).1.2.1 (srcFields d k α c i ζ).1.2.2)^[seedL d k α]
          (([], [([], (boxSide d k α : ℤ) • i + e)]), [])).2.length) := by
    unfold trialOpen
    rw [h1, ← h2, List.length_map]
  unfold fieldOut
  refine Prod.ext ?_ (funext fun n => ?_)
  · exact Bool.decide_congr hiff
  · unfold trialSteps
    refine if_congr (and_congr_left' hiff) ?_ rfl
    rw [← h2]
    exact (List.getD_map _ ((0 : Site d), (0 : Site d)) Prod.fst).symm

lemma measurable_addrOut_parts (d k : ℕ) (α : ℝ) :
    Measurable (fun ω : List (Fin 2) → BoxMark d =>
        open Classical in decide (ω ∈ boxOpen d k α)) ∧
      ∀ l, MeasurableSet {ω : List (Fin 2) → BoxMark d | (boxRun d k α ω).2 = l} := by
  classical
  constructor
  · refine measurable_to_countable' fun b => ?_
    cases b
    · have : (fun ω => decide (ω ∈ boxOpen d k α)) ⁻¹' {false} = (boxOpen d k α)ᶜ := by
        ext ω; simp
      rw [this]
      exact (measurableSet_boxOpen d k α).compl
    · have : (fun ω => decide (ω ∈ boxOpen d k α)) ⁻¹' {true} = boxOpen d k α := by
        ext ω; simp
      rw [this]
      exact measurableSet_boxOpen d k α
  · intro l
    have : {ω : List (Fin 2) → BoxMark d | (boxRun d k α ω).2 = l}
        = ⋃ σ ∈ {σ : Exploration d × List (List (Fin 2)) | σ.2 = l},
            {ω | (boxStepL ω)^[seedL d k α] (([], [([], (0 : Site d))]), []) = σ} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right', boxRun]
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ => measurableSet_boxStepL _ σ

lemma measurable_addrOut (d k : ℕ) (α : ℝ) : Measurable (addrOut d k α) := by
  classical
  obtain ⟨hg, hL⟩ := measurable_addrOut_parts d k α
  have hω : Measurable fun q : ((List (Fin 2) → BoxMark d) × (List (Fin 2) → Site d))
      × (ℕ → Site d) => q.1.1 := measurable_fst.comp measurable_fst
  refine (hg.comp hω).prodMk (Measurable.of_eval fun n => ?_)
  refine Measurable.ite ?_ ?_ ((measurable_pi_apply n).comp measurable_snd)
  · exact ((hg.comp hω) (measurableSet_singleton true)).inter (MeasurableSet.const _)
  · intro s hs
    have : (fun q : ((List (Fin 2) → BoxMark d) × (List (Fin 2) → Site d)) × (ℕ → Site d) =>
          q.1.2 ((boxRun d k α q.1.1).2.getD n [])) ⁻¹' s
        = ⋃ l, ((fun q => q.1.1) ⁻¹' {ω | (boxRun d k α ω).2 = l})
            ∩ {q | q.1.2 (l.getD n []) ∈ s} := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.iUnion fun l => (hω (hL l)).inter
      (((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)) hs)

lemma measurable_fieldOut (d k : ℕ) (α : ℝ) (x₀ : Site d) : Measurable (fieldOut d k α x₀) := by
  let g : (Site d → Bool) × (Site d → ℕ → Bool) × (Site d → ℕ → TrialMark d) →
      Place d → ReadVal d := fun f p => (f.1 p.1, f.2.1 p.1 p.2.1, f.2.2 p.1 p.2.1)
  have hg : Measurable g := by
    refine Measurable.of_eval fun p => ?_
    simp only [g]
    fun_prop
  have h : fieldOut d k α x₀ = fun q => addrOut d k α
      ((boxMarksOf (readOut (boxSched x₀) (g q.1, default)),
        jumpsOf (readOut (boxSched x₀) (g q.1, default))), q.2) := by
    funext q
    exact fieldOut_eq_addrOut d k α x₀ (g q.1) default q.2
  rw [h]
  have hr : Measurable fun q : ((Site d → Bool) × (Site d → ℕ → Bool) × (Site d → ℕ → TrialMark d))
      × (ℕ → Site d) => readOut (boxSched x₀) (g q.1, default) :=
    (ArwLongrange.Forest.AdaptRead.measurable_readOut _ (boxSched_once x₀)).comp
      ((hg.comp measurable_fst).prodMk measurable_const)
  refine (measurable_addrOut d k α).comp (((Measurable.prodMk ?_ ?_).comp hr).prodMk measurable_snd)
  · unfold boxMarksOf; fun_prop
  · unfold jumpsOf; fun_prop

/-- The fields are measurable functions of the sources. -/
lemma measurable_srcFields (hG : GapLawPiece) (d k : ℕ) (lam α c : ℝ) (hlam : 0 < lam)
    (hc : 0 < c) (i : Site d) [IsProbabilityMeasure (stepLaw d α)]
    [IsProbabilityMeasure (markLaw d k α c)]
    (hS : ∀ a : Site d, (∀ t, 2 * |a t| ≤ (boxSide d k α : ℤ)) →
      (stepLaw d α).real (shortSteps d k α) + c * (boxSide d k α : ℝ) ^ (-α) ≤ 1 ∧
        (stepLaw d α).restrict (shortSteps d k α)
          + ENNReal.ofReal (c * (boxSide d k α : ℝ) ^ (-α)) • longLaw d α (boxSide d k α) a
          ≤ stepLaw d α) :
    Measurable (srcFields d k α c i) := by
  have hoff : ∀ x : Site d, ∀ t, 2 * |offset d k α i x t| ≤ (boxSide d k α : ℤ) := by
    intro x t
    unfold offset
    split_ifs with h
    · exact h t
    · simp
  have hx : ∀ x : Site d, Measurable fun ζ : Source d => (gapBit (ζ.1.2 x),
      fun j => oneMark d k α c (offset d k α i x) (gapDir (ζ.1.2 x) j) (ζ.2.1 x j)) := by
    intro x
    exact (site_marks hG d k lam α c hlam hc (offset d k α i x) (hS _ (hoff x)).1
      (hS _ (hoff x)).2).measurable.comp
        (show Measurable fun ζ : Source d => (ζ.1.2 x, ζ.2.1 x) by fun_prop)
  unfold srcFields
  refine Measurable.prodMk (Measurable.prodMk (by fun_prop) (Measurable.prodMk
    (Measurable.of_eval fun x => (hx x).fst) (Measurable.of_eval fun x => (hx x).snd)))
    (by fun_prop)

end ArwLongrange.StageB.BoxRead

namespace ArwLongrange.StageB

open ArwLongrange.Forest (readOut)
open BoxRead

theorem BoxReadPiece_holds : BoxReadPiece := by
  intro hG hSplit d hd
  obtain ⟨c₀, hc₀, H⟩ := hSplit d hd
  refine ⟨c₀, hc₀, fun c hc lam hlam k hk => ?_⟩
  obtain ⟨α₀, hα₀, H'⟩ := H c hc lam hlam k hk
  refine ⟨α₀, hα₀, fun α hα r hr i e he => ?_⟩
  have hS := H' α hα r hr
  have h1 : IsProbabilityMeasure (coin r) := Gap.prob_coin hr
  have h2 : IsProbabilityMeasure (coin (sOf lam)) := Gap.prob_coin (Gap.sOf_mem hlam)
  have h3 : IsProbabilityMeasure (stepLaw d α) := stepLaw_prob hd hα.1
  have h4 : IsProbabilityMeasure
      (kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α))) :=
    kindLaw_prob α _ _ (mul_nonneg hc.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (hS 0 fun t => by simp).1
  have h5 : IsProbabilityMeasure (readLaw d k lam α r c) := by unfold readLaw; infer_instance
  set x₀ := (boxSide d k α : ℤ) • i + e with hx₀
  set Q := Measure.infinitePi fun _ : ℕ => stepLaw d α with hQ
  set A := Measure.infinitePi fun _ : Place d => readLaw d k lam α r c with hA
  set B := Measure.infinitePi fun _ : Spot => readLaw d k lam α r c with hB
  have hOut : Measurable (fieldOut d k α x₀) := measurable_fieldOut d k α x₀
  -- from the sources to the fields
  have hfun : (fun ζ => (open Classical in decide (trialOpen d k α c i e ζ),
        trialSteps d k α c i e ζ))
      = fieldOut d k α x₀ ∘ srcFields d k α c i :=
    funext fun ζ => trial_eq_fieldOut d k α c i e he ζ
  have hsrc := srcFields_law hG d k hd lam α r c hlam hα.1 hr hc.1 i hS
  have hm4 : IsProbabilityMeasure (BoxRead.markLaw d k α c) := by
    unfold BoxRead.markLaw; infer_instance
  have hsm : Measurable (srcFields d k α c i) :=
    measurable_srcFields hG d k lam α c hlam hc.1 i hS
  rw [hfun, ← Measure.map_map hOut hsm, hsrc]
  -- from the fields to independent places
  rw [← fieldsOf_law d k lam α r c]
  have hf : Measurable fun ξ : Place d → ReadVal d =>
      ((fieldsOf ξ).1, (fieldsOf ξ).2.1, fun x n => tidy ((fieldsOf ξ).2.2 x n)) := by
    unfold fieldsOf tidy
    refine (by fun_prop : Measurable _).prodMk ((by fun_prop : Measurable _).prodMk ?_)
    refine Measurable.of_eval fun x => Measurable.of_eval fun n => ?_
    exact (Measurable.of_discrete (f := fun q : TrialMark d => tidy q)).comp (by fun_prop)
  have hQid : Q.map id = Q := Measure.map_id
  rw [← hA, ← hQ]
  conv_lhs => rw [← hQid]
  rw [Measure.map_prod_map _ _ hf measurable_id, Measure.map_map hOut (hf.prodMap measurable_id)]
  -- add the unused family over addresses
  have hfst : (A.prod B).map Prod.fst = A := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hAQ : A.prod Q = ((A.prod B).prod Q).map (Prod.map Prod.fst id) := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, hfst, hQid]
  rw [hAQ, Measure.map_map (hOut.comp (hf.prodMap measurable_id))
    (measurable_fst.prodMap measurable_id)]
  have hchain : (fieldOut d k α x₀ ∘ Prod.map
          (fun ξ : Place d → ReadVal d =>
            ((fieldsOf ξ).1, (fieldsOf ξ).2.1, fun x n => tidy ((fieldsOf ξ).2.2 x n))) id)
        ∘ Prod.map Prod.fst id
      = addrOut d k α ∘ Prod.map (fun η => (boxMarksOf η, jumpsOf η)) id
          ∘ Prod.map (readOut (boxSched x₀)) id := by
    funext ⟨⟨ξ, η₀⟩, sp⟩
    refine Eq.trans ?_ (fieldOut_eq_addrOut d k α x₀ ξ η₀ sp)
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    unfold fieldOut
    simp only [fieldStep_tidy]
  have hro : Measurable (readOut (boxSched x₀) :
      (Place d → ReadVal d) × (Spot → ReadVal d) → Spot → ReadVal d) :=
    ArwLongrange.Forest.AdaptRead.measurable_readOut _ (boxSched_once x₀)
  have hmj : Measurable fun η : Spot → ReadVal d => (boxMarksOf η, jumpsOf η) := by
    unfold boxMarksOf jumpsOf; fun_prop
  rw [hchain, ← Measure.map_map (measurable_addrOut d k α)
      ((hmj.prodMap measurable_id).comp (hro.prodMap measurable_id)),
    ← Measure.map_map (hmj.prodMap measurable_id) (hro.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hro measurable_id, hQid]
  -- the adaptive reading
  have hread : (A.prod B).map (readOut (boxSched x₀)) = B :=
    ArwLongrange.Forest.AdaptReadPiece_holds (Place d) Spot (ReadVal d)
      (readLaw d k lam α r c) (boxSched x₀) (boxSched_once x₀)
  rw [hread]
  rw [← Measure.map_prod_map _ _ hmj measurable_id]
  simp only [Measure.map_id]
  rw [hB, boxMarks_law]
  -- the long jumps at the listed addresses
  obtain ⟨hg, hL⟩ := measurable_addrOut_parts d k α
  have hbox : IsProbabilityMeasure (boxLaw d lam α r (shortSteps d k α)
      (c * (boxSide d k α : ℝ) ^ (-α))) := by unfold boxLaw; infer_instance
  classical
  refine (pick_law _ (stepLaw d α) _ hg (fun ω => (boxRun d k α ω).2) hL
    (fun ω => (boxStepL_spec ω _).2) (seedEmit d k α) fun ω h => ?_).trans ?_
  · exact ((mem_boxOpen_iff d k α ω).1 (of_decide_eq_true h)).2
  refine congrArg (fun μ : Measure Bool => μ.prod Q) (Measure.ext_of_singleton fun b => ?_)
  rw [Measure.map_apply hg (measurableSet_singleton b)]
  unfold openProb
  cases b
  · have : (fun ω => decide (ω ∈ boxOpen d k α)) ⁻¹' {false} = (boxOpen d k α)ᶜ := by
      ext ω; simp
    rw [this, prob_compl_eq_one_sub (measurableSet_boxOpen d k α), coin]
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _
      (measurableSet_singleton false), Set.indicator, Set.mem_singleton_iff, Pi.one_apply,
      Bool.true_eq_false, ite_false, ite_true, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal]
  · have : (fun ω => decide (ω ∈ boxOpen d k α)) ⁻¹' {true} = boxOpen d k α := by
      ext ω; simp
    rw [this, coin]
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _
      (measurableSet_singleton true), Set.indicator, Set.mem_singleton_iff, Pi.one_apply,
      Bool.false_eq_true, ite_false, ite_true, smul_eq_mul, mul_zero, mul_one, add_zero]
    rw [ofReal_measureReal]

end ArwLongrange.StageB
