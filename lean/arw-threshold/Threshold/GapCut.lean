import Threshold.Pieces
import ArwDensity.FirstStep
import ArwDensity.StackProb

/-!
`GapPiece` from three statements about one stack. The measurability of the jump sequence and the
passage from one stack to the field are proved here.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-- The law of the instructions at one site. -/
noncomputable def stackLaw (d : ℕ) (lam : ℝ) : Measure (ℕ → Instr d) :=
  Measure.infinitePi fun _ : ℕ => instrLaw d lam

/-- The jump instructions of a stack, in order. -/
noncomputable def stackJumps (a : ℕ → Instr d) : ℕ → Instr d :=
  open Classical in fun j => a (Nat.nth (fun i => a i ≠ none) j)

/-- The instruction which follows the first `c` jumps of a stack. -/
noncomputable def stackAfter (a : ℕ → Instr d) (c : ℕ) : Instr d :=
  open Classical in
  if c = 0 then a 0 else a (Nat.nth (fun i => a i ≠ none) (c - 1) + 1)

/-! ## The statements -/

/-- A stack has infinitely many jumps. -/
def StackJumpsPiece : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∀ᵐ a ∂stackLaw d lam, {j : ℕ | a j ≠ none}.Infinite

/-- What a first letter does to the jumps and to the letter after `c` jumps. -/
def StackConsPiece : Prop :=
  ∀ (d : ℕ) (w : ℕ → Instr d), {j : ℕ | w j ≠ none}.Infinite →
    (stackJumps (consSeq none w) = stackJumps w ∧
      stackAfter (consSeq none w) 0 = none ∧
      ∀ c, stackAfter (consSeq none w) (c + 1) = stackAfter w (c + 1)) ∧
    ∀ p : Fin d × Bool,
      stackJumps (consSeq (some p) w) = consSeq (some p) (stackJumps w) ∧
      stackAfter (consSeq (some p) w) 0 = some p ∧
      ∀ c, stackAfter (consSeq (some p) w) (c + 1) = stackAfter w c

/-- The letter after `c` jumps is a jump with probability `u`, whatever the jumps are. -/
def GapStackPiece : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (c : ℕ) (B : Set (ℕ → Instr d)), MeasurableSet B →
    stackLaw d lam {a | stackJumps a ∈ B ∧ stackAfter a c ≠ none}
      = ENNReal.ofReal (uOf lam) * stackLaw d lam {a | stackJumps a ∈ B}

def GapStackStep : Prop := StackJumpsPiece → StackConsPiece → GapStackPiece

/-! ## Measurability -/

private lemma nth_eq_iff (p : ℕ → Prop) [DecidablePred p] (j n : ℕ) :
    Nat.nth p j = n ↔ p n ∧ Nat.count p n = j ∨ n = 0 ∧ ∀ m, ¬(p m ∧ Nat.count p m = j) := by
  by_cases h : ∃ m, p m ∧ Nat.count p m = j
  · obtain ⟨m, hm, hc⟩ := h
    have e : Nat.nth p j = m := by rw [← hc]; exact Nat.nth_count hm
    constructor
    · intro h'
      rw [← h', e]
      exact Or.inl ⟨hm, hc⟩
    · rintro (⟨hn, hc'⟩ | ⟨_, h'⟩)
      · rw [← hc']; exact Nat.nth_count hn
      · exact absurd ⟨hm, hc⟩ (h' m)
  · have e : Nat.nth p j = 0 := by
      by_cases hlt : ∀ hf : (Set.ofPred p).Finite, j < hf.toFinset.card
      · exact absurd ⟨_, Nat.nth_mem j hlt, Nat.count_nth hlt⟩ h
      · push Not at hlt
        obtain ⟨hf, hj⟩ := hlt
        exact Nat.nth_of_card_le hf hj
    rw [e]
    constructor
    · intro h'
      exact Or.inr ⟨h'.symm, not_exists.1 h⟩
    · rintro (⟨hn, hc⟩ | ⟨h', _⟩)
      · exact absurd ⟨n, hn, hc⟩ h
      · exact h'.symm

private lemma measurableSet_jumpAt (i : ℕ) : MeasurableSet {a : ℕ → Instr d | a i ≠ none} := by
  have h : MeasurableSet ({none} : Set (Instr d)) := trivial
  exact (measurable_pi_apply (X := fun _ : ℕ => Instr d) i h).compl

private lemma measurable_nthJumpTime (j : ℕ) :
    Measurable fun a : ℕ → Instr d => open Classical in Nat.nth (fun i => a i ≠ none) j := by
  classical
  have hc : ∀ m, Measurable fun a : ℕ → Instr d => Nat.count (fun i => a i ≠ none) m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.count_succ]
      exact ih.add (Measurable.ite (measurableSet_jumpAt m) measurable_const measurable_const)
  have hS : ∀ m, MeasurableSet
      {a : ℕ → Instr d | a m ≠ none ∧ Nat.count (fun i => a i ≠ none) m = j} := fun m =>
    (measurableSet_jumpAt m).inter (hc m (measurableSet_singleton j))
  refine measurable_to_countable' fun n => ?_
  have e : (fun a : ℕ → Instr d => Nat.nth (fun i => a i ≠ none) j) ⁻¹' {n}
      = {a | a n ≠ none ∧ Nat.count (fun i => a i ≠ none) n = j} ∪
        ({_a | n = 0} ∩
          ⋂ m, {a | a m ≠ none ∧ Nat.count (fun i => a i ≠ none) m = j}ᶜ) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact nth_eq_iff (fun i => a i ≠ none) j n
  rw [e]
  exact (hS n).union ((MeasurableSet.const _).inter (.iInter fun m => (hS m).compl))

private lemma measurable_entry :
    Measurable fun q : (ℕ → Instr d) × ℕ => q.1 q.2 :=
  measurable_from_prod_countable_left fun n => measurable_pi_apply n

lemma measurable_stackJumps : Measurable (stackJumps : (ℕ → Instr d) → ℕ → Instr d) :=
  Measurable.of_eval fun j =>
    measurable_entry.comp (measurable_id.prodMk (measurable_nthJumpTime j))

lemma measurable_stackAfter (c : ℕ) : Measurable fun a : ℕ → Instr d => stackAfter a c := by
  unfold stackAfter
  split_ifs
  · exact measurable_pi_apply 0
  · exact measurable_entry.comp
      (measurable_id.prodMk ((measurable_nthJumpTime (c - 1)).add_const 1))

private lemma measurable_noSleep (W : Finset (Site d)) :
    Measurable (noSleep W : Env d → Env d) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun j => ?_)
  by_cases hx : x ∈ W
  · simp only [ite_eq_left hx]
    exact (measurable_pi_apply j).comp
      (measurable_stackJumps.comp ((measurable_pi_apply x).comp measurable_snd))
  · simp only [ite_eq_right hx]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)

/-! ## From one stack to the field -/

/-- Redrawing one coordinate keeps a product of copies of one law. -/
private lemma map_update {ι X : Type*} [DecidableEq ι] [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (w : ι) :
    MeasurePreserving (fun q : (ι → X) × X => Function.update q.1 w q.2)
      ((Measure.infinitePi fun _ : ι => ν).prod ν) (Measure.infinitePi fun _ : ι => ν) := by
  have hm : Measurable fun q : (ι → X) × X => Function.update q.1 w q.2 := by
    refine Measurable.of_eval fun i => ?_
    rcases eq_or_ne i w with rfl | hi
    · simpa using measurable_snd
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hbox : (fun q : (ι → X) × X => Function.update q.1 w q.2) ⁻¹' Set.pi (s : Set ι) t
      = Set.pi (s.erase w : Set ι) t ×ˢ (if w ∈ s then t w else Set.univ) := by
    ext ⟨f, a⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_erase, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using h i hi.2, ?_⟩
      split_ifs with hw
      · simpa using h w hw
      · trivial
    · rintro ⟨h1, h2⟩ i hi
      rcases eq_or_ne i w with rfl | hiw
      · simpa [hi] using h2
      · simpa [Function.update_of_ne hiw] using h1 i ⟨hiw, hi⟩
  rw [Measure.map_apply hm (.pi (Finset.countable_toSet _) fun i _ => ht i), hbox,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i)]
  split_ifs with hw
  · exact Finset.prod_erase_mul s (fun i => ν (t i)) hw
  · rw [Finset.erase_eq_of_notMem hw, measure_univ, mul_one]

theorem gap_of_stack : GapStackPiece → GapPiece := by
  intro hS d lam ρ hd hlam hρ W w hw A c hA hc
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (coin ρ) :=
    ⟨by simp [coin, ← ENNReal.ofReal_add hρ.1 (sub_nonneg.2 hρ.2)]⟩
  have : IsProbabilityMeasure (stackLaw d lam) := by unfold stackLaw; infer_instance
  have : IsProbabilityMeasure (law d lam ρ) := by unfold law; infer_instance
  set g : Env d × (ℕ → Instr d) → Env d := fun q => (q.1.1, Function.update q.1.2 w q.2)
  have hg : MeasurePreserving g ((law d lam ρ).prod (stackLaw d lam)) (law d lam ρ) :=
    ((MeasurePreserving.id (Measure.infinitePi fun _ : Site d => coin ρ)).prod
      (map_update (stackLaw d lam) w)).comp
      (measurePreserving_prodAssoc (Measure.infinitePi fun _ : Site d => coin ρ)
        (Measure.infinitePi fun _ : Site d => stackLaw d lam) (stackLaw d lam))
  set E : Set (Env d) := {ω | noSleep W ω ∈ A} with hEdef
  set F : Set (Env d) :=
    {ω | noSleep W ω ∈ A ∧ afterJump ω w (c (noSleep W ω)) ≠ none}
  have hE : MeasurableSet E := measurable_noSleep W hA
  have hF : MeasurableSet F := by
    have e : F = E ∩ ⋃ n, {ω | c (noSleep W ω) = n} ∩ {ω | stackAfter (ω.2 w) n ≠ none} := by
      ext ω
      simp only [hEdef, F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion]
      exact and_congr_right fun _ => ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩
    rw [e]
    refine hE.inter (.iUnion fun n => ?_)
    refine ((hc.comp (measurable_noSleep W)) (measurableSet_singleton n)).inter ?_
    exact (((measurable_stackAfter n).comp ((measurable_pi_apply w).comp measurable_snd))
      (show MeasurableSet ({none} : Set (Instr d)) from trivial)).compl
  have key : law d lam ρ F = ENNReal.ofReal (uOf lam) * law d lam ρ E := by
    rw [← hg.measure_preimage hF.nullMeasurableSet, ← hg.measure_preimage hE.nullMeasurableSet,
      Measure.prod_apply (hg.measurable hF), Measure.prod_apply (hg.measurable hE),
      ← lintegral_const_mul _ (measurable_measure_prodMk_left (hg.measurable hE))]
    refine lintegral_congr fun ω => ?_
    set h : (ℕ → Instr d) → Env d :=
      fun b => (ω.1, Function.update (noSleep W ω).2 w b) with hhdef
    have hh : Measurable h := by
      refine measurable_const.prodMk (Measurable.of_eval fun x => ?_)
      rcases eq_or_ne x w with rfl | hx
      · simp only [Function.update_self]; exact measurable_id
      · simp only [Function.update_of_ne hx]; exact measurable_const
    have hsleep : ∀ a, noSleep W (g (ω, a)) = h (stackJumps a) := by
      intro a
      refine Prod.ext rfl (funext fun x => funext fun j => ?_)
      rcases eq_or_ne x w with rfl | hx
      · simp only [noSleep, g, hhdef, ite_eq_left hw, Function.update_self]
        unfold nthJump stackJumps
        simp only [Function.update_self]
      · simp only [noSleep, g, hhdef, Function.update_of_ne hx]
        unfold nthJump
        simp only [Function.update_of_ne hx]
    have hafter : ∀ a n, afterJump (g (ω, a)) w n = stackAfter a n := by
      intro a n
      unfold afterJump stackAfter
      simp only [g, Function.update_self]
    set B : ℕ → Set (ℕ → Instr d) := fun n => {b | h b ∈ A ∧ c (h b) = n}
    have hB : ∀ n, MeasurableSet (B n) := fun n =>
      (hh hA).inter ((hc.comp hh) (measurableSet_singleton n))
    have hsecE : Prod.mk ω ⁻¹' (g ⁻¹' E) = ⋃ n, {a | stackJumps a ∈ B n} := by
      ext a
      simp only [hEdef, B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, hsleep]
      exact ⟨fun h' => ⟨_, h', rfl⟩, fun ⟨_, h', _⟩ => h'⟩
    have hsecF : Prod.mk ω ⁻¹' (g ⁻¹' F)
        = ⋃ n, {a | stackJumps a ∈ B n ∧ stackAfter a n ≠ none} := by
      ext a
      simp only [F, B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, hsleep, hafter]
      exact ⟨fun h' => ⟨_, ⟨h'.1, rfl⟩, h'.2⟩, fun ⟨_, ⟨h1, h2⟩, h3⟩ => ⟨h1, h2 ▸ h3⟩⟩
    have hmE : ∀ n, MeasurableSet {a : ℕ → Instr d | stackJumps a ∈ B n} := fun n =>
      measurable_stackJumps (hB n)
    have hmF : ∀ n, MeasurableSet {a : ℕ → Instr d | stackJumps a ∈ B n ∧ stackAfter a n ≠ none} :=
      fun n => (hmE n).inter ((measurable_stackAfter n
        (show MeasurableSet ({none} : Set (Instr d)) from trivial)).compl)
    have hdis : Pairwise (Function.onFun Disjoint fun n => {a | stackJumps a ∈ B n}) :=
      fun m n hmn => Set.disjoint_left.2 fun a h1 h2 => hmn (h1.2.symm.trans h2.2)
    rw [hsecE, hsecF, measure_iUnion (fun m n hmn => (hdis hmn).mono (fun _ h' => h'.1)
      (fun _ h' => h'.1)) hmF, measure_iUnion hdis hmE, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n => hS d lam hd hlam n (B n) (hB n)
  have hu : 0 ≤ uOf lam := by
    unfold uOf sOf
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  change (law d lam ρ).real F = uOf lam * (law d lam ρ).real E
  rw [measureReal_def, measureReal_def, key, ENNReal.toReal_mul, ENNReal.toReal_ofReal hu]

theorem gap_of_parts : StackJumpsPiece → StackConsPiece → GapStackStep → GapPiece :=
  fun h1 h2 h3 => gap_of_stack (h3 h1 h2)

end ArwThreshold
