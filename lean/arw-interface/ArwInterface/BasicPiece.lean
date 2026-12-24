/-
F0 for the model: the spaces are probability spaces, the variables are measurable and take
values in the stated ranges.
-/
import ArwInterface.ConsPieces
import ArwDensity.StackProb
import ArwMonotonicity.Absorption
import ArwMonotonicity.WiredLimit

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface
namespace BasicProof

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance : MeasurableSingletonClass (Option ℕ) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option (Site 1)) := ⊤
local instance : MeasurableSingletonClass (Option (Site 1)) := ⟨fun _ => trivial⟩

/-- A choice among countably many measurable functions by a measurable index is measurable. -/
lemma choose_measurable {Ω κ β : Type*} [MeasurableSpace Ω] [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace β] {F : Ω → κ} (hF : Measurable F)
    {G : κ → Ω → β} (hG : ∀ k, Measurable (G k)) : Measurable fun ω => G (F ω) ω := by
  have h : Measurable fun p : Ω × κ => G p.2 p.1 :=
    measurable_from_prod_countable_left fun k => hG k
  exact h.comp (measurable_id.prodMk hF)

/-! ### The laws -/

lemma mem_dom (n i : ℕ) : pt i ∈ dom n ↔ i ∈ Finset.Icc 1 n := by
  simp only [dom, ArwHyper.seg, Finset.mem_map, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨z, hz, h⟩
    have h0 : z = (i : ℤ) := congrFun h 0
    omega
  · intro h
    exact ⟨(i : ℤ), by omega, rfl⟩

lemma card_dom (n : ℕ) : (dom n).card = n := by
  simp [dom, ArwHyper.seg]

lemma isProb_first {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IsProbabilityMeasure (firstLaw lam n) := by
  constructor
  have h1 : ∑ y : dom n → Bool, wired 1 lam (dom n) y = 1 :=
    sum_wired lawIsProbability le_rfl hlam (dom n)
  have h0 : ∀ y : dom n → Bool, 0 ≤ wired 1 lam (dom n) y :=
    fun y => wired_nonneg lawIsProbability le_rfl hlam (dom n) y
  simp only [firstLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y, h1, ENNReal.ofReal_one]

lemma isProb_add (n : ℕ) : IsProbabilityMeasure (addLaw n) := by
  unfold addLaw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Measure.pi_of_empty]
    infer_instance
  · have : IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) := by
      constructor
      rw [Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        Fintype.card_coe, card_dom, smul_eq_mul, ENat.toENNReal_coe]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    infer_instance

lemma isProb_ins {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (insLaw lam) := by
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  unfold insLaw
  infer_instance

/-! ### Measurability of the run -/

variable {n : ℕ}

/-- The coordinates of a state depend measurably on the sample. -/
structure Meas (s : Sample n → State) : Prop where
  conf : ∀ y, Measurable fun ω => (s ω).1 y
  used : ∀ y, Measurable fun ω => (s ω).2.1 y
  count : Measurable fun ω => (s ω).2.2

lemma measurable_ins (x : Site 1) {c : Sample n → ℕ} (hc : Measurable c) :
    Measurable fun ω : Sample n => ω.2.2 x (c ω) :=
  choose_measurable (G := fun k (ω : Sample n) => ω.2.2 x k) hc fun k =>
    (measurable_pi_apply k).comp
      ((measurable_pi_apply x).comp (measurable_snd.comp measurable_snd))

lemma measurable_find {η : Sample n → Site 1 → Option ℕ} (hη : ∀ y, Measurable fun ω => η ω y)
    (l : List (Site 1)) :
    Measurable fun ω => l.find? fun x => decide (0 < actives (η ω x)) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have h : (fun ω => (a :: l).find? fun x => decide (0 < actives (η ω x)))
        = fun ω => if 0 < actives (η ω a) then some a
          else l.find? fun x => decide (0 < actives (η ω x)) := by
      funext ω
      by_cases ha : 0 < actives (η ω a)
      · simp [ha]
      · simp [ha]
    rw [h]
    refine Measurable.ite ?_ measurable_const ih
    exact hη a (MeasurableSpace.measurableSet_top (s := {o : Option ℕ | 0 < actives o}))

lemma measurable_first {s : Sample n → State} (hs : Meas s) :
    Measurable fun ω => firstActive n (s ω).1 :=
  measurable_find hs.conf _

/-- The site of the next addition, if there is one. -/
def nextSite (n : ℕ) (ω : Sample n) (k : ℕ) : Option (Site 1) :=
  if h : k < n then some (ω.2.1 ⟨k, h⟩ : Site 1) else none

lemma measurable_next (k : ℕ) : Measurable fun ω : Sample n => nextSite n ω k := by
  unfold nextSite
  by_cases h : k < n
  · simp only [dite_eq_left h]
    exact (measurable_of_countable fun z : dom n => (some (z : Site 1) : Option (Site 1))).comp
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
  · simp only [dite_eq_right h]
    exact measurable_const

/-- One step written by two choices among countably many cases. -/
lemma step_eq (ω : Sample n) (s : State) :
    step n ω s =
      match firstActive n s.1 with
      | some x => (useInstr 1 x (ω.2.2 x (s.2.1 x)) s.1,
          Function.update s.2.1 x (s.2.1 x + 1), s.2.2)
      | none =>
        match nextSite n ω s.2.2 with
        | some z => (Function.update s.1 z (arrive (s.1 z)), s.2.1, s.2.2 + 1)
        | none => s := by
  unfold step nextSite
  cases h : firstActive n s.1 with
  | some x => rfl
  | none =>
    by_cases hk : s.2.2 < n
    · simp only [dite_eq_left hk]
    · simp only [dite_eq_right hk]

lemma measurable_use (x y : Site 1) (i : Instr 1) {η : Sample n → Site 1 → Option ℕ}
    (hη : ∀ y, Measurable fun ω => η ω y) :
    Measurable fun ω => useInstr 1 x i (η ω) y := by
  cases i with
  | none =>
    simp only [useInstr, Function.update_apply]
    split_ifs
    · exact (measurable_of_countable sleepTry).comp (hη x)
    · exact hη y
  | some p =>
    simp only [useInstr, Function.update_apply]
    split_ifs
    · exact (measurable_of_countable fun q : Option ℕ => arrive (some (actives q - 1))).comp (hη x)
    · exact (measurable_of_countable arrive).comp (hη _)
    · exact (measurable_of_countable fun q : Option ℕ => (some (actives q - 1) : Option ℕ)).comp
        (hη x)
    · exact hη y

lemma meas_step {s : Sample n → State} (hs : Meas s) : Meas fun ω => step n ω (s ω) := by
  have hF := measurable_first hs
  have hN : Measurable fun ω => nextSite n ω (s ω).2.2 :=
    choose_measurable (G := fun k (ω : Sample n) => nextSite n ω k) hs.count
      fun k => measurable_next k
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · simp only [step_eq]
    refine choose_measurable
      (G := fun o ω => (match o with
        | some x => (useInstr 1 x (ω.2.2 x ((s ω).2.1 x)) (s ω).1,
            Function.update (s ω).2.1 x ((s ω).2.1 x + 1), (s ω).2.2)
        | none =>
          match nextSite n ω (s ω).2.2 with
          | some z => (Function.update (s ω).1 z (arrive ((s ω).1 z)), (s ω).2.1, (s ω).2.2 + 1)
          | none => s ω : State).1 y) hF fun o => ?_
    cases o with
    | some x =>
      exact choose_measurable (G := fun i ω => useInstr 1 x i (s ω).1 y)
        (measurable_ins x (hs.used x)) fun i => measurable_use x y i hs.conf
    | none =>
      refine choose_measurable
        (G := fun o ω => (match o with
          | some z => (Function.update (s ω).1 z (arrive ((s ω).1 z)), (s ω).2.1, (s ω).2.2 + 1)
          | none => s ω : State).1 y) hN fun o => ?_
      cases o with
      | some z =>
        simp only [Function.update_apply]
        split_ifs
        · exact (measurable_of_countable arrive).comp (hs.conf z)
        · exact hs.conf y
      | none => exact hs.conf y
  · simp only [step_eq]
    refine choose_measurable
      (G := fun o ω => (match o with
        | some x => (useInstr 1 x (ω.2.2 x ((s ω).2.1 x)) (s ω).1,
            Function.update (s ω).2.1 x ((s ω).2.1 x + 1), (s ω).2.2)
        | none =>
          match nextSite n ω (s ω).2.2 with
          | some z => (Function.update (s ω).1 z (arrive ((s ω).1 z)), (s ω).2.1, (s ω).2.2 + 1)
          | none => s ω : State).2.1 y) hF fun o => ?_
    cases o with
    | some x =>
      simp only [Function.update_apply]
      split_ifs
      · exact (hs.used x).add_const 1
      · exact hs.used y
    | none =>
      refine choose_measurable
        (G := fun o ω => (match o with
          | some z => (Function.update (s ω).1 z (arrive ((s ω).1 z)), (s ω).2.1, (s ω).2.2 + 1)
          | none => s ω : State).2.1 y) hN fun o => ?_
      cases o with
      | some z => exact hs.used y
      | none => exact hs.used y
  · simp only [step_eq]
    refine choose_measurable
      (G := fun o ω => (match o with
        | some x => (useInstr 1 x (ω.2.2 x ((s ω).2.1 x)) (s ω).1,
            Function.update (s ω).2.1 x ((s ω).2.1 x + 1), (s ω).2.2)
        | none =>
          match nextSite n ω (s ω).2.2 with
          | some z => (Function.update (s ω).1 z (arrive ((s ω).1 z)), (s ω).2.1, (s ω).2.2 + 1)
          | none => s ω : State).2.2) hF fun o => ?_
    cases o with
    | some x => exact hs.count
    | none =>
      refine choose_measurable
        (G := fun o ω => (match o with
          | some z => (Function.update (s ω).1 z (arrive ((s ω).1 z)), (s ω).2.1, (s ω).2.2 + 1)
          | none => s ω : State).2.2) hN fun o => ?_
      cases o with
      | some z => exact hs.count.add_const 1
      | none => exact hs.count

lemma meas_start : Meas fun ω : Sample n => startState n ω.1 := by
  refine ⟨fun y => ?_, fun _ => measurable_const, measurable_const⟩
  exact (measurable_of_countable fun ξ : dom n → Bool => (startState n ξ).1 y).comp
    measurable_fst

lemma meas_run (t : ℕ) : Meas fun ω : Sample n => run n ω t := by
  induction t with
  | zero => exact meas_start
  | succ t ih =>
    have h : (fun ω : Sample n => run n ω (t + 1)) = fun ω => step n ω (run n ω t) := by
      funext ω
      exact Function.iterate_succ_apply' (step n ω) t (startState n ω.1)
    rw [h]
    exact meas_step ih

lemma measurableSet_done (t : ℕ) : MeasurableSet {ω : Sample n | Done n (run n ω t)} := by
  have h1 := measurable_first (meas_run (n := n) t) (measurableSet_singleton none)
  have h2 := (meas_run (n := n) t).count (measurableSet_singleton n)
  exact h1.inter h2

open Classical in
/-- The first time at which the run is done, if there is one. -/
noncomputable def doneTime (n : ℕ) (ω : Sample n) : Option ℕ :=
  if h : ∃ t, Done n (run n ω t) then some (Nat.find h) else none

lemma measurable_doneTime : Measurable (doneTime n) := by
  classical
  refine measurable_to_countable' fun o => ?_
  cases o with
  | none =>
    have h : doneTime n ⁻¹' {none} = ⋂ t, {ω : Sample n | Done n (run n ω t)}ᶜ := by
      ext ω
      simp only [doneTime, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      split_ifs with h
      · simpa using h
      · simpa using h
    rw [h]
    exact MeasurableSet.iInter fun t => (measurableSet_done t).compl
  | some t =>
    have h : doneTime n ⁻¹' {some t} = {ω : Sample n | Done n (run n ω t)}
        ∩ ⋂ s ∈ Set.Iio t, {ω : Sample n | Done n (run n ω s)}ᶜ := by
      ext ω
      simp only [doneTime, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_Iio]
      split_ifs with h
      · rw [Option.some_inj, Nat.find_eq_iff]
      · simp only [false_iff, not_and]
        exact fun ht => absurd ⟨t, ht⟩ h
    rw [h]
    exact (measurableSet_done t).inter
      (MeasurableSet.biInter (Set.to_countable _) fun s _ => (measurableSet_done s).compl)

lemma final_eq (ω : Sample n) :
    final n ω = match doneTime n ω with
      | some t => run n ω t
      | none => startState n ω.1 := by
  classical
  unfold final doneTime
  split_ifs <;> rfl

lemma meas_final : Meas fun ω : Sample n => final n ω := by
  refine ⟨fun y => ?_, fun y => ?_, ?_⟩
  · simp only [final_eq]
    refine choose_measurable (G := fun o (ω : Sample n) => (match o with
      | some t => run n ω t
      | none => startState n ω.1 : State).1 y) measurable_doneTime fun o => ?_
    cases o with
    | some t => exact (meas_run t).conf y
    | none => exact meas_start.conf y
  · simp only [final_eq]
    refine choose_measurable (G := fun o (ω : Sample n) => (match o with
      | some t => run n ω t
      | none => startState n ω.1 : State).2.1 y) measurable_doneTime fun o => ?_
    cases o with
    | some t => exact (meas_run t).used y
    | none => exact meas_start.used y
  · simp only [final_eq]
    refine choose_measurable (G := fun o (ω : Sample n) => (match o with
      | some t => run n ω t
      | none => startState n ω.1 : State).2.2) measurable_doneTime fun o => ?_
    cases o with
    | some t => exact (meas_run t).count
    | none => exact meas_start.count

/-! ### Measurability of the variables -/

lemma measurable_u (i : ℕ) : Measurable (modelU n i) := by
  refine choose_measurable (G := fun k (ω : Sample n) => jumpsOut 1 (0, ω.2.2) (pt i) k)
    (meas_final.used (pt i)) fun k => ?_
  simp only [jumpsOut, Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_of_countable fun a : Instr 1 => if a ≠ none then 1 else 0).comp
    (measurable_ins (pt i) measurable_const)

lemma measurable_X (r : ℕ) : Measurable (modelX n r) := by
  unfold modelX
  by_cases h : r < n
  · simp only [dite_eq_left h]
    exact (measurable_of_countable fun z : dom n => ((z : Site 1) 0).toNat).comp
      ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
  · simp only [dite_eq_right h]
    exact measurable_const

lemma measurable_xi (i : ℕ) : Measurable (modelXi n i) :=
  (measurable_of_countable fun ξ : dom n → Bool =>
    if h : pt i ∈ dom n then (if ξ ⟨pt i, h⟩ then 1 else 0) else 0).comp measurable_fst

lemma measurable_eta (i : ℕ) : Measurable (modelEta n i) := by
  unfold modelEta
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : pt i ∈ dom n
  · simp only [h, true_and]
    exact (meas_final (n := n)).conf (pt i) (measurableSet_singleton none)
  · simp only [h, false_and, Set.ofPred_false, MeasurableSet.empty]

/-- The position of jump number `k` in a list of instructions; `0` if there is none. -/
lemma measurable_nth (k : ℕ) :
    Measurable fun a : ℕ → Instr 1 => Nat.nth (fun t => a t ≠ none) k := by
  have hset : ∀ m : ℕ, MeasurableSet
      {a : ℕ → Instr 1 | a m ≠ none ∧ Nat.count (fun t => a t ≠ none) m = k} := by
    intro m
    have hne : ∀ t, MeasurableSet {a : ℕ → Instr 1 | a t ≠ none} := fun t => by
      have h := measurable_pi_apply (X := fun _ : ℕ => Instr 1) t
        (show MeasurableSet {i : Instr 1 | i ≠ none} from trivial)
      exact h
    have hc : Measurable fun a : ℕ → Instr 1 => Nat.count (fun t => a t ≠ none) m := by
      simp only [Nat.count_eq_card_filter_range, Finset.card_filter]
      refine Finset.measurable_sum _ fun t _ => ?_
      exact Measurable.ite (hne t) measurable_const measurable_const
    exact (hne m).inter (hc (measurableSet_singleton k))
  have huniq : ∀ (a : ℕ → Instr 1) (m : ℕ),
      a m ≠ none → Nat.count (fun t => a t ≠ none) m = k →
        Nat.nth (fun t => a t ≠ none) k = m := by
    intro a m hm hk
    rw [← hk]
    exact Nat.nth_count hm
  have hnone : ∀ a : ℕ → Instr 1,
      (¬ ∃ m, a m ≠ none ∧ Nat.count (fun t => a t ≠ none) m = k) →
        Nat.nth (fun t => a t ≠ none) k = 0 := by
    intro a h
    rcases (Set.ofPred fun t => a t ≠ none).finite_or_infinite with hf | hi
    · rcases lt_or_ge k hf.toFinset.card with hk | hk
      · refine absurd ⟨_, Nat.nth_mem_of_lt_card hf hk, ?_⟩ h
        exact Nat.count_nth fun _ => hk
      · exact Nat.nth_of_card_le hf hk
    · refine absurd ⟨_, Nat.nth_mem_of_infinite hi k, ?_⟩ h
      exact Nat.count_nth fun hf => absurd hf hi
  refine measurable_to_countable' fun m => ?_
  have h : (fun a : ℕ → Instr 1 => Nat.nth (fun t => a t ≠ none) k) ⁻¹' {m}
      = {a | a m ≠ none ∧ Nat.count (fun t => a t ≠ none) m = k}
        ∪ (if m = 0
            then (⋃ j, {a : ℕ → Instr 1 | a j ≠ none ∧ Nat.count (fun t => a t ≠ none) j = k})ᶜ
            else ∅) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hex : ∃ j, a j ≠ none ∧ Nat.count (fun t => a t ≠ none) j = k
    · obtain ⟨j, hj, hjk⟩ := hex
      have hnot : a ∉ (if m = 0
          then (⋃ j, {a : ℕ → Instr 1 | a j ≠ none ∧ Nat.count (fun t => a t ≠ none) j = k})ᶜ
          else ∅) := by
        split_ifs
        · simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_ofPred_eq]
          exact ⟨j, hj, hjk⟩
        · exact Set.notMem_empty a
      rw [huniq a j hj hjk]
      constructor
      · rintro rfl
        exact Or.inl ⟨hj, hjk⟩
      · rintro (⟨hm, hmk⟩ | h)
        · rw [← huniq a j hj hjk, ← huniq a m hm hmk]
        · exact absurd h hnot
    · have hm : ¬ (a m ≠ none ∧ Nat.count (fun t => a t ≠ none) m = k) := fun h => hex ⟨m, h⟩
      rw [hnone a hex]
      simp only [hm, false_or]
      split_ifs with h0
      · simp only [h0, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, hex, not_false_eq_true]
      · simp only [Set.mem_empty_iff_false, iff_false]
        exact fun h => h0 h.symm
  rw [h]
  refine (hset m).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion hset).compl
  · exact MeasurableSet.empty

lemma measurable_sig (j k : ℕ) : Measurable (modelSig n j k) := by
  have ha : Measurable fun ω : Sample n => ω.2.2 (pt j) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  exact (measurable_of_countable signOf).comp
    (measurable_ins (pt j) ((measurable_nth k).comp ha))

/-! ### The ranges -/

/-- Only the sites `1, ..., n` use instructions. -/
lemma used_run (ω : Sample n) (x : Site 1) (hx : x ∉ dom n) (t : ℕ) :
    (run n ω t).2.1 x = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : run n ω (t + 1) = step n ω (run n ω t) :=
      Function.iterate_succ_apply' (step n ω) t (startState n ω.1)
    rw [h, step_eq]
    cases hf : firstActive n (run n ω t).1 with
    | some y =>
      have hy : y ∈ dom n := by
        have hm := List.mem_of_find?_eq_some hf
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
        rw [mem_dom, Finset.mem_Icc]
        have := List.mem_range.1 hk
        omega
      have hxy : x ≠ y := fun e => hx (e ▸ hy)
      simp only [Function.update_of_ne hxy]
      exact ih
    | none =>
      cases hN : nextSite n ω (run n ω t).2.2 with
      | some z => exact ih
      | none => exact ih

lemma used_final (ω : Sample n) (x : Site 1) (hx : x ∉ dom n) : (final n ω).2.1 x = 0 := by
  unfold final
  split_ifs
  · exact used_run ω x hx _
  · rfl

end BasicProof

open BasicProof in
theorem BasicPiece_holds : BasicPiece := by
  intro hJ _ lam hlam n
  have h1 := isProb_first hlam n
  have h2 := isProb_add n
  have h3 := isProb_ins hlam
  refine ⟨?_, fun i => ⟨measurable_u i, measurable_X i, measurable_xi i, measurable_eta i⟩,
    fun j k => measurable_sig j k, ?_⟩
  · show IsProbabilityMeasure (sampleLaw lam n)
    unfold sampleLaw
    infer_instance
  · have hins : ∀ᵐ ω : Sample n ∂sampleLaw lam n,
        ∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite := by
      have h : ∀ᵐ p : (Fin n → dom n) × (Site 1 → ℕ → Instr 1) ∂(addLaw n).prod (insLaw lam),
          ∀ x : Site 1, {t | p.2 x t ≠ none}.Infinite :=
        Measure.quasiMeasurePreserving_snd.ae (hJ lam hlam)
      unfold sampleLaw
      exact (Measure.quasiMeasurePreserving_snd (μ := firstLaw lam n)).ae h
    show ∀ᵐ ω ∂sampleLaw lam n, _
    filter_upwards [hins] with ω hω
    refine ⟨fun i hi => ?_, fun i => ⟨?_, ?_⟩, fun r hr => ?_, fun j _ k => ?_⟩
    · have hd : pt i ∉ dom n := fun h => hi ((mem_dom n i).1 h)
      refine ⟨?_, ?_, ?_⟩
      · show modelU n i ω = 0
        unfold modelU
        rw [used_final ω _ hd]
        rfl
      · show modelXi n i ω = 0
        unfold modelXi
        rw [dite_eq_right hd]
      · show modelEta n i ω = 0
        unfold modelEta
        rw [ite_eq_right fun h => hd h.1]
    · show modelXi n i ω ≤ 1
      unfold modelXi
      split_ifs <;> omega
    · show modelEta n i ω ≤ 1
      unfold modelEta
      split_ifs <;> omega
    · show modelX n r ω ∈ Finset.Icc 1 n
      unfold modelX
      rw [dite_eq_left hr]
      have hz := (ω.2.1 ⟨r, hr⟩).2
      simp only [dom, ArwHyper.seg, Finset.mem_map, Finset.mem_Ico] at hz
      obtain ⟨z, hz, h⟩ := hz
      have h0 : z = (ω.2.1 ⟨r, hr⟩ : Site 1) 0 := congrFun h 0
      rw [Finset.mem_Icc]
      omega
    · show modelSig n j k ω = 1 ∨ modelSig n j k ω = -1
      have hmem : ω.2.2 (pt j) (Nat.nth (fun t => ω.2.2 (pt j) t ≠ none) k) ≠ none :=
        Nat.nth_mem_of_infinite (p := fun t => ω.2.2 (pt j) t ≠ none) (hω (pt j)) k
      unfold modelSig
      cases h : ω.2.2 (pt j) (Nat.nth (fun t => ω.2.2 (pt j) t ≠ none) k) with
      | none => exact absurd h hmem
      | some p =>
        simp only [signOf]
        split_ifs <;> simp

end ArwInterface
