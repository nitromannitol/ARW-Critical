/-
The law of the final occupation when one particle starts at each site of `V`, in terms of the
instruction lists: it is the law of the finite network.
-/
import ArwPoint.PiecesA
import ArwPoint.Toppling
import ArwDensity.BoxPush
import ArwDensity.FirstStep
import ArwDensity.MoveLawSpec

open ArwMonotonicity ArwDensity MeasureTheory
open scoped ENNReal NNReal

namespace ArwPoint

section Network

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The instructions `s` stabilize `η` to the pattern `x`. -/
def Ex (s : MStacks V) (η : Conf V) (x : V → Bool) : Prop :=
  ∃ l, MLegal s η l ∧ Stable (mrun s η l).1 ∧ pattern (mrun s η l).1 = x

/-- An active site may be used first. -/
private lemma move_front (z : V) (l : List V) (s : MStacks V) (η : Conf V) (hl : MLegal s η l)
    (hs : Stable (mrun s η l).1) (hz : 0 < actives (η z)) :
    ∃ l', MLegal (shiftAt z s) (move z (s z 0) η) l' ∧
      (mrun (shiftAt z s) (move z (s z 0) η) l').1 = (mrun s η l).1 := by
  induction l generalizing s η with
  | nil => exact absurd (hs z) (Nat.ne_of_gt hz)
  | cons a l ih =>
    rw [mlegal_cons] at hl
    rw [mrun_cons] at hs ⊢
    rcases eq_or_ne a z with rfl | haz
    · exact ⟨l, hl.2, rfl⟩
    obtain ⟨l', hl', he⟩ :=
      ih (shiftAt a s) (move a (s a 0) η) hl.2 hs (active_move haz.symm hz _)
    have hc : after (after (s, η) z) a = after (after (s, η) a) z := after_comm haz _ hl.1 hz
    refine ⟨a :: l', ?_, ?_⟩
    · rw [mlegal_cons]
      refine ⟨active_move haz hl.1 _, ?_⟩
      change MLegal (after (after (s, η) z) a).1 (after (after (s, η) z) a).2 l'
      rw [hc]
      exact hl'
    · rw [mrun_cons]
      change (mrun (after (after (s, η) z) a).1 (after (after (s, η) z) a).2 l').1 = _
      rw [hc]
      exact he

private lemma ex_shift (s : MStacks V) (η : Conf V) (x : V → Bool) (z : V)
    (hz : 0 < actives (η z)) : Ex s η x ↔ Ex (shiftAt z s) (move z (s z 0) η) x := by
  constructor
  · rintro ⟨l, hl, hs, hx⟩
    obtain ⟨l', hl', he⟩ := move_front z l s η hl hs hz
    exact ⟨l', hl', by rw [he]; exact hs, by rw [he]; exact hx⟩
  · rintro ⟨l, hl, hs, hx⟩
    refine ⟨z :: l, (mlegal_cons s η z l).2 ⟨hz, hl⟩, ?_, ?_⟩
    · rw [mrun_cons]
      exact hs
    · rw [mrun_cons]
      exact hx

omit [Fintype V] in
private lemma ex_of_stable (s : MStacks V) (η : Conf V) (x : V → Bool) (hη : Stable η) :
    Ex s η x ↔ pattern η = x := by
  constructor
  · rintro ⟨l, hl, -, hx⟩
    cases l with
    | nil => exact hx
    | cons a l =>
      rw [mlegal_cons] at hl
      exact absurd (hη a) (Nat.ne_of_gt hl.1)
  · exact fun hx => ⟨[], mlegal_nil _ _, hη, hx⟩

lemma ex_unique (s : MStacks V) (η : Conf V) (x y : V → Bool) (hx : Ex s η x)
    (hy : Ex s η y) : x = y := by
  obtain ⟨l, hl, hs, hp⟩ := hx
  induction l generalizing s η with
  | nil => exact hp.symm.trans ((ex_of_stable s η y hs).1 hy)
  | cons a l ih =>
    rw [mlegal_cons] at hl
    rw [mrun_cons] at hs hp
    exact ih _ _ ((ex_shift s η y a hl.1).1 hy) hl.2 hs hp

omit [Fintype V] in
private lemma measurable_shiftAt' (a : V) : Measurable (shiftAt a : MStacks V → MStacks V) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
  by_cases h : i = a
  · subst h
    have e : (fun s : MStacks V => shiftAt i s i k) = fun s => s i (k + 1) := by
      funext s
      simp [shiftAt]
    rw [e]
    exact (measurable_pi_apply (k + 1)).comp (measurable_pi_apply i)
  · have e : (fun s : MStacks V => shiftAt a s i k) = fun s => s i k := by
      funext s
      rw [shiftAt_of_ne h]
    rw [e]
    exact (measurable_pi_apply k).comp (measurable_pi_apply i)

private lemma measurableSet_list (P : Conf V → Prop) (l : List V) (η : Conf V) :
    MeasurableSet {s : MStacks V | MLegal s η l ∧ P (mrun s η l).1} := by
  induction l generalizing η with
  | nil =>
    have e : {s : MStacks V | MLegal s η [] ∧ P (mrun s η []).1} = {_s | P η} := by
      ext s
      exact and_iff_right (mlegal_nil s η)
    rw [e]
    exact MeasurableSet.const _
  | cons a l ih =>
    have e : {s : MStacks V | MLegal s η (a :: l) ∧ P (mrun s η (a :: l)).1} =
        {_s | 0 < actives (η a)} ∩ ⋃ m : Move V, {s | s a 0 = m} ∩
          shiftAt a ⁻¹' {s | MLegal s (move a m η) l ∧ P (mrun s (move a m η) l).1} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage, mlegal_cons,
        mrun_cons, and_assoc, exists_eq_left']
    rw [e]
    refine (MeasurableSet.const _).inter (MeasurableSet.iUnion fun m => ?_)
    refine MeasurableSet.inter ?_ (measurable_shiftAt' a (ih _))
    have h0 : Measurable fun s : MStacks V => s a 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply a)
    exact h0 (show MeasurableSet ({m} : Set (Move V)) from trivial)

lemma ex_measurable (η : Conf V) (x : V → Bool) :
    MeasurableSet {s : MStacks V | Ex s η x} := by
  have e : {s : MStacks V | Ex s η x} =
      ⋃ l : List V, {s | MLegal s η l ∧ (Stable (mrun s η l).1 ∧ pattern (mrun s η l).1 = x)} := by
    ext s
    simp [Ex]
  rw [e]
  exact MeasurableSet.iUnion fun l =>
    measurableSet_list (fun ζ => Stable ζ ∧ pattern ζ = x) l η

private lemma moveMeasure_prob {N : Data V} (hN : Admissible N) :
    IsProbabilityMeasure (moveMeasure N) := by
  have : ∀ i, IsProbabilityMeasure (moveLaw N i) := fun i => (moveLawSpec_holds V N hN i).1
  unfold moveMeasure
  infer_instance

lemma ex_law {N : Data V} (hN : Admissible N) (η : Conf V) (x : V → Bool) :
    (moveMeasure N).real {s | Ex s η x} = lawFrom N η x := by
  have := moveMeasure_prob hN
  have harm : HarmonicOn N Finset.univ (fun ζ => (moveMeasure N).real {s | Ex s ζ x}) := by
    intro ζ z _ hz
    have e : {s : MStacks V | Ex s ζ x} =
        {s | shiftAt z s ∈ (fun m => {s' : MStacks V | Ex s' (move z m ζ) x}) (s z 0)} := by
      ext s
      exact ex_shift s ζ x z hz
    rw [(moveLawSpec_holds V N hN z).2]
    change _ = (moveMeasure N).real {s : MStacks V | Ex s ζ x}
    rw [e]
    exact (firstStep_holds V N hN z (fun m => {s' : MStacks V | Ex s' (move z m ζ) x})
      (fun m => ex_measurable _ _)).symm
  rw [lawFrom_eq_stab hN]
  refine congrFun (eq_stab_of_harmonic hN harm fun ζ hζ => ?_) η
  have hs : Stable ζ := fun i => hζ i (Finset.mem_univ i)
  by_cases hp : pattern ζ = x
  · have e : {s : MStacks V | Ex s ζ x} = Set.univ :=
      Set.eq_univ_of_forall fun s => (ex_of_stable s ζ x hs).2 hp
    rw [e, probReal_univ, ite_eq_left hp]
  · have e : {s : MStacks V | Ex s ζ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun s h => hp ((ex_of_stable s ζ x hs).1 h)
    rw [e, measureReal_empty, ite_eq_right hp]

private lemma measure_ex_union {N : Data V} (hN : Admissible N) (h : V → ℕ)
    (F : Finset (V → Bool)) :
    moveMeasure N (⋃ x ∈ F, {s | Ex s (fun i => some (h i)) x})
      = ∑ x ∈ F, ENNReal.ofReal (law N h x) := by
  have := moveMeasure_prob hN
  have hdis : (F : Set (V → Bool)).PairwiseDisjoint
      fun x => {s : MStacks V | Ex s (fun i => some (h i)) x} := fun x _ y _ hxy =>
    Set.disjoint_left.2 fun s hx hy => hxy (ex_unique s _ x y hx hy)
  rw [measure_biUnion_finset hdis fun x _ => ex_measurable _ _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ofReal_measureReal (measure_ne_top _ _), ex_law hN]
  rfl

lemma ex_ae {N : Data V} (hN : Admissible N) (h : V → ℕ) :
    ∀ᵐ s ∂moveMeasure N, ∃ x : V → Bool, Ex s (fun i => some (h i)) x := by
  have := moveMeasure_prob hN
  have hU : moveMeasure N (⋃ x ∈ Finset.univ, {s | Ex s (fun i => some (h i)) x}) = 1 := by
    have hl := lawIsProbability V N hN h
    rw [measure_ex_union hN, ← ENNReal.ofReal_sum_of_nonneg fun x _ => hl.1 x, hl.2,
      ENNReal.ofReal_one]
  have hm : MeasurableSet (⋃ x ∈ Finset.univ, {s : MStacks V | Ex s (fun i => some (h i)) x}) :=
    Finset.measurableSet_biUnion _ fun x _ => ex_measurable _ _
  filter_upwards [(mem_ae_iff_prob_eq_one hm).2 hU] with s hs
  obtain ⟨x, -, hx⟩ := Set.mem_iUnion₂.1 hs
  exact ⟨x, hx⟩

end Network

variable {d : ℕ}

lemma boxMoves_map [NeZero d] (lam : ℝ) (hlam : 0 < lam) (V : Finset (Site d)) :
    Measurable (fun ins : Site d → ℕ → Instr d => boxMoves V (fun _ => 1, ins)) ∧
      (instrMeasure d lam).map (fun ins => boxMoves V (fun _ => 1, ins))
        = moveMeasure (grid d lam V) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : IsProbabilityMeasure (instrMeasure d lam) := by
    unfold instrMeasure
    infer_instance
  have hg : Measurable (fun ins : Site d → ℕ → Instr d => boxMoves V (fun _ => 1, ins)) :=
    Measurable.of_eval fun v => Measurable.of_eval fun k =>
      (measurable_from_top (f := moveOf V v)).comp
        ((measurable_pi_apply k).comp (measurable_pi_apply (v : Site d)))
  refine ⟨hg, ?_⟩
  obtain ⟨h1, h2⟩ := boxPush_holds d lam 0 hd hlam V
  have h3 := congrArg (Measure.map Prod.snd) h2
  have : IsProbabilityMeasure (ArwDensity.input 0 : Measure (V → ℕ)) := by
    unfold ArwDensity.input
    infer_instance
  have := moveMeasure_prob (gridAdmissible d hd lam hlam V)
  have h4 : (stackMeasure d lam 0).map Prod.snd = instrMeasure d lam := by
    unfold stackMeasure instrMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [Measure.map_map measurable_snd h1, Measure.map_snd_prod, measure_univ, one_smul] at h3
  rw [← h3, ← h4, Measure.map_map hg measurable_snd]
  rfl

lemma ex_finalOcc (V : Finset (Site d)) (ins : Site d → ℕ → Instr d) (x : V → Bool)
    (h : Ex (boxMoves V (fun _ => 1, ins)) (fun _ => some 1) x) (v : V) :
    finalOcc d V (fun _ => 1, ins) v = x v := by
  obtain ⟨l, hl, hs, hx⟩ := h
  set ω : Stacks d := (fun _ => 1, ins) with hω
  have hr := (runList_restrict V ω l).1
  have hleg : Legal d V ω (l.map Subtype.val) := (legal_map_val V ω l).2 hl
  rw [finalOcc_eq_of_stable V ω (l.map Subtype.val) hleg
    (fun y hy => by rw [hr ⟨y, hy⟩]; exact hs ⟨y, hy⟩) v v.2, hr v]
  exact congrFun hx v

theorem StackPattern_holds : StackPattern := by
  intro d _ lam hlam V E
  classical
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  obtain ⟨hg, hmap⟩ := boxMoves_map lam hlam V
  set F := Finset.univ.filter (fun x : V → Bool => x ∈ E) with hF
  set U := ⋃ x ∈ F, {s : MStacks V | Ex s (fun _ => some 1) x} with hU
  have hUm : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun x _ => ex_measurable _ _
  have hae : ∀ᵐ ins ∂instrMeasure d lam,
      ∃ x : V → Bool, Ex (boxMoves V (fun _ => 1, ins)) (fun _ => some 1) x := by
    refine ae_of_ae_map (p := fun s => ∃ x : V → Bool, Ex s (fun _ => some 1) x) hg.aemeasurable ?_
    rw [hmap]
    exact ex_ae hN (fun _ => 1)
  have hset : {ins | (fun j : V => finalOcc d V (fun _ => 1, ins) j) ∈ E}
      =ᵐ[instrMeasure d lam] (fun ins => boxMoves V (fun _ => 1, ins)) ⁻¹' U := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [hae] with ins ⟨x, hx⟩
    have hfo : (fun j : V => finalOcc d V (fun _ => 1, ins) j) = x :=
      funext fun j => ex_finalOcc V ins x hx j
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hU, Set.mem_iUnion, hF, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    rw [hfo]
    exact ⟨fun h => ⟨x, h, hx⟩, fun ⟨y, hy, h⟩ => ex_unique _ _ y x h hx ▸ hy⟩
  rw [measure_congr hset, ← Measure.map_apply hg hUm, hmap]
  exact measure_ex_union hN (fun _ => 1) F

end ArwPoint
