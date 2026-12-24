/-
Changing the present bit of one site from one to zero multiplies the mass of an event by the ratio
of the two weights of the bit.
-/
import ArwStacks.ChainLaw

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma update_preserving (μ : Measure Bool) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : Bool × (ℤ → Bool) => Function.update q.2 0 q.1)
      (μ.prod (Measure.infinitePi fun _ : ℤ => μ)) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun q : Bool × (ℤ → Bool) => Function.update q.2 0 q.1 := by
    refine Measurable.of_eval fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  have h1 : (fun q : Bool × (ℤ → Bool) => Function.update q.2 0 q.1) ⁻¹' Set.pi s t
      = (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi (s.erase 0 : Finset ℤ) t := by
    ext ⟨a, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun k hk => by simpa [Function.update_of_ne hk.1] using h k hk.2⟩
      split_ifs with h0
      exacts [by simpa using h 0 h0, Set.mem_univ a]
    · rintro ⟨h0, h2⟩ k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [ite_eq_left hk] at h0
        simpa using h0
      · simpa [Function.update_of_ne hk0] using h2 k ⟨hk0, hk⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => ht k)]
  split_ifs with h0
  · exact Finset.mul_prod_erase s (fun k => μ (t k)) h0
  · rw [Finset.erase_eq_of_notMem h0, measure_univ, one_mul]

/-- Set the present bit of the site `i` to `b`. -/
private def redraw {V : Type u} [DecidableEq V] {A : V → Type v} (i : V) (b : Bool)
    (ω : Env A) : Env A :=
  (ω.1, Function.update ω.2 i (Function.update (ω.2 i) 0 b))

omit [(i : V) → Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma redraw_preserving (net : Net V A) (s : V → ℝ) (i : V) :
    MeasurePreserving (fun q : Bool × Env A => redraw i q.1 q.2)
      ((coin (s i)).toMeasure.prod (net.law (iidBits s))) (net.law (iidBits s)) := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have h : MeasurePreserving
      (fun q : Bool × Bits V => Function.update q.2 i (Function.update (q.2 i) 0 q.1))
      ((coin (s i)).toMeasure.prod (iidBits s)) (iidBits s) :=
    Chain.site_preserving (fun j => Measure.infinitePi fun _ : ℤ => (coin (s j)).toMeasure)
      (coin (s i)).toMeasure i _ (update_preserving (coin (s i)).toMeasure)
  have : IsProbabilityMeasure (iidBits s) := by unfold iidBits; infer_instance
  set κ := (coin (s i)).toMeasure
  have h1 := (measurePreserving_prodAssoc κ net.dirLaw (iidBits s)).symm _
  have h2 := (Measure.measurePreserving_swap (μ := κ) (ν := net.dirLaw)).prod
    (MeasurePreserving.id (iidBits s))
  have h3 := measurePreserving_prodAssoc net.dirLaw κ (iidBits s)
  have h4 := (MeasurePreserving.id net.dirLaw).prod h
  exact h4.comp (h3.comp (h2.comp h1))

omit [(i : V) → Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private lemma law_redraw (net : Net V A) (s : V → ℝ) (i : V) (E : Set (Env A))
    (hE : MeasurableSet E) :
    net.law (iidBits s) E
      = net.law (iidBits s) (redraw i true ⁻¹' E) * (coin (s i)).toMeasure {true}
        + net.law (iidBits s) (redraw i false ⁻¹' E) * (coin (s i)).toMeasure {false} := by
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (iidBits s) := by unfold iidBits; infer_instance
  have : IsProbabilityMeasure (net.law (iidBits s)) := by unfold Net.law; infer_instance
  have h := redraw_preserving net s i
  conv_lhs => rw [← h.measure_preimage hE.nullMeasurableSet, Measure.prod_apply (h.measurable hE),
    lintegral_fintype, Fintype.sum_bool]
  rfl

omit [(i : V) → Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem FlipOneBit_holds (net : Net V A) : FlipOneBit net := by
  intro s hs i E hE hsub
  have hs0 : 0 < s i := (hs i).1
  have hs1 : s i < 1 := (hs i).2
  have hflip : Measurable (flipBit (A := A) i) := by
    have hb : Measurable fun ω : Env A => !(ω.2 i 0) :=
      (measurable_of_finite (!·)).comp
        ((measurable_pi_apply 0).comp ((measurable_pi_apply i).comp measurable_snd))
    exact (redraw_preserving net s i).measurable.comp (hb.prodMk measurable_id)
  have hbit : ∀ (b : Bool) (ω : Env A), (redraw i b ω).2 i 0 = b := fun b ω => by
    simp [redraw]
  have h1 : redraw i false ⁻¹' E = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω h => ?_
    have := hsub h
    rw [Set.mem_ofPred_eq, hbit] at this
    exact Bool.false_ne_true this
  have h2 : redraw i true ⁻¹' (flipBit i ⁻¹' E) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω h => ?_
    have := hsub h
    simp [flipBit, redraw] at this
  have h3 : redraw i false ⁻¹' (flipBit i ⁻¹' E) = redraw i true ⁻¹' E := by
    ext ω
    have : flipBit i (redraw i false ω) = redraw i true ω := by
      simp [flipBit, redraw]
    simp only [Set.mem_preimage, this]
  have ht : (coin (s i)).toMeasure {true} = ENNReal.ofReal (s i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact min_eq_left (ENNReal.ofReal_le_one.2 hs1.le)
  have hf : (coin (s i)).toMeasure {false} = ENNReal.ofReal (1 - s i) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.ofReal_sub _ hs0.le, ENNReal.ofReal_one]
    exact congrArg (fun t => 1 - t) (min_eq_left (ENNReal.ofReal_le_one.2 hs1.le))
  rw [law_redraw net s i _ (hflip hE), law_redraw net s i E hE, h1, h2, h3, ht, hf]
  simp only [measure_empty, zero_mul, zero_add, add_zero]
  rw [mul_comm (net.law _ _) (ENNReal.ofReal (s i)), ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith) hs0.le), div_mul_cancel₀ _ hs0.ne', mul_comm]

end ArwStacks
