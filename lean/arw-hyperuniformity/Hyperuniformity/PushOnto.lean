/-
`le:undo`, l.459-463: the image of the push is everything with `i` empty. The push multiplies the
law of the states with no return by `u_i / s_i`, and by the forced identity the states with `i`
empty have at most that mass.
-/
import Hyperuniformity.PushMeasure

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (i : S.V)

lemma measurable_dLof {y : Env S.A → S.V → ℤ} (hy : Measurable y) :
    Measurable fun ω : Env S.A => dL ω.2 (y ω) := by
  refine Measurable.of_eval fun k => ?_
  have hz : Measurable fun ω : Env S.A => y ω k := (measurable_pi_apply k).comp hy
  have hb : Measurable fun ω : Env S.A => ω.2 k (y ω k) :=
    measurable_of_countable_index hz (g := fun m (ω : Env S.A) => ω.2 k m) fun m => by fun_prop
  have h0 : Measurable fun ω : Env S.A => ω.2 k 0 := by fun_prop
  have hif : Measurable fun b : Bool => (if b then (1 : ℤ) else 0) := measurable_of_finite _
  exact (hz.sub (hif.comp hb)).sub (measurable_const.sub (hif.comp h0))

lemma measurable_backward : Measurable (S.net.backward i) := by
  have hr : Measurable fun ω : Env S.A => restrictEnv (Finset.univ.erase i) ω := by
    unfold restrictEnv
    fun_prop
  refine measurable_of_countable_index (κ := S.A i)
    (c := fun ω : Env S.A => ω.1 i 0) (by fun_prop)
    (g := fun a ω => Net.ext0 i ((S.net.restrict (Finset.univ.erase i)).zL
      (restrictEnv (Finset.univ.erase i) ω) (-(S.net.dest i a)))) fun a => ?_
  have hz : Measurable fun ω : Env S.A => (S.net.restrict (Finset.univ.erase i)).zL
      (restrictEnv (Finset.univ.erase i) ω) (-(S.net.dest i a)) :=
    ((AllMeasurable_holds (S.net.restrict (Finset.univ.erase i))).2.2.2.1 _).comp hr
  refine Measurable.of_eval fun k => ?_
  unfold Net.ext0
  split_ifs with h
  · exact (measurable_pi_apply _).comp hz
  · exact measurable_const

lemma measurable_act : Measurable (S.net.act i) := by
  have hy := S.measurable_backward i
  exact measurable_of_countable_index ((S.measurable_dLof hy).prodMk hy)
    (g := fun c ω => flipBit i (shift (-(Pi.single i 1)) 0 (shift c.1 c.2 ω)))
    fun c => (S.measurable_flip i).comp ((S.measurable_shift _ _).comp (S.measurable_shift _ _))

private lemma measurableSet_eq_countable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β] {f g : α → β} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x | f x = g x} := by
  have h : {x | f x = g x} = ⋃ b, f ⁻¹' {b} ∩ g ⁻¹' {b} := by
    ext x
    simp [eq_comm]
  rw [h]
  exact MeasurableSet.iUnion fun b =>
    (hf (measurableSet_singleton b)).inter (hg (measurableSet_singleton b))

private lemma measurableSet_fixed {f : Env S.A → Env S.A} (hf : Measurable f) :
    MeasurableSet {ω | f ω = ω} := by
  have h : {ω | f ω = ω} = (⋂ j, ⋂ k, {ω | (f ω).1 j k = ω.1 j k}) ∩
      ⋂ j, ⋂ k, {ω | (f ω).2 j k = ω.2 j k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.ext_iff, funext_iff]
  rw [h]
  refine (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => ?_).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => ?_)
  · have h1 : Measurable fun ω : Env S.A => ω.1 j k := by fun_prop
    exact measurableSet_eq_countable (h1.comp hf) h1
  · have h1 : Measurable fun ω : Env S.A => ω.2 j k := by fun_prop
    exact measurableSet_eq_countable (h1.comp hf) h1

private lemma measurableSet_pushed : MeasurableSet (S.Pushed i) := by
  have hb : Measurable fun ω : Env S.A => ω.2 i 0 := by fun_prop
  exact (hb (measurableSet_singleton false)).inter
    ((S.measurable_act i (S.measurableSet_noRet i)).inter
      (S.measurableSet_fixed ((S.measurable_push i).comp (S.measurable_act i))))

/-- The states with `i` empty have at most `u_i / s_i` times the mass of the states with no
return. -/
private lemma law_emptyBit_le (hfo : ForcedIdentity) :
    S.law {ω | ω.2 i 0 = false}
      ≤ ENNReal.ofReal ((1 - S.s i) / S.s i) * S.law {ω | S.NoRet i ω} := by
  classical
  set a := ENNReal.ofReal ((1 - S.s i) / S.s i) with ha
  set F := Finset.univ.filter fun η : S.V → Bool => η i = false with hF
  set E : (S.V → Bool) → Set (Env S.A) :=
    fun η => {ω | ∀ k, k ≠ i → ω.2 k (S.fz i ω k) = η k} with hE
  have hEm : ∀ η, MeasurableSet (E η) := by
    intro η
    have h : ∀ k, Measurable fun ω : Env S.A => ω.2 k (S.fz i ω k) := fun k =>
      measurable_of_countable_index ((measurable_pi_apply k).comp (S.measurable_fz i))
        (g := fun m (ω : Env S.A) => ω.2 k m) fun m => by fun_prop
    simp only [hE, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      h k (measurableSet_singleton (η k))
  have hdisj : Set.PairwiseDisjoint (F : Set (S.V → Bool))
      fun η => {ω | S.NoRet i ω} ∩ E η := by
    intro η hη η' hη' hne
    refine Set.disjoint_left.2 fun ω h h' => hne (funext fun k => ?_)
    by_cases hk : k = i
    · have h1 : η i = false := (Finset.mem_filter.1 hη).2
      have h2 : η' i = false := (Finset.mem_filter.1 hη').2
      rw [hk, h1, h2]
    · exact (h.2 k hk).symm.trans (h'.2 k hk)
  have hcover : {ω : Env S.A | ω.2 i 0 = false} ⊆ ⋃ η ∈ F, {ω | bits0 ω = η} := by
    intro ω hω
    exact Set.mem_biUnion (x := bits0 ω) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hω⟩) rfl
  have hone : ∀ η ∈ F, S.law {ω | bits0 ω = η} ≤ a * S.law ({ω | S.NoRet i ω} ∩ E η) := by
    intro η hη
    rw [hfo S i η (Finset.mem_filter.1 hη).2]
    refine mul_le_mul_right (measure_mono fun ω hω => ?_) a
    obtain ⟨hbit, hag, -, hret, -⟩ := hω
    exact ⟨⟨hbit, hret⟩, hag⟩
  calc S.law {ω | ω.2 i 0 = false}
      ≤ ∑ η ∈ F, S.law {ω | bits0 ω = η} :=
        (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ η ∈ F, a * S.law ({ω | S.NoRet i ω} ∩ E η) := Finset.sum_le_sum hone
    _ = a * S.law (⋃ η ∈ F, {ω | S.NoRet i ω} ∩ E η) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj
          fun η _ => (S.measurableSet_noRet i).inter (hEm η)]
    _ ≤ a * S.law {ω | S.NoRet i ω} :=
        mul_le_mul_right (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)) a

end Sys

open Sys in
theorem pushOnto_of (hmea : PushMeasure) (hfo : ForcedIdentity) : PushOnto := by
  intro S i
  have : IsFiniteMeasure S.law := by
    have := ((BitLawsStationary_holds S.V).1 S.s).prob
    have : IsFiniteMeasure (S.net.law (iidBits S.s)) := by
      unfold Net.law Net.dirLaw
      infer_instance
    unfold Sys.law Net.lawG
    infer_instance
  have hsub : S.Pushed i ⊆ {ω | ω.2 i 0 = false} := fun ω hω => hω.1
  have hmass : ENNReal.ofReal ((1 - S.s i) / S.s i) * S.law {ω | S.NoRet i ω}
      = S.law (S.Pushed i) := by
    have h := hmea S i (fun _ => 1) measurable_const
    rwa [lintegral_indicator_const (S.measurableSet_noRet i), one_mul, setLIntegral_one] at h
  have h0 : S.law ({ω | ω.2 i 0 = false} \ S.Pushed i) = 0 := by
    rw [measure_sdiff hsub (S.measurableSet_pushed i).nullMeasurableSet (measure_ne_top _ _),
      tsub_eq_zero_iff_le, ← hmass]
    exact S.law_emptyBit_le i hfo
  refine ae_iff.2 (measure_mono_null (fun ω hω => ?_) h0)
  exact Classical.not_imp.1 hω

theorem pieceU5_holds : PieceU5 := fun _ _ _ hmea hfo => pushOnto_of hmea hfo

end ArwLower
