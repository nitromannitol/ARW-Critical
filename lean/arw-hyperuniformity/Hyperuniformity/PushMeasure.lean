/-
`le:undo`, l.459: on each set given by the jump and arrival counts the push is a translation of
the stacks followed by one flip from one to zero, so it multiplies the law by `u_i / s_i`.
-/
import Hyperuniformity.PushSelected
import ArwStacks.ShiftsPreserve
import ArwStacks.RestFlip

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open ArwMonotonicity ArwStacks

namespace ArwLower

lemma measurable_of_countable_index {α β κ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    {c : α → κ} (hc : Measurable c) {g : κ → α → β} (hg : ∀ k, Measurable (g k)) :
    Measurable fun x => g (c x) x := by
  have h : Measurable fun p : κ × α => g p.1 p.2 := measurable_from_prod_countable_right hg
  exact h.comp (hc.prodMk measurable_id)

namespace Sys

variable (S : Sys) (i : S.V)

lemma measurable_fz : Measurable (S.fz i) := by
  have hr : Measurable fun ω : Env S.A => restrictEnv (Finset.univ.erase i) ω := by
    unfold restrictEnv
    fun_prop
  refine measurable_of_countable_index (κ := S.A i)
    (c := fun ω : Env S.A => ω.1 i 1) (by fun_prop)
    (g := fun a ω => S.net.forward i a ω) fun a => ?_
  have hz : Measurable fun ω : Env S.A => (S.net.restrict (Finset.univ.erase i)).zL
      (restrictEnv (Finset.univ.erase i) ω) (S.net.dest i a) :=
    ((AllMeasurable_holds (S.net.restrict (Finset.univ.erase i))).2.2.2.1 _).comp hr
  refine Measurable.of_eval fun k => ?_
  unfold Net.forward Net.ext0
  split_ifs with h
  · exact (measurable_pi_apply _).comp hz
  · exact measurable_const

lemma measurable_dLfz : Measurable fun ω : Env S.A => dL ω.2 (S.fz i ω) := by
  refine Measurable.of_eval fun k => ?_
  have hz : Measurable fun ω : Env S.A => S.fz i ω k :=
    (measurable_pi_apply k).comp (S.measurable_fz i)
  have hb : Measurable fun ω : Env S.A => ω.2 k (S.fz i ω k) :=
    measurable_of_countable_index hz (g := fun m (ω : Env S.A) => ω.2 k m) fun m => by fun_prop
  have h0 : Measurable fun ω : Env S.A => ω.2 k 0 := by fun_prop
  have hif : Measurable fun b : Bool => (if b then (1 : ℤ) else 0) := measurable_of_finite _
  exact (hz.sub (hif.comp hb)).sub (measurable_const.sub (hif.comp h0))

/-- The two counts which fix the translation of the push. -/
private noncomputable def code (ω : Env S.A) : (S.V → ℤ) × (S.V → ℤ) :=
  (dL ω.2 (S.fz i ω) + Pi.single i 1, S.fz i ω)

private lemma measurable_code : Measurable (S.code i) :=
  ((S.measurable_dLfz i).add_const _).prodMk (S.measurable_fz i)

private lemma shift_shift (m n m' n' : S.V → ℤ) (ω : Env S.A) :
    shift m n (shift m' n' ω) = shift (m' + m) (n' + n) ω := by
  refine Prod.ext (funext fun j => funext fun k => ?_) (funext fun j => funext fun k => ?_)
  · simp [shift, add_assoc]
  · simp [shift, shiftBits, add_assoc]

private lemma shift_zero (ω : Env S.A) : shift (0 : S.V → ℤ) 0 ω = ω := by
  refine Prod.ext (funext fun j => funext fun k => ?_) (funext fun j => funext fun k => ?_)
  · simp [shift]
  · simp [shift, shiftBits]

private lemma push_eq (ω : Env S.A) :
    S.push i ω = flipBit i (shift (S.code i ω).1 (S.code i ω).2 ω) := by
  unfold push T code
  rw [S.shift_shift, add_zero]

private lemma flip_flip (ω : Env S.A) : flipBit i (flipBit i ω) = ω := by
  refine Prod.ext rfl (funext fun j => funext fun k => ?_)
  by_cases hj : j = i
  · subst hj
    by_cases hk : k = 0
    · subst hk
      simp [flipBit]
    · simp [flipBit]
  · simp [flipBit]

lemma measurable_flip : Measurable (flipBit (A := S.A) i) := by
  unfold flipBit
  refine measurable_fst.prodMk
    (Measurable.of_eval fun j => Measurable.of_eval fun k => ?_)
  by_cases hj : j = i
  · subst hj
    by_cases hk : k = 0
    · subst hk
      simp only [Function.update_self]
      exact (measurable_of_finite (fun b : Bool => !b)).comp (by fun_prop)
    · simp only [Function.update_self, Function.update_of_ne hk]
      fun_prop
  · simp only [Function.update_of_ne hj]
    fun_prop

lemma measurable_shift (m n : S.V → ℤ) : Measurable (shift (A := S.A) m n) := by
  unfold shift shiftBits
  fun_prop

lemma measurable_push : Measurable (S.push i) := by
  rw [funext (S.push_eq i)]
  exact measurable_of_countable_index (S.measurable_code i)
    (g := fun c ω => flipBit i (shift c.1 c.2 ω))
    fun c => (S.measurable_flip i).comp (S.measurable_shift _ _)

open Classical in
lemma measurableSet_noRet : MeasurableSet {ω : Env S.A | S.NoRet i ω} := by
  have hb : Measurable fun ω : Env S.A => ω.2 i 0 := by fun_prop
  refine (hb (measurableSet_singleton true)).inter ?_
  show MeasurableSet
    {ω : Env S.A | ∀ k a, S.net.head k a = some i → outCount ω (S.fz i ω) k a = 0}
  have ho : ∀ k a, Measurable fun ω : Env S.A => outCount ω (S.fz i ω) k a := by
    intro k a
    have hn : Measurable fun ω : Env S.A => dL ω.2 (S.fz i ω) k :=
      (measurable_pi_apply k).comp (S.measurable_dLfz i)
    refine measurable_of_countable_index hn
      (g := fun m (ω : Env S.A) => ArwStacks.count (ω.1 k) {a} m) fun m => ?_
    have h1 : ∀ l : ℤ, Measurable fun ω : Env S.A =>
        (if ω.1 k l ∈ ({a} : Set (S.A k)) then (1 : ℤ) else 0) := by
      intro l
      have hm : Measurable fun b : S.A k => (if b ∈ ({a} : Set (S.A k)) then (1 : ℤ) else 0) :=
        measurable_of_finite _
      exact hm.comp (by fun_prop)
    unfold ArwStacks.count
    exact (Finset.measurable_sum _ fun l _ => h1 l).sub
      (Finset.measurable_sum _ fun l _ => h1 l)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun a =>
    MeasurableSet.iInter fun _ => ho k a (measurableSet_singleton 0)

/-- The images of the states of `E` whose translation is given by `c`. -/
private def img (c : (S.V → ℤ) × (S.V → ℤ)) (E : Set (Env S.A)) : Set (Env S.A) :=
  flipBit i ⁻¹' (shift (-c.1) (-c.2) ⁻¹' (E ∩ S.code i ⁻¹' {c}))

private lemma measurableSet_img (c) {E : Set (Env S.A)} (hE : MeasurableSet E) :
    MeasurableSet (S.img i c E) :=
  S.measurable_flip i (S.measurable_shift _ _
    (hE.inter (S.measurable_code i (measurableSet_singleton c))))

private lemma push_mem_img {E : Set (Env S.A)} {ω : Env S.A} (hω : ω ∈ E) :
    S.push i ω ∈ S.img i (S.code i ω) E := by
  show shift _ _ (flipBit i (S.push i ω)) ∈ E ∩ S.code i ⁻¹' {S.code i ω}
  rw [S.push_eq, S.flip_flip, S.shift_shift, add_neg_cancel, add_neg_cancel, S.shift_zero]
  exact ⟨hω, rfl⟩

private lemma of_mem_img {c} {E : Set (Env S.A)} {ξ : Env S.A} (hξ : ξ ∈ S.img i c E) :
    ∃ ω ∈ E, S.code i ω = c ∧ S.push i ω = ξ := by
  obtain ⟨hE, hc⟩ := hξ
  refine ⟨_, hE, hc, ?_⟩
  rw [S.push_eq, show S.code i _ = c from hc, S.shift_shift, neg_add_cancel, neg_add_cancel,
    S.shift_zero, S.flip_flip]

/-- One translation and one flip. -/
private lemma lintegral_piece (c) {E : Set (Env S.A)} (hE : MeasurableSet E)
    (h1 : ∀ ω ∈ E, ω.2 i 0 = true) {F : Env S.A → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal ((1 - S.s i) / S.s i) *
        ∫⁻ ω in E ∩ S.code i ⁻¹' {c}, F (S.push i ω) ∂S.net.law (iidBits S.s)
      = ∫⁻ ξ in S.img i c E, F ξ ∂S.net.law (iidBits S.s) := by
  set μ := S.net.law (iidBits S.s) with hμ
  set a := ENNReal.ofReal ((1 - S.s i) / S.s i) with ha
  have hν : Stationary (iidBits S.s) := (BitLawsStationary_holds S.V).1 S.s
  have hsp := (ShiftsPreserve_holds S.net (iidBits S.s) hν).1
  set E' := shift (-c.1) (-c.2) ⁻¹' (E ∩ S.code i ⁻¹' {c}) with hE'
  have hE'm : MeasurableSet E' := S.measurable_shift _ _
    (hE.inter (S.measurable_code i (measurableSet_singleton c)))
  have hback : E ∩ S.code i ⁻¹' {c} = shift c.1 c.2 ⁻¹' E' := by
    ext ω
    rw [hE']
    show _ ↔ shift _ _ (shift c.1 c.2 ω) ∈ E ∩ S.code i ⁻¹' {c}
    rw [S.shift_shift, add_neg_cancel, add_neg_cancel, S.shift_zero]
  have hbit : E' ⊆ {ω | ω.2 i 0 = true} := by
    intro η hη
    have h2 := h1 _ hη.1
    have h3 : S.code i (shift (-c.1) (-c.2) η) = c := hη.2
    have h4 : c.2 i = 0 := by
      rw [← h3]
      exact S.fz_self i _
    simpa [shift, shiftBits, h4] using h2
  have hmove : ∫⁻ ω in E ∩ S.code i ⁻¹' {c}, F (S.push i ω) ∂μ
      = ∫⁻ η in E', F (flipBit i η) ∂μ := by
    have h2 : ∀ ω ∈ E ∩ S.code i ⁻¹' {c},
        F (S.push i ω) = F (flipBit i (shift c.1 c.2 ω)) := fun ω hω => by
      rw [S.push_eq, show S.code i ω = c from hω.2]
    rw [setLIntegral_congr_fun (hE.inter (S.measurable_code i (measurableSet_singleton c))) h2,
      hback]
    exact (hsp c.1 c.2).setLIntegral_comp_preimage hE'm (hF.comp (S.measurable_flip i))
  have hmap : Measure.map (flipBit i) (μ.restrict (flipBit i ⁻¹' E')) = a • μ.restrict E' := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.map_apply (S.measurable_flip i) hB, Measure.smul_apply,
      Measure.restrict_apply (S.measurable_flip i hB), Measure.restrict_apply hB,
      ← Set.preimage_inter, smul_eq_mul]
    exact FlipOneBit_holds S.net S.s (fun j => ⟨S.s_pos j, S.s_lt j⟩) i _ (hB.inter hE'm)
      (Set.inter_subset_right.trans hbit)
  rw [hmove]
  show _ = ∫⁻ ξ in flipBit i ⁻¹' E', F ξ ∂μ
  have h5 : ∫⁻ ξ in flipBit i ⁻¹' E', F ξ ∂μ
      = ∫⁻ ξ in flipBit i ⁻¹' E', (fun η => F (flipBit i η)) (flipBit i ξ) ∂μ :=
    lintegral_congr fun ξ => by simp only [S.flip_flip]
  have h6 : Measurable fun η => F (flipBit i η) := hF.comp (S.measurable_flip i)
  rw [h5, ← lintegral_map h6 (S.measurable_flip i), hmap, lintegral_smul_measure,
    smul_eq_mul]

end Sys

open Sys in
theorem pushMeasure_of (hinv : PushInverse) (hsel : PushSelected) : PushMeasure := by
  intro S i F hF
  set μ := S.net.law (iidBits S.s) with hμ
  set G := S.net.Gev with hG
  set a := ENNReal.ofReal ((1 - S.s i) / S.s i) with ha
  have hGm : MeasurableSet G := (AllMeasurable_holds S.net).2.1
  have hlaw : S.law = (μ G)⁻¹ • μ.restrict G := rfl
  have : IsFiniteMeasure μ := by
    have := ((BitLawsStationary_holds S.V).1 S.s).prob
    rw [hμ]
    unfold Net.law Net.dirLaw
    infer_instance
  -- the almost sure facts, seen on `G` for the unconditioned law
  have toμ : ∀ {P : Env S.A → Prop}, (∀ᵐ ω ∂S.law, P ω) → ∀ᵐ ω ∂μ, ω ∈ G → P ω := by
    intro P h
    rw [hlaw, Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)),
      ae_restrict_iff' hGm] at h
    exact h
  set good : Env S.A → Prop := fun ω => S.NoRet i ω →
    S.net.act i (S.push i ω) = ω ∧ S.push i ω ∈ G with hgood
  have hgae : ∀ᵐ ω ∂μ, ω ∈ G → good ω := by
    refine toμ ?_
    filter_upwards [hinv S i, hsel S i] with ω h1 h2 h3
    exact ⟨(h1 h3.1).2.1, h2 h3⟩
  set N := toMeasurable μ {ω | ¬ (ω ∈ G → good ω)} with hN
  have hN0 : μ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hgae
  set NR := {ω : Env S.A | S.NoRet i ω} with hNR
  have hNRm : MeasurableSet NR := S.measurableSet_noRet i
  set D := (NR ∩ G) \ N with hD
  have hDm : MeasurableSet D := (hNRm.inter hGm).diff (measurableSet_toMeasurable _ _)
  have hDgood : ∀ ω ∈ D, S.net.act i (S.push i ω) = ω ∧ S.push i ω ∈ G := by
    intro ω hω
    have h1 : ω ∈ G → good ω := by
      by_contra h
      exact hω.2 (subset_toMeasurable _ _ h)
    exact h1 hω.1.2 hω.1.1
  have hDbit : ∀ ω ∈ D, ω.2 i 0 = true := fun ω hω => hω.1.1.1
  -- the sum over the pieces
  have hdisj : Pairwise (Function.onFun Disjoint fun c => S.img i c D) := by
    intro c c' hcc
    refine Set.disjoint_left.2 fun ξ h h' => hcc ?_
    obtain ⟨ω, hω, hc, hp⟩ := S.of_mem_img i h
    obtain ⟨ω', hω', hc', hp'⟩ := S.of_mem_img i h'
    have e : ω = ω' := by
      rw [← (hDgood ω hω).1, ← (hDgood ω' hω').1, hp, hp']
    rw [← hc, ← hc', e]
  have hsum : a * ∫⁻ ω in D, F (S.push i ω) ∂μ = ∫⁻ ξ in ⋃ c, S.img i c D, F ξ ∂μ := by
    have h1 : D = ⋃ c, D ∩ S.code i ⁻¹' {c} := by
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion, Set.iUnion_of_singleton,
        Set.preimage_univ, Set.inter_univ]
    have h2 : ∫⁻ ω in D, F (S.push i ω) ∂μ
        = ∑' c, ∫⁻ ω in D ∩ S.code i ⁻¹' {c}, F (S.push i ω) ∂μ := by
      conv_lhs => rw [h1]
      refine lintegral_iUnion (fun c => hDm.inter
        (S.measurable_code i (measurableSet_singleton c))) (fun c c' hcc => ?_) _
      exact Set.disjoint_left.2 fun ω h h' => hcc (h.2.symm.trans h'.2)
    rw [h2, lintegral_iUnion (fun c => S.measurableSet_img i c hDm) hdisj, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun c => S.lintegral_piece i c hDm hDbit hF
  -- the pieces fill the images of the push
  set N' := N ∩ {ω : Env S.A | ω.2 i 0 = true} with hN'
  have hN'm : MeasurableSet N' := by
    have hb : Measurable fun ω : Env S.A => ω.2 i 0 := by fun_prop
    exact (measurableSet_toMeasurable _ _).inter (hb (measurableSet_singleton true))
  have hnull : μ (⋃ c, S.img i c N') = 0 := by
    refine measure_iUnion_null fun c => ?_
    have h1 := S.lintegral_piece i c hN'm (fun ω h => h.2) (F := fun _ => 1) measurable_const
    rw [setLIntegral_one, setLIntegral_one] at h1
    have h2 : μ (N' ∩ S.code i ⁻¹' {c}) = 0 :=
      measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_left) hN0
    rw [← h1, h2, mul_zero]
  have hset : (⋃ c, S.img i c D : Set (Env S.A)) =ᵐ[μ] (S.Pushed i ∩ G : Set (Env S.A)) := by
    have hback := toμ (S.ae_act_selected i)
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (t := ∅) (fun ξ h => ?_) measure_empty
      obtain ⟨c, hc⟩ := Set.mem_iUnion.1 h.1
      obtain ⟨ω, hω, -, hp⟩ := S.of_mem_img i hc
      refine h.2 ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← hp, S.push_bits i ω (hDbit ω hω), ite_eq_left ⟨rfl, rfl⟩]
      · rw [← hp, (hDgood ω hω).1]
        exact hω.1.1
      · rw [← hp, (hDgood ω hω).1]
      · rw [← hp]
        exact (hDgood ω hω).2
    · refine measure_mono_null (t := (⋃ c, S.img i c N') ∪
        {ξ | ¬ (ξ ∈ G → ξ ∈ S.Pushed i → S.net.act i ξ ∈ G)}) (fun ξ h => ?_)
        (measure_union_null hnull (ae_iff.1 hback))
      obtain ⟨⟨hP, hξ⟩, hnot⟩ := h
      by_cases hgb : ξ ∈ G → ξ ∈ S.Pushed i → S.net.act i ξ ∈ G
      swap
      · exact Or.inr hgb
      left
      set ω := S.net.act i ξ with hω
      have hsω : ω ∈ G := hgb hξ hP
      have hnr : S.NoRet i ω := hP.2.1
      have hp : S.push i ω = ξ := hP.2.2
      by_cases hωN : ω ∈ N
      · refine Set.mem_iUnion.2 ⟨S.code i ω, ?_⟩
        rw [← hp]
        exact S.push_mem_img i ⟨hωN, hnr.1⟩
      · refine absurd (Set.mem_iUnion.2 ⟨S.code i ω, ?_⟩) hnot
        rw [← hp]
        exact S.push_mem_img i ⟨⟨hnr, hsω⟩, hωN⟩
  -- the two sides
  have hL : ∫⁻ ω, NR.indicator (fun ω => F (S.push i ω)) ω ∂S.law
      = (μ G)⁻¹ * ∫⁻ ω in D, F (S.push i ω) ∂μ := by
    rw [lintegral_indicator hNRm, hlaw, Measure.restrict_smul, lintegral_smul_measure,
      Measure.restrict_restrict' hGm, smul_eq_mul]
    congr 1
    refine setLIntegral_congr ?_
    exact (sdiff_null_ae_eq_self hN0).symm
  have hR : ∫⁻ ω in S.Pushed i, F ω ∂S.law
      = (μ G)⁻¹ * ∫⁻ ξ in ⋃ c, S.img i c D, F ξ ∂μ := by
    rw [hlaw, Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict' hGm,
      smul_eq_mul, setLIntegral_congr hset]
  show a * ∫⁻ ω, NR.indicator (fun ω => F (S.push i ω)) ω ∂S.law = _
  rw [hL, hR, ← hsum]
  ring

theorem pieceU4_holds : PieceU4 := fun _ _ hinv hsel => pushMeasure_of hinv hsel

end ArwLower
