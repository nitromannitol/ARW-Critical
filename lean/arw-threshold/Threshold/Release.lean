/-
`ReleasePiece` from the statements of `Threshold.ReleaseCut`.
-/
import Threshold.ReleaseReturn
import ArwDensity.BoxPush

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

theorem ReleasePiece_of_parts (hRun : ReleaseRun) (hSec : ReleaseSecond) (hStack : ReleaseStack)
    (hW : WeakRunPiece) (hWM : WeakMeasurablePiece) : ReleasePiece := by
  classical
  intro hM hLA hBS hGood hFresh d lam ρ hd hlam hρ K v hv
  have := (hM d lam ρ hd hlam hρ).1
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set μ := law d lam ρ with hμ
  set ν := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  set th := thr K {v} with hth
  have hthr : ∀ x, 1 ≤ th x := hW.1 d K {v}
  have hgood : ∀ᵐ ω ∂μ, Good ω := hGood d lam ρ hd hlam hρ
  set V : Set (Env d) := {ω | v ∈ visK K ω} with hV
  have hVm : MeasurableSet V := hWM.2.2.1 hM d hd K v
  have hfin : ∀ x o, MeasurableSet {ω : Env d | final th ω x = o} :=
    fun x o => hWM.1 hM hLA d hd th hthr x o
  set letter : Env d → Instr d := fun ω => ω.2 v ((stabList th ω).count v) with hletter
  have hcount : Measurable fun ω : Env d => (stabList th ω).count v :=
    hWM.2.1 hM hLA d hd th hthr v
  have hlm : ∀ i : Instr d, MeasurableSet {ω : Env d | letter ω = i} := by
    intro i
    have e : {ω : Env d | letter ω = i}
        = ⋃ n : ℕ, {ω | (stabList th ω).count v = n} ∩ {ω | ω.2 v n = i} := by
      ext ω
      simp [hletter]
    rw [e]
    refine MeasurableSet.iUnion fun n => (hcount (measurableSet_singleton n)).inter ?_
    exact (measurableSet_singleton i).preimage
      ((measurable_pi_apply n).comp ((measurable_pi_apply v).comp measurable_snd))
  have hcoord : ∀ i : Instr d, MeasurableSet {a : ℕ → Instr d | a 0 = i} :=
    fun i => (measurableSet_singleton i).preimage (measurable_pi_apply 0)
  have hcoord : ∀ i : Instr d, MeasurableSet {a : ℕ → Instr d | a 0 = i} :=
    fun i => (measurableSet_singleton i).preimage (measurable_pi_apply 0)
  have hfirst : ∀ i : Instr d, Pr d lam ρ (V ∩ {ω | letter ω = i})
      = Pr d lam ρ V * ν.real {a | a 0 = i} :=
    release_first hW hM hLA hBS hGood hFresh hd hlam hρ hv
  set r : ℝ := 1 / (2 * d) + (1 - 1 / (2 * d)) * (uOf lam / (2 * d)) with hr
  have hret : ∀ p : Fin d × Bool, nbr v p ∈ K → Pr d lam ρ (releaseReturnSet K v p)
      = uOf lam / (2 * d) * (Pr d lam ρ V * (uOf lam / (2 * d))
        + Pr d lam ρ (V ∩ {ω | final th ω (nbr v p) = none}) * (r - uOf lam / (2 * d))) :=
    release_return hStack hW hWM hM hLA hBS hGood hFresh hd hlam hρ hv
  -- a sleep after the return
  set T : Set (Env d) := {ω | v ∈ visK K ω ∧ final (thr K ∅) ω v = none} with hT
  set Pin : Finset (Fin d × Bool) := Finset.univ.filter fun p => nbr v p ∈ K with hPin
  set Pout : Finset (Fin d × Bool) := Finset.univ.filter fun p => nbr v p ∉ K with hPout
  have hsecond : ∀ p ∈ Pin, ∃ F : Set (Env d), MeasurableSet F ∧
      Pr d lam ρ F = Pr d lam ρ (releaseReturnSet K v p) * sOf lam ∧
      ∀ᵐ ω ∂μ, ω ∈ F → ω ∈ T ∧ letter ω = some p := by
    intro p hp
    have hpK : nbr v p ∈ K := (Finset.mem_filter.1 hp).2
    obtain ⟨B, hBm, hBread, hBdis, hBcov, hBsub⟩ := hSec hM hLA hBS d hd K v p hv hpK
    let A : Set (Site d → ℕ → Instr d) := {a | a v ∈ {b : ℕ → Instr d | b 0 = none}}
    have hAm : MeasurableSet A := (hcoord none).preimage (measurable_pi_apply v)
    have hdis : Pairwise (Function.onFun (AEDisjoint μ) B) := by
      intro g g' hg
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hgood] with ω hω h
      exact hg (hBdis g g' ω hω h.1 h.2)
    refine ⟨⋃ g, B g ∩ {ω | (fun x j => ω.2 x (relHeights K g x + j)) ∈ A}, ?_, ?_, ?_⟩
    · refine MeasurableSet.iUnion fun g => (hBm g).inter (hAm.preimage ?_)
      exact Measurable.of_eval fun x => Measurable.of_eval fun j =>
        (measurable_pi_apply (relHeights K g x + j)).comp
          ((measurable_pi_apply x).comp measurable_snd)
    · have h := release_fresh_union hFresh hd hlam hρ (fun g => relHeights K g) B A hBm hAm
        hBread hdis
      rw [h, release_stacksLaw_one lam hd hlam v _ (hcoord none), (hStack d lam hd hlam p).2.1]
      congr 1
      refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
      filter_upwards [hgood] with ω hω
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨g, hg⟩ => (hBsub g ω hω hg).1, fun h => hBcov ω hω h⟩
    · filter_upwards [hgood] with ω hω h
      obtain ⟨g, hg, hA⟩ := Set.mem_iUnion.1 h
      have hsub := hBsub g ω hω hg
      have hsl : ω.2 v (g ⟨v, hv⟩) = none := by
        simpa [A, relHeights, hv] using hA
      exact ⟨⟨hsub.1.1, hsub.2 hsl⟩, hsub.1.2.1⟩
  choose! F hFm hFp hFsub using hsecond
  -- the sleeper at `v`
  have hTlow : Pr d lam ρ V * sOf lam
      + ∑ p ∈ Pin, Pr d lam ρ (releaseReturnSet K v p) * sOf lam ≤ Pr d lam ρ T := by
    have h0 : Pr d lam ρ (V ∩ {ω | letter ω = none}) = Pr d lam ρ V * sOf lam := by
      rcases isEmpty_or_nonempty (Fin d × Bool) with h | ⟨⟨q⟩⟩
      · exact (h.false (⟨0, hd⟩, true)).elim
      · rw [hfirst none, (hStack d lam hd hlam q).2.1]
    have hdis : Pairwise (Function.onFun (AEDisjoint μ)
        fun o : Option Pin => o.elim (V ∩ {ω | letter ω = none}) fun p => F p.1) := by
      intro a b hab
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      have hall : ∀ᵐ ω ∂μ, ∀ p ∈ Pin, ω ∈ F p → ω ∈ T ∧ letter ω = some p :=
        (Filter.eventually_all_finset Pin).2 hFsub
      filter_upwards [hall] with ω hω h
      have key : ∀ o : Option Pin,
          ω ∈ (o.elim (V ∩ {ω | letter ω = none}) fun p => F p.1) →
            letter ω = o.map Subtype.val := by
        rintro (_ | p) ho
        · exact ho.2
        · exact (hω p.1 p.2 ho).2
      have e := (key a h.1).symm.trans (key b h.2)
      exact hab (Option.map_injective Subtype.val_injective e)
    have hsum : Pr d lam ρ
          (⋃ o : Option Pin, o.elim (V ∩ {ω | letter ω = none}) fun p => F p.1)
        = Pr d lam ρ (V ∩ {ω | letter ω = none}) + ∑ p ∈ Pin, Pr d lam ρ (F p) := by
      unfold Pr Measure.real
      rw [measure_iUnion₀ hdis, tsum_fintype, Fintype.sum_option,
        ENNReal.toReal_add (measure_ne_top _ _)
          (ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top _ _),
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      · exact congrArg _ (Finset.sum_coe_sort Pin fun p => (law d lam ρ (F p)).toReal)
      · rintro (_ | p)
        · exact (hVm.inter (hlm none)).nullMeasurableSet
        · exact (hFm p.1 p.2).nullMeasurableSet
    rw [← h0, ← Finset.sum_congr rfl hFp, ← hsum]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hall : ∀ᵐ ω ∂μ, ∀ p ∈ Pin, ω ∈ F p → ω ∈ T ∧ letter ω = some p :=
      (Filter.eventually_all_finset Pin).2 hFsub
    filter_upwards [hall, hgood] with ω hω hg h
    obtain ⟨o, ho⟩ := Set.mem_iUnion.1 h
    rcases o with _ | p
    · exact ⟨ho.1, (hRun hLA hBS d hd K ω v hg hv ho.1).1 ho.2⟩
    · exact (hω p.1 p.2 ho).1
  -- the jumps out of `K`
  have hout : ∑ p ∈ Pout, Pr d lam ρ V * (uOf lam / (2 * d)) ≤ ∫ ω, (outK K ω v : ℝ) ∂μ := by
    have hom : Measurable fun ω : Env d => outK K ω v := hWM.2.2.2 hM hLA d hd K v
    have hint : Integrable (fun ω : Env d => (outK K ω v : ℝ)) μ := by
      refine Integrable.of_bound
        ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hom).aestronglyMeasurable
        (K.card : ℝ) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_natCast]
      exact_mod_cast hW.2.2.2.2.2.2.2.2 d K ω v
    have h1 : ∑ p ∈ Pout, Pr d lam ρ (V ∩ {ω | letter ω = some p})
        = Pr d lam ρ (⋃ p ∈ Pout, V ∩ {ω | letter ω = some p}) := by
      refine (measureReal_biUnion_finset ?_ fun p _ => hVm.inter (hlm _)).symm
      intro p _ p' _ hpp
      refine Set.disjoint_left.2 fun ω h h' => hpp ?_
      exact Option.some_injective _ (h.2.symm.trans h'.2)
    have h2 : Pr d lam ρ (⋃ p ∈ Pout, V ∩ {ω | letter ω = some p})
        ≤ μ.real {ω | (1 : ℝ) ≤ outK K ω v} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hgood] with ω hg h
      obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 h
      have := (hRun hLA hBS d hd K ω v hg hv h.1).2 p h.2 (Finset.mem_filter.1 hp).2
      show (1 : ℝ) ≤ outK K ω v
      exact_mod_cast this
    have h3 := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (α := ℝ) (outK K ω v)) hint 1
    rw [one_mul] at h3
    refine le_trans (le_of_eq ?_) (h2.trans h3)
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hfirst (some p), (hStack d lam hd hlam p).2.2.1]
  -- the integral
  have hN : allNbrsK K v = Pin.image (nbr v) := by
    ext w
    simp only [allNbrsK, hPin, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, p, rfl⟩
      exact ⟨p, h, rfl⟩
    · rintro ⟨p, h, rfl⟩
      exact ⟨h, p, rfl⟩
  have hNc : (allNbrsK K v).card = Pin.card := by
    rw [hN, Finset.card_image_of_injective _ (nbr_injective v)]
  have hcard : (Pout.card : ℝ) = 2 * d - Pin.card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p => nbr v p ∈ K)
    rw [← hPin, ← hPout, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool] at h
    have h' : (Pin.card : ℝ) + Pout.card = d * 2 := by exact_mod_cast h
    linarith
  have hnum : ∀ ω : Env d,
      (((allNbrsK K v).filter fun w => final th ω w = none).card : ℝ)
        = ∑ p ∈ Pin, {ω : Env d | final th ω (nbr v p) = none}.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [hN, Finset.filter_image,
      Finset.card_image_of_injective _ (nbr_injective v), Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun p _ => by simp [Set.indicator_apply]
  have hInt : ∫ ω in V, (sOf lam + uOf lam * (2 * d - (allNbrsK K v).card) / (2 * d)
        + sOf lam * uOf lam / (2 * d) ^ 2 * (uOf lam * (allNbrsK K v).card
          + (1 - uOf lam / (2 * d)) *
            (((allNbrsK K v).filter fun w => final th ω w = none).card : ℝ))) ∂μ
      = Pr d lam ρ V * (sOf lam + uOf lam * (2 * d - Pin.card) / (2 * d)
          + sOf lam * uOf lam / (2 * d) ^ 2 * (uOf lam * Pin.card))
        + sOf lam * uOf lam / (2 * d) ^ 2 * (1 - uOf lam / (2 * d))
          * ∑ p ∈ Pin, Pr d lam ρ (V ∩ {ω | final th ω (nbr v p) = none}) := by
    have hi : ∀ p ∈ Pin, Integrable
        ({ω : Env d | final th ω (nbr v p) = none}.indicator fun _ => (1 : ℝ))
        (μ.restrict V) := fun p _ => (integrable_const _).indicator (hfin _ _)
    have e : ∀ ω : Env d, sOf lam + uOf lam * (2 * d - (allNbrsK K v).card) / (2 * d)
          + sOf lam * uOf lam / (2 * d) ^ 2 * (uOf lam * (allNbrsK K v).card
            + (1 - uOf lam / (2 * d)) *
              (((allNbrsK K v).filter fun w => final th ω w = none).card : ℝ))
        = (sOf lam + uOf lam * (2 * d - Pin.card) / (2 * d)
            + sOf lam * uOf lam / (2 * d) ^ 2 * (uOf lam * Pin.card))
          + sOf lam * uOf lam / (2 * d) ^ 2 * (1 - uOf lam / (2 * d))
            * ∑ p ∈ Pin,
              {ω : Env d | final th ω (nbr v p) = none}.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      rw [hnum ω, hNc]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add (integrable_const _)
        ((integrable_finsetSum _ hi).const_mul _), integral_const, integral_const_mul,
      integral_finsetSum _ hi, measureReal_restrict_apply_univ, smul_eq_mul]
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_indicator_const _ (hfin _ _), measureReal_restrict_apply (hfin _ _),
      smul_eq_mul, mul_one, Set.inter_comm]
    rfl
  -- conclusion
  refine le_trans (le_of_eq hInt) (le_trans ?_ (add_le_add hTlow hout))
  have hsum : ∑ p ∈ Pin, Pr d lam ρ (releaseReturnSet K v p) * sOf lam
      = Pin.card * (sOf lam * (uOf lam / (2 * d)) * (Pr d lam ρ V * (uOf lam / (2 * d))))
        + sOf lam * (uOf lam / (2 * d)) * (r - uOf lam / (2 * d))
          * ∑ p ∈ Pin, Pr d lam ρ (V ∩ {ω | final th ω (nbr v p) = none}) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hret p (Finset.mem_filter.1 hp).2]
    ring
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, hr]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine le_of_eq ?_
  field_simp
  ring

end ArwThreshold
