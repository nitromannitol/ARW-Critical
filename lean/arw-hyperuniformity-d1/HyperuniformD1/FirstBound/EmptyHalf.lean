import HyperuniformD1.FirstBound.BackArrow
import HyperuniformD1.FirstBound.TreeMarginal
import HyperuniformD1.Common.Responses

/-!
Having no terminal sleeper in the right half is rare.

The terminal bits under the tree law are the bits at time zero under the law conditioned on the
reverse test (the inverse map). That test is increasing in the bits at time zero, which are
independent of everything else, so the terminal bits dominate independent ones.
-/

open MeasureTheory ProbabilityTheory ArwStacks
open scoped ENNReal

namespace ArwHyper
namespace P1_EmptyHalfAux

open P1_BackArrowAux

variable {n : ℕ}

/-- The bits with those at time zero on `H` put to zero. -/
def clear (H : Finset (Fin n)) (b : Bits (Fin n)) : Bits (Fin n) :=
  fun i k => if k = 0 ∧ i ∈ H then false else b i k

/-- The reverse test is increasing in the bits at time zero. -/
lemma gev_mono (e : Dirs fun _ : Fin n => Bool) (H : Finset (Fin n)) (b : Bits (Fin n))
    (h : (e, clear H b) ∈ (lineZ n).Gev) : (e, b) ∈ (lineZ n).Gev := by
  intro w hw
  obtain ⟨j, hj⟩ := h w hw
  refine ⟨j, lt_of_le_of_lt (neg_le_neg ?_) hj⟩
  refine Least.arr_mono (lineZ n) e (fun i => ?_) j
  simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
  by_cases h0 : w i = 0
  · simp [h0]
  · have h1 : clear H b i (-(w i : ℤ)) = b i (-(w i : ℤ)) := by
      unfold clear
      rw [ite_eq_right]
      omega
    have h2 : clear H b i 0 = true → b i 0 = true := by
      unfold clear
      split_ifs with hc
      · simp
      · exact id
    rw [h1]
    by_cases hc : clear H b i 0 = true
    · rw [ite_eq_left hc, ite_eq_left (h2 hc)]
    · rw [ite_eq_right hc]
      split_ifs <;> omega

lemma coords_indep (p : ℝ) : iIndepFun (fun (q : Fin n × ℤ) (b : Bits (Fin n)) => b q.1 q.2)
    (iidBits fun _ : Fin n => p) := by
  have h : iIndepFun (fun (q : (_ : Fin n) × ℤ) (b : Bits (Fin n)) => b q.1 q.2)
      (iidBits fun _ : Fin n => p) :=
    iIndepFun_uncurry_infinitePi (X := fun _ _ x => x) (fun _ _ => (coin p).toMeasure)
      (fun _ _ => measurable_id)
  exact h.precomp (g := fun q : Fin n × ℤ => (⟨q.1, q.2⟩ : (_ : Fin n) × ℤ))
    (fun a b hab => by
      obtain ⟨h1, h2⟩ := Sigma.mk.inj hab
      exact Prod.ext h1 (eq_of_heq h2))

lemma one_coord (lam : ℝ) (hlam : 0 < lam) (i : Fin n) :
    bits n lam {b | b i 0 = false} = ENNReal.ofReal (1 / (1 + lam)) := by
  have h1 : MeasurePreserving (fun b : Bits (Fin n) => b i) (bits n lam)
      (Measure.infinitePi fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure) :=
    measurePreserving_eval_infinitePi
      (fun _ : Fin n => Measure.infinitePi fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure) i
  have h2 : MeasurePreserving (fun c : ℤ → Bool => c 0)
      (Measure.infinitePi fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure)
      (coin (lam / (1 + lam))).toMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure) 0
  have h := (h2.comp h1).measure_preimage (s := {false})
    (measurableSet_singleton false).nullMeasurableSet
  refine Eq.trans h ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false)]
  have hs : lam / (1 + lam) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h0 : 0 ≤ lam / (1 + lam) := by positivity
  change 1 - min (ENNReal.ofReal (lam / (1 + lam))) 1 = _
  rw [min_eq_left (ENNReal.ofReal_le_one.2 hs), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ h0]
  congr 1
  field_simp
  ring

lemma meas_of_bits {α : Type*} [MeasurableSpace α] (f : α → Bits (Fin n))
    (h : ∀ i k, Measurable fun a => f a i k) : Measurable f :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 (h i)

/-- For fixed directions, zeros at time zero on `H` and the reverse test are negatively
correlated. -/
lemma section_le (lam : ℝ) (hlam : 0 < lam) (e : Dirs fun _ : Fin n => Bool)
    (H : Finset (Fin n)) :
    bits n lam (Prod.mk e ⁻¹' ((lineZ n).Gev ∩ {ω | ∀ i ∈ H, ω.2 i 0 = false}))
      ≤ ENNReal.ofReal (1 / (1 + lam)) ^ H.card
        * bits n lam (Prod.mk e ⁻¹' (lineZ n).Gev) := by
  set T : Finset (Fin n × ℤ) := H.image fun i => (i, 0) with hT
  set S : Set (Bits (Fin n)) := {b | ∀ i ∈ H, b i 0 = false} with hS
  set G : Set (Bits (Fin n)) := Prod.mk e ⁻¹' (lineZ n).Gev with hG
  have hGm : MeasurableSet G :=
    measurable_prodMk_left (AllMeasurable_holds (net := lineZ n)).2.1
  have heq : Prod.mk e ⁻¹' ((lineZ n).Gev ∩ {ω | ∀ i ∈ H, ω.2 i 0 = false})
      = S ∩ clear H ⁻¹' G := by
    ext b
    have hcl : b ∈ S → clear H b = b := by
      intro hb
      funext i k
      unfold clear
      split_ifs with h
      · rw [h.1, hb i h.2]
      · rfl
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      change clear H b ∈ G
      rw [hcl h2]
      exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      change clear H b ∈ G at h2
      rw [hcl h1] at h2
      exact h2
  have hsub : clear H ⁻¹' G ⊆ G := fun b hb => gev_mono e H b hb
  let m : Fin n × ℤ → MeasurableSpace (Bits (Fin n)) := fun q =>
    MeasurableSpace.comap (fun b : Bits (Fin n) => b q.1 q.2) inferInstance
  have hmeas : ∀ q : Fin n × ℤ, Measurable fun b : Bits (Fin n) => b q.1 q.2 := fun q =>
    (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have hle : ∀ q, m q ≤ (inferInstance : MeasurableSpace (Bits (Fin n))) := fun q =>
    (hmeas q).comap_le
  have hind := coords_indep (n := n) (lam / (1 + lam))
  have h2 := indep_iSup_of_disjoint hle ((iIndepFun_iff_iIndep _ _ _).1 hind)
    (S := (T : Set (Fin n × ℤ))) (T := (T : Set (Fin n × ℤ))ᶜ) disjoint_compl_right
  have hcoord : ∀ (U : Set (Fin n × ℤ)) (q : Fin n × ℤ), q ∈ U →
      Measurable[⨆ r ∈ U, m r] fun b : Bits (Fin n) => b q.1 q.2 := fun U q hq =>
    (comap_measurable _).mono (le_iSup₂ (f := fun r (_ : r ∈ U) => m r) q hq) le_rfl
  have hSm : MeasurableSet[⨆ r ∈ (T : Set (Fin n × ℤ)), m r] S := by
    have h : S = ⋂ i ∈ H, (fun b : Bits (Fin n) => b i 0) ⁻¹' {false} := by
      ext b
      simp [hS]
    rw [h]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have h3 : Measurable[⨆ r ∈ (T : Set (Fin n × ℤ)), m r] fun b : Bits (Fin n) => b i 0 :=
      hcoord (T : Set (Fin n × ℤ)) (i, 0)
        (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun i : Fin n => (i, (0 : ℤ))) hi))
    exact h3 (measurableSet_singleton false)
  have hcl : Measurable[⨆ r ∈ (T : Set (Fin n × ℤ))ᶜ, m r] (clear H) := by
    refine @meas_of_bits n (Bits (Fin n)) (⨆ r ∈ (T : Set (Fin n × ℤ))ᶜ, m r) (clear H)
      fun i k => ?_
    unfold clear
    by_cases h : k = 0 ∧ i ∈ H
    · simp only [ite_eq_left h]
      exact measurable_const
    · simp only [ite_eq_right h]
      refine hcoord ((T : Set (Fin n × ℤ))ᶜ) (i, k) fun hmem => h ?_
      obtain ⟨j, hj, hjk⟩ := Finset.mem_image.1 hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjk
      exact ⟨rfl, hj⟩
  have hmul := (Indep_iff _ _ _).1 h2 S (clear H ⁻¹' G) hSm (hcl hGm)
  have hSval : bits n lam S = ENNReal.ofReal (1 / (1 + lam)) ^ H.card := by
    have h : S = ⋂ i ∈ H, (fun b : Bits (Fin n) => b (i, (0 : ℤ)).1 (i, (0 : ℤ)).2) ⁻¹' {false} :=
        by
      ext b
      simp [hS]
    have hH : iIndepFun (fun (i : Fin n) (b : Bits (Fin n)) => b i 0) (bits n lam) :=
      hind.precomp (g := fun i : Fin n => (i, (0 : ℤ))) (fun a b hab => (Prod.mk.inj hab).1)
    rw [h, hH.measure_inter_preimage_eq_mul H (sets := fun _ => {false})
      (fun _ _ => measurableSet_singleton false), Finset.prod_eq_pow_card]
    exact fun i _ => one_coord lam hlam i
  rw [heq, hmul, hSval]
  exact mul_le_mul_right (measure_mono hsub) _

/-- Independent bits are dominated by those of the conditioned law. -/
lemma lawG_le (lam : ℝ) (hlam : 0 < lam) (H : Finset (Fin n)) :
    (lineZ n).lawG (bits n lam) {ω | ∀ i ∈ H, ω.2 i 0 = false}
      ≤ ENNReal.ofReal (1 / (1 + lam)) ^ H.card := by
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / (1 + lam)) ^ H.card with hc
  have : IsProbabilityMeasure (bits n lam) := (stat_bits lam).prob
  have hG : MeasurableSet (lineZ n).Gev := (AllMeasurable_holds (net := lineZ n)).2.1
  have hZ : MeasurableSet {ω : Env (fun _ : Fin n => Bool) | ∀ i ∈ H, ω.2 i 0 = false} := by
    have h : {ω : Env (fun _ : Fin n => Bool) | ∀ i ∈ H, ω.2 i 0 = false}
        = ⋂ i ∈ H, (fun ω : Env (fun _ : Fin n => Bool) => ω.2 i 0) ⁻¹' {false} := by
      ext ω
      simp
    rw [h]
    exact Finset.measurableSet_biInter _ fun i _ =>
      (show Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.2 i 0 from
        (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd))
        (measurableSet_singleton false)
  have : IsProbabilityMeasure (lineZ n).dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have hkey : (lineZ n).law (bits n lam)
        ((lineZ n).Gev ∩ {ω | ∀ i ∈ H, ω.2 i 0 = false})
      ≤ c * (lineZ n).law (bits n lam) (lineZ n).Gev := by
    unfold Net.law
    rw [Measure.prod_apply (hG.inter hZ), Measure.prod_apply hG,
      ← lintegral_const_mul c (measurable_measure_prodMk_left hG)]
    exact lintegral_mono fun e => section_le lam hlam e H
  unfold Net.lawG
  rw [cond_apply hG]
  calc _ ≤ ((lineZ n).law (bits n lam) (lineZ n).Gev)⁻¹
        * (c * (lineZ n).law (bits n lam) (lineZ n).Gev) := mul_le_mul_right hkey _
    _ = c * (((lineZ n).law (bits n lam) (lineZ n).Gev)⁻¹
        * (lineZ n).law (bits n lam) (lineZ n).Gev) := by ring
    _ ≤ c * 1 := mul_le_mul_right (ENNReal.inv_mul_le_one _) _
    _ = c := mul_one c

lemma half_card (n : ℕ) :
    n / 2 ≤ (Finset.univ.filter fun i : Fin n => n ≤ 2 * (i.1 + 1)).card := by
  have h : ∀ k ∈ Finset.range (n / 2), n - 1 - k < n := fun k hk => by
    have := Finset.mem_range.1 hk
    omega
  have := Finset.card_le_card_of_injOn (s := (Finset.range (n / 2)).attach)
    (t := Finset.univ.filter fun i : Fin n => n ≤ 2 * (i.1 + 1))
    (fun k => ⟨n - 1 - k.1, h k.1 k.2⟩) (fun k _ => by
      have := Finset.mem_range.1 k.2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      omega) (fun a _ b _ hab => by
      have h1 := Finset.mem_range.1 a.2
      have h2 := Finset.mem_range.1 b.2
      have h3 := Fin.mk.inj hab
      exact Subtype.ext (by omega))
  simpa using this

end P1_EmptyHalfAux

open P1_BackArrowAux P1_EmptyHalfAux in
theorem P1_EmptyHalf_holds : P1_EmptyHalf := by
  intro _ hsam lam hlam n
  set A : Set (Fin n → Bool) := {x | ∀ i : Fin n, n ≤ 2 * (i.1 + 1) → x i = false} with hA
  rw [← hsam lam hlam n A]
  set H := Finset.univ.filter fun i : Fin n => n ≤ 2 * (i.1 + 1) with hH
  have hmapr : Measure.map (restr 0 n) (lawTree lam n) = mu n lam :=
    Lib_TreeMarginal_map_restr lam n
  have hrm : Measurable (restr 0 n) := measurable_restr 0 n
  have hstat := stat_bits (n := n) lam
  have htr := LeastAE.transient_lineZ n
  have hall := AllMeasurable_holds (net := lineZ n)
  have hΦm : Measurable ((lineZ n).Phi 0) := by
    have hz : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).zsol ω 0 := hall.2.2.1 0
    have hdep : Measurable fun p : (Fin n → ℤ) × (Env fun _ : Fin n => Bool) => dep p.2.2 p.1 :=
      measurable_from_prod_countable_right fun z => Bij.measurable_dep z
    have hy : Measurable fun ω : Env (fun _ : Fin n => Bool) => (lineZ n).ysol ω 0 :=
      hdep.comp (hz.prodMk measurable_id)
    exact measurable_shift₂.comp (hy.prodMk (hz.prodMk measurable_id))
  have hmap : Measure.map ((lineZ n).Phi 0) (mu n lam) = (lineZ n).lawG (bits n lam) :=
    ShiftBijection_holds CountCocycle_holds (ShiftsPreserve_holds (lineZ n) (bits n lam)) hall
      hstat htr 0
  have hPm : MeasurableSet {ω : Env (fun _ : Fin n => Bool) | ∀ i ∈ H, ω.2 i 0 = false} := by
    have h : {ω : Env (fun _ : Fin n => Bool) | ∀ i ∈ H, ω.2 i 0 = false}
        = ⋂ i ∈ H, (fun ω : Env (fun _ : Fin n => Bool) => ω.2 i 0) ⁻¹' {false} := by
      ext ω
      simp
    rw [h]
    exact Finset.measurableSet_biInter _ fun i _ =>
      (show Measurable fun ω : Env (fun _ : Fin n => Bool) => ω.2 i 0 from
        (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply i).comp measurable_snd))
        (measurableSet_singleton false)
  have hpre : (lineZ n).Phi 0 ⁻¹' {ω | ∀ i ∈ H, ω.2 i 0 = false}
      = {ω | (lineZ n).eta ω 0 ∈ A} := by
    ext ω
    have h : ∀ i, ((lineZ n).Phi 0 ω).2 i 0 = (lineZ n).eta ω 0 i := fun i => by
      simp only [Net.Phi, shift, shiftBits, add_zero, Net.eta]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hA, hH, Finset.mem_filter, Finset.mem_univ,
      true_and, h]
  have hm : MeasurableSet {ω | (lineZ n).eta ω 0 ∈ A} := hpre ▸ hΦm hPm
  have hle : mu n lam {ω | (lineZ n).eta ω 0 ∈ A}
      ≤ ENNReal.ofReal (1 / (1 + lam)) ^ H.card := by
    rw [← hpre, ← Measure.map_apply hΦm hPm, hmap]
    exact lawG_le lam hlam H
  have hT : lawTree lam n {ω | termBits ω n ∈ A} = mu n lam {ω | (lineZ n).eta ω 0 ∈ A} := by
    rw [← hmapr, Measure.map_apply hrm hm]
    rfl
  have hb : (0 : ℝ) ≤ 1 / (1 + lam) := by positivity
  have hb1 : 1 / (1 + lam) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  rw [measureReal_def, hT]
  refine le_trans (ENNReal.toReal_mono (by simp) hle) ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hb]
  exact pow_le_pow_of_le_one hb hb1 (half_card n)

end ArwHyper
