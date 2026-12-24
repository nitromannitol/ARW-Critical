import PairedD1.Uniform.ExtCommon
import PairedD1.Uniform.TvShift

/-! `le:tv` before `th:q` is put in (l.1988-2015). -/

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired
namespace TvK
open ArwHyper

/-- The stacks of the site `0`. -/
def head0 (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) : (ℤ → Bool) × (ℤ → Bool) :=
  (ω.1 0, ω.2 0)

/-- `L(i)` as a function of the stacks of the site `0`. -/
noncomputable def ret0 (i : ℕ) (s : (ℤ → Bool) × (ℤ → Bool)) : ℕ :=
  (-(count s.1 {true}
    (-(i : ℤ) - (if s.2 (-(i : ℤ)) then 1 else 0) + (if s.2 0 then 1 else 0)))).toNat

lemma retCount_eq (n i : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    retCount n ω i = ret0 i (head0 n ω) := by
  have h : dL ω.2 (src (n + 1) (-(i : ℤ))) 0
      = -(i : ℤ) - (if ω.2 0 (-(i : ℤ)) then 1 else 0) + (if ω.2 0 0 then 1 else 0) := by
    have e : src (n + 1) (-(i : ℤ)) 0 = -(i : ℤ) := by simp [src]
    simp only [dL, dep, bit, Pi.sub_apply, Pi.zero_apply, e]; ring
  unfold retCount ret0 head0; rw [h]

lemma measurable_count1 (z : ℤ) : Measurable fun s : ℤ → Bool => count s {true} z := by
  have h1 : ∀ k : ℤ, Measurable fun s : ℤ → Bool => cond (s k) (1 : ℤ) 0 := fun k =>
    (Measurable.of_discrete (f := fun b : Bool => cond b (1 : ℤ) 0)).comp (measurable_pi_apply k)
  have e : (fun s : ℤ → Bool => count s {true} z)
      = fun s => (∑ k ∈ Finset.Ioc 0 z, cond (s k) (1 : ℤ) 0)
        - ∑ k ∈ Finset.Ioc z 0, cond (s k) (1 : ℤ) 0 := by
    funext s
    unfold count
    refine congrArg₂ (· - ·) ?_ ?_ <;>
      exact Finset.sum_congr rfl fun k _ => by cases h : s k <;> simp
  rw [e]
  exact (Finset.measurable_sum _ fun k _ => h1 k).sub (Finset.measurable_sum _ fun k _ => h1 k)

lemma measurable_ret0 (i : ℕ) : Measurable (ret0 i) := by
  have hc : Measurable fun p : ℤ × (ℤ → Bool) => count p.2 {true} p.1 :=
    measurable_from_prod_countable_right fun z => measurable_count1 z
  have hb : ∀ k : ℤ, Measurable fun s : (ℤ → Bool) × (ℤ → Bool) => cond (s.2 k) (1 : ℤ) 0 :=
    fun k => (Measurable.of_discrete (f := fun b : Bool => cond b (1 : ℤ) 0)).comp
      ((measurable_pi_apply k).comp measurable_snd)
  have hz : Measurable fun s : (ℤ → Bool) × (ℤ → Bool) =>
      -(i : ℤ) - cond (s.2 (-(i : ℤ))) 1 0 + cond (s.2 0) 1 0 :=
    (measurable_const.sub (hb _)).add (hb 0)
  have h := (Measurable.of_discrete (f := fun z : ℤ => (-z).toNat)).comp
    (hc.comp (hz.prodMk measurable_fst))
  have e : ret0 i = (fun z : ℤ => (-z).toNat) ∘ (fun p : ℤ × (ℤ → Bool) => count p.2 {true} p.1)
      ∘ fun s => (-(i : ℤ) - cond (s.2 (-(i : ℤ))) 1 0 + cond (s.2 0) 1 0, s.1) := by
    funext s
    have hb' : ∀ b : Bool, (if b then (1 : ℤ) else 0) = cond b 1 0 := fun b => by cases b <;> rfl
    simp only [ret0, Function.comp_apply, hb']
  rw [e]; exact h

lemma dirLaw_pi (m : ℕ) : (lineZ m).dirLaw = Measure.pi fun _ : Fin m => ExtC.dirSite := by
  unfold Net.dirLaw
  rw [Measure.infinitePi_eq_pi]
  rfl

/-- The site `0` is independent of the sites `1, ..., n`. -/
lemma split_law (n : ℕ) :
    MeasurePreserving (fun ω => (head0 n ω, tailEnv n ω))
      ((lineZ (n + 1)).law parityBits) ((ExtC.dirSite.prod ExtC.bitSite).prod ((lineZ n).law parityBits)) :=
  ⟨ExtC.measurable_split n, ExtC.map_split_law n⟩

/-- Under the law of the extended interval the site `0` and the old sites are independent, with
the free law and the conditioned law. -/
lemma extLaw_prod (n : ℕ) (A : Set ((ℤ → Bool) × (ℤ → Bool))) (hA : MeasurableSet A)
    (B : Set (Env fun _ : Fin n => Bool)) (hB : MeasurableSet B) :
    extLaw n (head0 n ⁻¹' A ∩ tailEnv n ⁻¹' B) = (ExtC.dirSite.prod ExtC.bitSite) A * pileEnv n B := by
  have hD : IsProbabilityMeasure (lineZ n).dirLaw := by rw [dirLaw_pi]; infer_instance
  have hbp : IsProbabilityMeasure (parityBits (V := Fin n)) := (AvBasics.stat_bits n).prob
  have hL : IsProbabilityMeasure ((lineZ n).law parityBits) := by unfold Net.law; infer_instance
  have hG : MeasurableSet (lineZ n).Gev := (AllMeasurable_holds (lineZ n)).2.1
  have hs := split_law n
  have ht : Measurable (tailEnv n) := measurable_snd.comp hs.measurable
  have hpre : ∀ (A' : Set ((ℤ → Bool) × (ℤ → Bool))) (B' : Set (Env fun _ : Fin n => Bool)),
      MeasurableSet A' → MeasurableSet B' →
      (lineZ (n + 1)).law parityBits (head0 n ⁻¹' A' ∩ tailEnv n ⁻¹' B')
        = (ExtC.dirSite.prod ExtC.bitSite) A' * (lineZ n).law parityBits B' := by
    intro A' B' hA' hB'
    rw [← Measure.prod_prod A' B', ← hs.measure_preimage (hA'.prod hB').nullMeasurableSet]
    rfl
  have h1 : (lineZ (n + 1)).law parityBits {ω | tailEnv n ω ∈ (lineZ n).Gev}
      = (lineZ n).law parityBits (lineZ n).Gev := by
    have := hpre Set.univ (lineZ n).Gev .univ hG
    rwa [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] at this
  have h2 : {ω | tailEnv n ω ∈ (lineZ n).Gev} ∩ (head0 n ⁻¹' A ∩ tailEnv n ⁻¹' B)
      = head0 n ⁻¹' A ∩ tailEnv n ⁻¹' ((lineZ n).Gev ∩ B) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  unfold extLaw pileEnv Net.lawG
  have hS : MeasurableSet {ω : Env (fun _ : Fin (n + 1) => Bool) | tailEnv n ω ∈ (lineZ n).Gev} :=
    ht hG
  rw [cond_apply hS, cond_apply hG, h1, h2, hpre A _ hA (hG.inter hB)]
  ring

lemma window_tail (n R : ℕ) (hR1 : 1 ≤ R) (ω : Env fun _ : Fin (n + 1) => Bool) :
    part R (n + 1 - R) (fun i => ω.2 i 0) = win n R (tailEnv n ω) := by
  funext j
  have hj := j.2
  have h1 : R + j.1 < n + 1 := by omega
  have h2 : R - 1 + j.1 < n := by omega
  have e : (⟨R + j.1, h1⟩ : Fin (n + 1)) = Fin.succ ⟨R - 1 + j.1, h2⟩ :=
    Fin.ext (by simp only [Fin.val_succ]; omega)
  unfold win part
  rw [dite_eq_left h1, dite_eq_left h2, e]
  rfl

theorem TvArrive_of (now : NowLaw) (change : ShiftChange) :
    Extension → ExtDisp → ShiftInvariance → SumDeviation → TvArrive := by
  intro hExt hDisp hShift hSum
  obtain ⟨C0, hC0, hDisp⟩ := hDisp
  obtain ⟨C', hC', hSum⟩ := hSum C0 hC0
  refine ⟨2 * (C' + 1), by positivity, fun n R M h2 hR hM E => ?_⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨hprob, hmeas, hae, hp0, hbits⟩ := hExt n hn
  have hp : 1 / 2 ≤ p0 n ∧ p0 n ≤ 1 := by
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    unfold p0
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
  have hp00 : 0 ≤ p0 n := le_trans (by norm_num) hp.1
  have hA : ∀ i, MeasurableSet (rise n i) := by
    intro i
    have e : rise n i = ⋂ j, ⋂ (_ : i < j), {ω | hgt n ω i < hgt n ω j} := by
      ext ω; simp [rise]
    rw [e]
    exact .iInter fun j => .iInter fun _ => measurableSet_lt (hmeas i) (hmeas j)
  have hAT : ∀ i, rise n i =ᵐ[extLaw n] extShift n i ⁻¹' rise n 0 := by
    intro i
    filter_upwards [(hShift n hn i).2] with ω h
    refine propext (show ω ∈ rise n i ↔ extShift n i ω ∈ rise n 0 from ?_)
    have h0 : hgt n (extShift n i ω) 0 = 0 := by rw [h 0, add_zero, sub_self]
    constructor
    · intro hω j hj
      have := hω (i + j) (by omega)
      rw [h0, h j]; omega
    · intro hω j hj
      have := hω (j - i) (by omega)
      rw [h0, h (j - i), Nat.add_sub_cancel' hj.le] at this; omega
  have hAp : ∀ i, extLaw n (rise n i) = ENNReal.ofReal (p0 n) := by
    intro i
    rw [measure_congr (hAT i), (hShift n hn i).1.measure_preimage (hA 0).nullMeasurableSet, hp0]
  have hS := hSum (Env fun _ : Fin (n + 1) => Bool) (extLaw n) (hgt n) (p0 n) hmeas
    (by filter_upwards [hae] with ω h using ⟨h.1, h.2.1⟩) hp.1 hp.2
    (fun i hi => hDisp n i hn hi) hAp M hM
  set S : Set (Env fun _ : Fin n => Bool) := {g | win n R g ∈ E} with hSdef
  have hSm : MeasurableSet S := measurable_win n R (MeasurableSet.of_discrete (s := E))
  have htail : Measurable (tailEnv n) := measurable_snd.comp (split_law n).measurable
  set F : Set (Env fun _ : Fin (n + 1) => Bool) := tailEnv n ⁻¹' S with hFdef
  have hF : MeasurableSet F := htail hSm
  set q : ℝ := arrive n R with hqdef
  have hq : 0 ≤ q := measureReal_nonneg
  set a : ℝ := pat (n + 1) R (n + 1 - R) E with hadef
  set b : ℝ := pat n (R - 1) (n + 1 - R) E with hbdef
  have h0 : (extLaw n).real (rise n 0 ∩ F) = p0 n * a := by
    have hm := measurable_bits0 (n + 1)
    have hset : MeasurableSet
        {y : Fin (n + 1) → Bool | part R (n + 1 - R) y ∈ E} := .of_discrete
    have e : (fun (ω : Env fun _ : Fin (n + 1) => Bool) i => ω.2 i 0) ⁻¹'
        {y | part R (n + 1 - R) y ∈ E} = F := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hFdef, hSdef]
      rw [window_tail n R (by omega) ω]
    have hreal : (extLaw n).real (rise n 0) = p0 n := by
      rw [measureReal_def, hp0, ENNReal.toReal_ofReal hp00]
    have ha : a = (p0 n)⁻¹ * (extLaw n).real (rise n 0 ∩ F) := by
      rw [hadef]; unfold pat
      rw [← hbits, map_measureReal_apply hm hset, e, measureReal_def, cond_apply (hA 0),
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hreal]
    have hpne : p0 n ≠ 0 := (lt_of_lt_of_le (by norm_num) hp.1).ne'
    rw [ha, ← mul_assoc, mul_inv_cancel₀ hpne, one_mul]
  have h1 : (extLaw n).real F = b := by
    have := extLaw_prod n Set.univ .univ S hSm
    rw [Set.preimage_univ, Set.univ_inter, measure_univ, one_mul] at this
    rw [hbdef, ← now n R E, measureReal_def, measureReal_def, hFdef, this]
  have hD : ∀ i : ℕ, (extLaw n).real {ω | ¬ (ω ∈ F ↔ extShift n i ω ∈ F)} ≤ (i + 1) * q := by
    intro i
    set V : ℕ → Set ((ℤ → Bool) × (ℤ → Bool)) := fun l => {s | ret0 i s = l} with hVdef
    set B : ℕ → Set (Env fun _ : Fin n => Bool) :=
      fun l => {g | win n R ((lineZ n).U (src n (-(l : ℤ))) g) ≠ win n R g} with hBdef
    have hV : ∀ l, MeasurableSet (V l) := fun l => measurable_ret0 i (measurableSet_singleton l)
    have hsub : {ω | ¬ (ω ∈ F ↔ extShift n i ω ∈ F)} ≤ᵐ[extLaw n]
        (⋃ l ∈ Finset.range (i + 2), head0 n ⁻¹' V l ∩ tailEnv n ⁻¹' B l : Set _) := by
      filter_upwards [hae] with ω h
      intro (hω : ¬ (ω ∈ F ↔ extShift n i ω ∈ F))
      have hr : retCount n ω i ≤ i + 1 := h.2.2.1 i
      refine Set.mem_iUnion₂.2 ⟨retCount n ω i, Finset.mem_range.2 (by omega),
        (retCount_eq n i ω).symm, ?_⟩
      intro heq
      apply hω
      have et : tailEnv n (extShift n i ω)
          = (lineZ n).U (src n (-(retCount n ω i : ℤ))) (tailEnv n ω) := rfl
      change win n R (tailEnv n ω) ∈ E ↔ win n R (tailEnv n (extShift n i ω)) ∈ E
      rw [et, heq]
    have hsum : ∑ l ∈ Finset.range (i + 2), (ExtC.dirSite.prod ExtC.bitSite).real (V l) ≤ 1 := by
      have hdisj : (↑(Finset.range (i + 2)) : Set ℕ).PairwiseDisjoint V := fun l _ m _ hlm =>
        Set.disjoint_left.2 fun s (hl : ret0 i s = l) (hm : ret0 i s = m) =>
          hlm (hl.symm.trans hm)
      have h := measureReal_biUnion_finset (μ := ExtC.dirSite.prod ExtC.bitSite) hdisj fun l _ => hV l
      exact h.symm.trans_le measureReal_le_one
    have hterm : ∀ l ∈ Finset.range (i + 2),
        (extLaw n).real (head0 n ⁻¹' V l ∩ tailEnv n ⁻¹' B l)
          ≤ (ExtC.dirSite.prod ExtC.bitSite).real (V l) * ((i + 1) * q) := by
      intro l hl
      have hl' : (l : ℝ) ≤ i + 1 := by
        have : l ≤ i + 1 := by have := Finset.mem_range.1 hl; omega
        exact_mod_cast this
      rw [measureReal_def, extLaw_prod n _ (hV l) _ (measurableSet_change n R _),
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
      exact mul_le_mul_of_nonneg_left ((change n R l h2 hR).trans
        (mul_le_mul_of_nonneg_right hl' hq)) measureReal_nonneg
    calc (extLaw n).real {ω | ¬ (ω ∈ F ↔ extShift n i ω ∈ F)}
        ≤ (extLaw n).real
            (⋃ l ∈ Finset.range (i + 2), head0 n ⁻¹' V l ∩ tailEnv n ⁻¹' B l) :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
      _ ≤ ∑ l ∈ Finset.range (i + 2), (extLaw n).real (head0 n ⁻¹' V l ∩ tailEnv n ⁻¹' B l) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ Finset.range (i + 2), (ExtC.dirSite.prod ExtC.bitSite).real (V l) * ((i + 1) * q) :=
          Finset.sum_le_sum hterm
      _ ≤ 1 * ((i + 1) * q) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = (i + 1) * q := one_mul _
  have hi : ∀ i : ℕ, |(extLaw n).real (rise n i ∩ F) - p0 n * a| ≤ (i + 1) * q := by
    intro i
    have hmp := (hShift n hn i).1
    have e0 : (extLaw n).real (rise n 0 ∩ F)
        = (extLaw n).real (rise n i ∩ extShift n i ⁻¹' F) := by
      rw [measureReal_def, measureReal_def,
        ← hmp.measure_preimage ((hA 0).inter hF).nullMeasurableSet]
      refine congrArg _ (measure_congr ?_)
      rw [Set.preimage_inter]
      exact (hAT i).symm.inter (Filter.EventuallyEq.refl _ _)
    have key : ∀ G H : Set (Env fun _ : Fin (n + 1) => Bool),
        (∀ ω, ¬ (ω ∈ G ↔ ω ∈ H) → ¬ (ω ∈ F ↔ extShift n i ω ∈ F)) →
        (extLaw n).real (rise n i ∩ G) ≤ (extLaw n).real (rise n i ∩ H) + (i + 1) * q := by
      intro G H hGH
      have hs : rise n i ∩ G ⊆ (rise n i ∩ H) ∪ {ω | ¬ (ω ∈ F ↔ extShift n i ω ∈ F)} := by
        rintro ω ⟨hr, hG⟩
        by_cases hH : ω ∈ H
        · exact Or.inl ⟨hr, hH⟩
        · exact Or.inr (hGH ω fun h => hH (h.1 hG))
      exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (hD i)))
    have k1 := key F (extShift n i ⁻¹' F) fun ω h => h
    have k2 := key (extShift n i ⁻¹' F) F fun ω h h' => h h'.symm
    rw [← h0, e0, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  set f : Env (fun _ : Fin (n + 1) => Bool) → ℝ :=
    fun ω => ∑ i ∈ Finset.range M, (if ∀ j, i < j → hgt n ω i < hgt n ω j then (1 : ℝ) else 0)
    with hfdef
  have hf : ∀ ω, f ω = ∑ i ∈ Finset.range M, (rise n i).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.indicator_apply]
    rfl
  have hind : ∀ i, Integrable ((rise n i ∩ F).indicator fun _ => (1 : ℝ)) (extLaw n) :=
    fun i => (integrable_const 1).indicator ((hA i).inter hF)
  have hfi : Integrable f (extLaw n) := by
    have : f = fun ω => ∑ i ∈ Finset.range M, (rise n i).indicator (fun _ => (1 : ℝ)) ω :=
      funext hf
    rw [this]
    exact integrable_finsetSum _ fun i _ => (integrable_const 1).indicator (hA i)
  have hFint : Integrable (F.indicator fun _ => (1 : ℝ)) (extLaw n) :=
    (integrable_const 1).indicator hF
  have hint : ∫ ω, F.indicator (fun ω => f ω - p0 n * M) ω ∂extLaw n
      = (∑ i ∈ Finset.range M, (extLaw n).real (rise n i ∩ F)) - p0 n * M * b := by
    have e : (F.indicator fun ω => f ω - p0 n * M)
        = fun ω => (∑ i ∈ Finset.range M, (rise n i ∩ F).indicator (fun _ => (1 : ℝ)) ω)
          - p0 n * M * F.indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      by_cases hω : ω ∈ F
      · have : ∀ i, (rise n i ∩ F).indicator (fun _ => (1 : ℝ)) ω
            = (rise n i).indicator (fun _ => (1 : ℝ)) ω := fun i => by
          simp only [Set.indicator_apply, Set.mem_inter_iff, hω, and_true]
        simp only [this, ← hf, Set.indicator_of_mem hω, mul_one]
      · have : ∀ i, (rise n i ∩ F).indicator (fun _ => (1 : ℝ)) ω = 0 := fun i =>
          Set.indicator_of_notMem (fun h => hω h.2) _
        simp [this, Set.indicator_of_notMem hω]
    rw [e, integral_sub (integrable_finsetSum _ fun i _ => hind i) (hFint.const_mul _),
      integral_finsetSum _ fun i _ => hind i, integral_const_mul,
      integral_indicator_const _ hF, h1, smul_eq_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator_const _ ((hA i).inter hF), smul_eq_mul, mul_one]
  have hdev : |(∑ i ∈ Finset.range M, (extLaw n).real (rise n i ∩ F)) - p0 n * M * b|
      ≤ C' * Real.sqrt M := by
    rw [← hint]
    refine le_trans (abs_integral_le_integral_abs) (le_trans ?_ hS)
    refine integral_mono (((hfi.sub (integrable_const _)).indicator hF).abs)
      (hfi.sub (integrable_const _)).abs fun ω => ?_
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, abs_zero]; exact abs_nonneg _
  have hmove : |(∑ i ∈ Finset.range M, (extLaw n).real (rise n i ∩ F)) - p0 n * M * a|
      ≤ (M : ℝ) * ((M : ℝ) * q) := by
    have e : (∑ i ∈ Finset.range M, (extLaw n).real (rise n i ∩ F)) - p0 n * M * a
        = ∑ i ∈ Finset.range M, ((extLaw n).real (rise n i ∩ F) - p0 n * a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [e]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have : ∀ i ∈ Finset.range M,
        |(extLaw n).real (rise n i ∩ F) - p0 n * a| ≤ (M : ℝ) * q := by
      intro i hiM
      refine (hi i).trans (mul_le_mul_of_nonneg_right ?_ hq)
      have : i + 1 ≤ M := Finset.mem_range.1 hiM
      exact_mod_cast this
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hs0 : 0 < Real.sqrt M := Real.sqrt_pos.2 hM0
  have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM0.le
  have hpow : (M : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt M)⁻¹ := by
    rw [Real.rpow_neg hM0.le, Real.sqrt_eq_rpow]
  have htot : p0 n * M * |a - b| ≤ (M : ℝ) * ((M : ℝ) * q) + C' * Real.sqrt M := by
    have e : p0 n * M * |a - b| = |p0 n * M * a - p0 n * M * b| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hp00 hM0.le)]
    rw [e]
    refine le_trans (abs_sub_le _ (∑ i ∈ Finset.range M, (extLaw n).real (rise n i ∩ F)) _) ?_
    rw [abs_sub_comm]
    exact add_le_add hmove hdev
  have hhalf : (M : ℝ) * |a - b| ≤ 2 * ((M : ℝ) * ((M : ℝ) * q) + C' * Real.sqrt M) := by
    have : 1 / 2 * ((M : ℝ) * |a - b|) ≤ p0 n * ((M : ℝ) * |a - b|) :=
      mul_le_mul_of_nonneg_right hp.1 (mul_nonneg hM0.le (abs_nonneg _))
    rw [mul_assoc] at htot
    linarith only [this, htot]
  have hfin : |a - b| ≤ 2 * ((M : ℝ) * q + C' * (Real.sqrt M)⁻¹) := by
    refine le_of_mul_le_mul_left (hhalf.trans_eq ?_) hM0
    have e : (M : ℝ) * (Real.sqrt M)⁻¹ = Real.sqrt M := by
      rw [← div_eq_mul_inv, div_eq_iff hs0.ne', hsq]
    linear_combination (-2 * C') * e
  rw [hpow]
  refine hfin.trans ?_
  have hMq : 0 ≤ (M : ℝ) * q := mul_nonneg hM0.le hq
  have hi0 : 0 ≤ (Real.sqrt M)⁻¹ := (inv_pos.2 hs0).le
  nlinarith only [mul_nonneg hC'.le hMq, hi0, hMq]

/-- `le:tv` before `th:q` is put in. -/
theorem TvArrive_holds : Extension → ExtDisp → ShiftInvariance → SumDeviation → TvArrive :=
  TvArrive_of nowLaw shiftChange

end TvK
end ArwPaired
