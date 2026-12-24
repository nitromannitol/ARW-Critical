/-
Bits asked one at a time, each at most once: the relative entropy of an event under two densities
is at most the relative entropy of one bit times the mean number of questions.

For fixed `ξ` the answers form a finite tree. Changing the density multiplies the mean over the
tree by the likelihood ratio of the answers, and the mean logarithm of that ratio is minus the
entropy of one bit times the mean number of questions. The inequality `log x ≤ x - 1`, used on the
event and on its complement, then gives the claim.
-/
import Threshold.AdaptiveTree

open MeasureTheory
open scoped ENNReal

namespace ArwThreshold

open Adaptive

variable {ι : Type}

/-! ## The likelihood ratio -/

/-- The ratio of the probabilities of the answer `b` under `t` and under `r`. -/
private noncomputable def bitRatio (r t : ℝ) (b : Bool) : ℝ :=
  if b = true then t / r else (1 - t) / (1 - r)

private noncomputable def ratio (r t : ℝ) (l : List Bool) : ℝ := (l.map (bitRatio r t)).prod

private lemma bitRatio_pos {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) : 0 < bitRatio r t b := by
  unfold bitRatio
  split
  · exact div_pos ht.1 hr.1
  · exact div_pos (sub_pos.2 ht.2) (sub_pos.2 hr.2)

private lemma ratio_pos {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (l : List Bool) : 0 < ratio r t l := by
  refine List.prod_pos fun x hx => ?_
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
  exact bitRatio_pos hr ht b

private lemma ratio_snoc (r t : ℝ) (l : List Bool) (b : Bool) :
    ratio r t (l ++ [b]) = ratio r t l * bitRatio r t b := by
  simp [ratio]

private lemma ratio_treeMean (next : List Bool → Option ι) {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (f : List Bool → ℝ) (n : ℕ) (l : List Bool) :
    ratio r t l * treeMean next t f n l
      = treeMean next r (fun m => ratio r t m * f m) n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases hl : next l with
    | none => simp [treeMean, hl]
    | some i =>
      simp only [treeMean, hl]
      rw [← ih (l ++ [true]), ← ih (l ++ [false]), ratio_snoc, ratio_snoc]
      have := hr.1.ne'
      have := (sub_pos.2 hr.2).ne'
      simp only [bitRatio, ite_true, Bool.false_eq_true, ite_false]
      field_simp

/-- Wald's identity for the logarithm of the likelihood ratio. -/
private lemma treeMean_log (next : List Bool → Option ι) {r t : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (l : List Bool) :
    treeMean next r (fun m => Real.log (ratio r t m) + klBern r t * m.length) n l
      = Real.log (ratio r t l) + klBern r t * l.length := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases hl : next l with
    | none => simp [treeMean, hl]
    | some i =>
      have step : ∀ b, Real.log (ratio r t (l ++ [b])) + klBern r t * (l ++ [b]).length
          = Real.log (ratio r t l) + klBern r t * l.length
            + (Real.log (bitRatio r t b) + klBern r t) := by
        intro b
        rw [ratio_snoc, Real.log_mul (ratio_pos hr ht l).ne' (bitRatio_pos hr ht b).ne',
          List.length_append, List.length_singleton]
        push_cast
        ring
      have mean : r * Real.log (bitRatio r t true) + (1 - r) * Real.log (bitRatio r t false)
          = -klBern r t := by
        have e₁ : Real.log (r / t) = -Real.log (t / r) := by
          rw [← Real.log_inv, inv_div]
        have e₂ : Real.log ((1 - r) / (1 - t)) = -Real.log ((1 - t) / (1 - r)) := by
          rw [← Real.log_inv, inv_div]
        simp only [bitRatio, ite_true, Bool.false_eq_true, ite_false, klBern, e₁, e₂]
        ring
      simp only [treeMean, hl]
      rw [ih (l ++ [true]), ih (l ++ [false]), step, step]
      linear_combination mean

/-- The inequality `log x ≤ x - 1` on one cell of the partition. -/
private lemma setIntegral_log_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : Set Ω) (Λ : Ω → ℝ) (hΛ : ∀ z, 0 < Λ z)
    (hi : Integrable Λ μ) (hl : Integrable (fun z => Real.log (Λ z)) μ) :
    ∫ z in S, Real.log (Λ z) ∂μ ≤ -(μ.real S * Real.log (μ.real S / ∫ z in S, Λ z ∂μ)) := by
  by_cases h0 : μ S = 0
  · simp [setIntegral_measure_zero _ h0, measureReal_def, h0]
  set p : ℝ := μ.real S with hp
  set q : ℝ := ∫ z in S, Λ z ∂μ with hq
  have hp0 : 0 < p := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hq0 : 0 < q := by
    rw [hq, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun z => (hΛ z).le)
      hi.integrableOn]
    have e : Function.support Λ = Set.univ :=
      Set.eq_univ_of_forall fun z => (hΛ z).ne'
    rw [e, Set.univ_inter]
    exact pos_iff_ne_zero.2 h0
  set α : ℝ := p / q with hα
  have hα0 : 0 < α := div_pos hp0 hq0
  have hb : ∀ z, Real.log (Λ z) ≤ α * Λ z - (1 + Real.log α) := by
    intro z
    have h := Real.log_le_sub_one_of_pos (mul_pos hα0 (hΛ z))
    rw [Real.log_mul hα0.ne' (hΛ z).ne'] at h
    linarith
  have hu : Integrable (fun z => α * Λ z - (1 + Real.log α)) μ :=
    (hi.const_mul α).sub (integrable_const _)
  have h := setIntegral_mono (s := S) hl.integrableOn hu.integrableOn hb
  rw [integral_sub (hi.const_mul α).integrableOn (integrable_const _).integrableOn,
    integral_const_mul, setIntegral_const, ← hp, ← hq, smul_eq_mul, hα,
    div_mul_cancel₀ _ hq0.ne'] at h
  linarith

/-! ## The bound -/

theorem AdaptivePiece_holds : AdaptivePiece := by
  intro ι Ξ _ _ μ _ next N A hsome heq hA _ hdist r t hr ht P E
  have hrI : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  have := isProbabilityMeasure_coin hrI
  have := isProbabilityMeasure_coin htI
  set νr : Measure (ι → Bool) := Measure.infinitePi fun _ : ι => coin r with hνr
  set νt : Measure (ι → Bool) := Measure.infinitePi fun _ : ι => coin t with hνt
  set m : (ι → Bool) × Ξ → List Bool := fun z => answers (next z.2) z.1 N with hm
  have hmrun : ∀ a ξ, m (a, ξ) = run (next ξ) a N [] := by
    intro a ξ
    have h := run_answers (next ξ) a N 0
    rw [zero_add] at h
    exact h.symm
  -- measurability of the answers
  have hstep : ∀ (k : ℕ) (l : List Bool),
      MeasurableSet {z : (ι → Bool) × Ξ | answers (next z.2) z.1 k = l} := by
    intro k
    induction k with
    | zero => exact fun l => MeasurableSet.const ([] = l)
    | succ k ih =>
      intro l
      have e : {z : (ι → Bool) × Ξ | answers (next z.2) z.1 (k + 1) = l}
          = ⋃ l' : List Bool, {z | answers (next z.2) z.1 k = l'} ∩
              (({z | (next z.2 l').isSome = false} ∩ {_z | l' = l}) ∪
                ⋃ i : ι, {z | next z.2 l' = some i} ∩ {z | l' ++ [z.1 i] = l}) := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨answers (next z.2) z.1 k, rfl, ?_⟩
          cases hn : next z.2 (answers (next z.2) z.1 k) with
          | none => exact Or.inl ⟨rfl, by simpa [answers, hn] using h⟩
          | some i => exact Or.inr ⟨i, rfl, by simpa [answers, hn] using h⟩
        · rintro ⟨l', hk, (⟨hn, hl⟩ | ⟨i, hn, hl⟩)⟩
          · have hn' : next z.2 l' = none := by simpa using hn
            simp [answers, hk, ← hl, hn']
          · simp [answers, hk, hn, hl]
      rw [e]
      refine MeasurableSet.iUnion fun l' => (ih l').inter (MeasurableSet.union ?_ ?_)
      · exact ((hsome l').comp measurable_snd (MeasurableSet.singleton false)).inter
          (MeasurableSet.const _)
      · refine MeasurableSet.iUnion fun i => ((heq l' i).preimage measurable_snd).inter ?_
        exact ((Measurable.of_discrete (f := fun b : Bool => l' ++ [b] = l)).comp
          ((measurable_pi_apply i).comp measurable_fst)).setOf
  -- functions of the answers are integrable
  have hfin : ∀ (ρ : ℝ) [IsProbabilityMeasure (coin ρ)] (g : List Bool → ℝ),
      Integrable (fun z => g (m z)) ((Measure.infinitePi fun _ : ι => coin ρ).prod μ) := by
    intro ρ _ g
    let : MeasurableSpace (List Bool) := ⊤
    have hmm : Measurable m := measurable_to_countable' fun l => hstep N l
    have hlen : ∀ z, (m z).length ≤ N := by
      intro z
      have : ∀ k, (answers (next z.2) z.1 k).length ≤ k := by
        intro k
        induction k with
        | zero => simp [answers]
        | succ k ih =>
          cases hn : next z.2 (answers (next z.2) z.1 k) with
          | none => simp only [answers, hn]; omega
          | some i => simp only [answers, hn, List.length_append, List.length_singleton]; omega
      exact this N
    have hS := List.finite_length_le Bool N
    refine Integrable.of_bound ((Measurable.of_discrete (f := g)).comp hmm).aestronglyMeasurable
      (∑ l ∈ hS.toFinset, ‖g l‖) (.of_forall fun z => ?_)
    exact Finset.single_le_sum (f := fun l => ‖g l‖) (fun _ _ => norm_nonneg _)
      (hS.mem_toFinset.2 (hlen z))
  have hset : ∀ B : Set (Ξ × List Bool), (∀ l, MeasurableSet {ξ | (ξ, l) ∈ B}) →
      MeasurableSet {z : (ι → Bool) × Ξ | (z.2, m z) ∈ B} := by
    intro B hB
    have e : {z : (ι → Bool) × Ξ | (z.2, m z) ∈ B}
        = ⋃ l, {z | m z = l} ∩ Prod.snd ⁻¹' {ξ | (ξ, l) ∈ B} := by
      ext z
      simp
    rw [e]
    exact MeasurableSet.iUnion fun l => (hstep N l).inter ((hB l).preimage measurable_snd)
  -- the change of density
  have hcm : ∀ B : Set (Ξ × List Bool), (∀ l, MeasurableSet {ξ | (ξ, l) ∈ B}) →
      (νt.prod μ).real {z | (z.2, m z) ∈ B}
        = ∫ z in {z | (z.2, m z) ∈ B}, ratio r t (m z) ∂νr.prod μ := by
    intro B hB
    set F : Set ((ι → Bool) × Ξ) := {z | (z.2, m z) ∈ B} with hF
    have hFm : MeasurableSet F := hset B hB
    have i₁ : Integrable (F.indicator fun _ => (1 : ℝ)) (νt.prod μ) :=
      (integrable_const 1).indicator hFm
    have i₂ : Integrable (F.indicator fun z => ratio r t (m z)) (νr.prod μ) :=
      (hfin r (ratio r t)).indicator hFm
    have e₁ : (νt.prod μ).real F = ∫ z, F.indicator (fun _ => (1 : ℝ)) z ∂νt.prod μ :=
      (integral_indicator_one hFm).symm
    rw [e₁, ← integral_indicator hFm, integral_prod_symm _ i₁, integral_prod_symm _ i₂]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    classical
    set g : List Bool → ℝ := fun l => if (ξ, l) ∈ B then 1 else 0 with hg
    have f₁ : (fun a => F.indicator (fun _ => (1 : ℝ)) (a, ξ))
        = fun a => g (run (next ξ) a N []) := by
      funext a
      simp only [Set.indicator_apply, hF, Set.mem_ofPred_eq, hg, hmrun]
    have f₂ : (fun a => F.indicator (fun z => ratio r t (m z)) (a, ξ))
        = fun a => (fun l => ratio r t l * g l) (run (next ξ) a N []) := by
      funext a
      simp only [Set.indicator_apply, hF, Set.mem_ofPred_eq, hg, hmrun, mul_ite, mul_one,
        mul_zero]
    change ∫ a, F.indicator (fun _ => (1 : ℝ)) (a, ξ) ∂νt
      = ∫ a, F.indicator (fun z => ratio r t (m z)) (a, ξ) ∂νr
    rw [f₁, f₂, (integral_run (next ξ) (hdist ξ) htI g N []).2,
      (integral_run (next ξ) (hdist ξ) hrI (fun l => ratio r t l * g l) N []).2,
      ← ratio_treeMean (next ξ) hr]
    simp [ratio]
  -- Wald's identity
  have hwald : ∫ z, (Real.log (ratio r t (m z)) + klBern r t * (m z).length) ∂νr.prod μ = 0 := by
    rw [integral_prod_symm _ (hfin r fun l => Real.log (ratio r t l) + klBern r t * l.length)]
    refine integral_eq_zero_of_ae (.of_forall fun ξ => ?_)
    simp only [hmrun, Pi.zero_apply]
    rw [(integral_run (next ξ) (hdist ξ) hrI
      (fun l => Real.log (ratio r t l) + klBern r t * l.length) N []).2,
      treeMean_log (next ξ) hr ht]
    simp [ratio]
  have hlogi := hfin r fun l => Real.log (ratio r t l)
  have hleni := hfin r fun l => (l.length : ℝ)
  rw [integral_add hlogi (hleni.const_mul _), integral_const_mul] at hwald
  -- the two cells
  have hE : MeasurableSet E := hset A hA
  have q₁ : (νt.prod μ).real E = ∫ z in E, ratio r t (m z) ∂νr.prod μ := hcm A hA
  have q₂ : (νt.prod μ).real Eᶜ = ∫ z in Eᶜ, ratio r t (m z) ∂νr.prod μ :=
    hcm Aᶜ fun l => (hA l).compl
  have c₁ := setIntegral_log_le (νr.prod μ) E (fun z => ratio r t (m z))
    (fun z => ratio_pos hr ht _) (hfin r (ratio r t)) hlogi
  have c₂ := setIntegral_log_le (νr.prod μ) Eᶜ (fun z => ratio r t (m z))
    (fun z => ratio_pos hr ht _) (hfin r (ratio r t)) hlogi
  rw [← q₁] at c₁
  rw [← q₂, probReal_compl_eq_one_sub hE, probReal_compl_eq_one_sub hE] at c₂
  have hsum := integral_add_compl hE hlogi
  change klBern ((νr.prod μ).real E) ((νt.prod μ).real E)
    ≤ klBern r t * ∫ z, ((m z).length : ℝ) ∂νr.prod μ
  unfold klBern at hwald ⊢
  linarith

end ArwThreshold
