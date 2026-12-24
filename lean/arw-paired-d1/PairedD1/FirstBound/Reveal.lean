/-
The two-copy variance bound (lines 682-689).

The variance is the sum of the second moments of the martingale differences. Each is, by the
symmetry of two independent copies of the coordinate, the second moment of a positive part, and
the hidden coordinates may be moved by the measure-preserving map before Jensen is used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open MeasureTheory

namespace ArwHyper

/-- A bounded measurable function is integrable for a probability measure. -/
private lemma P1_Reveal_int {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => hC x)

/-- The mean of a bounded function is bounded. -/
private lemma P1_Reveal_abs {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) : |∫ x, g x ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := g) (C := C)
    (ae_of_all _ fun x => (Real.norm_eq_abs (g x)).trans_le (hC x))
  simpa [Real.norm_eq_abs] using h

/-- The square of the mean is at most the mean square. -/
private lemma P1_Reveal_sq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Integrable g ν)
    (hg2 : Integrable (fun x => g x ^ 2) ν) : (∫ x, g x ∂ν) ^ 2 ≤ ∫ x, g x ^ 2 ∂ν := by
  set c : ℝ := ∫ x, g x ∂ν with hc
  have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have h1 : (fun x => (g x - c) ^ 2) = fun x => (g x ^ 2 - 2 * c * g x) + c ^ 2 := by
    funext x; ring
  have h2 : Integrable (fun x => g x ^ 2 - 2 * c * g x) ν := hg2.sub (hg.const_mul _)
  rw [h1, integral_add h2 (integrable_const _), integral_sub hg2 (hg.const_mul _),
    integral_const_mul, ← hc] at h0
  simp only [integral_const, probReal_univ, one_smul] at h0
  nlinarith

/-- The variance of a bounded function is the mean square of the positive part of the difference
of two independent copies. -/
private lemma P1_Reveal_copy {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ u, g u ^ 2 ∂ν - (∫ u, g u ∂ν) ^ 2 = ∫ u, ∫ v, (max 0 (g u - g v)) ^ 2 ∂ν ∂ν := by
  have hC0 : ∀ u v : α, max 0 (g u - g v) ≤ 2 * C := by
    intro u v
    obtain ⟨a1, a2⟩ := abs_le.1 (hC u)
    obtain ⟨b1, b2⟩ := abs_le.1 (hC v)
    exact max_le (by linarith) (by linarith)
  have hsq : ∀ u v : α, |(max 0 (g u - g v)) ^ 2| ≤ (2 * C) ^ 2 := by
    intro u v
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_left _ _) (hC0 u v) 2
  have hm : Measurable fun p : α × α => (max 0 (g p.1 - g p.2)) ^ 2 := by fun_prop
  have hm' : Measurable fun p : α × α => (max 0 (g p.2 - g p.1)) ^ 2 := by fun_prop
  have hP : Integrable (fun p : α × α => (max 0 (g p.1 - g p.2)) ^ 2) (ν.prod ν) :=
    P1_Reveal_int _ hm (fun p => hsq p.1 p.2)
  have hP' : Integrable (fun p : α × α => (max 0 (g p.2 - g p.1)) ^ 2) (ν.prod ν) :=
    P1_Reveal_int _ hm' (fun p => hsq p.2 p.1)
  have hswap : ∫ p, (max 0 (g p.2 - g p.1)) ^ 2 ∂ν.prod ν
      = ∫ p, (max 0 (g p.1 - g p.2)) ^ 2 ∂ν.prod ν :=
    integral_prod_swap (μ := ν) (ν := ν) fun p : α × α => (max 0 (g p.1 - g p.2)) ^ 2
  have hg1 : Integrable g ν := P1_Reveal_int _ hg hC
  have hg2 : Integrable (fun u => g u ^ 2) ν :=
    P1_Reveal_int _ (hg.pow_const 2) (C := C ^ 2) fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC u) 2
  have htot : ∫ p, (g p.1 - g p.2) ^ 2 ∂ν.prod ν
      = 2 * (∫ u, g u ^ 2 ∂ν - (∫ u, g u ∂ν) ^ 2) := by
    have h1 : (fun p : α × α => (g p.1 - g p.2) ^ 2)
        = fun p => (g p.1 ^ 2 + g p.2 ^ 2) - 2 * (g p.1 * g p.2) := by funext p; ring
    have a : Integrable (fun p : α × α => g p.1 ^ 2) (ν.prod ν) := hg2.comp_fst ν
    have b : Integrable (fun p : α × α => g p.2 ^ 2) (ν.prod ν) := hg2.comp_snd ν
    have c : Integrable (fun p : α × α => g p.1 * g p.2) (ν.prod ν) := hg1.mul_prod hg1
    have ab : Integrable (fun p : α × α => g p.1 ^ 2 + g p.2 ^ 2) (ν.prod ν) := a.add b
    rw [h1, integral_sub ab (c.const_mul 2), integral_add a b, integral_const_mul,
      integral_prod_mul, integral_fun_fst (fun u => g u ^ 2), integral_fun_snd (fun u => g u ^ 2)]
    simp only [probReal_univ, one_smul]
    ring
  have hsplit : ∫ p, (g p.1 - g p.2) ^ 2 ∂ν.prod ν
      = ∫ p, (max 0 (g p.1 - g p.2)) ^ 2 ∂ν.prod ν
        + ∫ p, (max 0 (g p.2 - g p.1)) ^ 2 ∂ν.prod ν := by
    rw [← integral_add hP hP']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    rcases le_total (g p.1) (g p.2) with h | h
    · simp only [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]; ring
    · simp only [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]; ring
  rw [hswap, htot] at hsplit
  rw [← integral_prod _ hP]
  linarith

/-- Taking the coordinates with `p` from one sample and the others from an independent one does
not change the product law. -/
private lemma P1_Reveal_merge {ι : Type*} [Fintype ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)] (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (fun w : (∀ j, S j) × (∀ j, S j) => fun j => if p j then w.1 j else w.2 j)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable
      fun w : (∀ j, S j) × (∀ j, S j) => fun j => if p j then w.1 j else w.2 j := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : p j
    · simp only [ite_eq_left h]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [ite_eq_right h]; exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : (∀ j, S j) × (∀ j, S j) => fun j => if p j then w.1 j else w.2 j) ⁻¹'
        Set.univ.pi s
      = (Set.univ.pi fun j => if p j then s j else Set.univ) ×ˢ
        (Set.univ.pi fun j => if p j then Set.univ else s j) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      constructor <;> intro j <;> have hj := h j <;> split_ifs at hj ⊢ <;>
        first | exact hj | exact Set.mem_univ _
    · rintro ⟨h1, h2⟩ j
      have a := h1 j
      have b := h2 j
      split_ifs at a b ⊢ <;> assumption
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem P1_Reveal_holds : P1_Reveal := by
  intro K S _ μ _ f hf ⟨M, hM⟩ τ hτ _
  set P : Measure (∀ i, S i) := Measure.pi μ with hPdef
  -- integration over a merged sample
  have two : ∀ (p : Fin K → Prop) [DecidablePred p] (H : (∀ i, S i) → ℝ), Measurable H →
      ∀ C : ℝ, (∀ x, |H x| ≤ C) →
      ∫ v, H v ∂P = ∫ x, ∫ y, H (fun j => if p j then x j else y j) ∂P ∂P := by
    intro p _ H hH C hC
    have hmp := P1_Reveal_merge μ p
    have h1 : ∫ v, H v ∂P = ∫ w, H (fun j => if p j then w.1 j else w.2 j) ∂P.prod P := by
      have h2 := integral_map (μ := P.prod P) hmp.measurable.aemeasurable (f := H)
        hH.aestronglyMeasurable
      rwa [hmp.map_eq] at h2
    rw [h1, integral_prod]
    exact P1_Reveal_int _ (hH.comp hmp.measurable) fun w => hC _
  set mg : ℕ → (∀ i, S i) → (∀ i, S i) → ∀ i, S i :=
    fun k x z j => if (j : ℕ) < k then x j else z j with hmg
  have hmgm : ∀ k, Measurable fun w : (∀ i, S i) × (∀ i, S i) => mg k w.1 w.2 := fun k =>
    (P1_Reveal_merge μ fun j : Fin K => (j : ℕ) < k).measurable
  set Mg : ℕ → (∀ i, S i) → ℝ := fun k x => ∫ z, f (mg k x z) ∂P with hMg
  have hMgm : ∀ k, Measurable (Mg k) := fun k =>
    ((hf.comp (hmgm k)).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hMgb : ∀ k x, |Mg k x| ≤ M := fun k x => P1_Reveal_abs _ fun z => hM _
  set V : ℕ → ℝ := fun k => ∫ x, Mg k x ^ 2 ∂P with hV
  have h0 : ∀ x, Mg 0 x = ∫ y, f y ∂P := by
    intro x
    simp only [hMg, hmg, Nat.not_lt_zero, ite_false]
  have hK : ∀ x, Mg K x = f x := by
    intro x
    have : ∀ z, mg K x z = x := by
      intro z; funext j; simp only [hmg, ite_eq_left j.2]
    simp only [hMg, this, integral_const, probReal_univ, one_smul]
  have hvar : ∫ x, (f x - ∫ y, f y ∂P) ^ 2 ∂P = V K - V 0 := by
    set c : ℝ := ∫ y, f y ∂P with hc
    have hf1 : Integrable f P := P1_Reveal_int _ hf hM
    have hf2 : Integrable (fun x => f x ^ 2) P :=
      P1_Reveal_int _ (hf.pow_const 2) (C := M ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
    have h1 : (fun x => (f x - c) ^ 2) = fun x => (f x ^ 2 - 2 * c * f x) + c ^ 2 := by
      funext x; ring
    have h2 : Integrable (fun x => f x ^ 2 - 2 * c * f x) P := hf2.sub (hf1.const_mul _)
    rw [h1, integral_add h2 (integrable_const _), integral_sub hf2 (hf1.const_mul _),
      integral_const_mul, ← hc]
    simp only [hV, hK, h0, integral_const, probReal_univ, one_smul]
    ring
  have hsum : V K - V 0 = ∑ i : Fin K, (V ((i : ℕ) + 1) - V i) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => V (k + 1) - V k), Finset.sum_range_sub]
  rw [hvar, hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- one step
  set G : (∀ i, S i) → (∀ i, S i) → ℝ := fun x u => ∫ z, f (splice i x u z) ∂P with hG
  have hsp : Measurable fun q : ((∀ i, S i) × (∀ i, S i)) × (∀ i, S i) =>
      splice i q.1.1 q.1.2 q.2 := by
    refine Measurable.of_eval fun j => ?_
    unfold splice
    split_ifs
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply j).comp measurable_snd
  have hsp' : ∀ x u : ∀ i, S i, Measurable fun z => splice i x u z := fun x u =>
    hsp.comp (measurable_prodMk_left (x := (x, u)))
  have hGm : Measurable fun w : (∀ i, S i) × (∀ i, S i) => G w.1 w.2 :=
    ((hf.comp hsp).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hGm' : ∀ x, Measurable (G x) := fun x =>
    hGm.comp (measurable_prodMk_left (x := x))
  have hGb : ∀ x u, |G x u| ≤ M := fun x u => P1_Reveal_abs _ fun z => hM _
  have hfint : ∀ x u : ∀ i, S i, Integrable (fun z => f (splice i x u z)) P := fun x u =>
    P1_Reveal_int _ (hf.comp (hsp' x u)) fun z => hM _
  have e1 : ∀ x u w : ∀ i, S i, Mg ((i : ℕ) + 1) (splice i x u w) = G x u := by
    intro x u w
    refine integral_congr_ae (ae_of_all _ fun z => congrArg f ?_)
    funext j
    simp only [hmg, splice, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have e2 : ∀ x u w : ∀ i, S i,
      mg i x (fun j => if j = i then u j else w j) = splice i x u w := by
    intro x u w
    funext j
    simp only [hmg, splice, Fin.lt_def]
  have hMsq : ∀ k x, |Mg k x ^ 2| ≤ M ^ 2 := fun k x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMgb k x) 2
  have hV1 : V ((i : ℕ) + 1) = ∫ x, ∫ u, G x u ^ 2 ∂P ∂P := by
    change ∫ v, Mg ((i : ℕ) + 1) v ^ 2 ∂P = _
    rw [two (fun j : Fin K => (j : ℕ) < i) _ ((hMgm _).pow_const 2) _ (hMsq _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hm2 : Measurable fun y : ∀ i, S i =>
        Mg ((i : ℕ) + 1) (fun j : Fin K => if (j : ℕ) < i then x j else y j) ^ 2 :=
      ((hMgm _).comp ((hmgm i).comp (measurable_const.prodMk measurable_id))).pow_const 2
    change ∫ y, Mg ((i : ℕ) + 1) (fun j : Fin K => if (j : ℕ) < i then x j else y j) ^ 2 ∂P = _
    rw [two (fun j : Fin K => j = i) _ hm2 _ fun y => hMsq _ _]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have : ∀ w : ∀ i, S i, Mg ((i : ℕ) + 1)
        (fun j : Fin K => if (j : ℕ) < i then x j else (if j = i then u j else w j)) = G x u := by
      intro w
      have h := e2 x u w
      simp only [hmg] at h
      rw [h, e1]
    simp only [this, integral_const, probReal_univ, one_smul]
  have hV0 : V i = ∫ x, (∫ u, G x u ∂P) ^ 2 ∂P := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hm2 : Measurable fun z => f (mg i x z) :=
      hf.comp ((hmgm i).comp (measurable_const.prodMk measurable_id))
    have h : Mg i x = ∫ u, G x u ∂P := by
      change ∫ z, f (mg i x z) ∂P = _
      rw [two (fun j : Fin K => j = i) _ hm2 M fun z => hM _]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      exact integral_congr_ae (ae_of_all _ fun w => congrArg f (e2 x u w))
    change Mg i x ^ 2 = (∫ u, G x u ∂P) ^ 2
    rw [h]
  set Φ : (∀ i, S i) → ℝ := fun v => ∫ y, (max 0 (G v v - G v y)) ^ 2 ∂P with hΦ
  have hpos : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |(max 0 (a - b)) ^ 2| ≤ (2 * M) ^ 2 := by
    intro a b ha hb
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le (by linarith) (by linarith)) 2
  have hGd : Measurable fun w : (∀ i, S i) × (∀ i, S i) => (max 0 (G w.1 w.1 - G w.1 w.2)) ^ 2 :=
    (measurable_const.max ((hGm.comp (measurable_fst.prodMk measurable_fst)).sub hGm)).pow_const 2
  have hΦm : Measurable Φ := (hGd.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hΦb : ∀ v, |Φ v| ≤ (2 * M) ^ 2 := fun v =>
    P1_Reveal_abs _ fun y => hpos _ _ (hGb _ _) (hGb _ _)
  have hstep : V ((i : ℕ) + 1) - V i = ∫ v, Φ v ∂P := by
    have a : Integrable (fun x => ∫ u, G x u ^ 2 ∂P) P := by
      refine P1_Reveal_int _ (C := M ^ 2)
        (((hGm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := P)).measurable)
        fun x => P1_Reveal_abs _ fun u => ?_
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb x u) 2
    have b : Integrable (fun x => (∫ u, G x u ∂P) ^ 2) P := by
      refine P1_Reveal_int _ (C := M ^ 2)
        ((hGm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable.pow_const 2)
        fun x => ?_
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (P1_Reveal_abs _ (hGb x)) 2
    rw [hV1, hV0, ← integral_sub a b]
    have hH : Measurable fun w : (∀ i, S i) × (∀ i, S i) × (∀ i, S i) =>
        (max 0 (G w.1 w.2.1 - G w.1 w.2.2)) ^ 2 :=
      (measurable_const.max ((hGm.comp (measurable_fst.prodMk (measurable_fst.comp
        measurable_snd))).sub (hGm.comp (measurable_fst.prodMk (measurable_snd.comp
        measurable_snd))))).pow_const 2
    set Ψ : (∀ i, S i) → (∀ i, S i) → ℝ := fun x u => ∫ y, (max 0 (G x u - G x y)) ^ 2 ∂P
      with hΨ
    have hΨm : Measurable fun w : (∀ i, S i) × (∀ i, S i) => Ψ w.1 w.2 := by
      have : Measurable fun q : ((∀ i, S i) × (∀ i, S i)) × (∀ i, S i) =>
          (max 0 (G q.1.1 q.1.2 - G q.1.1 q.2)) ^ 2 :=
        hH.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact (this.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
    have hΨi : Integrable (Function.uncurry Ψ) (P.prod P) :=
      P1_Reveal_int _ hΨm fun w => P1_Reveal_abs _ fun y => hpos _ _ (hGb _ _) (hGb _ _)
    have h1 : ∫ x, (∫ u, G x u ^ 2 ∂P - (∫ u, G x u ∂P) ^ 2) ∂P = ∫ x, ∫ u, Ψ x u ∂P ∂P :=
      integral_congr_ae (ae_of_all _ fun x => P1_Reveal_copy P (hGm' x) (hGb x))
    rw [h1, integral_integral_swap hΨi, two (fun j : Fin K => j = i) Φ hΦm _ hΦb]
    refine integral_congr_ae (ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun x => ?_))
    have h2 : ∀ y, G (fun j => if j = i then u j else x j) y = G x y := by
      intro y
      refine integral_congr_ae (ae_of_all _ fun z => congrArg f ?_)
      funext j
      simp only [splice]
      by_cases h : j < i
      · simp only [ite_eq_left h, ite_eq_right h.ne]
      · simp only [ite_eq_right h]
    have h3 : G (fun j => if j = i then u j else x j) (fun j => if j = i then u j else x j)
        = G x u := by
      refine integral_congr_ae (ae_of_all _ fun z => congrArg f ?_)
      funext j
      simp only [splice]
      by_cases h : j < i
      · simp only [ite_eq_left h, ite_eq_right h.ne]
      · by_cases h' : j = i
        · simp only [ite_eq_right h, ite_eq_left h']
        · simp only [ite_eq_right h, ite_eq_right h']
    change Ψ x u = Φ (fun j => if j = i then u j else x j)
    simp only [hΦ, hΨ, h3, h2]
  -- Jensen
  set D : (∀ i, S i) × (∀ i, S i) × (∀ i, S i) → ℝ :=
    fun w => (max 0 (f (splice i w.1 w.1 (τ i w.2.2)) - f (splice i w.1 w.2.1 w.2.2))) ^ 2 with hD
  have hDm : Measurable D := by
    have a : Measurable fun w : (∀ i, S i) × (∀ i, S i) × (∀ i, S i) =>
        splice i w.1 w.1 (τ i w.2.2) :=
      hsp.comp ((measurable_fst.prodMk measurable_fst).prodMk
        ((hτ i).measurable.comp (measurable_snd.comp measurable_snd)))
    have b : Measurable fun w : (∀ i, S i) × (∀ i, S i) × (∀ i, S i) =>
        splice i w.1 w.2.1 w.2.2 :=
      hsp.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
    exact (measurable_const.max ((hf.comp a).sub (hf.comp b))).pow_const 2
  have hDb : ∀ w, |D w| ≤ (2 * M) ^ 2 := fun w => hpos _ _ (hM _) (hM _)
  have hDi : Integrable D (P.prod (P.prod P)) := P1_Reveal_int _ hDm hDb
  have hslice : ∀ v y : ∀ i, S i, (max 0 (G v v - G v y)) ^ 2 ≤ ∫ z, D (v, y, z) ∂P := by
    intro v y
    have hτm := (hτ i).measurable
    have a : Integrable (fun z => f (splice i v v (τ i z))) P :=
      P1_Reveal_int _ (hf.comp ((hsp' v v).comp hτm)) fun z => hM _
    have hgv : G v v = ∫ z, f (splice i v v (τ i z)) ∂P := by
      have h := integral_map (μ := P) hτm.aemeasurable (f := fun z => f (splice i v v z))
        (hf.comp (hsp' v v)).aestronglyMeasurable
      rwa [(hτ i).map_eq] at h
    set g : (∀ i, S i) → ℝ := fun z => f (splice i v v (τ i z)) - f (splice i v y z) with hg
    have hgm : Measurable g := (hf.comp ((hsp' v v).comp hτm)).sub (hf.comp (hsp' v y))
    have hgi : Integrable g P := a.sub (hfint v y)
    have hdiff : G v v - G v y = ∫ z, g z ∂P := by
      rw [hgv]; exact (integral_sub a (hfint v y)).symm
    have hpi : Integrable (fun z => max 0 (g z)) P := (integrable_const (0 : ℝ)).sup hgi
    have hpi2 : Integrable (fun z => max 0 (g z) ^ 2) P :=
      P1_Reveal_int _ ((measurable_const.max hgm).pow_const 2) fun z => hDb (v, y, z)
    have h1 : max 0 (G v v - G v y) ≤ ∫ z, max 0 (g z) ∂P := by
      rw [hdiff]
      exact max_le (integral_nonneg fun z => le_max_left _ _)
        (integral_mono hgi hpi fun z => le_max_right _ _)
    exact (pow_le_pow_left₀ (le_max_left _ _) h1 2).trans (P1_Reveal_sq P hpi hpi2)
  change V ((i : ℕ) + 1) - V i ≤ ∫ w, D w ∂P.prod (P.prod P)
  rw [hstep, integral_prod _ hDi]
  have hDs : Integrable (fun v => ∫ w, D (v, w) ∂P.prod P) P := hDi.integral_prod_left
  refine integral_mono (P1_Reveal_int _ hΦm hΦb) hDs fun v => ?_
  have hDv : Integrable (fun w => D (v, w)) (P.prod P) :=
    P1_Reveal_int _ (hDm.comp (measurable_const.prodMk measurable_id)) fun w => hDb _
  rw [integral_prod _ hDv]
  have hGy : Integrable (fun y => (max 0 (G v v - G v y)) ^ 2) P :=
    P1_Reveal_int _ (hGd.comp (measurable_const.prodMk measurable_id))
      fun y => hpos _ _ (hGb _ _) (hGb _ _)
  exact integral_mono hGy hDv.integral_prod_left fun y => hslice v y

end ArwHyper
