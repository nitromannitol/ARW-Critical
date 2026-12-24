/-
The variance reduction, lines 1790 to 1801: the Efron and Stein inequality for the independent
copies, and the two facts that bound the change of the formula when one copy is replaced.

The variance bound on a finite product is taken from the two-copy bound of lines 682 to 689
(`P1_Reveal`) with no change of the hidden coordinates.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Statements
import PairedD1.FirstBound.Reveal

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

-- the value of a map is a limit and a joined map is an infimum: neither is ever unfolded here
attribute [local irreducible] MapData.ev glue

/-! ### The variance bound on a finite product -/

/-- Coordinates up to `i` from the first sample, the others from the second. -/
private lemma SmallPiece_merge {κ : Type*} [Fintype κ] {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (p : κ → Prop) [DecidablePred p] :
    MeasurePreserving (fun w : (κ → E) × (κ → E) => fun j => if p j then w.1 j else w.2 j)
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) := by
  have hm : Measurable fun w : (κ → E) × (κ → E) => fun j => if p j then w.1 j else w.2 j := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : p j
    · simp only [ite_eq_left h]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [ite_eq_right h]; exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : (κ → E) × (κ → E) => fun j => if p j then w.1 j else w.2 j) ⁻¹'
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

/-- Replacing one coordinate by an independent sample keeps the product law. -/
private lemma SmallPiece_update {κ : Type*} [Fintype κ] [DecidableEq κ] {E : Type*}
    [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν] (n : κ) :
    MeasurePreserving (fun w : (κ → E) × E => Function.update w.1 n w.2)
      ((Measure.pi fun _ => ν).prod ν) (Measure.pi fun _ => ν) := by
  have hm : Measurable fun w : (κ → E) × E => Function.update w.1 n w.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = n
    · subst h; simp only [Function.update_self]; exact measurable_snd
    · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : (κ → E) × E => Function.update w.1 n w.2) ⁻¹' Set.univ.pi s
      = (Set.univ.pi (Function.update s n Set.univ)) ×ˢ (s n) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h n⟩
      by_cases hj : j = n
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = n
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (Function.update s n Set.univ j))
      (Finset.mem_univ n),
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (s j)) (Finset.mem_univ n)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The one sided variance bound on a finite product of copies of one law. -/
private lemma SmallPiece_es {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (g : (ι → E) → ℝ) (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) :
    ∫ e, (g e - ∫ e', g e' ∂Measure.pi fun _ : ι => ν) ^ 2 ∂(Measure.pi fun _ : ι => ν)
      ≤ ∑ n : ι, ∫ w, (max 0 (g w.1 - g (Function.update w.1 n w.2))) ^ 2
          ∂(Measure.pi fun _ : ι => ν).prod ν := by
  set σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with hσ
  set P : Measure (ι → E) := Measure.pi fun _ => ν with hP
  set Q : Measure (Fin (Fintype.card ι) → E) := Measure.pi fun _ => ν with hQ
  set T : (Fin (Fintype.card ι) → E) → (ι → E) := fun x => x ∘ σ with hT
  have hTm : Measurable T := measurable_pi_iff.2 fun j => measurable_pi_apply (σ j)
  have hTp : MeasurePreserving T Q P := by
    have h := measurePreserving_piCongrLeft (fun _ : ι => ν) σ.symm
    have e : (MeasurableEquiv.piCongrLeft (fun _ : ι => E) σ.symm :
        (Fin (Fintype.card ι) → E) → ι → E) = T := by
      funext x j
      have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => E) σ.symm x (σ j)
      simpa [hT] using h2
    rw [e] at h
    exact h
  have key := ArwHyper.P1_Reveal_holds (Fintype.card ι) (fun _ => E) (fun _ => ν) (fun x => g (T x))
    (hg.comp hTm) ⟨M, fun x => hM _⟩ (fun _ x => x) (fun _ => MeasurePreserving.id _)
    (fun _ _ _ h => h)
  rw [← hQ] at key
  have hmean : ∫ y, g (T y) ∂Q = ∫ e, g e ∂P := by
    have h := integral_map (μ := Q) hTp.measurable.aemeasurable (f := g) hg.aestronglyMeasurable
    rw [hTp.map_eq] at h
    exact h.symm
  have hlhs : ∫ x, (g (T x) - ∫ y, g (T y) ∂Q) ^ 2 ∂Q = ∫ e, (g e - ∫ e', g e' ∂P) ^ 2 ∂P := by
    rw [hmean]
    have h := integral_map (μ := Q) hTp.measurable.aemeasurable
      (f := fun e => (g e - ∫ e', g e' ∂P) ^ 2)
      ((hg.sub measurable_const).pow_const 2).aestronglyMeasurable
    rw [hTp.map_eq] at h
    exact h.symm
  rw [hlhs] at key
  refine key.trans (le_of_eq ?_)
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun n _ => ?_
  set i : Fin (Fintype.card ι) := σ n with hi
  set H : (ι → E) × E → ℝ := fun w => (max 0 (g w.1 - g (Function.update w.1 n w.2))) ^ 2 with hH
  have hHm : Measurable H :=
    (measurable_const.max ((hg.comp measurable_fst).sub
      (hg.comp (SmallPiece_update ν n).measurable))).pow_const 2
  set Φ : (Fin (Fintype.card ι) → E) × (Fin (Fintype.card ι) → E) × (Fin (Fintype.card ι) → E) →
      (ι → E) × E := fun w => (T (fun j => if j ≤ i then w.1 j else w.2.2 j), w.2.1 i) with hΦ
  have hΦp : MeasurePreserving Φ (Q.prod (Q.prod Q)) (P.prod ν) := by
    have h1 : MeasurePreserving (Prod.map id Prod.swap) (Q.prod (Q.prod Q)) (Q.prod (Q.prod Q)) :=
      (MeasurePreserving.id Q).prod Measure.measurePreserving_swap
    have h2 := (measurePreserving_prodAssoc Q Q Q).symm MeasurableEquiv.prodAssoc
    have h3 : MeasurePreserving
        (Prod.map (fun w : (Fin (Fintype.card ι) → E) × (Fin (Fintype.card ι) → E) =>
          fun j => if j ≤ i then w.1 j else w.2 j) (Function.eval i))
        ((Q.prod Q).prod Q) (Q.prod ν) :=
      (SmallPiece_merge ν (fun j => j ≤ i)).prod (measurePreserving_eval (fun _ => ν) i)
    have h4 : MeasurePreserving (Prod.map T id) (Q.prod ν) (P.prod ν) :=
      hTp.prod (MeasurePreserving.id ν)
    exact h4.comp (h3.comp (h2.comp h1))
  have hint : ∫ w, H (Φ w) ∂Q.prod (Q.prod Q) = ∫ z, H z ∂P.prod ν := by
    have h := integral_map (μ := Q.prod (Q.prod Q)) hΦp.measurable.aemeasurable (f := H)
      hHm.aestronglyMeasurable
    rw [hΦp.map_eq] at h
    exact h.symm
  rw [← hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have ha : splice i w.1 w.1 w.2.2 = fun j => if j ≤ i then w.1 j else w.2.2 j := by
    funext j
    unfold splice
    rcases lt_trichotomy j i with h | h | h
    · rw [ite_eq_left h, ite_eq_left h.le]
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h.le]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hb : splice i w.1 w.2.1 w.2.2
      = Function.update (splice i w.1 w.1 w.2.2) i (w.2.1 i) := by
    funext j
    unfold splice
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne h]
      simp [h]
  have hc : T (Function.update (splice i w.1 w.1 w.2.2) i (w.2.1 i))
      = Function.update (T (splice i w.1 w.1 w.2.2)) n (w.2.1 i) := by
    have h := Function.update_comp_equiv (splice i w.1 w.1 w.2.2) σ i (w.2.1 i)
    have hn : σ.symm i = n := by rw [hi, σ.symm_apply_apply]
    rw [hn] at h
    exact h
  simp only [hH, hΦ]
  rw [hb, hc, ha]

/-- The variance is at most the mean square distance to any number. -/
private lemma SmallPiece_evar {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (X : α → ℝ) (hX : AEStronglyMeasurable X ν) (c : ℝ) :
    evariance X ν ≤ ∫⁻ x, ENNReal.ofReal ((X x - c) ^ 2) ∂ν := by
  by_cases h : ∫⁻ x, ENNReal.ofReal ((X x - c) ^ 2) ∂ν = ∞
  · rw [h]; exact le_top
  have hXc : AEStronglyMeasurable (fun x => X x - c) ν := hX.sub aestronglyMeasurable_const
  have hsq : Integrable (fun x => (X x - c) ^ 2) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (hXc.pow 2) (ae_of_all _ fun _ => sq_nonneg _)).1 h
  have h2 : MemLp (fun x => X x - c) 2 ν := (memLp_two_iff_integrable_sq hXc).2 hsq
  have h3 : MemLp X 2 ν := by
    have h4 := h2.add (memLp_const c)
    have e : ((fun x => X x - c) + fun _ => c) = X := by funext x; simp
    rwa [e] at h4
  rw [← h3.ofReal_variance_eq,
    ← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← variance_sub_const hX c]
  exact variance_le_expectation_sq hXc

/-! ### Suprema up to a point -/

/-- The supremum up to `v` at a larger first input is at most the supremum over rationals strictly
below `v` at a smaller one. -/
private lemma SmallPiece_sandwich (pb : MapData)
    (hbelow : ∀ a c : ℝ, Tendsto (fun p : ℝ × ℝ => pb.ev p.1 p.2)
      (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 (pb.ev a c)))
    (hanti : ∀ c : ℝ, Antitone fun a => (pb.ev a c).2) (J : ℝ → ℝ)
    (hJ : ∀ z, Tendsto J (𝓝[<] z) (𝓝 (J z))) {x a v y : ℝ} (hx : x < a) (hy : y ≤ v) :
    (((pb.ev a y).2 + J y : ℝ) : EReal)
      ≤ ⨆ q : ℚ, ⨆ _ : (q : ℝ) < v, (((pb.ev x q).2 + J q : ℝ) : EReal) := by
  have hz : ∀ n : ℕ, ∃ z : ℚ, y - 1 / ((n : ℝ) + 1) < z ∧ (z : ℝ) < y := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_rat_btwn (by linarith)
  choose z hz1 hz2 using hz
  set b : ℕ → ℝ := fun n => a - (a - x) * (1 / ((n : ℝ) + 1)) / 2 with hb
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbt : Tendsto b atTop (𝓝 a) := by
    have h := ((h0.const_mul (a - x)).div_const 2).const_sub a
    simpa [hb] using h
  have hzt : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 y) := by
    have h1 : Tendsto (fun n : ℕ => y - 1 / ((n : ℝ) + 1)) atTop (𝓝 y) := by
      simpa using h0.const_sub y
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n => (hz1 n).le) (fun n => (hz2 n).le)
  have hbpos : ∀ n : ℕ, x < b n ∧ b n < a := by
    intro n
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h3 : 0 < (a - x) * (1 / ((n : ℝ) + 1)) := mul_pos (by linarith) h1
    have h4 : (a - x) * (1 / ((n : ℝ) + 1)) ≤ (a - x) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    simp only [hb]
    constructor <;> linarith
  have hpair : Tendsto (fun n => (b n, (z n : ℝ))) atTop (𝓝[Set.Iio a ×ˢ Set.Iio y] (a, y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hbt.prodMk_nhds hzt, Eventually.of_forall fun n => ?_⟩
    exact ⟨(hbpos n).2, hz2 n⟩
  have h1 : Tendsto (fun n => (pb.ev (b n) (z n)).2) atTop (𝓝 ((pb.ev a y).2)) :=
    ((hbelow a y).comp hpair).snd_nhds
  have h2 : Tendsto (fun n => J (z n)) atTop (𝓝 (J y)) :=
    (hJ y).comp (tendsto_nhdsWithin_iff.2 ⟨hzt, Eventually.of_forall fun n => hz2 n⟩)
  refine le_of_tendsto' (EReal.tendsto_coe.2 (h1.add h2)) fun n => ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (q : ℚ) (_ : (q : ℝ) < v) =>
    (((pb.ev x q).2 + J q : ℝ) : EReal)) (z n) ((hz2 n).trans_le hy))
  exact EReal.coe_le_coe_iff.2 (add_le_add (hanti (z n) (hbpos n).1.le) le_rfl)

/-- A real supremum is the extended supremum read as a number. -/
private lemma SmallPiece_sSup (f : ℝ → ℝ) (v : ℝ) :
    sSup (f '' Set.Iic v) = (⨆ z : ℝ, ⨆ _ : z ≤ v, (f z : EReal)).toReal := by
  have hne : (f '' Set.Iic v).Nonempty := ⟨f v, v, Set.self_mem_Iic, rfl⟩
  have e : (⨆ z : ℝ, ⨆ _ : z ≤ v, (f z : EReal))
      = sSup (((↑) : ℝ → EReal) '' (f '' Set.Iic v)) := by
    rw [Set.image_image, sSup_image]
    rfl
  rw [e]
  by_cases h : BddAbove (f '' Set.Iic v)
  · have h1 : IsLUB (((↑) : ℝ → EReal) '' (f '' Set.Iic v)) ((sSup (f '' Set.Iic v) : ℝ) : EReal) := by
      have h0 := isLUB_csSup hne h
      constructor
      · rintro _ ⟨r, hr, rfl⟩
        exact EReal.coe_le_coe_iff.2 (h0.1 hr)
      · intro u hu
        induction u using EReal.rec with
        | bot =>
          obtain ⟨r, hr⟩ := hne
          exact absurd (le_bot_iff.1 (hu ⟨r, hr, rfl⟩)) (EReal.coe_ne_bot r)
        | coe u =>
          exact EReal.coe_le_coe_iff.2 (h0.2 fun r hr => EReal.coe_le_coe_iff.1 (hu ⟨r, hr, rfl⟩))
        | top => exact le_top
    rw [h1.sSup_eq, EReal.toReal_coe]
  · have h1 : sSup (((↑) : ℝ → EReal) '' (f '' Set.Iic v)) = ⊤ := by
      rw [sSup_eq_top]
      intro u hu
      induction u using EReal.rec with
      | bot =>
        obtain ⟨r, hr⟩ := hne
        exact ⟨r, ⟨r, hr, rfl⟩, EReal.bot_lt_coe r⟩
      | coe u =>
        obtain ⟨r, hr, hur⟩ := not_bddAbove_iff.1 h u
        exact ⟨r, ⟨r, hr, rfl⟩, EReal.coe_lt_coe_iff.2 hur⟩
      | top => exact absurd hu (lt_irrefl _)
    rw [h1, EReal.toReal_top, Real.sSup_of_not_bddAbove h]

/-- A bounded strictly increasing function on the extended line. -/
private noncomputable def SmallPiece_phi (y : EReal) : ℝ :=
  if y = ⊥ then -2 else if y = ⊤ then 2 else Real.arctan y.toReal

private lemma SmallPiece_phi_coe (r : ℝ) : SmallPiece_phi (r : EReal) = Real.arctan r := by
  simp [SmallPiece_phi, EReal.coe_ne_bot, EReal.coe_ne_top]

private lemma SmallPiece_phi_abs (y : EReal) : |SmallPiece_phi y| ≤ 2 := by
  unfold SmallPiece_phi
  split_ifs
  · norm_num
  · norm_num
  · have h1 := Real.arctan_lt_pi_div_two y.toReal
    have h2 := Real.neg_pi_div_two_lt_arctan y.toReal
    have h3 := Real.pi_le_four
    rw [abs_le]
    constructor <;> linarith

private lemma SmallPiece_phi_mono : StrictMono SmallPiece_phi := by
  have hlo : ∀ r : ℝ, -2 < Real.arctan r := fun r => by
    have h2 := Real.neg_pi_div_two_lt_arctan r
    have h3 := Real.pi_le_four
    linarith
  have hhi : ∀ r : ℝ, Real.arctan r < 2 := fun r => by
    have h1 := Real.arctan_lt_pi_div_two r
    have h3 := Real.pi_le_four
    linarith
  have hb : SmallPiece_phi ⊥ = -2 := by simp [SmallPiece_phi]
  have ht : SmallPiece_phi ⊤ = 2 := by simp [SmallPiece_phi]
  intro x y h
  induction x using EReal.rec with
  | bot =>
    induction y using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | coe r => rw [hb, SmallPiece_phi_coe]; exact hlo r
    | top => rw [hb, ht]; norm_num
  | coe s =>
    induction y using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | coe r =>
      rw [SmallPiece_phi_coe, SmallPiece_phi_coe]
      exact Real.arctan_strictMono (EReal.coe_lt_coe_iff.1 h)
    | top => rw [SmallPiece_phi_coe, ht]; exact hhi s
  | top => exact absurd h not_top_lt

private lemma SmallPiece_phi_meas : Measurable SmallPiece_phi :=
  SmallPiece_phi_mono.monotone.measurable

/-- A function squeezed between an antitone family and its limit from the left equals the family
for almost every value of the parameter. -/
private lemma SmallPiece_ae_eq {X : Type*} [MeasurableSpace X] (lam : Measure X)
    [IsFiniteMeasure lam] (N Nt : ℝ → X → EReal) (hNt : ∀ a, Measurable (Nt a))
    (hanti : ∀ x, Antitone fun a => Nt a x)
    (h : ∀ᵐ x ∂lam, (∀ a, Nt a x ≤ N a x) ∧ ∀ b a, b < a → N a x ≤ Nt b x) :
    ∀ᵐ a : ℝ, ∀ᵐ x ∂lam, N a x = Nt a x := by
  set K : ℝ → ℝ := fun a => ∫ x, SmallPiece_phi (Nt a x) ∂lam with hK
  have hint : ∀ a, Integrable (fun x => SmallPiece_phi (Nt a x)) lam := fun a =>
    Integrable.of_bound (SmallPiece_phi_meas.comp (hNt a)).aestronglyMeasurable 2
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (SmallPiece_phi_abs _))
  have hKa : Antitone K := fun a b hab =>
    integral_mono (hint b) (hint a) fun x => SmallPiece_phi_mono.monotone (hanti x hab)
  have hc := hKa.countable_not_continuousAt
  filter_upwards [hc.ae_notMem volume] with a ha
  have hcont : ContinuousAt K a := not_not.1 ha
  set b : ℕ → ℝ := fun n => a - 1 / ((n : ℝ) + 1) with hb
  have hbt : Tendsto b atTop (𝓝 a) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [hb] using h0.const_sub a
  have hba : ∀ n, b n < a := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [hb]; linarith
  set Ψ : X → ℝ := fun x => ⨅ n, SmallPiece_phi (Nt (b n) x) with hΨ
  have hbdd : ∀ x, BddBelow (Set.range fun n => SmallPiece_phi (Nt (b n) x)) := fun x =>
    ⟨-2, by
      rintro _ ⟨n, rfl⟩
      exact (abs_le.1 (SmallPiece_phi_abs _)).1⟩
  have hΨm : Measurable Ψ := Measurable.iInf fun n => SmallPiece_phi_meas.comp (hNt (b n))
  have hle : ∀ᵐ x ∂lam, SmallPiece_phi (Nt a x) ≤ SmallPiece_phi (N a x) ∧
      SmallPiece_phi (N a x) ≤ Ψ x := by
    filter_upwards [h] with x hx
    refine ⟨SmallPiece_phi_mono.monotone (hx.1 a), le_ciInf fun n => ?_⟩
    exact SmallPiece_phi_mono.monotone (hx.2 _ _ (hba n))
  have hΨi : Integrable Ψ lam := by
    refine Integrable.of_bound hΨm.aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_ciInf fun n => (abs_le.1 (SmallPiece_phi_abs _)).1,
      (ciInf_le (hbdd x) 0).trans (abs_le.1 (SmallPiece_phi_abs _)).2⟩
  have hΨK : ∫ x, Ψ x ∂lam ≤ K a :=
    ge_of_tendsto' (hcont.tendsto.comp hbt) fun n =>
      integral_mono hΨi (hint _) fun x => ciInf_le (hbdd x) n
  have h0 : ∀ᵐ x ∂lam, Ψ x - SmallPiece_phi (Nt a x) = 0 := by
    have hnn : 0 ≤ᵐ[lam] fun x => Ψ x - SmallPiece_phi (Nt a x) := by
      filter_upwards [hle] with x hx
      exact sub_nonneg.2 (hx.1.trans hx.2)
    have hi : Integrable (fun x => Ψ x - SmallPiece_phi (Nt a x)) lam := hΨi.sub (hint a)
    have hz : ∫ x, (Ψ x - SmallPiece_phi (Nt a x)) ∂lam = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
      rw [integral_sub hΨi (hint a)]
      exact sub_nonpos.2 hΨK
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hi).1 hz
  filter_upwards [h0, hle] with x hx0 hx
  refine SmallPiece_phi_mono.injective (le_antisymm (hx.2.trans ?_) hx.1)
  linarith

/-! ### Measurability -/

/-- For upper semicontinuous maps the response of a copy is measurable in the first input. -/
private lemma SmallPiece_hcopy (hev : EvMeasurableStmt) (p e : MapData)
    (hp : UpperSemicontinuous fun q : ℝ × ℝ => (p.ev q.1 q.2).2)
    (he : UpperSemicontinuous fun q : ℝ × ℝ => (e.ev q.1 q.2).1) (lo hi z : ℝ) :
    Measurable fun a => Hcopy p e (Set.Icc lo hi) a z := by
  set S : Set (ℝ × ℝ) := {q | 0 ≤ (p.ev q.1 q.2).2 + (e.ev q.2 z).1} with hS
  have hf : UpperSemicontinuous fun q : ℝ × ℝ => (p.ev q.1 q.2).2 + (e.ev q.2 z).1 :=
    hp.add (he.comp (continuous_snd.prodMk continuous_const))
  have hSc : IsClosed S := hf.isClosed_preimage 0
  have hproj : ∀ K : Set ℝ, IsCompact K → IsClosed {a : ℝ | ∃ s ∈ K, (a, s) ∈ S} := by
    intro K hK
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    have h1 : IsClosed ((fun w : ℝ × K => (w.1, (w.2 : ℝ))) ⁻¹' S) :=
      hSc.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have h2 := isClosedMap_fst_of_compactSpace (X := ℝ) (Y := K) _ h1
    have e1 : Prod.fst '' ((fun w : ℝ × K => (w.1, (w.2 : ℝ))) ⁻¹' S)
        = {a : ℝ | ∃ s ∈ K, (a, s) ∈ S} := by
      ext a
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, w.2.2, hw⟩
      · rintro ⟨s, hs, has⟩
        exact ⟨(a, ⟨s, hs⟩), has, rfl⟩
    rwa [e1] at h2
  set Ta : ℝ → Set ℝ := fun a => {r | r ∈ Set.Icc lo hi ∧ 0 ≤ (p.ev a r).2 + (e.ev r z).1} with hTa
  have hTc : ∀ a, IsClosed (Ta a) := fun a => by
    have h1 : IsClosed ((fun s : ℝ => (a, s)) ⁻¹' S) :=
      hSc.preimage (continuous_const.prodMk continuous_id)
    exact isClosed_Icc.inter h1
  have hbdd : ∀ a, BddBelow (Ta a) := fun a => ⟨lo, fun r hr => hr.1.1⟩
  have hN : MeasurableSet {a | (Ta a).Nonempty} :=
    (hproj (Set.Icc lo hi) isCompact_Icc).measurableSet
  have hrm : Measurable fun a => sInf (Ta a) := by
    refine measurable_of_Iic fun t => ?_
    have e1 : (fun a => sInf (Ta a)) ⁻¹' Set.Iic t
        = {a | ∃ s ∈ Set.Icc lo (min hi t), (a, s) ∈ S}
          ∪ ({a | (Ta a).Nonempty}ᶜ ∩ {_a | (0 : ℝ) ≤ t}) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      by_cases hne : (Ta a).Nonempty
      · simp only [hne, not_true_eq_false, false_and, or_false]
        constructor
        · intro h
          have hm := (hTc a).csInf_mem hne (hbdd a)
          exact ⟨_, ⟨hm.1.1, le_min hm.1.2 h⟩, hm.2⟩
        · rintro ⟨s, hs, has⟩
          exact (csInf_le (hbdd a) ⟨⟨hs.1, hs.2.trans (min_le_left _ _)⟩, has⟩).trans
            (hs.2.trans (min_le_right _ _))
      · have h0 : Ta a = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
        have h1 : ¬ ∃ s ∈ Set.Icc lo (min hi t), (a, s) ∈ S := by
          rintro ⟨s, hs, has⟩
          exact hne ⟨s, ⟨hs.1, hs.2.trans (min_le_left _ _)⟩, has⟩
        rw [h0, Real.sInf_empty]
        constructor
        · intro h
          exact Or.inr ⟨by simp, h⟩
        · rintro (h | h)
          · exact absurd h h1
          · exact h.2
    rw [e1]
    exact (hproj _ isCompact_Icc).measurableSet.union (hN.compl.inter (MeasurableSet.const _))
  have h2 : Measurable fun a => ((e.ev (sInf (Ta a)) z).2 : EReal) := by
    have h3 : Measurable fun a => e.ev (sInf (Ta a)) z :=
      hev.comp (measurable_const.prodMk (hrm.prodMk measurable_const))
    exact measurable_coe_real_ereal.comp h3.snd
  classical
  have e2 : (fun a => Hcopy p e (Set.Icc lo hi) a z)
      = fun a => if (Ta a).Nonempty then ((e.ev (sInf (Ta a)) z).2 : EReal) else ⊥ := by
    funext a
    unfold Hcopy
    congr
  rw [e2]
  exact Measurable.ite hN h2 measurable_const

/-- The window measure of line 1669 has a measurable version with a bounded mass. -/
private lemma SmallPiece_kernel (hev : EvMeasurableStmt) (ρ : Measure MapData)
    (hmono : ∀ᵐ r ∂ρ, Antitone fun z : ℝ => (r.ev z 0).2) (L : ℝ) :
    ∃ κ : Kernel MapData ℝ, (∀ r, κ r Set.univ ≤ ENNReal.ofReal (L ^ 20)) ∧
      ∀ᵐ r ∂ρ, κ r = nu L r := by
  classical
  obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hmono)
  set g : MapData → ℝ → ℝ := fun r z => if r ∈ t then 0 else -(r.ev z 0).2 with hg
  have hgm : ∀ r, Monotone (g r) := by
    intro r x y hxy
    by_cases h : r ∈ t
    · simp [hg, h]
    · have h1 : Antitone fun z : ℝ => (r.ev z 0).2 := by
        by_contra hc
        exact h (hsub hc)
      simp only [hg, ite_eq_right h]
      exact neg_le_neg (h1 hxy)
  have hgr : ∀ z : ℝ, Measurable fun r => g r z := by
    intro z
    have h1 : Measurable fun r : MapData => r.ev z 0 :=
      hev.comp (measurable_id.prodMk (measurable_const (a := (z, (0 : ℝ)))))
    exact Measurable.ite htm measurable_const h1.snd.neg
  set Fs : MapData → StieltjesFunction ℝ := fun r => (hgm r).stieltjesFunction with hFs
  have hFm : ∀ x : ℝ, Measurable fun r => Fs r x := by
    intro x
    refine measurable_of_tendsto_metrizable (f := fun n r => g r (x + 1 / ((n : ℝ) + 1)))
      (fun n => hgr _) (tendsto_pi_nhds.2 fun r => ?_)
    have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h0.const_add x
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact lt_add_of_pos_right x this
    have h2 := ((hgm r).tendsto_rightLim x).comp h1
    have e : Fs r x = Function.rightLim (g r) x := (hgm r).stieltjesFunction_eq x
    rw [e]
    exact h2
  obtain ⟨n0, hn0⟩ := exists_nat_gt (L ^ 10)
  set ρn : MapData → Measure ℝ := fun r => (Fs r).measure.restrict (Set.Ioc (-(n0 : ℝ)) n0) with hρn
  have hfin : ∀ r, IsFiniteMeasure (ρn r) := by
    intro r
    refine ⟨?_⟩
    simp only [hρn, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hρm : Measurable ρn := by
    refine Measurable.measure_of_isPiSystem (S := {s | ∃ l u, id l < id u ∧ Set.Ioc (id l) (id u) = s})
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ)) (isPiSystem_Ioc id id) ?_ ?_
    · rintro s ⟨l, u, -, rfl⟩
      have e : (fun r => ρn r (Set.Ioc (id l) (id u)))
          = fun r => ENNReal.ofReal (Fs r (min u n0) - Fs r (max l (-(n0 : ℝ)))) := by
        funext r
        simp only [hρn, id, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc,
          StieltjesFunction.measure_Ioc]
      rw [e]
      exact ENNReal.measurable_ofReal.comp ((hFm _).sub (hFm _))
    · have e : (fun r => ρn r Set.univ)
          = fun r => ENNReal.ofReal (Fs r n0 - Fs r (-(n0 : ℝ))) := by
        funext r
        simp only [hρn, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
      rw [e]
      exact ENNReal.measurable_ofReal.comp ((hFm _).sub (hFm _))
  set W : Set ℝ := Set.Ico (-(L ^ 10)) (L ^ 10) with hW
  have hWm : MeasurableSet W := measurableSet_Ico
  have hWsub : W ⊆ Set.Ioc (-(n0 : ℝ)) n0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by linarith, by linarith⟩
  set κ0 : MapData → Measure ℝ := fun r =>
    if ρn r W ≤ ENNReal.ofReal (L ^ 20) then (ρn r).restrict W else 0 with hκ0
  have hκm : Measurable κ0 := by
    have hres : Measurable fun m : Measure ℝ => m.restrict W :=
      Measure.measurable_of_measurable_coe _ fun s hs => by
        simp only [Measure.restrict_apply hs]
        exact Measure.measurable_coe (hs.inter hWm)
    refine Measurable.ite ?_ (hres.comp hρm) measurable_const
    exact measurableSet_le ((Measure.measurable_coe hWm).comp hρm) measurable_const
  refine ⟨⟨κ0, hκm⟩, fun r => ?_, ?_⟩
  · change κ0 r Set.univ ≤ _
    simp only [hκ0]
    split_ifs with h
    · rwa [Measure.restrict_apply_univ]
    · simp
  · have hae : ∀ᵐ r ∂ρ, r ∉ t := measure_eq_zero_iff_ae_notMem.1 ht0
    filter_upwards [hae] with r hr
    change κ0 r = nu L r
    have h1 : Antitone fun z : ℝ => (r.ev z 0).2 := by
      by_contra hc
      exact hr (hsub hc)
    have h2 : Monotone fun z : ℝ => -(r.ev z 0).2 := fun x y hxy => neg_le_neg (h1 hxy)
    have e1 : g r = fun z => -(r.ev z 0).2 := by
      funext z
      simp only [hg, ite_eq_right hr]
    have e2 : muZ r = (Fs r).measure := by
      unfold muZ
      rw [dite_eq_left h2]
      simp only [hFs, e1]
    have e3 : (ρn r).restrict W = (muZ r).restrict W := by
      simp only [hρn, e2]
      exact Measure.restrict_restrict_of_subset hWsub
    have e4 : ρn r W = muZ r W := by
      have h := congrArg (fun m : Measure ℝ => m Set.univ) e3
      simpa using h
    unfold nu
    rw [← hW]
    simp only [hκ0, e3, e4]

private lemma SmallPiece_nu_univ (L : ℝ) (r : MapData) :
    nu L r Set.univ ≤ ENNReal.ofReal (L ^ 20) := by
  unfold nu
  split_ifs with h
  · rwa [Measure.restrict_apply_univ]
  · simp

/-! ### One replaced copy -/

private lemma SmallPiece_clamp {A : ℝ} (hA : 0 ≤ A) (t : ℝ) : |max (-A) (min A t)| ≤ A := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma SmallPiece_avg_abs {δ B : ℝ} (hδ : 0 < δ) {h : ℝ → ℝ} (hh : ∀ a, |h a| ≤ B) :
    |avgA δ h| ≤ B := by
  unfold avgA
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) δ) (C := B)
    (f := h) measure_Icc_lt_top (fun a _ => (Real.norm_eq_abs _).trans_le (hh a))
  rw [Real.norm_eq_abs, Real.volume_real_Icc_of_le hδ.le, sub_zero] at h1
  rw [abs_mul, abs_inv, abs_of_pos hδ, inv_mul_le_iff₀ hδ, mul_comm δ]
  exact h1

/-- The formula is bounded whatever the maps are. -/
private lemma SmallPiece_Dtil_abs (μ : ℚ → Measure MapData) (δ : ℝ) (hδ : 0 < δ) (T : ℚ)
    (k j i : ℕ) (C₃ : ℝ) (hA : 0 ≤ C₃ * Real.sqrt (stepLen T k) * Lg k) (hL : 0 ≤ Lg k)
    [IsProbabilityMeasure (μ (postLen T k j))] (p b₀ : MapData) (e : cells k i → MapData) :
    |Dtil μ δ T k j i C₃ p b₀ e| ≤ C₃ * Real.sqrt (stepLen T k) * Lg k * Lg k ^ 20 := by
  set A : ℝ := C₃ * Real.sqrt (stepLen T k) * Lg k with hAd
  unfold Dtil
  refine SmallPiece_avg_abs hδ fun a => ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := A * Lg k ^ 20) (ae_of_all _ fun r => ?_)).trans
    (by rw [probReal_univ, mul_one])
  have h1 : (nu (Lg k) r).real Set.univ ≤ Lg k ^ 20 := by
    refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg hL 20) (SmallPiece_nu_univ _ _)
  have h2 : IsFiniteMeasure (nu (Lg k) r) :=
    ⟨(SmallPiece_nu_univ _ _).trans_lt ENNReal.ofReal_lt_top⟩
  refine (norm_integral_le_of_norm_le_const (C := A) (ae_of_all _ fun v => ?_)).trans
    (mul_le_mul_of_nonneg_left h1 hA)
  rw [Real.norm_eq_abs]
  exact SmallPiece_clamp hA _

/-- Replacing the copy in one cell raises the formula by at most `2 A W` there, and the weights
`W` add up to at most the cap on the mass. -/
private lemma SmallPiece_change (hev : EvMeasurableStmt) (μ : ℚ → Measure MapData) (δ : ℝ)
    (hδ : 0 < δ) (T : ℚ) (k j i : ℕ) (C₃ : ℝ)
    (hA : 0 ≤ C₃ * Real.sqrt (stepLen T k) * Lg k) (hL : 0 ≤ Lg k)
    (hl : (0 : ℝ) ≤ postLen T k j) [IsProbabilityMeasure (μ (postLen T k j))]
    (p b₀ : MapData)
    (hp : UpperSemicontinuous fun q : ℝ × ℝ => (p.ev q.1 q.2).2)
    (hbelow : ∀ a c : ℝ, Tendsto (fun q : ℝ × ℝ => (glue p b₀).ev q.1 q.2)
      (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 ((glue p b₀).ev a c)))
    (hanti : ∀ c : ℝ, Antitone fun a => ((glue p b₀).ev a c).2)
    (hmono : ∀ᵐ r ∂μ (postLen T k j), Antitone fun z : ℝ => (r.ev z 0).2)
    (hleft : ∀ᵐ r ∂μ (postLen T k j), ∀ z : ℝ,
      Tendsto (fun z' => (r.ev z' 0).1) (𝓝[<] z) (𝓝 ((r.ev z 0).1))) :
    ∀ e : cells k i → MapData,
      (∀ n, UpperSemicontinuous fun q : ℝ × ℝ => ((e n).ev q.1 q.2).1) →
      (∑ n, Wcopy μ δ T k j i p e n ≤ Lg k ^ 20) ∧ (∀ n, 0 ≤ Wcopy μ δ T k j i p e n) ∧
      ∀ (n : cells k i) (y : MapData),
        (UpperSemicontinuous fun q : ℝ × ℝ => (y.ev q.1 q.2).1) →
        Dtil μ δ T k j i C₃ p b₀ e - Dtil μ δ T k j i C₃ p b₀ (Function.update e n y)
          ≤ 2 * (C₃ * Real.sqrt (stepLen T k) * Lg k) * Wcopy μ δ T k j i p e n := by
  classical
  set A : ℝ := C₃ * Real.sqrt (stepLen T k) * Lg k with hAd
  set ρ : Measure MapData := μ (postLen T k j) with hρ
  set pb : MapData := glue p b₀ with hpb
  obtain ⟨κ, hκle, hκae⟩ := SmallPiece_kernel hev ρ hmono (Lg k)
  have hκfin : IsFiniteKernel κ := ⟨⟨ENNReal.ofReal (Lg k ^ 20), ENNReal.ofReal_lt_top, hκle⟩⟩
  set lam : Measure (MapData × ℝ) := ρ ⊗ₘ κ with hlam
  have hlamu : lam Set.univ ≤ ENNReal.ofReal (Lg k ^ 20) := by
    rw [hlam, Measure.compProd_apply MeasurableSet.univ]
    refine (lintegral_mono fun r => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    simpa using hκle r
  have hlamfin : IsFiniteMeasure lam := ⟨hlamu.trans_lt ENNReal.ofReal_lt_top⟩
  have hlamr : lam.real Set.univ ≤ Lg k ^ 20 :=
    ENNReal.toReal_le_of_le_ofReal (pow_nonneg hL 20) hlamu
  -- the supremum up to `v` and its measurable version
  set N : ℝ → MapData × ℝ → EReal := fun a x =>
    ⨆ z : ℝ, ⨆ _ : z ≤ x.2, ((sumHJ pb x.1 a z : ℝ) : EReal) with hN
  set Nt : ℝ → MapData × ℝ → EReal := fun a x =>
    ⨆ q : ℚ, ⨆ _ : (q : ℝ) < x.2, ((sumHJ pb x.1 a q : ℝ) : EReal) with hNt
  have hrz : ∀ z : ℝ, Measurable fun r : MapData => (r.ev z 0).1 := by
    intro z
    have h1 : Measurable fun r : MapData => r.ev z 0 :=
      hev.comp (measurable_id.prodMk (measurable_const (a := (z, (0 : ℝ)))))
    exact h1.fst
  have hpbz : ∀ z : ℝ, Measurable fun a : ℝ => (pb.ev a z).2 := by
    intro z
    have h1 : Measurable fun a : ℝ => pb.ev a z :=
      hev.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    exact h1.snd
  have hNtm : Measurable fun w : ℝ × (MapData × ℝ) => Nt w.1 w.2 := by
    refine Measurable.iSup fun q => ?_
    have h1 : Measurable fun w : ℝ × (MapData × ℝ) => ((sumHJ pb w.2.1 w.1 q : ℝ) : EReal) :=
      measurable_coe_real_ereal.comp
        (((hpbz q).comp measurable_fst).add ((hrz q).comp (measurable_fst.comp measurable_snd)))
    have h2 : MeasurableSet {w : ℝ × (MapData × ℝ) | (q : ℝ) < w.2.2} :=
      measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)
    have e : (fun w : ℝ × (MapData × ℝ) =>
          ⨆ _ : (q : ℝ) < w.2.2, ((sumHJ pb w.2.1 w.1 q : ℝ) : EReal))
        = fun w => if (q : ℝ) < w.2.2 then ((sumHJ pb w.2.1 w.1 q : ℝ) : EReal) else ⊥ := by
      funext w
      rw [iSup_eq_if]
    rw [e]
    exact Measurable.ite h2 h1 measurable_const
  have hae : ∀ᵐ a : ℝ, ∀ᵐ x ∂lam, N a x = Nt a x := by
    refine SmallPiece_ae_eq lam N Nt (fun a => hNtm.comp (measurable_const.prodMk measurable_id))
      (fun x a b hab => ?_) ?_
    · exact iSup₂_mono fun q _ => EReal.coe_le_coe_iff.2 (add_le_add (hanti q hab) le_rfl)
    · have h1 : ∀ᵐ x ∂lam, ∀ z : ℝ,
          Tendsto (fun z' => (x.1.ev z' 0).1) (𝓝[<] z) (𝓝 ((x.1.ev z 0).1)) := by
        have h2 : lam.map Prod.fst ≪ ρ := by
          refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
          rw [Measure.map_apply measurable_fst hs, hlam,
            Measure.compProd_apply (measurable_fst hs)]
          have h3 : ∀ᵐ r ∂ρ, κ r (Prod.mk r ⁻¹' (Prod.fst ⁻¹' s)) = 0 := by
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with r hr
            have : Prod.mk r ⁻¹' (Prod.fst ⁻¹' s : Set (MapData × ℝ)) = ∅ := by
              ext v; simp [hr]
            rw [this, measure_empty]
          rw [lintegral_congr_ae h3, lintegral_zero]
        exact ae_of_ae_map measurable_fst.aemeasurable (h2.ae_le hleft)
      filter_upwards [h1] with x hx
      refine ⟨fun a => ?_, fun b a hba => ?_⟩
      · exact iSup₂_le fun q hq => le_iSup₂ (f := fun (z : ℝ) (_ : z ≤ x.2) =>
          ((sumHJ pb x.1 a z : ℝ) : EReal)) (q : ℝ) hq.le
      · exact iSup₂_le fun y hy => SmallPiece_sandwich pb hbelow hanti (fun z => (x.1.ev z 0).1)
          hx hba hy
  -- the terms of the copies
  intro e he
  set Mc : cells k i → ℝ → MapData × ℝ → EReal := fun n a x =>
    Mcopy p (e n) x.1 (cellI k i n) (cellC k i n) a x.2 with hMc
  have hMcm : ∀ (e' : cells k i → MapData),
      (∀ n, UpperSemicontinuous fun q : ℝ × ℝ => ((e' n).ev q.1 q.2).1) → ∀ n : cells k i,
      Measurable fun w : ℝ × (MapData × ℝ) =>
        Mcopy p (e' n) w.2.1 (cellI k i n) (cellC k i n) w.1 w.2.2 := by
    intro e' he' n
    have e1 : (fun w : ℝ × (MapData × ℝ) =>
          Mcopy p (e' n) w.2.1 (cellI k i n) (cellC k i n) w.1 w.2.2)
        = fun w => ⨆ z : ℚ, if (z : ℝ) ∈ cellC k i n ∧ (z : ℝ) ≤ w.2.2 then
            Hcopy p (e' n) (cellI k i n) w.1 z + ((w.2.1.ev (z : ℝ) 0).1 : EReal) else ⊥ := by
      funext w
      unfold Mcopy
      rw [iSup_subtype]
      exact iSup_congr fun z => by rw [iSup_eq_dif]; split_ifs <;> rfl
    rw [e1]
    refine Measurable.iSup fun z => Measurable.ite ?_ ?_ measurable_const
    · exact (MeasurableSet.const _).inter
        (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))
    · have h1 : Measurable fun a : ℝ => Hcopy p (e' n) (cellI k i n) a z :=
        SmallPiece_hcopy hev p (e' n) hp (he' n) _ _ _
      exact (h1.comp measurable_fst).add (measurable_coe_real_ereal.comp
        ((hrz z).comp (measurable_fst.comp measurable_snd)))
  set X : (cells k i → MapData) → ℝ → MapData × ℝ → ℝ := fun e' a x =>
    max (-A) (min A (gE (postLen T k j) δ
        (⨆ n : cells k i, Mcopy p (e' n) x.1 (cellI k i n) (cellC k i n) a x.2)
      - gcut (postLen T k j) δ (Nt a x).toReal)) with hX
  have hgcutm : Measurable fun y : ℝ => gcut (postLen T k j) δ y := by
    unfold gcut
    exact measurable_const.min (measurable_const.max
      ((measurable_const.mul measurable_id).div_const δ))
  have hgEm : Measurable fun y : EReal => gE (postLen T k j) δ y := by
    unfold gE
    refine Measurable.ite (measurableSet_singleton _) measurable_const
      (Measurable.ite (measurableSet_singleton _) measurable_const ?_)
    exact hgcutm.comp measurable_ereal_toReal
  have hXm : ∀ (e' : cells k i → MapData),
      (∀ n, UpperSemicontinuous fun q : ℝ × ℝ => ((e' n).ev q.1 q.2).1) →
      Measurable fun w : ℝ × (MapData × ℝ) => X e' w.1 w.2 := by
    intro e' he'
    refine measurable_const.max (measurable_const.min ((hgEm.comp ?_).sub (hgcutm.comp ?_)))
    · exact Measurable.iSup fun n => hMcm e' he' n
    · exact measurable_ereal_toReal.comp hNtm
  have hXb : ∀ (e' : cells k i → MapData) a x, ‖X e' a x‖ ≤ A := fun e' a x =>
    (Real.norm_eq_abs _).trans_le (SmallPiece_clamp hA _)
  have hXi : ∀ (e' : cells k i → MapData),
      (∀ n, UpperSemicontinuous fun q : ℝ × ℝ => ((e' n).ev q.1 q.2).1) → ∀ a,
      Integrable (X e' a) lam := fun e' he' a =>
    Integrable.of_bound ((hXm e' he').comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable A (ae_of_all _ (hXb e' a))
  -- the formula as an integral against `lam`
  have hD : ∀ (e' : cells k i → MapData),
      (∀ n, UpperSemicontinuous fun q : ℝ × ℝ => ((e' n).ev q.1 q.2).1) →
      Dtil μ δ T k j i C₃ p b₀ e' = avgA δ fun a => ∫ x, X e' a x ∂lam := by
    intro e' he'
    unfold Dtil avgA
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with a ha
    have h1 : ∀ᵐ r ∂ρ, ∀ᵐ v ∂κ r, N a (r, v) = Nt a (r, v) := by
      rw [hlam] at ha
      exact Measure.ae_ae_of_ae_compProd ha
    have h2 := Measure.integral_compProd (μ := ρ) (κ := κ) (f := X e' a) (hXi e' he' a)
    rw [hlam, h2]
    refine integral_congr_ae ?_
    filter_upwards [h1, hκae] with r hr hk
    rw [← hk]
    refine integral_congr_ae ?_
    filter_upwards [hr] with v hv
    have e2 : Mval pb r a v = (Nt a (r, v)).toReal := by
      rw [← hv]
      exact SmallPiece_sSup (sumHJ pb r a) v
    simp only [hX, ← hpb, e2]
    rfl
  -- the sets on which a cell is the first maximiser
  set S : cells k i → ℝ → Set (MapData × ℝ) := fun n a =>
    {x | IsFirst (fun n' => Mc n' a x) n} with hS
  have hSm : ∀ n, MeasurableSet {w : ℝ × (MapData × ℝ) | w.2 ∈ S n w.1} := by
    intro n
    have e1 : {w : ℝ × (MapData × ℝ) | w.2 ∈ S n w.1}
        = (⋂ n', {w | Mc n' w.1 w.2 ≤ Mc n w.1 w.2}) ∩
          ⋂ n' : cells k i, ⋂ _ : (n' : ℤ) < n, {w | Mc n' w.1 w.2 < Mc n w.1 w.2} := by
      ext w
      simp only [hS, IsFirst, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e1]
    refine (MeasurableSet.iInter fun n' => ?_).inter
      (MeasurableSet.iInter fun n' => MeasurableSet.iInter fun _ => ?_)
    · exact measurableSet_le (hMcm e he n') (hMcm e he n)
    · exact measurableSet_lt (hMcm e he n') (hMcm e he n)
  have hSa : ∀ n a, MeasurableSet (S n a) := fun n a =>
    (hSm n).preimage (measurable_const.prodMk measurable_id : Measurable fun x => (a, x))
  have hSr : ∀ n, Measurable fun a => lam.real (S n a) := fun n =>
    (measurable_measure_prodMk_left (ν := lam) (hSm n)).ennreal_toReal
  have hWe : ∀ n, Wcopy μ δ T k j i p e n = avgA δ fun a => lam.real (S n a) := by
    intro n
    unfold Wcopy avgA
    congr 1
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change ∫ r, (nu (Lg k) r).real {v | IsFirst (fun n' => Mc n' a (r, v)) n} ∂ρ = lam.real (S n a)
    have h1 : lam (S n a) = ∫⁻ r, κ r (Prod.mk r ⁻¹' S n a) ∂ρ := by
      rw [hlam, Measure.compProd_apply (hSa n a)]
    rw [measureReal_def, h1, ← integral_toReal
      (Kernel.measurable_kernel_prodMk_left (hSa n a)).aemeasurable
      (ae_of_all _ fun r => (measure_lt_top (κ r) _))]
    refine integral_congr_ae ?_
    filter_upwards [hκae] with r hr
    rw [← hr]
    rfl
  have hSint : ∀ n, Integrable (fun a => lam.real (S n a)) (volume.restrict (Set.Icc 0 δ)) := by
    intro n
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) δ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    refine Integrable.of_bound (hSr n).aestronglyMeasurable (lam.real Set.univ)
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (Set.subset_univ _)
  have hdisj : ∀ a, (∑ n, lam.real (S n a)) ≤ Lg k ^ 20 := by
    intro a
    rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun n => S n a) ?_
      (fun n _ => hSa n a)]
    · exact (measureReal_mono (Set.subset_univ _)).trans hlamr
    · intro n _ m _ hnm
      refine Set.disjoint_left.2 fun x hx hy => hnm (Subtype.ext ?_)
      rcases lt_trichotomy (n : ℤ) m with h | h | h
      · exact absurd ((hy.2 n h).trans_le (hx.1 m)) (lt_irrefl _)
      · exact h
      · exact absurd ((hx.2 m h).trans_le (hy.1 n)) (lt_irrefl _)
  refine ⟨?_, fun n => ?_, fun n y hy => ?_⟩
  · simp only [hWe, avgA]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun n _ => hSint n]
    have h1 := SmallPiece_avg_abs hδ (h := fun a => ∑ n, lam.real (S n a)) (B := Lg k ^ 20)
      (fun a => by
        rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => measureReal_nonneg)]
        exact hdisj a)
    exact (le_abs_self _).trans h1
  · rw [hWe]
    exact mul_nonneg (inv_nonneg.2 hδ.le) (integral_nonneg fun a => measureReal_nonneg)
  · set e' : cells k i → MapData := Function.update e n y with he'd
    have he' : ∀ m, UpperSemicontinuous fun q : ℝ × ℝ => ((e' m).ev q.1 q.2).1 := by
      intro m
      by_cases h : m = n
      · subst h; simpa [he'd] using hy
      · simpa [he'd, Function.update_of_ne h] using he m
    have hgEmono : Monotone fun y : EReal => gE (postLen T k j) δ y := by
      have hg01 : ∀ t : ℝ, 0 ≤ gcut (postLen T k j) δ t ∧ gcut (postLen T k j) δ t ≤ 1 :=
        fun t => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
      have hgm : Monotone fun t : ℝ => gcut (postLen T k j) δ t := by
        intro a b hab
        unfold gcut
        exact min_le_min le_rfl (max_le_max le_rfl
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hl) hδ.le))
      intro a b hab
      unfold gE
      dsimp only
      by_cases ha : a = ⊥
      · rw [ite_eq_left ha]
        split_ifs
        · exact le_rfl
        · exact zero_le_one
        · exact (hg01 _).1
      have hb : b ≠ ⊥ := fun h => ha (le_bot_iff.1 (h ▸ hab))
      rw [ite_eq_right ha, ite_eq_right hb]
      by_cases hbt : b = ⊤
      · rw [ite_eq_left hbt]
        split_ifs
        · exact le_rfl
        · exact (hg01 _).2
      have hat : a ≠ ⊤ := fun h => hbt (top_le_iff.1 (h ▸ hab))
      rw [ite_eq_right hat, ite_eq_right hbt]
      exact hgm (EReal.toReal_le_toReal hab ha hbt)
    have hpt : ∀ a x, X e a x ≤ X e' a x + (S n a).indicator (fun _ => 2 * A) x := by
      intro a x
      by_cases hx : x ∈ S n a
      · rw [Set.indicator_of_mem hx]
        have h1 := (abs_le.1 (SmallPiece_clamp hA (gE (postLen T k j) δ
          (⨆ n : cells k i, Mcopy p (e n) x.1 (cellI k i n) (cellC k i n) a x.2)
          - gcut (postLen T k j) δ (Nt a x).toReal))).2
        have h2 := (abs_le.1 (SmallPiece_clamp hA (gE (postLen T k j) δ
          (⨆ n : cells k i, Mcopy p (e' n) x.1 (cellI k i n) (cellC k i n) a x.2)
          - gcut (postLen T k j) δ (Nt a x).toReal))).1
        simp only [hX]
        linarith
      · rw [Set.indicator_of_notMem hx, add_zero]
        have h1 : (⨆ m : cells k i, Mcopy p (e m) x.1 (cellI k i m) (cellC k i m) a x.2)
            ≤ ⨆ m : cells k i, Mcopy p (e' m) x.1 (cellI k i m) (cellC k i m) a x.2 := by
          have h2 : ∃ m, m ≠ n ∧ Mc n a x ≤ Mc m a x := by
            by_contra hc
            simp only [not_exists, not_and, not_le] at hc
            refine hx ⟨fun m => ?_, fun m hm => ?_⟩
            · by_cases h : m = n
              · subst h; exact le_rfl
              · exact (hc m h).le
            · exact hc m fun h => by rw [h] at hm; exact lt_irrefl _ hm
          obtain ⟨m, hm, hle⟩ := h2
          have h3 : ∀ m' : cells k i, m' ≠ n → Mc m' a x
              ≤ ⨆ m : cells k i, Mcopy p (e' m) x.1 (cellI k i m) (cellC k i m) a x.2 := by
            intro m' hm'
            refine le_trans (le_of_eq ?_) (le_iSup (fun m : cells k i =>
              Mcopy p (e' m) x.1 (cellI k i m) (cellC k i m) a x.2) m')
            simp only [hMc, he'd, Function.update_of_ne hm']
          refine iSup_le fun m' => ?_
          by_cases h : m' = n
          · subst h; exact hle.trans (h3 m hm)
          · exact h3 m' h
        simp only [hX]
        exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right (hgEmono h1) _))
    have hint : ∀ a, ∫ x, X e a x ∂lam ≤ ∫ x, X e' a x ∂lam + 2 * A * lam.real (S n a) := by
      intro a
      have h1 : Integrable ((S n a).indicator fun _ => 2 * A) lam :=
        (integrable_const _).indicator (hSa n a)
      refine (integral_mono (hXi e he a) ((hXi e' he' a).add h1) (hpt a)).trans (le_of_eq ?_)
      rw [integral_add' (hXi e' he' a) h1, integral_indicator_const _ (hSa n a), smul_eq_mul,
        mul_comm]
    have hai : ∀ (e'' : cells k i → MapData),
        (∀ n, UpperSemicontinuous fun q : ℝ × ℝ => ((e'' n).ev q.1 q.2).1) →
        Integrable (fun a => ∫ x, X e'' a x ∂lam) (volume.restrict (Set.Icc 0 δ)) := by
      intro e'' he''
      have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) δ)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
      refine Integrable.of_bound ((hXm e'' he'').stronglyMeasurable.integral_prod_right'
        (ν := lam)).aestronglyMeasurable (A * lam.real Set.univ) (ae_of_all _ fun a => ?_)
      exact norm_integral_le_of_norm_le_const (ae_of_all _ (hXb e'' a))
    have h2 : ∫ a in Set.Icc 0 δ, ∫ x, X e a x ∂lam
        ≤ (∫ a in Set.Icc 0 δ, ∫ x, X e' a x ∂lam)
          + 2 * A * ∫ a in Set.Icc 0 δ, lam.real (S n a) := by
      rw [← integral_const_mul, ← integral_add (hai e' he') ((hSint n).const_mul _)]
      exact integral_mono (hai e he) ((hai e' he').add ((hSint n).const_mul _)) hint
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hδ.le)
    rw [hD e he, hD e' he', hWe]
    unfold avgA
    rw [mul_add, mul_left_comm (δ⁻¹) (2 * A)] at h3
    linarith

/-! ### The proof -/

theorem SmallPiece_holds : SmallPiece := by
  classical
  intro hev hglue μ hL _ hS _ hAg δ hδ hδ1 T hT ε hε
  obtain ⟨C30, hA'⟩ := hAg δ hδ hδ1 T hT
  set C3 : ℝ := max C30 1 with hC3
  have hC3pos : 0 < C3 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε0 : ℝ := min (ε / 4) (ε / (16 * C3 ^ 2)) with hε0d
  have hε0 : 0 < ε0 := lt_min (by positivity) (by positivity)
  obtain ⟨C0, C, hC0, hC, hstrip⟩ := hS
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hcast : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hA' C3 (le_max_left _ _) ε0 hε0 22, eventually_ge_atTop 2,
    hcast.eventually_ge_atTop (560 * C0 * (T : ℝ) ^ (3 / 2 : ℝ)),
    hcast.eventually_ge_atTop (C * (2 * 4 ^ 20 + 2))] with k hk hk2 hkC0 hkC j hj
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans one_le_two hk2)
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le one_pos hk1
  have hLg : 0 < Lg k := by
    have h1 : (1 : ℝ) < k := by exact_mod_cast hk2
    exact Real.log_pos (one_lt_pow₀ h1 (by norm_num))
  have hLg4 : Lg k = 4 * Real.log k := by
    unfold Lg
    rw [Real.log_pow]
    norm_num
  have hLgle : Lg k ≤ 4 * k := by
    rw [hLg4]
    have := Real.log_le_sub_one_of_pos hkpos
    linarith
  have hm : 0 < stepLen T k := by
    unfold stepLen
    exact div_pos hT (pow_pos (by exact_mod_cast (lt_of_lt_of_le two_pos hk2)) 4)
  have hmR : (stepLen T k : ℝ) = (T : ℝ) / (k : ℝ) ^ 4 := by
    unfold stepLen
    push_cast
    ring
  have hLinv : (0 : ℝ) < (Lg k ^ 4)⁻¹ := inv_pos.2 (pow_pos hLg 4)
  have hpre : 0 < preLen T k j := by
    have h : (0 : ℝ) < preLen T k j := lt_of_lt_of_le hLinv hj.2.1
    exact_mod_cast h
  have hpost : 0 < postLen T k j := by
    have h : (0 : ℝ) < postLen T k j := lt_of_lt_of_le hLinv hj.2.2
    exact_mod_cast h
  have hPm := hL.prob _ hm
  have hPpre := hL.prob _ hpre
  have hPpost := hL.prob _ hpost
  set μm : Measure MapData := μ (stepLen T k) with hμm
  set μpre : Measure MapData := μ (preLen T k j) with hμpre
  set A : ℝ := C3 * Real.sqrt (stepLen T k) * Lg k with hAd
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hC3pos.le (Real.sqrt_nonneg _)) hLg.le
  -- the couplings of the copies
  have hΓ : ∀ i : Fin (k ^ 4), ∃ Γ : Measure (MapData × (cells k i → MapData)),
      IsCopyCoupling μm k i Γ := by
    intro i
    have hu : 1 ≤ 70 * Lg k := by
      have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log two_pos (by exact_mod_cast hk2)
      have h3 := Real.log_two_gt_d9
      rw [hLg4]
      linarith
    have hlohi : ∀ n : cells k i, offs k i + (n : ℤ) * gridW k + marg k / 4
        ≤ offs k i + ((n : ℤ) + 1) * gridW k - marg k / 4 := by
      intro n
      have h1 : marg k ≤ gridW k := by
        unfold marg gridW
        exact inv_anti₀ (pow_pos hkpos 2) (pow_le_pow_right₀ hk1 (by norm_num))
      have h2 : 0 ≤ marg k := by unfold marg; positivity
      nlinarith
    have hsep : C0 * (70 * Lg k) * (stepLen T k : ℝ) ^ (3 / 2 : ℝ) ≤ marg k / 2 := by
      have h1 : (stepLen T k : ℝ) ^ (3 / 2 : ℝ) = (T : ℝ) ^ (3 / 2 : ℝ) / (k : ℝ) ^ 6 := by
        rw [hmR, Real.div_rpow hTR.le (pow_nonneg hkpos.le 4), ← Real.rpow_natCast_mul hkpos.le]
        have : ((4 : ℕ) : ℝ) * (3 / 2) = ((6 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [h1]
      unfold marg
      set t : ℝ := (T : ℝ) ^ (3 / 2 : ℝ) with ht
      have ht0 : 0 ≤ t := Real.rpow_nonneg hTR.le _
      have h2 : C0 * (70 * Lg k) * t ≤ 280 * C0 * t * k := by
        have h3 : C0 * (70 * Lg k) ≤ C0 * (70 * (4 * k)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0.le
        have h4 := mul_le_mul_of_nonneg_right h3 ht0
        nlinarith
      have h5 : 560 * C0 * t * k ≤ (k : ℝ) ^ 3 := by
        have h6 : 560 * C0 * t * k ≤ k * k := mul_le_mul_of_nonneg_right hkC0 hkpos.le
        have h7 : (k : ℝ) * k ≤ (k : ℝ) ^ 3 := by
          have := pow_le_pow_right₀ hk1 (show 2 ≤ 3 by norm_num)
          rwa [pow_two] at this
        exact h6.trans h7
      have h8 : C0 * (70 * Lg k) * t * ((k : ℝ) ^ 3 * 2) ≤ 1 * (k : ℝ) ^ 6 := by
        have h9 : C0 * (70 * Lg k) * t * 2 ≤ (k : ℝ) ^ 3 := by linarith
        have h10 := mul_le_mul_of_nonneg_right h9 (pow_nonneg hkpos.le 3)
        have e : (k : ℝ) ^ 6 = (k : ℝ) ^ 3 * (k : ℝ) ^ 3 := by ring
        rw [e]
        linarith
      have e1 : C0 * (70 * Lg k) * (t / (k : ℝ) ^ 6)
          = C0 * (70 * Lg k) * t / (k : ℝ) ^ 6 := by ring
      have e2 : ((k : ℝ) ^ 3)⁻¹ / 2 = 1 / ((k : ℝ) ^ 3 * 2) := by
        rw [one_div, mul_inv, div_eq_mul_inv]
      rw [e1, e2, div_le_div_iff₀ (pow_pos hkpos 6) (mul_pos (pow_pos hkpos 3) two_pos)]
      exact h8
    obtain ⟨Γ, h1, h2, h3⟩ := hstrip (stepLen T k) hm (70 * Lg k) hu (cells k i)
      (fun n => offs k i + (n : ℤ) * gridW k + marg k / 4)
      (fun n => offs k i + ((n : ℤ) + 1) * gridW k - marg k / 4) hlohi (by
        intro n n' hne x hx y hy
        refine hsep.trans ?_
        have hw : 0 ≤ gridW k := by unfold gridW; positivity
        have hkey : ∀ a b : ℤ, a < b → ∀ x y : ℝ,
            x ≤ offs k i + ((a : ℝ) + 1) * gridW k - marg k / 4 →
            offs k i + (b : ℝ) * gridW k + marg k / 4 ≤ y → marg k / 2 ≤ y - x := by
          intro a b hab x y hx hy
          have h1 : ((a : ℝ) + 1) * gridW k ≤ (b : ℝ) * gridW k :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hw
          linarith
        rcases lt_or_gt_of_ne (show (n : ℤ) ≠ n' from fun h => hne (Subtype.ext h)) with h | h
        · rw [abs_sub_comm]
          exact (hkey _ _ h x y hx.2 hy.1).trans (le_abs_self _)
        · exact (hkey _ _ h y x hy.2 hx.1).trans (le_abs_self _))
    refine ⟨Γ, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have hcard : (Fintype.card (cells k i) : ℝ) ≤ 2 * Lg k ^ 20 * (k : ℝ) ^ 2 + 2 := by
      rw [Fintype.card_coe]
      unfold cells
      rw [Int.card_Icc]
      set x : ℝ := (-(Lg k ^ 20) - offs k i) / gridW k with hx
      set y : ℝ := (Lg k ^ 20 - offs k i) / gridW k with hy
      have hxy : y - x = 2 * Lg k ^ 20 * (k : ℝ) ^ 2 := by
        simp only [hx, hy, gridW, div_inv_eq_mul]
        ring
      have h1 := Int.floor_le y
      have h2 := Int.le_ceil x
      have h3 : 0 ≤ 2 * Lg k ^ 20 * (k : ℝ) ^ 2 + 2 := by positivity
      set z : ℤ := ⌊y⌋ + 1 - (⌈x⌉ - 1) with hz
      have h4 : (z : ℝ) ≤ 2 * Lg k ^ 20 * (k : ℝ) ^ 2 + 2 := by
        rw [hz]
        push_cast
        linarith
      rcases le_total 0 z with h | h
      · have e : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h
        rw [e]
        exact h4
      · rw [Int.toNat_of_nonpos h]
        simpa using h3
    have hexp : Real.exp (-(70 * Lg k)) = (((k : ℝ) ^ 4) ^ 70)⁻¹ := by
      rw [Real.exp_neg]
      congr 1
      have : (70 : ℝ) = ((70 : ℕ) : ℝ) := by norm_num
      rw [this, Real.exp_nat_mul]
      unfold Lg
      rw [Real.exp_log (pow_pos hkpos 4)]
    have hcard2 : C * (Fintype.card (cells k i) : ℝ) ≤ ((k : ℝ) ^ 4) ^ 10 := by
      have h1 : 2 * Lg k ^ 20 * (k : ℝ) ^ 2 + 2 ≤ (2 * 4 ^ 20 + 2) * (k : ℝ) ^ 22 := by
        have h2 : Lg k ^ 20 ≤ (4 * (k : ℝ)) ^ 20 := pow_le_pow_left₀ hLg.le hLgle 20
        rw [mul_pow] at h2
        have h3 : Lg k ^ 20 * (k : ℝ) ^ 2 ≤ 4 ^ 20 * (k : ℝ) ^ 22 := by
          have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hkpos.le 2)
          have e : (k : ℝ) ^ 22 = (k : ℝ) ^ 20 * (k : ℝ) ^ 2 := by rw [← pow_add]
          rw [e, ← mul_assoc]
          exact h4
        have h5 : (1 : ℝ) ≤ (k : ℝ) ^ 22 := one_le_pow₀ hk1
        linarith
      have h6 : C * (Fintype.card (cells k i) : ℝ)
          ≤ C * ((2 * 4 ^ 20 + 2) * (k : ℝ) ^ 22) :=
        mul_le_mul_of_nonneg_left (hcard.trans h1) hC.le
      have h7 : C * ((2 * 4 ^ 20 + 2) * (k : ℝ) ^ 22) ≤ (k : ℝ) * (k : ℝ) ^ 22 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hkC (pow_nonneg hkpos.le 22)
      have h8 : (k : ℝ) * (k : ℝ) ^ 22 ≤ ((k : ℝ) ^ 4) ^ 10 := by
        rw [← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ hk1 (by norm_num)
      exact h6.trans (h7.trans h8)
    rw [hexp]
    have hK : (0 : ℝ) < (k : ℝ) ^ 4 := pow_pos hkpos 4
    have e : (((k : ℝ) ^ 4) ^ 60)⁻¹ = ((k : ℝ) ^ 4) ^ 10 * (((k : ℝ) ^ 4) ^ 70)⁻¹ := by
      have h70 : ((k : ℝ) ^ 4) ^ 70 = ((k : ℝ) ^ 4) ^ 10 * ((k : ℝ) ^ 4) ^ 60 := by
        rw [← pow_add]
      rw [h70, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 10 hK.ne'), one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right hcard2 (inv_nonneg.2 (pow_nonneg hK.le 70))
  choose Γ hΓc using hΓ
  obtain ⟨hDm, herr, hW⟩ := hk j hj Γ hΓc
  -- the function of the data whose variance is bounded
  have hcast1 : stepCost μ δ T k j
      = ∫⁻ p, evariance (fval μ δ (preLen T k j) (postLen T k j) p) μm ∂μpre := by
    unfold stepCost lawAt
    rw [ite_eq_right hpre.ne']
  set f : MapData → MapData → ℝ := fval μ δ (preLen T k j) (postLen T k j) with hf
  have hfm : Measurable fun z : MapData × MapData => f z.1 z.2 := by
    have hY : Measurable fun d : MapData => Yof δ d := by
      have h1 : Measurable fun w : (MapData × ℝ) × ℝ => (w.1.1.ev w.1.2 w.2).2 :=
        (hev.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).snd
      have h2 := h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc 0 δ))
      have h3 := h2.integral_prod_right' (ν := volume.restrict (Set.Icc 0 δ))
      exact h3.measurable.const_mul _
    have hj3 : Measurable fun w : (MapData × MapData) × MapData =>
        glue (glue w.1.1 w.1.2) w.2 :=
      hglue.comp ((hglue.comp measurable_fst).prodMk measurable_snd)
    have h4 := (hY.comp hj3).stronglyMeasurable.integral_prod_right' (ν := μ (postLen T k j))
    have e : (fun z : MapData × MapData => f z.1 z.2)
        = fun z => ∫ r, Yof δ (glue (glue z.1 z.2) r) ∂μ (postLen T k j) := by
      funext z
      simp only [hf, fval, lawAt, join3, ite_eq_right hpre.ne', ite_eq_right hpost.ne']
    rw [e]
    exact h4.measurable
  set c : ℝ≥0∞ := ENNReal.ofReal (4 * A ^ 2 * Lg k ^ 20) with hc
  set E : Fin (k ^ 4) → MapData → ℝ≥0∞ := fun i p =>
    ∫⁻ b₀, ∫⁻ q, ENNReal.ofReal ((f p q.1 - f p b₀ - Dtil μ δ T k j i C3 p b₀ q.2) ^ 2)
      ∂Γ i ∂μm with hE
  set B : Fin (k ^ 4) → MapData → ℝ≥0∞ := fun i p =>
    ∫⁻ e, ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n)
      ∂(Measure.pi fun _ : cells k i => μm) with hB
  -- one offset
  have hone : ∀ i : Fin (k ^ 4),
      stepCost μ δ T k j ≤ 2 * (∫⁻ p, E i p ∂μpre) + 2 * (c * ∫⁻ p, B i p ∂μpre) := by
    intro i
    have hΓp : IsProbabilityMeasure (Γ i) := by
      refine ⟨?_⟩
      have h := congrArg (fun m : Measure MapData => m Set.univ) (hΓc i).1
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
    set π : Measure (cells k i → MapData) := Measure.pi fun _ => μm with hπ
    have h1m : MeasurePreserving Prod.fst (Γ i) μm := ⟨measurable_fst, (hΓc i).1⟩
    have h2m : MeasurePreserving Prod.snd (Γ i) π := ⟨measurable_snd, (hΓc i).2.1⟩
    -- measurability of the error term
    have hF : AEMeasurable (fun w : MapData × (MapData × (MapData × (cells k i → MapData))) =>
        ENNReal.ofReal ((f w.1 w.2.2.1 - f w.1 w.2.1
          - Dtil μ δ T k j i C3 w.1 w.2.1 w.2.2.2) ^ 2)) (μpre.prod (μm.prod (Γ i))) := by
      have h3 : MeasurePreserving (Prod.map id (Prod.map id Prod.snd) :
            MapData × (MapData × (MapData × (cells k i → MapData))) →
              MapData × (MapData × (cells k i → MapData)))
          (μpre.prod (μm.prod (Γ i))) (μpre.prod (μm.prod π)) :=
        (MeasurePreserving.id μpre).prod ((MeasurePreserving.id μm).prod h2m)
      have h4 := (hDm i).comp_quasiMeasurePreserving h3.quasiMeasurePreserving
      have h5 : Measurable fun w : MapData × (MapData × (MapData × (cells k i → MapData))) =>
          f w.1 w.2.2.1 :=
        hfm.comp (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      have h6 : Measurable fun w : MapData × (MapData × (MapData × (cells k i → MapData))) =>
          f w.1 w.2.1 := hfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      exact (((h5.sub h6).aemeasurable.sub h4).pow_const 2).ennreal_ofReal
    have hEm : AEMeasurable (E i) μpre := by
      refine hF.lintegral_prod_right'.congr ?_
      filter_upwards [hF.aestronglyMeasurable.prodMk_left] with p hp
      exact lintegral_prod _ hp.aemeasurable
    -- the bound at fixed `p` and `b₀`
    have hptw : ∀ᵐ p ∂μpre, evariance (f p) μm ≤ 2 * E i p + 2 * (c * B i p) := by
      have hslice : ∀ᵐ p ∂μpre, ∀ᵐ b₀ ∂μm,
          AEMeasurable (fun e => Dtil μ δ T k j i C3 p b₀ e) π := by
        filter_upwards [(hDm i).aestronglyMeasurable.prodMk_left] with p hp
        filter_upwards [hp.prodMk_left] with b₀ hb
        exact hb.aemeasurable
      have hglued : ∀ᵐ p ∂μpre, ∀ᵐ b₀ ∂μm,
          (∀ a c : ℝ, Tendsto (fun q : ℝ × ℝ => (glue p b₀).ev q.1 q.2)
            (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 ((glue p b₀).ev a c))) ∧
          ∀ c : ℝ, Antitone fun a => ((glue p b₀).ev a c).2 := by
        have hsum : (0 : ℚ) < preLen T k j + stepLen T k := add_pos hpre hm
        have h1 := (hL.fromBelow _ hsum).and (hL.opposite _ hsum)
        rw [hL.glued _ _ hpre hm] at h1
        have h2 := ae_of_ae_map hglue.aemeasurable h1
        filter_upwards [Measure.ae_ae_of_ae_prod h2] with p hp
        filter_upwards [hp] with b₀ hb
        exact ⟨hb.1, hb.2.2⟩
      filter_upwards [hL.usc _ hpre, hslice, hglued] with p hpu hps hpg
      have hb0 : ∀ᵐ b₀ ∂μm, evariance (f p) μm ≤
          2 * (∫⁻ q, ENNReal.ofReal ((f p q.1 - f p b₀ - Dtil μ δ T k j i C3 p b₀ q.2) ^ 2) ∂Γ i)
            + 2 * (c * B i p) := by
        filter_upwards [hps, hpg] with b₀ hbm hbg
        have hmono : ∀ᵐ r ∂μ (postLen T k j), Antitone fun z : ℝ => (r.ev z 0).2 := by
          filter_upwards [hL.opposite _ hpost] with r hr
          exact hr.2 0
        have hleft : ∀ᵐ r ∂μ (postLen T k j), ∀ z : ℝ,
            Tendsto (fun z' => (r.ev z' 0).1) (𝓝[<] z) (𝓝 ((r.ev z 0).1)) := by
          filter_upwards [hL.lineRight _ hpost 0] with r hr z
          exact (hr z).fst_nhds
        have hpost0 : (0 : ℝ) ≤ postLen T k j := by exact_mod_cast hpost.le
        have hch := SmallPiece_change hev μ δ hδ T k j i C3 hA0 hLg.le hpost0 p b₀ hpu.2 hbg.1
          hbg.2 hmono hleft
        set D : (cells k i → MapData) → ℝ := fun e => Dtil μ δ T k j i C3 p b₀ e with hDd
        set M : ℝ := A * Lg k ^ 20 with hMd
        have hDb : ∀ e, |D e| ≤ M := fun e =>
          SmallPiece_Dtil_abs μ δ hδ T k j i C3 hA0 hLg.le p b₀ e
        have hM0 : 0 ≤ M := mul_nonneg hA0 (pow_nonneg hLg.le 20)
        set g : (cells k i → MapData) → ℝ := fun e => max (-M) (min M (hbm.mk D e)) with hg
        have hgm : Measurable g :=
          measurable_const.max (measurable_const.min hbm.measurable_mk)
        have hgb : ∀ e, |g e| ≤ M := fun e => SmallPiece_clamp hM0 _
        have hgD : ∀ᵐ e ∂π, g e = D e := by
          filter_upwards [hbm.ae_eq_mk] with e he
          have h1 := abs_le.1 (hDb e)
          simp only [hg, ← he, min_eq_right h1.2, max_eq_right h1.1]
        have huscm : ∀ᵐ y ∂μm, UpperSemicontinuous fun q : ℝ × ℝ => (y.ev q.1 q.2).1 := by
          filter_upwards [hL.usc _ hm] with y hy
          exact hy.1
        have husc : ∀ᵐ e ∂π, ∀ n,
            UpperSemicontinuous fun q : ℝ × ℝ => ((e n).ev q.1 q.2).1 := by
          refine ae_all_iff.2 fun n => ?_
          exact (measurePreserving_eval (fun _ => μm) n).quasiMeasurePreserving.ae huscm
        -- the variance bound for the copies
        set Φ : (cells k i → MapData) → ℝ := fun e =>
          ∑ n, ∫ y, (max 0 (g e - g (Function.update e n y))) ^ 2 ∂μm with hΦ
        set H : cells k i → (cells k i → MapData) × MapData → ℝ := fun n w =>
          (max 0 (g w.1 - g (Function.update w.1 n w.2))) ^ 2 with hH
        have hHm : ∀ n, Measurable (H n) := fun n =>
          (measurable_const.max ((hgm.comp measurable_fst).sub
            (hgm.comp (SmallPiece_update μm n).measurable))).pow_const 2
        have hHi : ∀ n, Integrable (H n) (π.prod μm) := by
          intro n
          refine Integrable.of_bound (hHm n).aestronglyMeasurable ((2 * M) ^ 2)
            (ae_of_all _ fun w => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := abs_le.1 (hgb w.1)
          have h2 := abs_le.1 (hgb (Function.update w.1 n w.2))
          exact pow_le_pow_left₀ (le_max_left _ _)
            (max_le (by linarith [h1.1]) (by linarith [h1.2, h2.1])) 2
        have hΦi : Integrable Φ π :=
          integrable_finsetSum _ fun n _ => (hHi n).integral_prod_left
        have hΦ0 : ∀ e, 0 ≤ Φ e := fun e =>
          Finset.sum_nonneg fun n _ => integral_nonneg fun y => sq_nonneg _
        have hvar : ∫ e, (g e - ∫ e', g e' ∂π) ^ 2 ∂π ≤ ∫ e, Φ e ∂π := by
          refine (SmallPiece_es μm g hgm hgb).trans (le_of_eq ?_)
          rw [integral_finsetSum _ fun n _ => (hHi n).integral_prod_left]
          exact Finset.sum_congr rfl fun n _ => integral_prod _ (hHi n)
        have hΦW : ∀ᵐ e ∂π, ENNReal.ofReal (Φ e)
            ≤ c * ⨆ n : cells k i, ENNReal.ofReal (Wcopy μ δ T k j i p e n) := by
          have hupd : ∀ᵐ e ∂π, ∀ n, ∀ᵐ y ∂μm,
              g (Function.update e n y) = D (Function.update e n y) := by
            refine ae_all_iff.2 fun n => ?_
            exact Measure.ae_ae_of_ae_prod ((SmallPiece_update μm n).quasiMeasurePreserving.ae hgD)
          filter_upwards [hgD, husc, hupd] with e he1 he2 he3
          obtain ⟨hsum, hW0, hdiff⟩ := hch e he2
          set W : cells k i → ℝ := fun n => Wcopy μ δ T k j i p e n with hWd
          have h1 : Φ e ≤ ∑ n, (2 * A * W n) ^ 2 := by
            refine Finset.sum_le_sum fun n _ => ?_
            have h2 : ∀ᵐ y ∂μm, H n (e, y) ≤ (2 * A * W n) ^ 2 := by
              filter_upwards [he3 n, huscm] with y hy1 hy2
              have h3 := hdiff n y hy2
              have h4 : 0 ≤ 2 * A * W n := mul_nonneg (by linarith) (hW0 n)
              refine pow_le_pow_left₀ (le_max_left _ _) (max_le h4 ?_) 2
              change g e - g (Function.update e n y) ≤ _
              rw [he1, hy1]
              exact h3
            have h5 : Integrable (fun y => H n (e, y)) μm := by
              refine Integrable.of_bound ((hHm n).comp
                (measurable_prodMk_left (x := e))).aestronglyMeasurable ((2 * M) ^ 2)
                (ae_of_all _ fun y => ?_)
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have h1 := abs_le.1 (hgb e)
              have h2 := abs_le.1 (hgb (Function.update e n y))
              exact pow_le_pow_left₀ (le_max_left _ _)
                (max_le (by linarith [h1.1]) (by linarith [h1.2, h2.1])) 2
            refine (integral_mono_ae h5 (integrable_const _) h2).trans_eq ?_
            rw [integral_const, probReal_univ, one_smul]
          set s : ℝ≥0∞ := ⨆ n : cells k i, ENNReal.ofReal (W n) with hs
          have h6 : ENNReal.ofReal (∑ n, (2 * A * W n) ^ 2)
              ≤ ENNReal.ofReal (4 * A ^ 2) * (s * ENNReal.ofReal (∑ n, W n)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun n _ => sq_nonneg _,
              ENNReal.ofReal_sum_of_nonneg fun n _ => hW0 n, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun n _ => ?_
            have e1 : (2 * A * W n) ^ 2 = 4 * A ^ 2 * (W n * W n) := by ring
            rw [e1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hW0 n)]
            exact mul_le_mul' le_rfl (mul_le_mul'
              (le_iSup (fun n : cells k i => ENNReal.ofReal (W n)) n) le_rfl)
          refine (ENNReal.ofReal_le_ofReal h1).trans (h6.trans ?_)
          have h7 : ENNReal.ofReal (∑ n, W n) ≤ ENNReal.ofReal (Lg k ^ 20) :=
            ENNReal.ofReal_le_ofReal hsum
          refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h7)).trans (le_of_eq ?_)
          rw [hc, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * A ^ 2 by positivity),
            mul_comm s, mul_assoc]
        have hvarB : ∫⁻ e, ENNReal.ofReal ((g e - ∫ e', g e' ∂π) ^ 2) ∂π ≤ c * B i p := by
          have hi : Integrable (fun e => (g e - ∫ e', g e' ∂π) ^ 2) π := by
            refine Integrable.of_bound ((hgm.sub measurable_const).pow_const 2).aestronglyMeasurable
              ((2 * M) ^ 2) (ae_of_all _ fun e => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |∫ e', g e' ∂π| ≤ M := by
              have h2 := norm_integral_le_of_norm_le_const (μ := π) (f := g) (C := M)
                (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hgb x))
              simpa using h2
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            have h3 := abs_sub (g e) (∫ e', g e' ∂π)
            have h4 := hgb e
            linarith
          rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
          refine (ENNReal.ofReal_le_ofReal hvar).trans ?_
          rw [ofReal_integral_eq_lintegral_ofReal hΦi (ae_of_all _ hΦ0)]
          refine (lintegral_mono_ae hΦW).trans_eq ?_
          rw [lintegral_const_mul' c _ (by rw [hc]; exact ENNReal.ofReal_ne_top)]
        -- the variance of `f`
        set m₀ : ℝ := ∫ e', g e' ∂π with hm0
        have hfp : Measurable fun b => f p b := hfm.comp (measurable_prodMk_left (x := p))
        refine (SmallPiece_evar μm (f p) hfp.aestronglyMeasurable (f p b₀ + m₀)).trans ?_
        have h1 : ∫⁻ b, ENNReal.ofReal ((f p b - (f p b₀ + m₀)) ^ 2) ∂μm
            = ∫⁻ q, ENNReal.ofReal ((f p q.1 - (f p b₀ + m₀)) ^ 2) ∂Γ i :=
          (h1m.lintegral_comp
            (f := fun b => ENNReal.ofReal ((f p b - (f p b₀ + m₀)) ^ 2))
            ((hfp.sub measurable_const).pow_const 2).ennreal_ofReal).symm
        rw [h1]
        have h2 : ∀ᵐ q ∂Γ i, ENNReal.ofReal ((f p q.1 - (f p b₀ + m₀)) ^ 2)
            ≤ 2 * ENNReal.ofReal ((f p q.1 - f p b₀ - Dtil μ δ T k j i C3 p b₀ q.2) ^ 2)
              + 2 * ENNReal.ofReal ((g q.2 - m₀) ^ 2) := by
          filter_upwards [h2m.quasiMeasurePreserving.ae hgD] with q hq
          have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e3 : f p q.1 - (f p b₀ + m₀)
              = (f p q.1 - f p b₀ - Dtil μ δ T k j i C3 p b₀ q.2) + (g q.2 - m₀) := by
            rw [hq]
            simp only [hDd]
            ring
          rw [e3]
          nlinarith [sq_nonneg ((f p q.1 - f p b₀ - Dtil μ δ T k j i C3 p b₀ q.2) - (g q.2 - m₀))]
        refine (lintegral_mono_ae h2).trans ?_
        have h3 : Measurable fun q : MapData × (cells k i → MapData) =>
            2 * ENNReal.ofReal ((g q.2 - m₀) ^ 2) :=
          (((hgm.comp measurable_snd).sub measurable_const).pow_const 2).ennreal_ofReal.const_mul 2
        rw [lintegral_add_right _ h3, lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
        refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
        have h4 : ∫⁻ q, ENNReal.ofReal ((g q.2 - m₀) ^ 2) ∂Γ i
            = ∫⁻ e, ENNReal.ofReal ((g e - m₀) ^ 2) ∂π :=
          h2m.lintegral_comp (f := fun e => ENNReal.ofReal ((g e - m₀) ^ 2))
            ((hgm.sub measurable_const).pow_const 2).ennreal_ofReal
        rw [h4]
        exact hvarB
      calc evariance (f p) μm = ∫⁻ _b₀, evariance (f p) μm ∂μm := by
            rw [lintegral_const, measure_univ, mul_one]
        _ ≤ _ := lintegral_mono_ae hb0
        _ = 2 * E i p + 2 * (c * B i p) := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top, lintegral_const, measure_univ, mul_one]
    rw [hcast1]
    refine (lintegral_mono_ae hptw).trans_eq ?_
    rw [lintegral_add_left' (hEm.const_mul 2), lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' c _ (by rw [hc]; exact ENNReal.ofReal_ne_top)]
  -- the average over the offsets
  set K : ℝ≥0∞ := (k : ℝ≥0∞) ^ 4 with hK
  have hK0 : K ≠ 0 := pow_ne_zero 4 (by
    simp only [ne_eq, Nat.cast_eq_zero]; omega)
  have hKt : K ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
  have hcardK : ∑ _i : Fin (k ^ 4), stepCost μ δ T k j = stepCost μ δ T k j * K := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm, hK]
    push_cast
    rfl
  have hEs : ∑ i, ∫⁻ p, E i p ∂μpre ≤ ENNReal.ofReal (ε0 * stepLen T k) * K :=
    (ENNReal.div_le_iff hK0 hKt).1 herr
  have hBs : ∑ i, ∫⁻ p, B i p ∂μpre ≤ ENNReal.ofReal (ε0 * (Lg k ^ 22)⁻¹) * K :=
    (ENNReal.div_le_iff hK0 hKt).1 hW
  have hsum : stepCost μ δ T k j * K
      ≤ (2 * ENNReal.ofReal (ε0 * stepLen T k)
          + 2 * (c * ENNReal.ofReal (ε0 * (Lg k ^ 22)⁻¹))) * K := by
    rw [← hcardK]
    refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, add_mul,
      mul_assoc, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul' le_rfl hEs) (mul_le_mul' le_rfl (mul_le_mul' le_rfl hBs))
  refine ((ENNReal.mul_le_mul_iff_left hK0 hKt).1 hsum).trans ?_
  have hm0 : (0 : ℝ) ≤ stepLen T k := by exact_mod_cast hm.le
  have hsq : A ^ 2 = C3 ^ 2 * (stepLen T k : ℝ) * Lg k ^ 2 := by
    rw [hAd, mul_pow, mul_pow, Real.sq_sqrt hm0]
  have hfin : 2 * (ε0 * (stepLen T k : ℝ))
      + 2 * (4 * A ^ 2 * Lg k ^ 20 * (ε0 * (Lg k ^ 22)⁻¹)) ≤ ε * stepLen T k := by
    have e1 : 4 * A ^ 2 * Lg k ^ 20 * (ε0 * (Lg k ^ 22)⁻¹) = 4 * C3 ^ 2 * ε0 * stepLen T k := by
      rw [hsq]
      have h22 : Lg k ^ 2 * Lg k ^ 20 = Lg k ^ 22 := by rw [← pow_add]
      have : 4 * (C3 ^ 2 * (stepLen T k : ℝ) * Lg k ^ 2) * Lg k ^ 20 * (ε0 * (Lg k ^ 22)⁻¹)
          = 4 * C3 ^ 2 * ε0 * stepLen T k * (Lg k ^ 22 * (Lg k ^ 22)⁻¹) := by
        rw [← h22]; ring
      rw [this, mul_inv_cancel₀ (pow_ne_zero 22 hLg.ne'), mul_one]
    rw [e1]
    have h1 : ε0 ≤ ε / 4 := min_le_left _ _
    have h2 : ε0 ≤ ε / (16 * C3 ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 2 * ε0 + 8 * C3 ^ 2 * ε0 ≤ ε := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 hm0
    linarith
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hpos1 : 0 ≤ ε0 * (stepLen T k : ℝ) := mul_nonneg hε0.le hm0
  have hpos2 : 0 ≤ 4 * A ^ 2 * Lg k ^ 20 := by
    have := pow_nonneg hLg.le 20
    positivity
  have hpos3 : 0 ≤ ε0 * (Lg k ^ 22)⁻¹ := mul_nonneg hε0.le (inv_nonneg.2 (pow_nonneg hLg.le 22))
  rw [hc, e2, ← ENNReal.ofReal_mul hpos2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg two_pos.le hpos1)
    (mul_nonneg two_pos.le (mul_nonneg hpos2 hpos3))]
  exact ENNReal.ofReal_le_ofReal hfin

end ArwHyper.Variance

#print axioms ArwHyper.Variance.SmallPiece_holds
