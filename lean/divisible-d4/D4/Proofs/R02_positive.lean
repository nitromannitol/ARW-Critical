-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The limiting coefficient is positive at `1` (l.1357-1362).  The lattice walk meets
a site where the barrier condition holds and `h_n ≥ m_n + 1/2` with probability
bounded below, so the limit of the stopping values has a positive mean.  If
`J(1) = 0` the limit source vanishes and the limit is zero.
-/
import D4.Pieces.Removal
import D4.Pieces.Walk
import D4.Pieces.Scales
import D4.Proofs.Shared.LatticeLaw

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

private lemma R02_positive_nonneg {χ : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ}
    (hJ : IsCoeff χ J Jlim) (z : ℝ) : 0 ≤ Jlim z :=
  ge_of_tendsto' ((hJ.lim_uniform |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩)
    fun _ => hJ.nonneg _ Nat.one_le_two_pow z

private lemma R02_positive_walkProb (x : Z4) :
    IsProbabilityMeasure (Sandpile.walkLaw 4 x) := by
  have : IsProbabilityMeasure (Sandpile.stepLaw 4) := by
    constructor
    simp only [Sandpile.stepLaw, LatticeProb.instructionLaw, Measure.smul_apply,
      Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add, Pi.add_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    have h8 : (((4 : ℕ) : ℝ≥0∞) * (1 + 1)) = 2 * ((4 : ℕ) : ℝ≥0∞) := by norm_num
    rw [h8]
    exact ENNReal.inv_mul_cancel (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (by norm_num))
  unfold Sandpile.walkLaw
  infer_instance

/-- The stopping value is at least half the probability of meeting a good site. -/
private lemma R02_positive_sval (H : Z4 → ℝ) (hH0 : ∀ y, 0 ≤ H y) (hH1 : ∀ y, H y ≤ 1)
    (j : ℕ) (x : Z4) (S : Set Z4) (hS : ∀ y ∈ S, 1 / 2 ≤ H y) :
    Sandpile.walkLaw 4 x {X | ∃ i ≤ j, X i ∈ S} ≤ ENNReal.ofReal (2 * Sval H j x) := by
  classical
  have := R02_positive_walkProb x
  set τ : (ℕ → Z4) → ℕ :=
    fun X => if hX : ∃ i, i ≤ j ∧ X i ∈ S then Nat.find hX else j with hτ
  have hτj : ∀ X, τ X ≤ j := by
    intro X
    simp only [hτ]
    split
    · next hX => exact (Nat.find_spec hX).1
    · exact le_rfl
  have hτeq : ∀ X Y : ℕ → Z4, ∀ k, (∀ i ≤ k, X i = Y i) → τ X = k → τ Y = k := by
    intro X Y k hXY hk
    by_cases hX : ∃ i, i ≤ j ∧ X i ∈ S
    · have h1 : Nat.find hX = k := by
        simpa only [hτ, dite_eq_left hX] using hk
      have h2 := Nat.find_spec hX
      rw [h1] at h2
      have hY : ∃ i, i ≤ j ∧ Y i ∈ S := ⟨k, h2.1, hXY k le_rfl ▸ h2.2⟩
      simp only [hτ, dite_eq_left hY]
      rw [Nat.find_eq_iff]
      refine ⟨⟨h2.1, hXY k le_rfl ▸ h2.2⟩, fun i hi h => ?_⟩
      exact Nat.find_min hX (h1.symm ▸ hi) ⟨h.1, (hXY i hi.le).symm ▸ h.2⟩
    · have h1 : j = k := by simpa only [hτ, dite_eq_right hX] using hk
      have hY : ¬∃ i, i ≤ j ∧ Y i ∈ S := by
        rintro ⟨i, hi, hiS⟩
        exact hX ⟨i, hi, (hXY i (h1 ▸ hi)).symm ▸ hiS⟩
      simpa only [hτ, dite_eq_right hY] using h1
  have hstop : Sandpile.IsWalkStopping τ := fun k X Y hXY hk => hτeq X Y k hXY hk
  have hmem : (∫ X, H (X (τ X)) ∂Sandpile.walkLaw 4 x) ≤ Sval H j x := by
    unfold Sval Sandpile.stoppingSup
    refine le_csSup ⟨1, ?_⟩ ⟨τ, hstop, hτj, rfl⟩
    rintro a ⟨σ, _, _, rfl⟩
    by_cases hi : Integrable (fun X => H (X (σ X))) (Sandpile.walkLaw 4 x)
    · refine (integral_mono hi (integrable_const 1) fun X => hH1 _).trans ?_
      simp
    · rw [integral_undef hi]
      exact zero_le_one
  set A : Set (ℕ → Z4) := {X | ∃ i ≤ j, X i ∈ S} with hA
  have hAm : MeasurableSet A := by
    have e : A = ⋃ i ∈ Set.Iic j, (fun X : ℕ → Z4 => X i) ⁻¹' S := by
      ext X
      simp [hA]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
      measurable_pi_apply i (Set.to_countable S).measurableSet
  have hτm : Measurable τ := by
    refine measurable_to_countable' fun k => ?_
    have hdep : τ ⁻¹' {k} = (fun X : ℕ → Z4 => fun i : Fin (k + 1) => X i) ⁻¹'
        ((fun X : ℕ → Z4 => fun i : Fin (k + 1) => X i) '' (τ ⁻¹' {k})) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
      rintro Y ⟨X, hX, hXY⟩
      exact hτeq X Y k (fun i hi => congrFun hXY ⟨i, Nat.lt_succ_of_le hi⟩) hX
    rw [hdep]
    have hr : Measurable fun X : ℕ → Z4 => fun i : Fin (k + 1) => X i :=
      Measurable.of_eval fun i => measurable_pi_apply _
    exact hr (Set.to_countable _).measurableSet
  have hint : Integrable (fun X => H (X (τ X))) (Sandpile.walkLaw 4 x) := by
    have h0 : Measurable fun q : ℕ × (ℕ → Z4) => H (q.2 q.1) :=
      measurable_from_prod_countable_right fun i =>
        (measurable_of_countable H).comp (measurable_pi_apply i)
    refine (integrable_const (1 : ℝ)).mono' (h0.comp (hτm.prodMk measurable_id)
      ).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (hH0 _)]
    exact hH1 _
  have hlow : (Sandpile.walkLaw 4 x A).toReal * (1 / 2) ≤
      ∫ X, H (X (τ X)) ∂Sandpile.walkLaw 4 x := by
    have h1 : ∫ X, A.indicator (fun _ => (1 / 2 : ℝ)) X ∂Sandpile.walkLaw 4 x =
        (Sandpile.walkLaw 4 x A).toReal * (1 / 2) := by
      rw [integral_indicator_const _ hAm, smul_eq_mul]
      rfl
    rw [← h1]
    refine integral_mono ((integrable_const _).indicator hAm) hint fun X => ?_
    by_cases hX : X ∈ A
    · rw [Set.indicator_of_mem hX]
      have hX' : ∃ i, i ≤ j ∧ X i ∈ S := hX
      have e : τ X = Nat.find hX' := by simp only [hτ, dite_eq_left hX']
      rw [e]
      exact hS _ (Nat.find_spec hX').2
    · rw [Set.indicator_of_notMem hX]
      exact hH0 _
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)]
  · linarith
  · have : 0 ≤ (Sandpile.walkLaw 4 x A).toReal := ENNReal.toReal_nonneg
    linarith

/-- A positive lower bound for the mean of the lattice pairings. -/
private lemma R02_positive_pairing {P : Measure Ω} [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (hm : ∀ s x, Measurable (h s x))
    (hcont : ∀ x ω, Continuous fun s => h s x ω) {N n c : ℝ} (hn : 0 ≤ n) (j : ℕ)
    (H : Ω → Z4 → ℝ) (hH0 : ∀ ω y, 0 ≤ H ω y) (hH1 : ∀ ω y, H ω y ≤ 1)
    (hHS : ∀ ω y, Below n 1 h ω y → mlat n + 1 / 2 ≤ h n y ω → 1 / 2 ≤ H ω y)
    (hhit : ∀ x0 : Z4, ENNReal.ofReal c ≤ jointLaw x0 P
      {p | ∃ i ≤ j, Below n 1 h p.2 (p.1 i) ∧ mlat n + 1 / 2 ≤ h n (p.1 i) p.2})
    (φ : E4 → ℝ) (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ) :
    ENNReal.ofReal (c / 2) * ∫⁻ z, ENNReal.ofReal (φ z) ≤
      ∫⁻ ω, ENNReal.ofReal (latticePairing N (fun x => Sval (H ω) j x) φ) ∂P := by
  set S : Set (Z4 × Ω) :=
    {q | Below n 1 h q.2 q.1 ∧ mlat n + 1 / 2 ≤ h n q.1 q.2} with hS
  have hSm : MeasurableSet S := by
    refine MeasurableSet.inter ?_ ?_
    · have h0 : Measurable fun q : Z4 × Ω => q ∈ {q : Z4 × Ω | Below n 1 h q.2 q.1} := by
        refine measurable_from_prod_countable_right fun x => ?_
        exact (LatticeLaw_measurableSet_below hn hm hcont x).mem
      exact measurableSet_setOfPred.2 h0
    · have h0 : Measurable fun q : Z4 × Ω => h n q.1 q.2 :=
        measurable_from_prod_countable_right fun x => hm n x
      exact measurableSet_le measurable_const h0
  set Bad : Z4 → Set ((ℕ → Z4) × Ω) :=
    fun _ => {p | ∃ i ≤ j, (p.1 i, p.2) ∈ S} with hBad
  have hBm : MeasurableSet {p : (ℕ → Z4) × Ω | ∃ i ≤ j, (p.1 i, p.2) ∈ S} := by
    have e : {p : (ℕ → Z4) × Ω | ∃ i ≤ j, (p.1 i, p.2) ∈ S} =
        ⋃ i ∈ Set.Iic j, (fun p : (ℕ → Z4) × Ω => (p.1 i, p.2)) ⁻¹' S := by
      ext p
      simp
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd) hSm
  have hwp : ∀ x : Z4, IsProbabilityMeasure (Sandpile.walkLaw 4 x) := R02_positive_walkProb
  set Φ : Z4 × Ω → ℝ≥0∞ :=
    fun q => Sandpile.walkLaw 4 q.1 {X | ∃ i ≤ j, (X i, q.2) ∈ S} with hΦ
  have hΦm : Measurable Φ := by
    refine measurable_from_prod_countable_right fun x => ?_
    have := hwp x
    exact measurable_measure_prodMk_right (μ := Sandpile.walkLaw 4 x) hBm
  have hΦle : ∀ z ω, Φ (z, ω) ≤ ENNReal.ofReal (2 * Sval (H ω) j z) := fun z ω =>
    R02_positive_sval (H ω) (hH0 ω) (hH1 ω) j z {y | (y, ω) ∈ S}
      fun y hy => hHS ω y hy.1 hy.2
  have hΦint : ∀ z, ENNReal.ofReal c ≤ ∫⁻ ω, Φ (z, ω) ∂P := by
    intro z
    have := hwp z
    refine (hhit z).trans (le_of_eq ?_)
    exact Measure.prod_apply_symm hBm
  set cl : E4 → Z4 := fun z i => ⌊N * z i⌋ with hcl
  have hclm : Measurable cl := Measurable.of_eval fun i =>
    ((by fun_prop : Continuous fun z : E4 => z i).measurable.const_mul N).floor
  have h0 : ∀ ω x, 0 ≤ Sval (H ω) j x := fun ω x => by
    unfold Sval Sandpile.stoppingSup
    refine Real.sSup_nonneg ?_
    rintro a ⟨τ, _, _, rfl⟩
    exact integral_nonneg fun _ => hH0 _ _
  have h1 : ∀ ω x, Sval (H ω) j x ≤ 1 := fun ω x => by
    unfold Sval Sandpile.stoppingSup
    refine Real.sSup_le ?_ zero_le_one
    rintro a ⟨τ, _, _, rfl⟩
    have := hwp x
    by_cases hi : Integrable (fun X => H ω (X (τ X))) (Sandpile.walkLaw 4 x)
    · refine (integral_mono hi (integrable_const 1) fun X => hH1 _ _).trans ?_
      simp
    · rw [integral_undef hi]
      exact zero_le_one
  have hjm : Measurable fun q : Ω × E4 => Φ (cl q.2, q.1) * ENNReal.ofReal (φ q.2) :=
    (hΦm.comp ((hclm.comp measurable_snd).prodMk measurable_fst)).mul
      (hφ.comp measurable_snd).ennreal_ofReal
  have hb : ∀ ω, ENNReal.ofReal (1 / 2) * ∫⁻ z, Φ (cl z, ω) * ENNReal.ofReal (φ z) ≤
      ENNReal.ofReal (latticePairing N (fun x => Sval (H ω) j x) φ) := by
    intro ω
    have hi : Integrable fun z => Sval (H ω) j (cl z) * φ z :=
      hφi.bdd_mul (c := 1)
        ((measurable_of_countable (fun x => Sval (H ω) j x)).comp hclm).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (h0 _ _)]
          exact h1 _ _)
    change _ ≤ ENNReal.ofReal (∫ z, Sval (H ω) j (cl z) * φ z)
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun z => mul_nonneg (h0 _ _) (hφ0 z)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [ENNReal.ofReal_mul (h0 _ _), ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    refine (mul_le_mul' le_rfl (hΦle (cl z) ω)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hc2 : ENNReal.ofReal (c / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  refine le_trans ?_ (lintegral_mono hb)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hjm.aemeasurable,
    hc2, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' (hΦint _) le_rfl

theorem R02_positive_holds (h1 : L01_hit) (h2 : S14_coupling) (h3 : M03_limit)
    (h4 : M04_properties) : R02_positive := by
  intro χ hχ J Jlim hJ hE
  refine lt_of_le_of_ne (R02_positive_nonneg hJ 1) fun h01 => ?_
  have hNk : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨s, _, Ω, _, P, _, h, Fl, X, F, Xlim, hC⟩ :=
    h2 χ hχ _ hNk fun k => le_add_of_nonneg_left (Nat.cast_nonneg k)
  set Nk : ℕ → ℝ := fun k => ((s k : ℕ) : ℝ) + 1 with hNkdef
  have hex : ∀ b : ℕ, ∃ D : Ω → Measure E4, 1 ≤ b → IsBarrierMeasure P X b D := by
    intro b
    by_cases hb : 1 ≤ b
    · obtain ⟨D, hD⟩ := h3 χ hχ Ω P X F hC.input b hb
      exact ⟨D, fun _ => hD⟩
    · exact ⟨fun _ => 0, fun h => absurd h hb⟩
  choose D hD using hex
  have hgood := (h4 χ hχ Ω P X F hC.input D hD).1 1 le_rfl
  have hev : EvData χ Nk P h Fl X F Xlim 1 (D 1) 0 (fun _ _ _ => 0) (fun _ _ => 0) :=
    { coupling := hC
      one_le_b := le_rfl
      barrier := hD 1 le_rfl
      good := hgood
      measurable_fN := fun _ _ => measurable_const
      measurable_f := measurable_const
      continuous_f := fun _ => continuous_const
      bound_fN := fun _ _ _ => by simp
      bound_f := fun _ _ => by simp
      tendsto_f := ae_of_all _ fun _ _ _ _ hε =>
        Eventually.of_forall fun _ _ _ => by simpa using hε.le }
  obtain ⟨w, _, hws, hwt⟩ := hE Ω P Nk h Fl X F Xlim 1 (D 1) 0 _ _ hev 0 1 le_rfl one_pos
  let f0 : ContDiffBump (0 : E4) := ⟨1, 2, one_pos, one_lt_two⟩
  have htest : IsTestFn Set.univ (f0 : E4 → ℝ) :=
    ⟨f0.contDiff, f0.hasCompactSupport, Set.subset_univ _⟩
  obtain ⟨hfi, hgi, hlim⟩ := hwt f0 htest
  have ht := tendsto_integral_of_L1' _ (Eventually.of_forall hfi) hlim
  have hzero : ∀ᵐ ω ∂P, ∫ x, (w ω 1 x).toReal * f0 x = 0 := by
    filter_upwards [hws] with ω hω
    have h0 : ∀ x, w ω 1 x = 0 := by
      intro x
      rw [hω.2 1 x]
      have hs : ∀ (r : ℝ) (y : E4),
          srcVal (cutSource Jlim ((1 : ℕ) : ℝ) 0 fun _ => 0) y (w ω r y) = 0 := by
        intro r y
        unfold srcVal cutSource
        split
        · rfl
        · have hJ0 : Jlim (((1 : ℕ) : ℝ) + (0 + 0 - (w ω r y).toReal)) = 0 := by
            refine le_antisymm ?_ (R02_positive_nonneg hJ _)
            rw [h01]
            refine hJ.lim_monotone ?_
            have := ENNReal.toReal_nonneg (a := w ω r y)
            push_cast
            linarith
          rw [hJ0, mul_zero, ENNReal.ofReal_zero]
      simp only [hs, mul_zero, lintegral_zero]
    simp [h0]
  obtain ⟨c, hc, hhit⟩ := h1 χ hχ 1 one_pos
  have hI : 0 < ∫ x, f0 x := f0.integral_pos
  have hlow : c / 2 * ∫ x, f0 x ≤ ∫ ω, (∫ x, (w ω 1 x).toReal * f0 x) ∂P := by
    refine ge_of_tendsto ht ?_
    filter_upwards [hC.large.eventually hhit] with k hk
    obtain hk := hk Ω P (h k) (Fl k) (hC.lattice k)
    have hlat := hC.lattice k
    have hn : 0 ≤ Vsc χ (Nk k) := LatticeLaw_Vsc_nonneg hχ _
    set H : Ω → Z4 → ℝ := fun ω => evPay χ Nk h 1 0 (fun _ _ _ => 0) k ω with hH
    have hHval : ∀ ω y, H ω y =
        payoff (Vsc χ (Nk k)) ((1 : ℕ) : ℝ) 0 (h k) ω y := fun ω y => by
      simp [hH, evPay]
    have hH0 : ∀ ω y, 0 ≤ H ω y := fun ω y => by
      rw [hHval]
      unfold payoff
      split
      · exact le_max_right _ _
      · exact le_rfl
    have hH1 : ∀ ω y, H ω y ≤ 1 := fun ω y => by
      rw [hHval]
      unfold payoff
      split
      · next hB =>
          have h5 := hB (Vsc χ (Nk k)) ⟨hn, le_rfl⟩
          rw [LatticeLaw_slope_mul, Nat.cast_one] at h5
          exact max_le (by linarith) zero_le_one
      · exact zero_le_one
    have hHS : ∀ ω y, Below (Vsc χ (Nk k)) 1 (h k) ω y →
        mlat (Vsc χ (Nk k)) + 1 / 2 ≤ h k (Vsc χ (Nk k)) y ω → 1 / 2 ≤ H ω y := by
      intro ω y hB hy
      rw [hHval, Nat.cast_one]
      unfold payoff
      rw [ite_eq_left hB]
      exact le_trans (by linarith) (le_max_left _ _)
    have hp := R02_positive_pairing (P := P) (h k) hlat.measurable_h hlat.continuous
      (N := Nk k) (n := Vsc χ (Nk k)) (c := c) hn ⌊(1 : ℝ) * Nk k ^ 2⌋₊ H hH0 hH1 hHS hk
      f0 f0.continuous.measurable (fun _ => f0.nonneg) f0.integrable
    have h6 : ∀ ω, 0 ≤ latticePairing (Nk k)
        (fun x => Sval (H ω) ⌊(1 : ℝ) * Nk k ^ 2⌋₊ x) f0 := fun ω => by
      refine integral_nonneg fun z => mul_nonneg ?_ f0.nonneg
      change 0 ≤ Sval (H ω) ⌊(1 : ℝ) * Nk k ^ 2⌋₊ _
      unfold Sval Sandpile.stoppingSup
      refine Real.sSup_nonneg ?_
      rintro a ⟨τ, _, _, rfl⟩
      exact integral_nonneg fun _ => hH0 _ _
    have h7 : Integrable (fun ω => latticePairing (Nk k)
        (fun x => Sval (H ω) ⌊(1 : ℝ) * Nk k ^ 2⌋₊ x) f0) P := hfi k
    rw [← ofReal_integral_eq_lintegral_ofReal f0.integrable (ae_of_all _ fun _ => f0.nonneg),
      ← ofReal_integral_eq_lintegral_ofReal h7 (ae_of_all _ h6),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg h6)] at hp
    exact hp
  rw [integral_eq_zero_of_ae hzero] at hlow
  exact absurd hlow (not_le.2 (by positivity))

end D4
