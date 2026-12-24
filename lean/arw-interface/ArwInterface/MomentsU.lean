/-
The number of jumps from a site: `‖u_j‖_p ≤ C_p n s_j`, and the run of all
stabilizations ends.

`u_j` is at most the number of visits to `j` when every particle jumps until it leaves. There are
at most `2 n` particles, and the visits of each have the law of the visits of one walk.
-/
import ArwInterface.WalkMeasure
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

lemma mem_Icc_of_mem_startList {n : ℕ} (ξ : dom n → Bool) (X : Fin n → dom n) {x : ℕ}
    (hx : x ∈ startList ξ X) : x ∈ Finset.Icc 1 n := by
  unfold startList at hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨h, -⟩ := List.mem_filter.1 h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    have := List.mem_range.1 hk
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · obtain ⟨r, hr⟩ := List.mem_ofFn.1 h
    obtain ⟨z, hz, he⟩ := Finset.mem_map.1 (X r).2
    have h0 : (X r : Site 1) 0 = z := by
      rw [← he]
      rfl
    have := Finset.mem_Ico.1 hz
    rw [h0] at hr
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩

lemma length_startList_le {n : ℕ} (ξ : dom n → Bool) (X : Fin n → dom n) :
    (startList ξ X).length ≤ 2 * n := by
  unfold startList
  rw [List.length_append, List.length_ofFn]
  refine le_trans (Nat.add_le_add_right (List.length_filter_le _ _) _) ?_
  rw [List.length_map, List.length_range]
  omega

lemma G_diag_le_s (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) : G n j j ≤ 2 * s n j := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2' : (j : ℝ) ≤ n := by exact_mod_cast h2
  have hL : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold G s
  rw [min_self, max_self, div_le_iff₀ hL]
  rcases le_total (j : ℝ) ((n : ℝ) + 1 - j) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

lemma card_dom (n : ℕ) : Fintype.card (dom n) = n := by
  rw [Fintype.card_coe, dom, ArwHyper.seg, Finset.card_map, Int.card_Ico]
  omega

lemma isProbabilityMeasure_addLaw (n : ℕ) (hn : 1 ≤ n) : IsProbabilityMeasure (addLaw n) := by
  have h : IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) := by
    constructor
    rw [Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, card_dom,
      smul_eq_mul, ENat.toENNReal_coe,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top n)]
  unfold addLaw
  infer_instance

lemma isProbabilityMeasure_insLaw (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (insLaw lam) := by
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  unfold insLaw
  infer_instance

/-- A bound for the integral over the instructions, uniform in the first state and the additions,
is a bound for the integral over the sample. -/
lemma lintegral_sampleLaw_le (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (hn : 1 ≤ n)
    (hP : IsProbabilityMeasure (sampleLaw lam n)) (F : Sample n → ℝ≥0∞) (hF : Measurable F)
    (B : ℝ≥0∞) (h : ∀ ξ X, ∫⁻ ins, F (ξ, X, ins) ∂insLaw lam ≤ B) :
    ∫⁻ ω, F ω ∂sampleLaw lam n ≤ B := by
  have := isProbabilityMeasure_addLaw n hn
  have := isProbabilityMeasure_insLaw lam hlam
  have h1 : firstLaw lam n Set.univ = 1 := by
    have h1 := hP.measure_univ
    rwa [sampleLaw, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := (addLaw n).prod (insLaw lam)), mul_one] at h1
  rw [sampleLaw, lintegral_prod _ hF.aemeasurable]
  refine le_trans (lintegral_mono (g := fun _ => B) fun ξ => ?_) ?_
  · have hFξ : Measurable fun y : (Fin n → dom n) × (Site 1 → ℕ → Instr 1) => F (ξ, y) :=
      hF.comp measurable_prodMk_left
    rw [lintegral_prod _ hFξ.aemeasurable]
    refine le_trans (lintegral_mono (g := fun _ => B) fun X => h ξ X) ?_
    rw [lintegral_const, measure_univ, mul_one]
  · rw [lintegral_const, h1, mul_one]

/-- **F3**, `‖u_j‖_p ≤ C_p n s_j`. -/
theorem momentsU : MomentsUPiece := by
  intro hJ hD hL hV lam hlam hB p hp
  obtain ⟨C, hC⟩ := hV p hp
  refine ⟨4 * max C 0, fun n j hj => ?_⟩
  have hn : 1 ≤ n := by
    have := Finset.mem_Icc.1 hj
    omega
  obtain ⟨hP, hmeas, hsig, -⟩ := hB n
  have hP' : IsProbabilityMeasure (sampleLaw lam n) := hP
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq1 : 1 ≤ q := by
    rw [hq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : pt 1 ∈ dom n :=
    Finset.mem_map.2 ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, rfl⟩
  have mpair : Measurable fun ins : Site 1 → ℕ → Instr 1 =>
      (((fun _ => false), (fun _ => ⟨pt 1, hmem⟩), ins) : Sample n) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have msig : Measurable fun ins : Site 1 → ℕ → Instr 1 => sigOf ins :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => (hsig i k).comp mpair
  set g : Sample n → ℝ := fun ω =>
    (usedAfter n (sigOf ω.2.2) (startList ω.1 ω.2.1) j : ℝ) with hg
  have mg : Measurable g := by
    refine measurable_from_prod_countable_right fun ξ => ?_
    refine measurable_from_prod_countable_right fun X => ?_
    show Measurable fun ins : Site 1 → ℕ → Instr 1 =>
      (usedAfter n (sigOf ins) (startList ξ X) j : ℝ)
    exact (measurable_of_countable fun N : ℕ => (N : ℝ)).comp
      ((measurable_pi_apply j).comp ((measurable_usedAfter n _).comp msig))
  set B : ℝ := 4 * max C 0 * n * s n j with hBdef
  have hs0 : 0 ≤ s n j := by
    have h2 : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
    exact le_min (Nat.cast_nonneg _) (by linarith)
  -- the walk out, for a fixed first state and fixed additions
  have key : ∀ ξ X, eLpNorm (fun ins => g (ξ, X, ins)) q (insLaw lam) ≤ ENNReal.ofReal B := by
    intro ξ X
    set l := startList ξ X with hl
    have mv : ∀ r, Measurable fun ins : Site 1 → ℕ → Instr 1 => (visits n (sigOf ins) l r j : ℝ) :=
      fun r => (measurable_of_countable fun N : ℕ => (N : ℝ)).comp
        ((measurable_visits n l r j).comp msig)
    have hsum : (fun ins => g (ξ, X, ins))
        = ∑ r ∈ Finset.range l.length, fun ins => (visits n (sigOf ins) l r j : ℝ) := by
      funext ins
      simp only [hg, ← hl, Finset.sum_apply]
      rw [usedAfter_eq_sum_visits, Nat.cast_sum]
    have one : ∀ r ∈ Finset.range l.length,
        eLpNorm (fun ins => (visits n (sigOf ins) l r j : ℝ)) q (insLaw lam)
          ≤ ENNReal.ofReal (max C 0 * (2 * s n j)) := by
      intro r hr
      have hr' : r < l.length := Finset.mem_range.1 hr
      have hx : l[r] ∈ Finset.Icc 1 n := mem_Icc_of_mem_startList ξ X (List.getElem_mem hr')
      have m1 : Measurable fun ins : Site 1 → ℕ → Instr 1 => visits n (sigOf ins) l r j :=
        (measurable_visits n l r j).comp msig
      have m2 : Measurable fun c : ℕ × ℕ → Bool => visits n (coinSig c) [l[r]] 0 j :=
        (measurable_visits n _ 0 j).comp measurable_coinSig
      have hlaw : IdentDistrib (fun ins => visits n (sigOf ins) l r j)
          (fun c => visits n (coinSig c) [l[r]] 0 j) (insLaw lam) coinLaw := by
        refine ⟨m1.aemeasurable, m2.aemeasurable, Measure.ext_of_singleton fun k => ?_⟩
        rw [Measure.map_apply m1 (measurableSet_singleton k),
          Measure.map_apply m2 (measurableSet_singleton k)]
        exact (hL lam hlam n ξ X).2 r hr' j k
      have hlaw' := hlaw.comp (u := fun N : ℕ => (N : ℝ)) (measurable_of_countable _)
      refine le_trans (le_of_eq (hlaw'.eLpNorm_eq q)) ?_
      refine (hC n _ hx j hj).2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hG0 : 0 ≤ G n j j := by
        have h2 : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hj).2
        have h3 : (0 : ℝ) ≤ (n : ℝ) + 1 - j := by linarith
        unfold G
        rw [min_self, max_self]
        positivity
      exact mul_le_mul (le_max_left _ _) (G_diag_le_s n j hj) hG0 (le_max_right _ _)
    rw [hsum]
    refine (eLpNorm_sum_le hq1).trans ((Finset.sum_le_card_nsmul _ _ _ one).trans ?_)
    rw [Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlen : (l.length : ℝ) ≤ 2 * n := by exact_mod_cast length_startList_le ξ X
    have h0 : 0 ≤ max C 0 * (2 * s n j) := mul_nonneg (le_max_right _ _) (by linarith)
    refine (mul_le_mul_of_nonneg_right hlen h0).trans (le_of_eq ?_)
    rw [hBdef]
    ring
  -- the whole sample
  have hgB : eLpNorm g q (sampleLaw lam n) ≤ ENNReal.ofReal B := by
    have hpow : ∫⁻ ω, ‖g ω‖ₑ ^ q.toReal ∂sampleLaw lam n ≤ ENNReal.ofReal B ^ q.toReal := by
      refine lintegral_sampleLaw_le lam hlam n hn hP' _ (mg.enorm.pow_const _) _ fun ξ X => ?_
      have m : Measurable fun ins => g (ξ, X, ins) :=
        mg.comp (measurable_prodMk_left.comp measurable_prodMk_left)
      have h := key ξ X
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt m.aestronglyMeasurable,
        one_div] at h
      exact (ENNReal.rpow_inv_le_iff (ENNReal.toReal_pos hq0 hqt)).1 h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqt mg.aestronglyMeasurable, one_div]
    exact (ENNReal.rpow_inv_le_iff (ENNReal.toReal_pos hq0 hqt)).2 hpow
  -- `u_j` is at most the number of visits
  have mu : Measurable fun ω : Sample n => (modelU n j ω : ℝ) :=
    (measurable_of_countable fun N : ℕ => (N : ℝ)).comp (hmeas j).1
  have hdom : ∀ᵐ ω ∂sampleLaw lam n, ‖(modelU n j ω : ℝ)‖ ≤ ‖g ω‖ := by
    have := isProbabilityMeasure_insLaw lam hlam
    have := isProbabilityMeasure_addLaw n hn
    have hins : ∀ᵐ ins ∂insLaw lam, (∀ x : Site 1, {t | ins x t ≠ none}.Infinite) ∧
        ∀ ξ : dom n → Bool, ∀ X : Fin n → dom n,
          AllWalksEnd n (sigOf ins) (startList ξ X) := by
      refine (hJ lam hlam).and (ae_all_iff.2 fun ξ => ae_all_iff.2 fun X => ?_)
      exact (hL lam hlam n ξ X).1
    have hsample : ∀ᵐ ω ∂sampleLaw lam n, (∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite) ∧
        ∀ ξ : dom n → Bool, ∀ X : Fin n → dom n,
          AllWalksEnd n (sigOf ω.2.2) (startList ξ X) :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hins
    filter_upwards [hsample] with ω hω
    have h := (hD n ω hω.1 (hω.2 ω.1 ω.2.1)).2 j hj
    simp only [hg, Real.norm_natCast]
    exact_mod_cast h
  have hle : eLpNorm (fun ω => (modelU n j ω : ℝ)) q (sampleLaw lam n) ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_ae mu.aestronglyMeasurable hdom).trans hgB
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, hle⟩

/-- The run of all stabilizations ends almost surely. -/
theorem terminates : TerminatesPiece := by
  intro hJ hD hL lam hlam n
  have := isProbabilityMeasure_insLaw lam hlam
  have hins : ∀ᵐ ins ∂insLaw lam, (∀ x : Site 1, {t | ins x t ≠ none}.Infinite) ∧
      ∀ ξ : dom n → Bool, ∀ X : Fin n → dom n, AllWalksEnd n (sigOf ins) (startList ξ X) := by
    refine (hJ lam hlam).and (ae_all_iff.2 fun ξ => ae_all_iff.2 fun X => ?_)
    exact (hL lam hlam n ξ X).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ae_of_all _ fun ω => ⟨0, ?_⟩
    exact ⟨rfl, rfl⟩
  have := isProbabilityMeasure_addLaw n hn
  have hsample : ∀ᵐ ω ∂sampleLaw lam n, (∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite) ∧
      ∀ ξ : dom n → Bool, ∀ X : Fin n → dom n,
        AllWalksEnd n (sigOf ω.2.2) (startList ξ X) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hins
  filter_upwards [hsample] with ω hω
  exact (hD n ω hω.1 (hω.2 ω.1 ω.2.1)).1

end ArwInterface
