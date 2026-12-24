/-
The passage to the limit in the coupling of separated squares, and the reflected orientation
(line 1589).

For the family itself, the coupling of the discrete maps passes to the limit directly. The law of
the reflected map is the image of the law of the map under the exchange of the two inputs and of
the two responses (translation invariance). To exchange the two inside an evaluation, the limit
from below has to exist; it exists on a measurable set of full measure, because positive increases
are uniformly small on compact sets.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### Limits from below -/

lemma StripLimitPiece_eval (v : ℚ × ℚ) : Measurable fun d : MapData => d v :=
  measurable_pi_apply v

/-- Data whose positive increases are uniformly small on compact sets. -/
def StripLimitPiece_Good (d : MapData) : Prop :=
  ∀ M k : ℕ, ∃ N : ℕ, ∀ w w' : ℚ × ℚ, |w.1| ≤ M → |w.2| ≤ M → |w'.1| ≤ M → |w'.2| ≤ M →
    w ≤ w' → w'.1 - w.1 ≤ 1 / (N + 1) → w'.2 - w.2 ≤ 1 / (N + 1) →
    (d w').1 - (d w).1 ≤ 1 / (k + 1) ∧ (d w').2 - (d w).2 ≤ 1 / (k + 1)

lemma StripLimitPiece_measurableSet : MeasurableSet {d : MapData | StripLimitPiece_Good d} := by
  refine measurableSet_setOfPred.2 ?_
  unfold StripLimitPiece_Good
  refine Measurable.forall fun M => Measurable.forall fun k => Measurable.exists fun N =>
    Measurable.forall fun w => Measurable.forall fun w' => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp
    (measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))))))
  refine measurableSet_setOfPred.1 (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le ((StripLimitPiece_eval w').fst.sub (StripLimitPiece_eval w).fst)
      measurable_const
  · exact measurableSet_le ((StripLimitPiece_eval w').snd.sub (StripLimitPiece_eval w).snd)
      measurable_const

lemma StripLimitPiece_below (a : ℝ) (n : ℕ) :
    (below a n : ℝ) < a ∧ a - (1 / 2) ^ n ≤ below a n ∧ below a n ≤ below a (n + 1) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (below a n : ℝ) = ((⌈a * 2 ^ n⌉ : ℝ) - 1) / 2 ^ n := by
    unfold below; push_cast; ring
  have h3 := Int.ceil_lt_add_one (a * 2 ^ n)
  have h4 := Int.le_ceil (a * 2 ^ n)
  refine ⟨?_, ?_, ?_⟩
  · rw [e, div_lt_iff₀ h2]; linarith
  · rw [e, le_div_iff₀ h2, sub_mul, ← mul_pow]
    norm_num
    linarith
  · have h5 : 2 * ⌈a * 2 ^ n⌉ - 1 ≤ ⌈a * 2 ^ (n + 1)⌉ := by
      have h6 : 2 * ⌈a * 2 ^ n⌉ - 2 < ⌈a * 2 ^ (n + 1)⌉ := by
        rw [Int.lt_ceil]
        push_cast
        rw [pow_succ]
        linarith
      omega
    unfold below
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have h7 : ((2 * ⌈a * 2 ^ n⌉ - 1 : ℤ) : ℚ) ≤ (⌈a * 2 ^ (n + 1)⌉ : ℚ) := by exact_mod_cast h5
    push_cast at h7 ⊢
    have h8 : (0 : ℚ) ≤ 2 ^ n := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right h7 h8]

lemma StripLimitPiece_monotone (a : ℝ) : Monotone (below a) :=
  monotone_nat_of_le_succ fun n => (StripLimitPiece_below a n).2.2

/-- A sequence bounded below whose later increases are small converges. -/
lemma StripLimitPiece_tendsto (u : ℕ → ℝ) (B : ℝ) (hB : ∀ᶠ n in atTop, B ≤ u n)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ m ≥ n, u m - u n ≤ ε) :
    ∃ z, Tendsto u atTop (𝓝 z) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB.and (h (ε / 4) (by positivity)))
  have hne : (u '' Set.Ici N).Nonempty := Set.Nonempty.image _ Set.nonempty_Ici
  have hbdd : BddBelow (u '' Set.Ici N) := ⟨B, by
    rintro _ ⟨n, hn, rfl⟩
    exact (hN n hn).1⟩
  obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (u '' Set.Ici N) < sInf (u '' Set.Ici N) + ε / 4 by linarith)
  refine ⟨n, fun m hm => ?_⟩
  have h1 := (hN n hn).2 m hm
  have h2 := csInf_le hbdd ⟨m, le_trans hn hm, rfl⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma StripLimitPiece_component (d : MapData) (π : ℝ × ℝ → ℝ) (a c : ℝ)
    (h : ∀ M k : ℕ, ∃ N : ℕ, ∀ w w' : ℚ × ℚ, |w.1| ≤ M → |w.2| ≤ M → |w'.1| ≤ M → |w'.2| ≤ M →
      w ≤ w' → w'.1 - w.1 ≤ 1 / (N + 1) → w'.2 - w.2 ≤ 1 / (N + 1) →
      π (d w') - π (d w) ≤ 1 / (k + 1)) :
    ∃ z, Tendsto (fun n => π (d (below a n, below c n))) atTop (𝓝 z) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (|a| + |c| + 2)
  have box : ∀ (x : ℝ) (q : ℚ), |x| + 2 ≤ (M : ℝ) → x - 1 ≤ q → (q : ℝ) ≤ x + 1 → |q| ≤ M := by
    intro x q hx h1 h2
    have h3 : |(q : ℝ)| ≤ M := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    exact_mod_cast h3
  have ha : |a| + 2 ≤ (M : ℝ) := by linarith [abs_nonneg c]
  have hc : |c| + 2 ≤ (M : ℝ) := by linarith [abs_nonneg a]
  have pt : ∀ (x : ℝ), |x| + 2 ≤ (M : ℝ) → ∀ n, |below x n| ≤ M := by
    intro x hx n
    obtain ⟨h1, h2, -⟩ := StripLimitPiece_below x n
    have h3 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact box x _ hx (by linarith) (by linarith)
  have small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ((1 : ℝ) / 2) ^ n ≤ δ := fun δ hδ =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_le_const hδ
  have step : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m ≥ n,
      π (d (below a m, below c m)) - π (d (below a n, below c n)) ≤ 1 / (k + 1) := by
    intro k
    obtain ⟨N, hN⟩ := h M k
    filter_upwards [small (1 / (N + 1)) (by positivity)] with n hn m hm
    have gap : ∀ x : ℝ, below x m - below x n ≤ 1 / (N + 1) := by
      intro x
      have h1 := (StripLimitPiece_below x m).1
      have h2 := (StripLimitPiece_below x n).2.1
      have h3 : (below x m : ℝ) - below x n ≤ 1 / (N + 1) := by linarith
      exact (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h3)
    exact hN (below a n, below c n) (below a m, below c m) (pt a ha n) (pt c hc n) (pt a ha m)
      (pt c hc m) ⟨StripLimitPiece_monotone a hm, StripLimitPiece_monotone c hm⟩ (gap a) (gap c)
  -- the lower bound, from one rational point above
  obtain ⟨N, hN⟩ := h M 0
  have hδ : (0 : ℝ) < 1 / (N + 1) / 2 := by positivity
  have above : ∀ x : ℝ, ∃ q : ℚ, x < q ∧ (q : ℝ) < x + 1 / (N + 1) / 2 := fun x =>
    exists_rat_btwn (by linarith)
  obtain ⟨p, hp1, hp2⟩ := above a
  obtain ⟨q, hq1, hq2⟩ := above c
  have hδ1 : (1 : ℝ) / (N + 1) / 2 ≤ 1 := by
    have : (1 : ℝ) / (N + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg _]
    linarith
  refine StripLimitPiece_tendsto _ (π (d (p, q)) - 1) ?_ fun ε hε => ?_
  · filter_upwards [small _ hδ] with n hn
    have gap : ∀ (x : ℝ) (r : ℚ), x < r → (r : ℝ) < x + 1 / (N + 1) / 2 →
        below x n ≤ r ∧ r - below x n ≤ 1 / (N + 1) := by
      intro x r h1 h2
      have h3 := (StripLimitPiece_below x n).1
      have h4 := (StripLimitPiece_below x n).2.1
      have h5 : (below x n : ℝ) ≤ r := by linarith
      have h6 : (r : ℝ) - below x n ≤ 1 / (N + 1) := by linarith
      exact ⟨by exact_mod_cast h5, (Rat.cast_le (K := ℝ)).1 (by push_cast; exact h6)⟩
    have H := hN (below a n, below c n) (p, q) (pt a ha n) (pt c hc n)
      (box a p ha (by linarith) (by linarith)) (box c q hc (by linarith) (by linarith))
      ⟨(gap a p hp1 hp2).1, (gap c q hq1 hq2).1⟩ (gap a p hp1 hp2).2 (gap c q hq1 hq2).2
    norm_num at H
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    filter_upwards [step k] with n hn m hm
    exact le_trans (hn m hm) hk.le

lemma StripLimitPiece_converges {d : MapData} (hd : StripLimitPiece_Good d) (a c : ℝ) :
    ∃ z, Tendsto (fun n => d (below a n, below c n)) atTop (𝓝 z) := by
  have h1 := StripLimitPiece_component d Prod.fst a c fun M k => by
    obtain ⟨N, hN⟩ := hd M k
    exact ⟨N, fun w w' e1 e2 e3 e4 e5 e6 e7 => (hN w w' e1 e2 e3 e4 e5 e6 e7).1⟩
  have h2 := StripLimitPiece_component d Prod.snd a c fun M k => by
    obtain ⟨N, hN⟩ := hd M k
    exact ⟨N, fun w w' e1 e2 e3 e4 e5 e6 e7 => (hN w w' e1 e2 e3 e4 e5 e6 e7).2⟩
  obtain ⟨y, hy⟩ := h1
  obtain ⟨z, hz⟩ := h2
  exact ⟨(y, z), hy.prodMk_nhds hz⟩

/-! ### Exchanging the inputs and the responses -/

/-- The data with the two inputs and the two responses exchanged. -/
def StripLimitPiece_flip (d : MapData) : MapData :=
  fun p => ((d (p.2, p.1)).2, (d (p.2, p.1)).1)

lemma StripLimitPiece_flip_measurable : Measurable StripLimitPiece_flip :=
  Measurable.of_eval fun p =>
    (StripLimitPiece_eval (p.2, p.1)).snd.prodMk (StripLimitPiece_eval (p.2, p.1)).fst

def StripLimitPiece_flipEquiv : MapData ≃ᵐ MapData where
  toFun := StripLimitPiece_flip
  invFun := StripLimitPiece_flip
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := StripLimitPiece_flip_measurable
  measurable_invFun := StripLimitPiece_flip_measurable

lemma StripLimitPiece_ev_flip {d : MapData} (hd : StripLimitPiece_Good d) (a c : ℝ) :
    (StripLimitPiece_flip d).ev a c = (d.ev c a).swap := by
  obtain ⟨z, hz⟩ := StripLimitPiece_converges hd c a
  have h1 : d.ev c a = z := hz.limUnder_eq
  have h2 : (StripLimitPiece_flip d).ev a c = z.swap :=
    ((continuous_swap.tendsto z).comp hz).limUnder_eq
  rw [h1, h2]

/-- The coupling of separated squares passes to the exchanged laws. -/
lemma StripLimitPiece_transfer (μ ν : ℚ → Measure MapData) (h : Strip μ)
    (hprob : ∀ l : ℚ, 0 < l → IsProbabilityMeasure (μ l))
    (hgood : ∀ l : ℚ, 0 < l → ∀ᵐ d ∂μ l, StripLimitPiece_Good d)
    (hν : ∀ l : ℚ, 0 < l → ν l = (μ l).map StripLimitPiece_flip) : Strip ν := by
  obtain ⟨C₀, C, hC₀, hC, H⟩ := h
  refine ⟨C₀, C, hC₀, hC, fun m hm u hu ι _ lo hi hle hsep => ?_⟩
  obtain ⟨Γ, h1, h2, h3⟩ := H m hm u hu ι lo hi hle hsep
  have := hprob m hm
  set Ψ : MapData × (ι → MapData) ≃ᵐ MapData × (ι → MapData) :=
    MeasurableEquiv.prodCongr StripLimitPiece_flipEquiv
      (MeasurableEquiv.piCongrRight fun _ => StripLimitPiece_flipEquiv) with hΨ
  refine ⟨Γ.map Ψ, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst Ψ.measurable, hν m hm, ← h1,
      Measure.map_map StripLimitPiece_flip_measurable measurable_fst]
    rfl
  · have hf : Measurable fun (y : ι → MapData) i => StripLimitPiece_flip (y i) :=
      Measurable.of_eval fun i => StripLimitPiece_flip_measurable.comp (measurable_pi_apply i)
    have e : Prod.snd ∘ Ψ = (fun (y : ι → MapData) i => StripLimitPiece_flip (y i)) ∘ Prod.snd :=
      rfl
    rw [Measure.map_map measurable_snd Ψ.measurable, e, ← Measure.map_map hf measurable_snd, h2,
      hν m hm]
    exact Measure.pi_map_pi fun _ => StripLimitPiece_flip_measurable.aemeasurable
  · rw [Ψ.map_apply]
    refine le_trans (measure_mono_ae ?_) h3
    have g1 : ∀ᵐ q ∂Γ, StripLimitPiece_Good q.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [h1]; exact hgood m hm)
    have g2 : ∀ᵐ q ∂Γ, ∀ i, StripLimitPiece_Good (q.2 i) := by
      refine ae_all_iff.2 fun i => ?_
      have hm2 : Measurable fun q : MapData × (ι → MapData) => q.2 i :=
        (measurable_pi_apply i).comp measurable_snd
      refine ae_of_ae_map hm2.aemeasurable ?_
      have e : Γ.map (fun q => q.2 i) = μ m := by
        have e' : (fun q : MapData × (ι → MapData) => q.2 i) = Function.eval i ∘ Prod.snd := rfl
        rw [e', ← Measure.map_map (measurable_pi_apply i) measurable_snd, h2]
        exact (measurePreserving_eval (fun _ : ι => μ m) i).map_eq
      rw [e]
      exact hgood m hm
    filter_upwards [g1, g2] with q hq1 hq2 hbad
    obtain ⟨i, a, ha, c, hc, hne⟩ := hbad
    refine ⟨i, c, hc, a, ha, fun heq => hne ?_⟩
    change (StripLimitPiece_flip q.1).ev a c = (StripLimitPiece_flip (q.2 i)).ev a c
    rw [StripLimitPiece_ev_flip hq1, StripLimitPiece_ev_flip (hq2 i), heq]

/-! ### The proof -/

theorem StripLimitPiece_holds (𝓜 : Set Model) : StripLimitPiece 𝓜 := by
  intro hDisc _ _ _ hLim hScale hFam lam ε₀ S hrec φ hφ Ω _ P _ F G R hfam
  have hrow := hFam lam ε₀ S hrec φ hφ Ω P F G R hfam
  have hmeas : ∀ x y : ℚ, x < y → Measurable (dataOf F G x y) := fun x y hxy =>
    Measurable.of_eval fun p =>
      ((hrow.measF x y hxy).comp (measurable_prodMk_left (x := ((p.1 : ℝ), (p.2 : ℝ))))).prodMk
        ((hrow.measG x y hxy).comp (measurable_prodMk_left (x := ((p.1 : ℝ), (p.2 : ℝ)))))
  have hfirst : Strip (mapLaw P F G) := by
    obtain ⟨C₀, C, hC₀, hC, H⟩ := hDisc lam ε₀ S hrec
    refine ⟨C₀, C, hC₀, hC, fun m hm u hu ι _ lo hi hle hsep => ?_⟩
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
    set α : Fin (Fintype.card ι) → ℝ := fun j => (lo (e j) + hi (e j)) / 2 with hα
    set b : Fin (Fintype.card ι) → ℝ := fun j => (hi (e j) - lo (e j)) / 2 with hb
    have hb0 : ∀ j, 0 ≤ b j := fun j => by
      simp only [hb]
      linarith [hle (e j)]
    have hIcc : ∀ j, Set.Icc (α j - b j) (α j + b j) = Set.Icc (lo (e j)) (hi (e j)) := by
      intro j
      simp only [hα, hb]
      congr 1 <;> ring
    have hsep' : ∀ i j, i ≠ j → ∀ x ∈ Set.Icc (α i - b i) (α i + b i),
        ∀ y ∈ Set.Icc (α j - b j) (α j + b j), C₀ * u * (m : ℝ) ^ (3 / 2 : ℝ) ≤ |x - y| := by
      intro i j hij x hx y hy
      rw [hIcc] at hx hy
      exact hsep (e i) (e j) (e.injective.ne hij) x hx y hy
    set p : ℝ := C * (Fintype.card ι) * Real.exp (-u) with hp
    have hp0 : 0 ≤ p := by positivity
    obtain ⟨Γ, hΓ, h1, h2, h3⟩ := hLim lam (3 / 8) (5 / 8) 1 Real.sqrt S (hScale lam ε₀ S hrec) φ
      hφ Ω P F G R hfam m hm (Fintype.card ι) α α b p hb0 hp0 ((m : ℝ) ^ (3 / 2 : ℝ))
      (Real.rpow_pos_of_pos hm' _) S.θ fun ε hε =>
        hφ.tendsto_atTop.eventually (H m hm u hu _ α b hb0 hsep' S.θ ε hε)
    set Ψ : MapData × (Fin (Fintype.card ι) → MapData) ≃ᵐ MapData × (ι → MapData) :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl MapData)
        (MeasurableEquiv.piCongrLeft (fun _ => MapData) e) with hΨ
    have : IsProbabilityMeasure (mapLaw P F G m) := by
      unfold mapLaw
      infer_instance
    refine ⟨Γ.map Ψ, ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst Ψ.measurable, ← h1]
      rfl
    · have e' : Prod.snd ∘ Ψ = MeasurableEquiv.piCongrLeft (fun _ => MapData) e ∘ Prod.snd := rfl
      rw [Measure.map_map measurable_snd Ψ.measurable, e',
        ← Measure.map_map (MeasurableEquiv.measurable _) measurable_snd, h2]
      exact Measure.pi_map_piCongrLeft e fun _ => mapLaw P F G m
    · rw [Ψ.map_apply]
      refine le_trans (measure_mono ?_) h3
      rintro x ⟨i, a, ha, c, hc, hne⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [← hIcc] at ha hc
      have hxj : (Ψ x).2 (e j) = x.2 j :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => MapData) e x.2 j
      refine ⟨j, a, c, ?_, ?_, ?_⟩
      · rw [abs_le]
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · rw [abs_le]
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
      · rw [hxj] at hne
        exact hne
  have hprob : ∀ l : ℚ, 0 < l → IsProbabilityMeasure (mapLaw P F G l) := fun l _ => by
    unfold mapLaw
    infer_instance
  refine ⟨hfirst, StripLimitPiece_transfer (mapLaw P F G) _ hfirst hprob (fun l hl => ?_)
    fun l hl => ?_⟩
  · refine (ae_map_iff (hmeas 0 l hl).aemeasurable StripLimitPiece_measurableSet).2 ?_
    filter_upwards [hrow.smallRise 0 l hl] with ω hω M k
    obtain ⟨δ, hδ, hw⟩ := hω M (1 / (k + 1)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun w w' h1 h2 h3 h4 h5 h6 h7 => ?_⟩
    have cast_abs : ∀ q : ℚ, |q| ≤ (M : ℚ) → |(q : ℝ)| ≤ (M : ℝ) := fun q hq => by
      exact_mod_cast hq
    have cast_gap : ∀ q q' : ℚ, q' - q ≤ 1 / (N + 1) → (q' : ℝ) - q ≤ δ := fun q q' hq => by
      have h : (q' : ℝ) - q ≤ 1 / (N + 1) := by
        have := (Rat.cast_le (K := ℝ)).2 hq
        push_cast at this
        exact this
      exact le_trans h hN.le
    exact hw ((w.1 : ℝ), (w.2 : ℝ)) ((w'.1 : ℝ), (w'.2 : ℝ)) (cast_abs _ h1) (cast_abs _ h2)
      (cast_abs _ h3) (cast_abs _ h4) ⟨Rat.cast_le.2 h5.1, Rat.cast_le.2 h5.2⟩
      (cast_gap _ _ h6) (cast_gap _ _ h7)
  · have hl0 : -l < 0 := neg_neg_of_pos hl
    have e : dataOf (reflect G) (reflect F) 0 l = StripLimitPiece_flip ∘ dataOf F G (-l) 0 := by
      funext ω p
      simp only [dataOf, reflect, StripLimitPiece_flip, Function.comp_apply, neg_zero]
    have hlaw := hrow.law 0 l (-l) hl
    rw [zero_add, add_neg_cancel] at hlaw
    unfold mapLaw
    rw [e, ← Measure.map_map StripLimitPiece_flip_measurable (hmeas _ _ hl0), hlaw]

end ArwHyper.Variance
