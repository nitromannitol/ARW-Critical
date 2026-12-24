/-
The piece `LevelB` (l.302-304 of driven.tex): the coefficient of degree `n` of `log P_t(G_l)` does
not depend on `l ≥ n`.

For small `p ≥ 0` the matrix `p • x` is sub-stochastic, so `P_t(G_l)` is a polynomial in `p` with
value `1` at `0`. By `CutB` two levels `l, l' ≥ n` differ by `O(p^(n+1))`, and so do the logarithms.
-/
import HighDim.SSMPieces
import HighDim.CutAgree

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical ContDiff

namespace ArwHighDim

private lemma ssmLev_coef {f G : ℝ → ℝ} {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hfG : ∀ p ∈ Set.Icc 0 δ, f p = G p) (hG : ContDiffAt ℝ ∞ G 0) :
    coef f n = iteratedDeriv n G 0 / n.factorial := by
  have he : f =ᶠ[𝓝[Set.Ici 0] 0] G := by
    filter_upwards [Icc_mem_nhdsGE hδ] with x hx using hfG x hx
  unfold coef
  rw [he.iteratedDerivWithin_eq (hfG 0 ⟨le_rfl, hδ.le⟩)]
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hG.of_le (by exact_mod_cast le_top)) Set.self_mem_Ici]

private lemma ssmLev_log {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
    |Real.log u - Real.log v| ≤ 2 * |u - v| := by
  have hlip : ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → Real.log a - Real.log b ≤ 2 * |a - b| := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
    nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]
  rw [abs_le]
  have h1 := hlip u v hu hv
  have h2 := hlip v u hv hu
  rw [abs_sub_comm v u] at h2
  constructor <;> linarith

/-- The cut probability as a polynomial in the weight. -/
private noncomputable def ssmLev_poly {V : Type} [Fintype V] [DecidableEq V]
    (β : ℝ → Measure (ℤ → Bool)) (x : Matrix V V ℝ) (t : ℝ) (ℓ : ℕ) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset,
    Polynomial.C ((-1 : ℝ) ^ F.card
      * ((if ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2
          then ∏ a ∈ slots F, x a.1 a.2.2 else 0) * bitP β F t))
      * Polynomial.X ^ (slots F).card

private lemma ssmLev_eval {V : Type} [Fintype V] [DecidableEq V]
    (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) (ℓ : ℕ) {p : ℝ} (hsub : Sub (p • x)) :
    Phic β ℓ (p • x) t = (ssmLev_poly β x t ℓ).eval p := by
  unfold ssmLev_poly
  rw [Phic_eq_sum Violations_holds, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    (Factorization_holds β V (p • x) hsub t ℓ).1 F, mul_assoc]
  congr 1
  split
  · have : ∏ a ∈ slots F, (p • x) a.1 a.2.2
        = p ^ (slots F).card * ∏ a ∈ slots F, x a.1 a.2.2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
    rw [this]
    ring
  · simp only [zero_mul]

private lemma ssmLev_zero {V : Type} [Fintype V] [DecidableEq V]
    (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (x : Matrix V V ℝ) (t : ℝ) (ℓ : ℕ) : (ssmLev_poly β x t ℓ).eval 0 = 1 := by
  unfold ssmLev_poly
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single (∅ : Finset (Spec V ℓ))]
  · have h1 : slots (∅ : Finset (Spec V ℓ)) = ∅ := by simp [slots]
    have h2 : bitP β (∅ : Finset (Spec V ℓ)) t = 1 := by
      have : IsProbabilityMeasure (bitsT (V := V) β t) := by
        unfold bitsT; infer_instance
      unfold bitP
      simp
    simp [h1, h2]
  · intro F _ hF
    obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.2 hF
    obtain ⟨a, ha⟩ := S.2.nonempty
    have : (slots F).card ≠ 0 :=
      Finset.card_ne_zero.2 ⟨a, Finset.mem_biUnion.2 ⟨S, hS, ha⟩⟩
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow this, mul_zero]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- The cut at level `ℓ ≥ n` is within `O(p^(n+1))` of the whole event. -/
private lemma ssmLev_near (hC : CutB) (β : ℝ → Measure (ℤ → Bool))
    [∀ t, IsProbabilityMeasure (β t)] {V : Type} [Fintype V] [DecidableEq V]
    (x : Matrix V V ℝ) (hx : ∀ i j, 0 ≤ x i j) (t : ℝ) {n ℓ : ℕ} (hn : n ≤ ℓ) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ p ∈ Set.Icc 0 δ,
      |Phic β ℓ (p • x) t - (mu β (p • x) t (net (p • x)).Gev).toReal| ≤ K * p ^ (n + 1) := by
  obtain ⟨K, δ, hδ, h⟩ := hC V x hx ℓ
  refine ⟨max K 0, min δ 1, le_max_right _ _, lt_min hδ one_pos, fun p hp => ?_⟩
  have hbits : IsProbabilityMeasure (bitsT (V := V) β t) := by
    unfold bitsT; infer_instance
  have hdir : IsProbabilityMeasure (net (p • x)).dirLaw := by
    unfold Net.dirLaw; infer_instance
  have hprob : IsProbabilityMeasure (mu (V := V) β (p • x) t) := by
    unfold mu Net.law; infer_instance
  have hle : (net (p • x)).Gev ⊆ Gcut (p • x) ℓ := by
    intro om hom w hw _ hv
    obtain ⟨j, hj⟩ := hom w hw
    exact absurd (hv j) (not_le.2 hj)
  have hG : MeasurableSet (net (p • x)).Gev := AllMeas.measurableSet_Gev _
  have h1 := h β t p ⟨hp.1, hp.2.trans (min_le_left _ _)⟩
  have h2 := measureReal_sdiff (μ := mu (V := V) β (p • x) t) hle hG
  have h3 := measureReal_mono (μ := mu (V := V) β (p • x) t) hle
  simp only [measureReal_def] at h2 h3
  unfold Phic
  rw [abs_of_nonneg (sub_nonneg.2 h3), ← h2]
  refine h1.trans ?_
  have hpow : p ^ (ℓ + 1) ≤ p ^ (n + 1) :=
    pow_le_pow_of_le_one hp.1 (hp.2.trans (min_le_right _ _)) (by omega)
  exact (mul_le_mul_of_nonneg_right (le_max_left K 0) (pow_nonneg hp.1 _)).trans
    (mul_le_mul_of_nonneg_left hpow (le_max_right _ _))

theorem LevelB_holds : LevelB := by
  intro hC V _ _ x hx β _ t n ℓ ℓ' hn hn'
  obtain ⟨K, δ, hK, hδ, h⟩ := ssmLev_near hC β x hx t hn
  obtain ⟨K', δ', hK', hδ', h'⟩ := ssmLev_near hC β x hx t hn'
  set P := ssmLev_poly β x t ℓ with hP
  set P' := ssmLev_poly β x t ℓ' with hP'
  set S := ∑ i, ∑ j, x i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hx i j
  have hsub : ∀ p ∈ Set.Icc 0 (1 / (1 + S)), Sub (p • x) := by
    intro p hp
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hp.1 (hx i j)
    · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have h1 : ∑ j, x i j ≤ S :=
        Finset.single_le_sum (f := fun i => ∑ j, x i j)
          (fun i _ => Finset.sum_nonneg fun j _ => hx i j) (Finset.mem_univ i)
      refine (mul_le_mul hp.2 h1 (Finset.sum_nonneg fun j _ => hx i j) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
  have hP0 : P.eval 0 = 1 := ssmLev_zero β x t ℓ
  have hP0' : P'.eval 0 = 1 := ssmLev_zero β x t ℓ'
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ), 1 / 2 < P.eval p :=
    P.continuous.continuousAt.eventually_const_lt (by
      show 1 / 2 < P.eval 0
      rw [hP0]
      norm_num)
  have h2 : ∀ᶠ p in 𝓝 (0 : ℝ), 1 / 2 < P'.eval p :=
    P'.continuous.continuousAt.eventually_const_lt (by
      show 1 / 2 < P'.eval 0
      rw [hP0']
      norm_num)
  obtain ⟨ε, hε, hhalf⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set δ1 := min (min (min δ δ') (1 / (1 + S))) (ε / 2) with hδ1
  have hδ10 : 0 < δ1 :=
    lt_min (lt_min (lt_min hδ hδ') (by positivity)) (by positivity)
  have hm : ∀ p ∈ Set.Icc 0 δ1, p ∈ Set.Icc 0 δ ∧ p ∈ Set.Icc 0 δ' ∧
      p ∈ Set.Icc 0 (1 / (1 + S)) ∧ 1 / 2 ≤ P.eval p ∧ 1 / 2 ≤ P'.eval p := by
    intro p hp
    have h3 : p ≤ min (min δ δ') (1 / (1 + S)) := hp.2.trans (min_le_left _ _)
    have h4 : p ≤ min δ δ' := h3.trans (min_le_left _ _)
    have h5 : dist p 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
      exact lt_of_le_of_lt (hp.2.trans (min_le_right _ _)) (by linarith)
    exact ⟨⟨hp.1, h4.trans (min_le_left _ _)⟩, ⟨hp.1, h4.trans (min_le_right _ _)⟩,
      ⟨hp.1, h3.trans (min_le_right _ _)⟩, (hhalf h5).1.le, (hhalf h5).2.le⟩
  have hsm : ∀ Q : Polynomial ℝ, Q.eval 0 = 1 →
      ContDiffAt ℝ ∞ (fun p => Real.log (Q.eval p)) 0 := by
    intro Q hQ
    refine (Q.contDiff_aeval (𝕜 := ℝ) ∞).contDiffAt.log ?_
    change Q.eval 0 ≠ 0
    rw [hQ]
    exact one_ne_zero
  have hG := hsm P hP0
  have hG' := hsm P' hP0'
  rw [ssmLev_coef (G := fun p => Real.log (P.eval p)) hδ10
      (fun p hp => by rw [ssmLev_eval β x t ℓ (hsub p (hm p hp).2.2.1)]) hG,
    ssmLev_coef (G := fun p => Real.log (P'.eval p)) hδ10
      (fun p hp => by rw [ssmLev_eval β x t ℓ' (hsub p (hm p hp).2.2.1)]) hG']
  have hflat : ∀ p ∈ Set.Icc 0 δ1,
      |Real.log (P.eval p) - Real.log (P'.eval p)| ≤ 2 * (K + K') * p ^ (n + 1) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3, hh, hh'⟩ := hm p hp
    refine (ssmLev_log hh hh').trans ?_
    have e1 := h p hp1
    have e2 := h' p hp2
    rw [ssmLev_eval β x t ℓ (hsub p hp3), ← hP] at e1
    rw [ssmLev_eval β x t ℓ' (hsub p hp3), ← hP'] at e2
    rw [abs_sub_comm] at e2
    have := (abs_sub_le (P.eval p) (mu β (p • x) t (net (p • x)).Gev).toReal (P'.eval p)).trans
      (add_le_add e1 e2)
    linarith
  have h0 := CutAux.iteratedDeriv_flat (hG.sub hG') hδ10 hflat n le_rfl
  have hsubd : iteratedDeriv n
        ((fun p => Real.log (P.eval p)) - fun p => Real.log (P'.eval p)) 0
      = iteratedDeriv n (fun p => Real.log (P.eval p)) 0
        - iteratedDeriv n (fun p => Real.log (P'.eval p)) 0 :=
    iteratedDeriv_sub (hG.of_le (by exact_mod_cast le_top)) (hG'.of_le (by exact_mod_cast le_top))
  change iteratedDeriv n
    ((fun p => Real.log (P.eval p)) - fun p => Real.log (P'.eval p)) 0 = 0 at h0
  rw [hsubd, sub_eq_zero] at h0
  rw [h0]

end ArwHighDim
