/-
The logarithm of the probability of the level-l event of the sandpile at tilt zero has the
same low coefficients as the logarithm of the determinant.  At tilt zero the tilted identity
says that the probability of `G_V` is the determinant.  `G_l` differs from `G_V` by
`O(p^(l+1))`, and both probabilities are smooth in `p` with value `1` at `0`.
-/
import HighDim.SSMPieces
import HighDim.Shared
import HighDim.Factorization
import HighDim.Violations
import HighDim.CutAgree
import HighDim.TiltIdentity
import ArwStacks.SelectionProb
import ArwStacks.ShiftBijection
import ArwStacks.BitLawsStationary
import ArwStacks.AllMeasurable
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical ContDiff

namespace ArwHighDim
open CutAux

/-- The law of the terminal occupation has mass one. -/
private lemma stat_mass {V : Type} [Fintype V] [DecidableEq V] {A : V → Type}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (N : Net V A) (htr : N.Transient) : IsProbabilityMeasure (N.stat parityBits) := by
  have hstat : Stationary (parityBits (V := V)) := (BitLawsStationary_holds V).2
  have hmeas := AllMeasurable_holds (net := N)
  obtain ⟨hdet, hF, -⟩ := SelectionProb_holds (net := N) hstat htr
  have hsp := ShiftsPreserve_holds (net := N) (ν := parityBits)
  have hPhi := (Bij.measure_inter_preimage_Phi (net := N) CountCocycle_holds hsp hmeas hstat
    htr 1).1
  have := hstat.prob
  have : IsProbabilityMeasure N.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (N.law parityBits) := by unfold Net.law; infer_instance
  have : IsProbabilityMeasure (N.lawF parityBits) :=
    cond_isProbabilityMeasure (by rw [hF]; exact (ENNReal.ofReal_pos.2 hdet).ne')
  have heta : (fun w : Env A => N.eta w 1) = fun w i => (N.Phi 1 w).2 i 0 := by
    funext w i
    simp [Net.eta, Net.Phi, ArwStacks.shift, shiftBits]
  have hm : Measurable fun w : Env A => N.eta w 1 := by
    rw [heta]
    exact (by fun_prop : Measurable fun w : Env A => fun i => w.2 i 0).comp hPhi
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this

/-- Near `0` from the right a function has the derivatives of a smooth function equal to it. -/
private lemma within_eq {f G : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ p ∈ Set.Icc 0 δ, f p = G p)
    (hG : ContDiffAt ℝ ∞ G 0) (n : ℕ) :
    iteratedDerivWithin n f (Set.Ici 0) 0 = iteratedDeriv n G 0 := by
  have he : f =ᶠ[𝓝[Set.Ici 0] 0] G := by
    filter_upwards [Icc_mem_nhdsGE hδ] with x hx using h x hx
  rw [he.iteratedDerivWithin_eq (h 0 ⟨le_rfl, hδ.le⟩)]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (hG.of_le (by exact_mod_cast le_top)) Set.self_mem_Ici

/-- The logarithm is `2`-Lipschitz above `1 / 2`. -/
private lemma log_close {a b : ℝ} (ha : 1 / 2 < a) (hb : 1 / 2 < b) :
    |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  have key : ∀ a b : ℝ, 1 / 2 < a → 1 / 2 < b → Real.log a - Real.log b ≤ 2 * |a - b| := by
    intro a b ha hb
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [div_sub_one hb'.ne', div_le_iff₀ hb']
    nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]
  exact abs_sub_le_iff.2 ⟨key a b ha hb, by rw [abs_sub_comm]; exact key b a hb ha⟩

/-- Two smooth functions with value `1` at `0` which are `O(p^(l+1))` apart have logarithms
with the same coefficients up to order `l`. -/
private lemma coef_log_eq {f g F D : ℝ → ℝ} {δ K : ℝ} {ℓ n : ℕ} (hn : n ≤ ℓ) (hδ : 0 < δ)
    (hF : ContDiff ℝ ∞ F) (hD : ContDiff ℝ ∞ D) (hD0 : D 0 = 1)
    (hfF : ∀ p ∈ Set.Icc 0 δ, f p = Real.log (F p))
    (hgD : ∀ p ∈ Set.Icc 0 δ, g p = Real.log (D p))
    (h : ∀ p ∈ Set.Icc 0 δ, |F p - D p| ≤ K * p ^ (ℓ + 1)) : coef f n = coef g n := by
  have hF0 : F 0 = 1 := by
    have h0 := h 0 ⟨le_rfl, hδ.le⟩
    rw [zero_pow (Nat.succ_ne_zero ℓ), mul_zero, abs_nonpos_iff, sub_eq_zero] at h0
    rw [h0, hD0]
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ), 1 / 2 < F p ∧ 1 / 2 < D p :=
    (hF.continuous.continuousAt.eventually_const_lt (by rw [hF0]; norm_num)).and
      (hD.continuous.continuousAt.eventually_const_lt (by rw [hD0]; norm_num))
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set d := min δ (e / 2) with hd
  have hd0 : 0 < d := lt_min hδ (by linarith)
  have hsub : ∀ p ∈ Set.Icc 0 d, p ∈ Set.Icc 0 δ := fun p hp =>
    ⟨hp.1, hp.2.trans (min_le_left _ _)⟩
  have hFs : ContDiffAt ℝ ∞ (fun p => Real.log (F p)) 0 :=
    hF.contDiffAt.log (by rw [hF0]; norm_num)
  have hDs : ContDiffAt ℝ ∞ (fun p => Real.log (D p)) 0 :=
    hD.contDiffAt.log (by rw [hD0]; norm_num)
  have hb : ∀ p ∈ Set.Icc 0 d,
      |Real.log (F p) - Real.log (D p)| ≤ 2 * K * p ^ (ℓ + 1) := by
    intro p hp
    have hpe : dist p 0 < e := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
      linarith [hp.2.trans (min_le_right δ (e / 2))]
    have h1 := hball hpe
    refine (log_close h1.1 h1.2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h p (hsub p hp)) (by norm_num)
  have hflat := iteratedDeriv_flat (hFs.sub hDs) hd0 hb n hn
  have hsplit : iteratedDeriv n ((fun p => Real.log (F p)) - fun p => Real.log (D p)) 0
      = iteratedDeriv n (fun p => Real.log (F p)) 0
        - iteratedDeriv n (fun p => Real.log (D p)) 0 :=
    iteratedDeriv_sub (hFs.of_le (by exact_mod_cast le_top))
      (hDs.of_le (by exact_mod_cast le_top))
  unfold coef
  rw [within_eq hd0 (fun p hp => hfF p (hsub p hp)) hFs n,
    within_eq hd0 (fun p hp => hgD p (hsub p hp)) hDs n]
  exact congrArg (· / (n.factorial : ℝ)) (sub_eq_zero.1 (hsplit.symm.trans hflat))

/-- At tilt zero the level-`l` logarithm agrees with the logarithm of the determinant up to
order `l`. -/
theorem ZeroFrom_holds : ZeroFrom := by
  intro hT hC V _ _ x hx ℓ n hn
  obtain ⟨K, δ, hδ, hcut⟩ := hC V x hx.1.1 ℓ
  set d := min δ (1 / 2) with hd
  have hd0 : 0 < d := lt_min hδ (by norm_num)
  have hgood : ∀ p ∈ Set.Icc 0 d, Good (p • x) := by
    intro p hp
    have hp1 : p ≤ 1 / 2 := hp.2.trans (min_le_right _ _)
    refine ⟨⟨fun i j => mul_nonneg hp.1 (hx.1.1 i j), fun i => ?_⟩, fun i => ?_, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      calc p * ∑ j, x i j ≤ p * 1 := mul_le_mul_of_nonneg_left (hx.1.2 i) hp.1
        _ ≤ 1 := by linarith
    · rw [Matrix.smul_apply, hx.2.1 i, smul_zero]
    · have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hp.1 (by linarith : p < 1)
      have h2 := h1.smul hx.2.2
      rw [zero_smul] at h2
      simpa only [smul_pow] using h2
  set Q : Polynomial ℝ := ∑ F ∈ (Finset.univ : Finset (Spec V ℓ)).powerset,
    Polynomial.C ((-1 : ℝ) ^ F.card *
      ((if ∀ a ∈ slots F, ∀ b ∈ slots F, a.1 = b.1 → a.2.1 = b.2.1 → a.2.2 = b.2.2
        then ∏ a ∈ slots F, x a.1 a.2.2 else 0) * bitP ssmSite F 0))
      * Polynomial.X ^ (slots F).card with hQ
  have hPhic : ∀ p ∈ Set.Icc 0 d, Phic ssmSite ℓ (p • x) 0 = Q.eval p := by
    intro p hp
    rw [Phic_eq_sum Violations_holds, hQ, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [(Factorization_holds ssmSite V (p • x) (hgood p hp).1 0 ℓ).1 F,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hprod : ∏ a ∈ slots F, (p • x) a.1 a.2.2
        = p ^ (slots F).card * ∏ a ∈ slots F, x a.1 a.2.2 := by
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod]
    split_ifs <;> ring
  set D : ℝ → ℝ := fun p => (1 - p • x).det with hD
  have hDs : ContDiff ℝ ∞ D := by
    show ContDiff ℝ ∞ fun p : ℝ => (1 - p • x).det
    refine det_smooth fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.sub (contDiff_id.mul contDiff_const)
  have hclose : ∀ p ∈ Set.Icc 0 d, |Q.eval p - D p| ≤ K * p ^ (ℓ + 1) := by
    intro p hp
    have hsub := (hgood p hp).1
    have hP : (net (p • x)).P = p • x := net_P hsub
    have htr : (net (p • x)).Transient := by
      unfold Net.Transient
      rw [hP]
      exact (hgood p hp).2.2
    have := stat_mass (net (p • x)) htr
    have h0 := hT V (fun _ => Letter V) (net (p • x)) htr 0
    have h11 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    simp only [hP, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
      mul_one, h11, one_pow] at h0
    have hbits : IsProbabilityMeasure (bitsT (V := V) ssmSite 0) := by
      unfold bitsT; infer_instance
    have : IsProbabilityMeasure (net (p • x)).dirLaw := by
      unfold Net.dirLaw; infer_instance
    have : IsProbabilityMeasure (mu (V := V) ssmSite (p • x) 0) := by
      unfold mu Net.law; infer_instance
    have hGm : MeasurableSet (net (p • x)).Gev := AllMeas.measurableSet_Gev _
    have hle : (net (p • x)).Gev ⊆ Gcut (p • x) ℓ := by
      intro om hom w hw _ hv
      obtain ⟨j, hj⟩ := hom w hw
      exact absurd (hv j) (not_le.2 hj)
    have h1 := measureReal_sdiff (μ := mu (V := V) ssmSite (p • x) 0) hle hGm
    have h2 := measureReal_mono (μ := mu (V := V) ssmSite (p • x) 0) hle
    have h3 := hcut ssmSite 0 p ⟨hp.1, hp.2.trans (min_le_left _ _)⟩
    simp only [measureReal_def] at h1 h2
    unfold Phi at h0
    rw [← hPhic p hp]
    unfold Phic
    simp only [hD]
    rw [← h0, abs_of_nonneg (sub_nonneg.2 h2), ← h1]
    exact h3
  have hD0 : D 0 = 1 := by simp only [hD, zero_smul, sub_zero, Matrix.det_one]
  exact coef_log_eq (F := fun p => Q.eval p) (D := D) hn hd0
    (Q.contDiff_aeval (𝕜 := ℝ) ∞) hDs hD0 (fun p hp => by rw [hPhic p hp])
    (fun p _ => rfl) hclose

end ArwHighDim
