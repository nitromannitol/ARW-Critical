import HighDimSeeded.UpperPieces

/-! The series `Σ ν A ^ n F` for nonnegative matrices near a family with one nonzero eigenvalue.
Near that family `det (1 - z A)` is `1 - (trace A) z` plus a small tail, so it has at most one zero
in the disc of radius `3 / 2`. -/

open Filter Matrix Polynomial
open scoped Topology NNReal ENNReal

namespace ArwHighDim.Seeded

namespace MatSeries

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def cplx (M : Matrix S S ℝ) : Matrix S S ℂ := Complex.ofRealHom.mapMatrix M

noncomputable def P (M : Matrix S S ℝ) (z : ℂ) : ℂ := (1 - z • cplx M).det

lemma P_eq (M : Matrix S S ℝ) (z : ℂ) : P M z = M.charpolyRev.eval₂ Complex.ofRealHom z := by
  unfold P charpolyRev cplx
  rw [← coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
    ring
  · simp [h]
    ring

lemma P_ofReal (M : Matrix S S ℝ) (t : ℝ) : P M t = ((1 - t • M).det : ℂ) := by
  change _ = Complex.ofRealHom (1 - t • M).det
  rw [RingHom.map_det]
  unfold P cplx
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

lemma eval_rev (M : Matrix S S ℝ) (t : ℝ) : M.charpolyRev.eval t = (1 - t • M).det := by
  have h := (P_eq M t).symm.trans (P_ofReal M t)
  rw [show (t : ℂ) = Complex.ofRealHom t from rfl, eval₂_at_apply] at h
  exact Complex.ofReal_injective h

lemma P_conj (M : Matrix S S ℝ) (z : ℂ) : P M (starRingEnd ℂ z) = starRingEnd ℂ (P M z) := by
  rw [P_eq, P_eq, hom_eval₂]
  congr 1
  ext r
  simp

lemma P_smul (M : Matrix S S ℝ) (s : ℝ) (z : ℂ) : P (s • M) z = P M (z * s) := by
  unfold P
  congr 2
  rw [mul_smul]
  congr 1
  ext i j
  simp [cplx]

lemma mem_spec (M : Matrix S S ℝ) {l : ℂ} (hl : l ≠ 0) :
    l ∈ spectrum ℂ (cplx M) ↔ P M l⁻¹ = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have : algebraMap ℂ (Matrix S S ℂ) l - cplx M = l • (1 - l⁻¹ • cplx M) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hl, one_smul, Algebra.algebraMap_eq_smul_one]
  rw [this, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ hl)]
  rfl

/-! ## The tail of `det (1 - z M)` -/

noncomputable def tl (M : Matrix S S ℝ) (k : ℕ) : ℝ :=
  if k < 2 then 0 else M.charpolyRev.coeff k

noncomputable def err (M : Matrix S S ℝ) : ℝ :=
  ∑ k ∈ Finset.range (Fintype.card S + 1), |tl M k| * ((k + 1) * 2 ^ k)

noncomputable def tail (M : Matrix S S ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (Fintype.card S + 1), (tl M k : ℂ) * z ^ k

lemma P_split [Nonempty S] (M : Matrix S S ℝ) (z : ℂ) :
    P M z = 1 - (M.trace : ℂ) * z + tail M z := by
  have hdeg : M.charpolyRev.natDegree < Fintype.card S + 1 := by
    rw [← reverse_charpoly]
    exact Nat.lt_succ_of_le ((reverse_natDegree_le _).trans (charpoly_natDegree_eq_dim _).le)
  have h0 : M.charpolyRev.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_charpolyRev]
  have h1 : 1 ∈ Finset.range (Fintype.card S + 1) :=
    Finset.mem_range.2 (Nat.succ_lt_succ Fintype.card_pos)
  have hk (k : ℕ) : (M.charpolyRev.coeff k : ℂ) * z ^ k = (if k = 0 then 1 else 0)
      + (if k = 1 then -(M.trace : ℂ) * z else 0) + (tl M k : ℂ) * z ^ k := by
    match k with
    | 0 => simp [tl, h0]
    | 1 => simp [tl, coeff_charpolyRev_eq_neg_trace]
    | k + 2 => simp [tl]
  rw [P_eq, eval₂_eq_sum_range' _ hdeg]
  simp only [Complex.ofRealHom_eq_coe, hk]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.2 (Nat.succ_pos _)), ite_eq_left h1, tail]
  ring

lemma pow_sub_le {z w : ℂ} (hz : ‖z‖ ≤ 3 / 2) (hw : ‖w‖ ≤ 3 / 2) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ k * 2 ^ k * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z ^ (k + 1) - w ^ (k + 1) = z ^ k * (z - w) + (z ^ k - w ^ k) * w := by ring
    have h1 : ‖z ^ k * (z - w)‖ ≤ 2 ^ k * ‖z - w‖ := by
      rw [norm_mul, norm_pow]
      gcongr
      linarith
    have h2 : ‖(z ^ k - w ^ k) * w‖ ≤ (k * 2 ^ k * ‖z - w‖) * 2 := by
      rw [norm_mul]
      exact mul_le_mul ih (by linarith) (norm_nonneg _) (by positivity)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have : (0 : ℝ) ≤ 2 ^ k * ‖z - w‖ := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

lemma tail_le (M : Matrix S S ℝ) {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) : ‖tail M z‖ ≤ err M := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖z‖ ^ k ≤ 2 ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    _ ≤ (k + 1) * 2 ^ k := le_mul_of_one_le_left (by positivity) (by simp)

lemma tail_lip (M : Matrix S S ℝ) {z w : ℂ} (hz : ‖z‖ ≤ 3 / 2) (hw : ‖w‖ ≤ 3 / 2) :
    ‖tail M z - tail M w‖ ≤ err M * ‖z - w‖ := by
  unfold tail err
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pow_sub_le hz hw k).trans ?_) (abs_nonneg _)
  gcongr
  exact le_add_of_nonneg_right zero_le_one

section

variable [Nonempty S] {M : Matrix S S ℝ} (htr : 0 ≤ M.trace) (herr : err M ≤ 1 / 4)
include htr herr

lemma trace_ge {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) (h : P M z = 0) : 1 / 2 ≤ M.trace := by
  rw [P_split] at h
  have e : (M.trace : ℂ) * z = 1 + tail M z := by linear_combination -h
  have h1 : 1 - ‖tail M z‖ ≤ ‖1 + tail M z‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (-tail M z)
  rw [← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg htr] at h1
  have h2 := (tail_le M hz).trans herr
  have h3 := mul_le_mul_of_nonneg_left hz htr
  linarith

lemma root_unique {z w : ℂ} (hz : ‖z‖ ≤ 3 / 2) (hw : ‖w‖ ≤ 3 / 2) (h : P M z = 0)
    (h' : P M w = 0) : z = w := by
  have ha := trace_ge htr herr hz h
  rw [P_split] at h h'
  have e : (M.trace : ℂ) * (z - w) = tail M z - tail M w := by linear_combination h' - h
  have h1 := congrArg norm e
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htr] at h1
  have h2 := (tail_lip M hz hw).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  have h3 := mul_le_mul_of_nonneg_right ha (norm_nonneg (z - w))
  have : ‖z - w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

lemma real_root {z : ℂ} (hz : ‖z‖ ≤ 1) (h : P M z = 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z = t := by
  have hz' : ‖z‖ ≤ 3 / 2 := hz.trans (by norm_num)
  have hc : starRingEnd ℂ z = z :=
    root_unique htr herr (by rwa [RCLike.norm_conj]) hz' (by rw [P_conj, h, map_zero]) h
  obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.1 hc
  subst ht
  rw [Complex.norm_real, Real.norm_eq_abs] at hz hz'
  refine ⟨t, ?_, (le_abs_self t).trans hz, rfl⟩
  have ha := trace_ge htr herr (z := (t : ℂ)) (by rwa [Complex.norm_real]) h
  rw [P_split] at h
  have h1 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.zero_re] at h1
  have h2 : |(tail M t).re| ≤ 1 / 4 :=
    (Complex.abs_re_le_norm _).trans ((tail_le M (by rwa [Complex.norm_real])).trans herr)
  have h3 := (abs_le.1 h2).1
  by_contra hc'
  have := mul_nonpos_of_nonneg_of_nonpos htr (not_lt.1 hc')
  linarith

/-- A real zero in `(0, 1]` forces `det (1 - M) ≤ 0`. -/
lemma det_nonpos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (h : P M t = 0) : (1 - M).det ≤ 0 := by
  have hn : ‖(t : ℂ)‖ ≤ 3 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith
  have h1n : ‖(1 : ℂ)‖ ≤ 3 / 2 := by norm_num
  have ha := trace_ge htr herr hn h
  have h1 := P_ofReal M 1
  rw [one_smul, Complex.ofReal_one, P_split] at h1
  rw [P_split] at h
  have hl := (tail_lip M h1n hn).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg _))
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 ht1), Complex.ofReal_one] at hl
  have hr := (abs_le.1 ((Complex.abs_re_le_norm _).trans hl)).2
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, mul_one, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.zero_re] at e1 e2 hr
  have h3 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 ht1)
  linarith

end

/-! ## The series -/

open scoped Matrix.Norms.Operator in
lemma summable_entry (M : Matrix S S ℝ) (hM : ∀ z : ℂ, ‖z‖ ≤ 1 → P M z ≠ 0) (i j : S) :
    Summable fun n : ℕ => (M ^ n) i j := by
  have : Nonempty S := ⟨i⟩
  have hρ : spectralRadius ℂ (cplx M) < ((1 : ℝ≥0) : ℝ≥0∞) := by
    refine spectrum.spectralRadius_lt_of_forall_lt _ fun l hl => ?_
    by_contra hc
    have h1 : 1 ≤ ‖l‖ := by exact_mod_cast not_lt.1 hc
    have hl0 : l ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le h1)
    refine hM l⁻¹ ?_ ((mem_spec M hl0).1 hl)
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h1
  obtain ⟨r, hr1, hr2⟩ := exists_between hρ
  have hr : r ≠ ⊤ := (hr2.trans ENNReal.coe_lt_top).ne
  lift r to ℝ≥0 using hr
  have hr1' : (r : ℝ) < 1 := by exact_mod_cast ENNReal.coe_lt_coe.1 hr2
  have hg := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (cplx M)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => (r : ℝ) ^ n)
    (summable_geometric_of_lt_one r.coe_nonneg hr1') ?_
  filter_upwards [hg.eventually (gt_mem_nhds hr1), eventually_ge_atTop 1] with n hn h1
  have hn0 : n ≠ 0 := by omega
  have h2 : (‖cplx M ^ n‖₊ : ℝ≥0∞) ≤ (r : ℝ≥0∞) ^ n := by
    have := pow_le_pow_left₀ zero_le hn.le n
    rwa [one_div, ENNReal.rpow_inv_natCast_pow hn0] at this
  have h3 : ‖cplx M ^ n‖₊ ≤ r ^ n := by exact_mod_cast h2
  have h4 : ‖(cplx M ^ n) i j‖₊ ≤ ‖cplx M ^ n‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun j => ‖(cplx M ^ n) i j‖₊) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i => ∑ j, ‖(cplx M ^ n) i j‖₊)
      (Finset.mem_univ i))
  have h5 : (cplx M ^ n) i j = (((M ^ n) i j : ℝ) : ℂ) := by
    unfold cplx
    rw [← map_pow]
    rfl
  have h6 := h4.trans h3
  rw [h5, Complex.nnnorm_real] at h6
  exact_mod_cast h6

lemma series_of_no_zero (M : Matrix S S ℝ) (hM : ∀ z : ℂ, ‖z‖ ≤ 1 → P M z ≠ 0) :
    (1 - M).det ≠ 0 ∧ ∀ ν G : S → ℝ, HasSum (fun n : ℕ => ν ⬝ᵥ (M ^ n).mulVec G)
      (ν ⬝ᵥ (1 - M).adjugate.mulVec G / (1 - M).det) := by
  have hs : Summable (fun n : ℕ => M ^ n) :=
    Pi.summable.2 fun i => Pi.summable.2 fun j => summable_entry M hM i j
  have h := hs.one_sub_mul_tsum_pow
  set T := ∑' n : ℕ, M ^ n with hT
  have hd : (1 - M).det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have ha : (1 - M).adjugate = (1 - M).det • T := by
    calc (1 - M).adjugate = (1 - M).adjugate * ((1 - M) * T) := by rw [h, mul_one]
      _ = (1 - M).det • T := by rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  refine ⟨hd, fun ν G => ?_⟩
  have e : ν ⬝ᵥ (1 - M).adjugate.mulVec G / (1 - M).det = ν ⬝ᵥ T.mulVec G := by
    rw [ha, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_div_cancel_left₀ _ hd]
  rw [e]
  let φ : Matrix S S ℝ →+ ℝ :=
    { toFun := fun N => ν ⬝ᵥ N.mulVec G
      map_zero' := by simp
      map_add' := fun N N' => by simp [add_mulVec] }
  have hφ : Continuous φ :=
    Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const)
  exact hs.hasSum.map φ hφ

lemma det_pos_of_no_zero (M : Matrix S S ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ t ∈ Set.Icc 0 s, (1 - t • M).det ≠ 0) : 0 < (1 - s • M).det := by
  by_contra hc
  have hf : Continuous fun t : ℝ => (1 - t • M).det :=
    Continuous.matrix_det (continuous_const.sub (continuous_id.smul continuous_const))
  have h0 : (1 - (0 : ℝ) • M).det = 1 := by rw [zero_smul, sub_zero, det_one]
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hs hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc ((1 - s • M).det) ((1 - (0 : ℝ) • M).det) from
      ⟨not_lt.1 hc, h0 ▸ zero_le_one⟩)
  exact h t ht e

lemma continuous_coeff (k : ℕ) : Continuous fun M : Matrix S S ℝ => M.charpolyRev.coeff k := by
  let U : Matrix S S (MvPolynomial (S × S) ℝ) := Matrix.of fun i j => MvPolynomial.X (i, j)
  have e : (fun M : Matrix S S ℝ => M.charpolyRev.coeff k)
      = fun M => MvPolynomial.eval (fun p : S × S => M p.1 p.2) (U.charpolyRev.coeff k) := by
    funext M
    set φ : MvPolynomial (S × S) ℝ →+* ℝ := MvPolynomial.eval fun p : S × S => M p.1 p.2 with hφ
    have h : M.charpolyRev = U.charpolyRev.map φ := by
      unfold charpolyRev
      rw [← coe_mapRingHom, RingHom.map_det]
      congr 1
      ext1 i j
      rcases eq_or_ne i j with rfl | h
      · simp [U, hφ]
      · simp [U, hφ, h]
    rw [h, coeff_map]
  rw [e]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))

lemma continuous_err : Continuous fun M : Matrix S S ℝ => err M := by
  unfold err
  refine continuous_finsetSum _ fun k _ => Continuous.mul (Continuous.abs ?_) continuous_const
  unfold tl
  split
  · exact continuous_const
  · exact continuous_coeff k

lemma main : MatrixSeriesStmt := by
  intro S X _ _ _ K hK A ν F μ hA hν _ _ hdet hleft hnorm hF
  rcases isEmpty_or_nonempty S with hS | hS
  · refine Eventually.of_forall fun τ x hx => ?_
    have := hnorm x hx
    simp at this
  have hAc : Continuous fun q : X × ℝ => A q.1 q.2 :=
    continuous_pi fun i => continuous_pi fun j => hA i j
  have he : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ K, err (A x τ) < 1 / 4 := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have h0 : err (A x 0) = 0 := by
      have hp : (A x 0).charpolyRev = 1 - C (μ x) * Polynomial.X := by
        refine Polynomial.funext fun t => ?_
        rw [eval_rev, hdet x hx t, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : tl (A x 0) k = 0 := by
        unfold tl
        split
        · rfl
        · next hk =>
          rw [hp, coeff_sub, coeff_one, coeff_C_mul_X, ite_eq_right (by omega),
            ite_eq_right (by omega), sub_zero]
      rw [this, abs_zero, zero_mul]
    have hc : Continuous fun z : ℝ × X => err (A z.2 z.1) :=
      continuous_err.comp (hAc.comp continuous_swap)
    exact (hc.tendsto (0, x)).eventually (gt_mem_nhds (by rw [h0]; norm_num))
  have hNc : Continuous fun q : (X × ℝ) × ℝ =>
      ν q.1.1 q.1.2 ⬝ᵥ (1 - q.2 • A q.1.1 q.1.2).adjugate.mulVec F := by
    refine Continuous.dotProduct ((continuous_pi hν).comp continuous_fst)
      (Continuous.matrix_mulVec (Continuous.matrix_adjugate ?_) continuous_const)
    exact continuous_const.sub (continuous_snd.smul (hAc.comp continuous_fst))
  have hN : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ K ×ˢ Set.Icc (0 : ℝ) 1,
      0 < ν y.1 τ ⬝ᵥ (1 - y.2 • A y.1 τ).adjugate.mulVec F := by
    refine (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy => ?_
    have h1 : ν y.1 0 ⬝ᵥ (1 - y.2 • A y.1 0).adjugate.mulVec F = 1 := by
      rw [dotProduct_mulVec, hleft _ hy.1, hnorm _ hy.1]
    have hc : Continuous fun z : ℝ × X × ℝ =>
        ν z.2.1 z.1 ⬝ᵥ (1 - z.2.2 • A z.2.1 z.1).adjugate.mulVec F := by
      have : Continuous fun z : ℝ × X × ℝ => (((z.2.1, z.1), z.2.2) : (X × ℝ) × ℝ) := by
        fun_prop
      exact hNc.comp this
    exact (hc.tendsto (0, y)).eventually (lt_mem_nhds (by rw [h1]; norm_num))
  filter_upwards [he, hN] with τ he hN x hx hA0 hν0
  set M := A x τ with hM
  have htr : 0 ≤ M.trace := Finset.sum_nonneg fun i _ => hA0 i i
  have herr : err M ≤ 1 / 4 := (he x hx).le
  by_cases hroot : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ P M t = 0
  swap
  · have hz : ∀ z : ℂ, ‖z‖ ≤ 1 → P M z ≠ 0 := by
      intro z hz h
      obtain ⟨t, ht0, ht1, rfl⟩ := real_root htr herr hz h
      exact hroot ⟨t, ht0, ht1, h⟩
    have hs := (series_of_no_zero M hz).2
    have hpos : 0 < (1 - M).det := by
      have := det_pos_of_no_zero M zero_le_one fun t ht h => by
        refine hz t ?_ (by rw [P_ofReal, h, Complex.ofReal_zero])
        rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact ht.2
      rwa [one_smul] at this
    exact ⟨⟨fun _ => hpos, fun _ => (hs _ F).summable⟩, fun _ G => hs _ G⟩
  obtain ⟨t0, ht0, ht1, hP⟩ := hroot
  have hdet0 := det_nonpos htr herr ht0 ht1 hP
  refine ⟨⟨fun hs => ?_, fun h => absurd h (not_lt.2 hdet0)⟩,
    fun h => absurd h (not_lt.2 hdet0)⟩
  exfalso
  have hpow : ∀ (n : ℕ) (i j : S), 0 ≤ (M ^ n) i j := by
    intro n
    induction n with
    | zero =>
      intro i j
      rw [pow_zero, one_apply]
      split <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih _ _) (hA0 _ _)
  have hterm (n : ℕ) : 0 ≤ ν x τ ⬝ᵥ (M ^ n).mulVec F :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hν0 i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (hpow n i j) (hF j))
  set c := ∑' n : ℕ, ν x τ ⬝ᵥ (M ^ n).mulVec F with hc
  have hbound : ∀ s ∈ Set.Ico 0 t0,
      ν x τ ⬝ᵥ (1 - s • M).adjugate.mulVec F ≤ c * (1 - s • M).det := by
    intro s hs'
    have hz : ∀ z : ℂ, ‖z‖ ≤ 1 → P (s • M) z ≠ 0 := by
      intro z hz h
      rw [P_smul] at h
      have hn : ‖z * (s : ℂ)‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]
        exact mul_le_of_le_one_left hs'.1 hz
      have hu := root_unique htr herr (hn.trans (by linarith [hs'.2]))
        (w := (t0 : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith) h hP
      rw [hu, Complex.norm_real, Real.norm_of_nonneg ht0.le] at hn
      linarith [hs'.2]
    have hsum := (series_of_no_zero (s • M) hz).2 (ν x τ) F
    have hpos : 0 < (1 - s • M).det := by
      refine det_pos_of_no_zero M hs'.1 fun t ht h => ?_
      rcases eq_or_lt_of_le hs'.1 with h0 | h0
      · have : t = 0 := le_antisymm (h0 ▸ ht.2) ht.1
        rw [this, zero_smul, sub_zero, det_one] at h
        exact one_ne_zero h
      have hu := root_unique htr herr (z := (t : ℂ)) (w := (t0 : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; linarith [ht.2, hs'.2])
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith)
        (by rw [P_ofReal, h, Complex.ofReal_zero]) hP
      have := Complex.ofReal_injective hu
      linarith [ht.2, hs'.2]
    have hle : ν x τ ⬝ᵥ (1 - s • M).adjugate.mulVec F / (1 - s • M).det ≤ c := by
      refine hasSum_le (fun n => ?_) hsum hs.hasSum
      rw [_root_.smul_pow, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_le_of_le_one_left (hterm n)
        (pow_le_one₀ hs'.1 (by linarith [hs'.2]))
    exact (div_le_iff₀ hpos).1 hle
  have h0 : (1 - t0 • M).det = 0 := by
    have := (P_ofReal M t0).symm.trans hP
    exact_mod_cast this
  have hfN : Continuous fun s : ℝ => ν x τ ⬝ᵥ (1 - s • M).adjugate.mulVec F :=
    Continuous.dotProduct continuous_const (Continuous.matrix_mulVec (Continuous.matrix_adjugate
      (continuous_const.sub (continuous_id.smul continuous_const))) continuous_const)
  have hfd : Continuous fun s : ℝ => c * (1 - s • M).det :=
    continuous_const.mul
      (Continuous.matrix_det (continuous_const.sub (continuous_id.smul continuous_const)))
  have hlim := le_of_tendsto_of_tendsto (b := 𝓝[<] t0) (hfN.continuousWithinAt (s := Set.Iio t0))
    (hfd.continuousWithinAt (s := Set.Iio t0))
    (eventually_of_mem (Ico_mem_nhdsLT ht0) hbound)
  beta_reduce at hlim
  rw [h0, mul_zero] at hlim
  exact absurd (hN (x, t0) ⟨hx, ht0.le, ht1⟩) (not_lt.2 hlim)

end MatSeries

theorem MatrixSeriesStmt_holds : MatrixSeriesStmt := MatSeries.main

end ArwHighDim.Seeded
