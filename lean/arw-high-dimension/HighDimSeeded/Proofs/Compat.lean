import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.PerronAsm

/-! One expansion of `r_h` for every depth `h ≥ 2q`. -/

open Filter Asymptotics Polynomial ArwMonotonicity ArwThreshold
open scoped Topology ENNReal

namespace ArwHighDim.Seeded

namespace Compat

/-! ## Polynomials along the sequence `1 / (2 d)` -/

lemma tau_ne : ∀ᶠ d in atTop, tauOf d ≠ 0 := by
  filter_upwards [eventually_gt_atTop 0] with d hd
  unfold tauOf
  positivity

lemma tau_nonneg (d : ℕ) : 0 ≤ tauOf d := by unfold tauOf; positivity

lemma tendsto_eval (P : ℝ[X]) : Tendsto (fun d => P.eval (tauOf d)) atTop (𝓝 (P.eval 0)) :=
  (P.continuous.tendsto 0).comp tendsto_tauOf

lemma isBigO_of_dvd {P : ℝ[X]} {n : ℕ} (h : X ^ n ∣ P) :
    (fun d => P.eval (tauOf d)) =O[atTop] fun d => tauOf d ^ n := by
  obtain ⟨R, rfl⟩ := h
  have h1 := (isBigO_refl (fun d => tauOf d ^ n) atTop).mul ((tendsto_eval R).isBigO_one ℝ)
  simpa only [eval_mul, eval_pow, eval_X, mul_one] using h1

lemma dvd_of_isBigO (n : ℕ) : ∀ P : ℝ[X],
    (fun d => P.eval (tauOf d)) =O[atTop] (fun d => tauOf d ^ n) → X ^ n ∣ P := by
  induction n with
  | zero => intro P _; simp
  | succ n ih =>
    intro P h
    have h0 : (fun d => tauOf d ^ (n + 1)) =O[atTop] fun d => tauOf d ^ n := by
      have h1 := (isBigO_refl (fun d => tauOf d ^ n) atTop).mul
        (tendsto_tauOf.isBigO_one ℝ)
      simpa only [← pow_succ, mul_one] using h1
    obtain ⟨R, rfl⟩ := ih P (h.trans h0)
    obtain ⟨c, hc⟩ := h.bound
    have h2 : Tendsto (fun d => R.eval (tauOf d)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun d => c * ‖tauOf d‖) ?_ ?_
      · filter_upwards [hc, tau_ne] with d hd hd0
        have hpos : 0 < ‖tauOf d ^ n‖ := norm_pos_iff.2 (pow_ne_zero _ hd0)
        refine le_of_mul_le_mul_left ?_ hpos
        rw [eval_mul, eval_pow, eval_X, norm_mul] at hd
        rw [pow_succ, norm_mul] at hd
        linarith
      · simpa using tendsto_tauOf.norm.const_mul c
    have h3 : R.eval 0 = 0 := tendsto_nhds_unique (tendsto_eval R) h2
    rw [pow_succ]
    refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
    rwa [coeff_zero_eq_eval_zero]

/-! ## The value of a polynomial in `(r, p, τ)` -/

lemma cont_ev (F : MvPolynomial (Fin 3) ℝ) (p : ℝ) :
    Continuous fun z : ℝ × ℝ => ev F z.1 p z.2 := by
  refine (MvPolynomial.continuous_eval F).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [continuous_fst, continuous_const, continuous_snd]

lemma tendsto_ev (F : MvPolynomial (Fin 3) ℝ) (p : ℝ) {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun d => ev F (x d) p (tauOf d)) atTop (𝓝 (ev F a p 0)) :=
  ((cont_ev F p).tendsto (a, 0)).comp (f := fun d => (x d, tauOf d))
    (hx.prodMk_nhds tendsto_tauOf)

lemma eval_aevalX {n : ℕ} (F : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ[X]) (t : ℝ) :
    (MvPolynomial.aeval v F).eval t = MvPolynomial.eval (fun i => (v i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, eval_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hP]

lemma eval_line (F : MvPolynomial (Fin 3) ℝ) (g : ℝ[X]) (p t : ℝ) :
    (MvPolynomial.aeval ![g, C p, X] F).eval t = ev F (g.eval t) p t := by
  rw [eval_aevalX, ev]
  congr 2
  funext i
  fin_cases i <;> simp

lemma hasDerivAt_ev (F : MvPolynomial (Fin 3) ℝ) (p t z : ℝ) :
    HasDerivAt (fun r => ev F r p t) (ev (MvPolynomial.pderiv 0 F) z p t) z := by
  unfold ev
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const z a
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · exact (hP.mul (hasDerivAt_id z)).congr_deriv
        (by simp [MvPolynomial.pderiv_X]; ring)
    · exact (hP.mul_const p).congr_deriv
        (by simp [MvPolynomial.pderiv_X]; ring)
    · exact (hP.mul_const t).congr_deriv
        (by simp [MvPolynomial.pderiv_X]; ring)

/-- The first order expansion in `r`. -/
lemma taylor (F : MvPolynomial (Fin 3) ℝ) (g a b e : ℝ[X]) :
    ∃ k : ℝ[X], MvPolynomial.aeval ![g + a, b, e] F = MvPolynomial.aeval ![g, b, e] F
      + MvPolynomial.aeval ![g, b, e] (MvPolynomial.pderiv 0 F) * a + k * a ^ 2 := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨k, hk⟩ := hP
    obtain ⟨l, hl⟩ := hQ
    exact ⟨k + l, by simp only [map_add, hk, hl]; ring⟩
  | mul_X P i hP =>
    obtain ⟨k, hk⟩ := hP
    fin_cases i
    · refine ⟨MvPolynomial.aeval ![g, b, e] (MvPolynomial.pderiv 0 P) + k * (g + a), ?_⟩
      simp [MvPolynomial.pderiv_X, hk]; ring
    · refine ⟨k * b, ?_⟩
      simp [MvPolynomial.pderiv_X, hk]; ring
    · refine ⟨k * e, ?_⟩
      simp [MvPolynomial.pderiv_X, hk]; ring

/-! ## The root of `Δ (·, 1, τ)` near `s` -/

variable {Δ : MvPolynomial (Fin 3) ℝ} {s : ℝ}

lemma pderiv_at_zero (hΔ : ∀ r, ev Δ r 1 0 = s - r) (z : ℝ) :
    ev (MvPolynomial.pderiv 0 Δ) z 1 0 = -1 := by
  refine (hasDerivAt_ev Δ 1 0 z).unique ?_
  simp only [hΔ]
  exact (hasDerivAt_id z).const_sub s

/-- Near `(s, 0)` the difference of two points is at most twice that of the values. -/
lemma isBigO_sub (hΔ : ∀ r, ev Δ r 1 0 = s - r) {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 s))
    (hy : Tendsto y atTop (𝓝 s)) :
    (fun d => x d - y d) =O[atTop]
      fun d => ev Δ (x d) 1 (tauOf d) - ev Δ (y d) 1 (tauOf d) := by
  have h1 : ∀ᶠ z in 𝓝 ((s, 0) : ℝ × ℝ),
      ‖ev (MvPolynomial.pderiv 0 Δ) z.1 1 z.2 + 1‖ < 1 / 2 := by
    have h0 : Continuous fun z : ℝ × ℝ => ‖ev (MvPolynomial.pderiv 0 Δ) z.1 1 z.2 + 1‖ :=
      ((cont_ev (MvPolynomial.pderiv 0 Δ) 1).add continuous_const).norm
    have h2 := h0.tendsto (s, 0)
    refine h2.eventually_lt_const ?_
    rw [pderiv_at_zero hΔ]
    norm_num
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h1
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hx.eventually (Metric.ball_mem_nhds s hρ),
    hy.eventually (Metric.ball_mem_nhds s hρ),
    tendsto_tauOf.eventually (Metric.ball_mem_nhds 0 hρ)] with d hxd hyd ht
  have h4 := (convex_ball s ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => ev Δ r 1 (tauOf d) + r)
    (f' := fun r => ev (MvPolynomial.pderiv 0 Δ) r 1 (tauOf d) + 1) (C := 1 / 2)
    (fun z _ => ((hasDerivAt_ev Δ 1 (tauOf d) z).add (hasDerivAt_id z)).hasDerivWithinAt)
    (fun z hz => by
      refine (h3 (y := (z, tauOf d)) ?_).le
      rw [Prod.dist_eq]
      exact max_lt hz ht) hyd hxd
  have h5 : x d - y d = (ev Δ (x d) 1 (tauOf d) + x d - (ev Δ (y d) 1 (tauOf d) + y d))
      - (ev Δ (x d) 1 (tauOf d) - ev Δ (y d) 1 (tauOf d)) := by ring
  have h6 := norm_sub_le (ev Δ (x d) 1 (tauOf d) + x d - (ev Δ (y d) 1 (tauOf d) + y d))
    (ev Δ (x d) 1 (tauOf d) - ev Δ (y d) 1 (tauOf d))
  rw [← h5] at h6
  linarith

/-! ## The formal root -/

/-- `Δ (g, 1, X)`. -/
noncomputable def line (Δ : MvPolynomial (Fin 3) ℝ) (g : ℝ[X]) : ℝ[X] :=
  MvPolynomial.aeval ![g, 1, X] Δ

lemma eval_line_one (g : ℝ[X]) (t : ℝ) : (line Δ g).eval t = ev Δ (g.eval t) 1 t := by
  have := eval_line Δ g 1 t
  rwa [map_one] at this

noncomputable def gSeq (Δ : MvPolynomial (Fin 3) ℝ) (s : ℝ) : ℕ → ℝ[X]
  | 0 => C s
  | n + 1 => gSeq Δ s n + C ((line Δ (gSeq Δ s n)).coeff (n + 1)) * X ^ (n + 1)

lemma gSeq_eval_zero (n : ℕ) : (gSeq Δ s n).eval 0 = s := by
  induction n with
  | zero => simp [gSeq]
  | succ n ih => simp [gSeq, ih]

lemma gSeq_coeff_zero (n : ℕ) : (gSeq Δ s n).coeff 0 = s := by
  rw [coeff_zero_eq_eval_zero, gSeq_eval_zero]

lemma gSeq_coeff {j n m : ℕ} (hj : j ≤ n) (hnm : n ≤ m) :
    (gSeq Δ s m).coeff j = (gSeq Δ s n).coeff j := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [gSeq, coeff_add, coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero, ih]

lemma gSeq_dvd (hΔ : ∀ r, ev Δ r 1 0 = s - r) (n : ℕ) :
    X ^ (n + 1) ∣ line Δ (gSeq Δ s n) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, X_dvd_iff, coeff_zero_eq_eval_zero, eval_line_one, gSeq_eval_zero,
      hΔ, sub_self]
  | succ n ih =>
    set g := gSeq Δ s n with hg
    set c := (line Δ g).coeff (n + 1) with hc
    set a : ℝ[X] := C c * X ^ (n + 1) with ha
    have hstep : gSeq Δ s (n + 1) = g + a := rfl
    obtain ⟨k, hk⟩ := taylor Δ g a 1 X
    set D := MvPolynomial.aeval ![g, 1, X] (MvPolynomial.pderiv 0 Δ) with hD
    have hD1 : X ∣ D + 1 := by
      have h1 := eval_line (MvPolynomial.pderiv 0 Δ) g 1 0
      rw [map_one, ← hD, hg, gSeq_eval_zero, pderiv_at_zero hΔ] at h1
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_add, h1, eval_one, neg_add_cancel]
    have hrest : X ^ (n + 1 + 1) ∣ line Δ g - a := by
      rw [X_pow_dvd_iff]
      intro j hj
      rw [coeff_sub, ha, coeff_C_mul_X_pow]
      split_ifs with h
      · rw [h, hc, sub_self]
      · rw [sub_zero]
        exact X_pow_dvd_iff.1 ih j (by omega)
    have haX : X ^ (n + 1) ∣ a := Dvd.intro_left _ rfl
    have e : line Δ (g + a) = (line Δ g - a) + (D + 1) * a + k * a ^ 2 := by
      unfold line
      rw [hk]
      ring
    rw [hstep, e]
    refine dvd_add (dvd_add hrest ?_) (dvd_mul_of_dvd_right ?_ _)
    · rw [pow_succ']
      exact mul_dvd_mul hD1 haX
    · rw [sq]
      refine dvd_trans ?_ (mul_dvd_mul haX haX)
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)

/-- A root of `Δ (·, 1, 1/(2d))` which tends to `s` has the expansion of the formal root. -/
lemma root_expansion (hΔ : ∀ r, ev Δ r 1 0 = s - r) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 s))
    (h0 : ∀ᶠ d in atTop, ev Δ (x d) 1 (tauOf d) = 0) (n : ℕ) :
    (fun d => x d - (gSeq Δ s n).eval (tauOf d)) =O[atTop] fun d => tauOf d ^ (n + 1) := by
  have hy : Tendsto (fun d => (gSeq Δ s n).eval (tauOf d)) atTop (𝓝 s) := by
    have := tendsto_eval (gSeq Δ s n)
    rwa [gSeq_eval_zero] at this
  refine (isBigO_sub hΔ hx hy).trans ?_
  refine (isBigO_of_dvd (gSeq_dvd hΔ n)).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [h0] with d hd
  rw [hd, zero_sub, eval_line_one]

/-! ## Polynomial identities in `(r, p)` -/

/-- `F` as a polynomial in `τ` with coefficients in `(r, p)`. -/
noncomputable def bi (F : MvPolynomial (Fin 3) ℝ) : (MvPolynomial (Fin 2) ℝ)[X] :=
  MvPolynomial.aeval ![C (MvPolynomial.X 0), C (MvPolynomial.X 1), X] F

lemma map_bi (F : MvPolynomial (Fin 3) ℝ) (r p : ℝ) :
    (bi F).map (MvPolynomial.eval ![r, p]) = MvPolynomial.aeval ![C r, C p, X] F := by
  unfold bi
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.map_mul, MvPolynomial.aeval_X, hP]
    congr 1
    fin_cases i <;> simp

lemma eval_map_bi (F : MvPolynomial (Fin 3) ℝ) (r p t : ℝ) :
    ((bi F).map (MvPolynomial.eval ![r, p])).eval t = ev F r p t := by
  rw [map_bi, eval_line, eval_C]

/-- A polynomial in `(r, p)` which vanishes for `p ∈ (0, 1/8)` and `r` near `s` is zero. -/
lemma eq_zero_of_local (c : MvPolynomial (Fin 2) ℝ)
    (h : ∀ p : ℝ, 0 < p → p < 1 / 8 → ∃ δ : ℝ, 0 < δ ∧ ∀ r, |r - s| < δ →
      MvPolynomial.eval ![r, p] c = 0) : c = 0 := by
  have hr (p : ℝ) (hp : 0 < p) (hp8 : p < 1 / 8) (r : ℝ) : MvPolynomial.eval ![r, p] c = 0 := by
    obtain ⟨δ, hδ, hz⟩ := h p hp hp8
    have e (t : ℝ) : (MvPolynomial.aeval ![X, C p] c).eval t = MvPolynomial.eval ![t, p] c := by
      rw [eval_aevalX]
      congr 2
      funext i
      fin_cases i <;> simp
    have h0 : MvPolynomial.aeval ![X, C p] c = 0 := by
      refine eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite
        (show s - δ < s + δ by linarith)).mono fun t ht => ?_)
      rw [Set.mem_ofPred_eq, IsRoot.def, e]
      exact hz t (abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    rw [← e, h0, eval_zero]
  refine MvPolynomial.funext fun v => ?_
  rw [map_zero]
  have e (t : ℝ) : (MvPolynomial.aeval ![C (v 0), X] c).eval t
      = MvPolynomial.eval ![v 0, t] c := by
    rw [eval_aevalX]
    congr 2
    funext i
    fin_cases i <;> simp
  have h0 : MvPolynomial.aeval ![C (v 0), X] c = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite
      (show (0 : ℝ) < 1 / 8 by norm_num)).mono fun t ht => ?_)
    rw [Set.mem_ofPred_eq, IsRoot.def, e]
    exact hr t ht.1 ht.2 _
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, ← e, h0, eval_zero]

/-- The remainder of a polynomial in `(r, p, τ)` of high order in `τ`, along a convergent
sequence. -/
lemma isBigO_along (F : MvPolynomial (Fin 3) ℝ) (n : ℕ) (h : X ^ n ∣ bi F) (p : ℝ)
    {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) :
    (fun d => ev F (x d) p (tauOf d)) =O[atTop] fun d => tauOf d ^ n := by
  obtain ⟨G, hG⟩ := h
  have hcont : Continuous fun z : ℝ × ℝ => (G.map (MvPolynomial.eval ![z.1, p])).eval z.2 := by
    simp only [eval_map, eval₂_eq_sum, Polynomial.sum_def]
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ (continuous_snd.pow i)
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun j => ?_)
    fin_cases j
    exacts [continuous_fst, continuous_const]
  have h1 : Tendsto (fun d => (G.map (MvPolynomial.eval ![x d, p])).eval (tauOf d)) atTop
      (𝓝 ((G.map (MvPolynomial.eval ![a, p])).eval 0)) :=
    (hcont.tendsto (a, 0)).comp (f := fun d => (x d, tauOf d)) (hx.prodMk_nhds tendsto_tauOf)
  have h2 := (isBigO_refl (fun d => tauOf d ^ n) atTop).mul (h1.isBigO_one ℝ)
  refine h2.congr (fun d => ?_) fun d => mul_one _
  rw [← eval_map_bi, hG]
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul, eval_pow, eval_X]

end Compat

open Compat in
theorem CompatStmt_holds : CompatStmt := by
  intro hFH hMR hR hD4 lam hlam
  set s := sOf lam with hs
  set u := uOf lam with hu
  have hus : u = 1 - s := rfl
  choose Δ NT NJ hΔ0 hNT0 hNJ0 δ hδ d₀ H using hMR lam hlam
  set x : ℕ → ℕ → ℝ := fun h d => rh d lam h with hxdef
  have hx (h : ℕ) (hh : 4 ≤ h) : Tendsto (x h) atTop (𝓝 s) := (hR lam hlam h hh).1
  have hroot (h : ℕ) (hh : 4 ≤ h) : ∀ᶠ d in atTop, ev (Δ h hh) (x h d) 1 (tauOf d) = 0 := by
    filter_upwards [eventually_ge_atTop (d₀ h hh)] with d hd
    exact (H h hh d hd).1.2
  have hline (h : ℕ) (hh : 4 ≤ h) (r : ℝ) : ev (Δ h hh) r 1 0 = s - r := by
    rw [hΔ0 h hh, ← hu, hus]
    ring
  -- the roots of two depths agree
  have hfree (q h h' : ℕ) (hq : 1 ≤ q) (hh : 4 ≤ h) (hh' : 4 ≤ h') (h2 : 2 * q ≤ h)
      (h2' : 2 * q ≤ h') : (fun d => x h d - x h' d) =O[atTop] fun d => tauOf d ^ (q + 1) := by
    set F := NT h hh * Δ h' hh' - NT h' hh' * Δ h hh with hF
    have hlocal (p : ℝ) (hp : 0 < p) (hp8 : p < 1 / 8) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r, |r - s| < ρ →
        (fun d => ev F r p (tauOf d)) =O[atTop] fun d => tauOf d ^ (q + 1) := by
      obtain ⟨C1, δ1, hδ1, e1, H1⟩ := hFH lam hlam q h hq h2 p hp hp8
      obtain ⟨C2, δ2, hδ2, e2, H2⟩ := hFH lam hlam q h' hq h2' p hp hp8
      refine ⟨min (min δ1 δ2) (min (min (δ h hh) (δ h' hh')) 1), lt_min (lt_min hδ1 hδ2)
        (lt_min (lt_min (hδ h hh) (hδ h' hh')) one_pos), fun r hr => ?_⟩
      simp only [lt_min_iff] at hr
      obtain ⟨⟨hr1, hr2⟩, ⟨hr3, hr4⟩, hr5⟩ := hr
      have hI {ρ : ℝ} (h : |r - s| < ρ) : r ∈ Set.Icc (s - ρ) (s + ρ) := by
        rw [abs_sub_lt_iff] at h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, by linarith⟩
      have hpos (k : ℕ) (hk : 4 ≤ k) : 0 < ev (Δ k hk) r p 0 := by
        rw [hΔ0 k hk, ← hu, hus]
        have := (abs_sub_lt_iff.1 hr5).1
        have : p * (1 - s + r) ≤ p * 2 := mul_le_mul_of_nonneg_left (by linarith) hp.le
        linarith
      have htΔ (k : ℕ) (hk : 4 ≤ k) := tendsto_ev (Δ k hk) p (x := fun _ => r) tendsto_const_nhds
      have htN (k : ℕ) (hk : 4 ≤ k) := tendsto_ev (NT k hk) p (x := fun _ => r) tendsto_const_nhds
      have hT (k : ℕ) (hk : 4 ≤ k) (hrk : |r - s| < δ k hk) : ∀ᶠ d in atTop,
          0 < ev (Δ k hk) r p (tauOf d) ∧ (newMean d lam k r p).toReal
            = ev (NT k hk) r p (tauOf d) / ev (Δ k hk) r p (tauOf d) := by
        have hN : ∀ᶠ d in atTop, 0 < ev (NT k hk) r p (tauOf d) :=
          (htN k hk).eventually_const_lt (by rw [hNT0]; exact one_pos)
        filter_upwards [(htΔ k hk).eventually_const_lt (hpos k hk), hN,
          eventually_ge_atTop (d₀ k hk)] with d h1 h3 hd
        refine ⟨h1, ?_⟩
        rw [(((H k hk d hd).2 r (hI hrk) p hpI).2 h1).1,
          ENNReal.toReal_ofReal (div_pos h3 h1).le]
      have hdiff : (fun d => (newMean d lam h r p).toReal - (newMean d lam h' r p).toReal)
          =O[atTop] fun d => tauOf d ^ (q + 1) := by
        refine IsBigO.of_bound (C1 + C2) ?_
        filter_upwards [eventually_ge_atTop (max e1 e2)] with d hd
        have a := (H1 d (le_of_max_le_left hd) r (hI hr1)).1.2.2
        have b := (H2 d (le_of_max_le_right hd) r (hI hr2)).1.2.2
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (tau_nonneg d) _), add_mul]
        rw [abs_le] at a b ⊢
        exact ⟨by linarith [a.1, a.2, b.1, b.2], by linarith [a.1, a.2, b.1, b.2]⟩
      have h1 := ((htΔ h hh).mul (htΔ h' hh')).isBigO_one ℝ
      refine (hdiff.mul h1).congr' ?_ (Eventually.of_forall fun d => mul_one _)
      filter_upwards [hT h hh hr3, hT h' hh' hr4] with d a b
      rw [a.2, b.2, hF]
      have ha := a.1.ne'
      have hb := b.1.ne'
      simp only [ev] at ha hb ⊢
      rw [map_sub, map_mul, map_mul]
      field_simp
    have hdvd : X ^ (q + 1) ∣ bi F := by
      rw [X_pow_dvd_iff]
      intro j hj
      refine eq_zero_of_local (s := s) _ fun p hp hp8 => ?_
      obtain ⟨ρ, hρ, h1⟩ := hlocal p hp hp8
      refine ⟨ρ, hρ, fun r hr => ?_⟩
      have h3 : X ^ (q + 1) ∣ (bi F).map (MvPolynomial.eval ![r, p]) := by
        refine dvd_of_isBigO _ _ ?_
        simpa only [eval_map_bi] using h1 r hr
      have := X_pow_dvd_iff.1 h3 j hj
      rwa [coeff_map] at this
    have h1 := isBigO_along F _ hdvd 1 (hx h hh)
    have hN : Tendsto (fun d => (ev (NT h hh) (x h d) 1 (tauOf d))⁻¹) atTop (𝓝 1) := by
      have := tendsto_ev (NT h hh) 1 (hx h hh)
      rw [hNT0] at this
      simpa using this.inv₀ one_ne_zero
    have hNne : ∀ᶠ d in atTop, ev (NT h hh) (x h d) 1 (tauOf d) ≠ 0 := by
      have := tendsto_ev (NT h hh) 1 (hx h hh)
      rw [hNT0] at this
      exact this.eventually_ne one_ne_zero
    have h3 : (fun d => ev (Δ h' hh') (x h d) 1 (tauOf d)) =O[atTop]
        fun d => tauOf d ^ (q + 1) := by
      refine ((hN.isBigO_one ℝ).mul h1).congr' ?_ (Eventually.of_forall fun d => one_mul _)
      filter_upwards [hroot h hh, hNne] with d a b
      have : ev F (x h d) 1 (tauOf d)
          = ev (NT h hh) (x h d) 1 (tauOf d) * ev (Δ h' hh') (x h d) 1 (tauOf d) := by
        simp only [ev, hF] at a ⊢
        rw [map_sub, map_mul, map_mul, a, mul_zero, sub_zero]
      rw [this, inv_mul_cancel_left₀ b]
    refine ((isBigO_sub (hline h' hh') (hx h hh) (hx h' hh')).trans ?_)
    refine h3.congr' ?_ EventuallyEq.rfl
    filter_upwards [hroot h' hh'] with d a
    rw [a, sub_zero]
  -- the coefficients
  have h4 (j : ℕ) : 4 ≤ max 4 (2 * j) := le_max_left _ _
  set g : (h : ℕ) → 4 ≤ h → ℕ → ℝ[X] := fun h hh n => gSeq (Δ h hh) s n with hg
  set c : ℕ → ℝ := fun j => (g (max 4 (2 * j)) (h4 j) j).coeff j with hc
  have hexp (h : ℕ) (hh : 4 ≤ h) (n : ℕ) :
      (fun d => x h d - (g h hh n).eval (tauOf d)) =O[atTop] fun d => tauOf d ^ (n + 1) :=
    root_expansion (hline h hh) (hx h hh) (hroot h hh) n
  have hcoeff (q h : ℕ) (hh : 4 ≤ h) (h2 : 2 * q ≤ h) (j : ℕ) (hj : j ≤ q) :
      (g h hh q).coeff j = c j := by
    simp only [hg, hc]
    rw [gSeq_coeff le_rfl hj]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [gSeq_coeff_zero, gSeq_coeff_zero]
    set k := max 4 (2 * j) with hk
    have h3 : X ^ (j + 1) ∣ g h hh j - g k (h4 j) j := by
      refine dvd_of_isBigO _ _ ?_
      have a := hfree j h k hj0 hh (h4 j) (by omega) (le_max_right _ _)
      refine ((a.sub (hexp h hh j)).add (hexp k (h4 j) j)).congr_left fun d => ?_
      rw [eval_sub]
      ring
    have := X_pow_dvd_iff.1 h3 j (Nat.lt_succ_self j)
    rwa [coeff_sub, sub_eq_zero] at this
  have h44 : (4 : ℕ) ≤ 4 := le_rfl
  have hD : (g 4 h44 2 - (C s + C (s * u) * X + C (s * u * (2 + u - 2 * s * u)) * X ^ 2)).coeff 1
        = 0 ∧ (g 4 h44 2 - (C s + C (s * u) * X
          + C (s * u * (2 + u - 2 * s * u)) * X ^ 2)).coeff 2 = 0 := by
    have h3 : X ^ 3 ∣ g 4 h44 2
        - (C s + C (s * u) * X + C (s * u * (2 + u - 2 * s * u)) * X ^ 2) := by
      refine dvd_of_isBigO _ _ ?_
      obtain ⟨K, e, hK⟩ := hD4 lam hlam
      have a : (fun d => x 4 d - (s + s * u * tauOf d
          + s * u * (2 + u - 2 * s * u) * tauOf d ^ 2)) =O[atTop] fun d => tauOf d ^ 3 := by
        refine IsBigO.of_bound K ?_
        filter_upwards [eventually_ge_atTop e] with d hd
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (tau_nonneg d) _)]
        exact hK d hd
      refine (a.sub (hexp 4 h44 2)).congr_left fun d => ?_
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    exact ⟨X_pow_dvd_iff.1 h3 1 (by norm_num), X_pow_dvd_iff.1 h3 2 (by norm_num)⟩
  refine ⟨c, ?_, ?_, ?_, fun q h hq hh h2 => ?_⟩
  · simp only [hc, hg, gSeq_coeff_zero]
  · have h1 := hD.1
    rw [coeff_sub, sub_eq_zero] at h1
    rw [← hcoeff 2 4 le_rfl (by norm_num) 1 (by norm_num), h1]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  · have h1 := hD.2
    rw [coeff_sub, sub_eq_zero] at h1
    rw [← hcoeff 2 4 le_rfl (by norm_num) 2 le_rfl, h1]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  · have h1 : (fun d => x h d - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j)
        =O[atTop] fun d => tauOf d ^ (q + 1) := by
      set P := g h hh q with hP
      have h3 : X ^ (q + 1) ∣ P - ∑ j ∈ Finset.range (q + 1), C (c j) * X ^ j := by
        rw [X_pow_dvd_iff]
        intro i hi
        rw [coeff_sub, finsetSum_coeff]
        simp only [coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hi),
          hcoeff q h hh h2 i (by omega), sub_self]
      refine ((hexp h hh q).add (isBigO_of_dvd h3)).congr_left fun d => ?_
      simp only [eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, ← hP]
      ring
    obtain ⟨K, hK⟩ := h1.bound
    obtain ⟨e, he⟩ := eventually_atTop.1 hK
    refine ⟨K, e, fun d hd => ?_⟩
    have := he d hd
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (tau_nonneg d) _)] at this

end ArwHighDim.Seeded
