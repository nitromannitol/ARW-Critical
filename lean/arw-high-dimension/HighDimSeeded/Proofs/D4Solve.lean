/-
Solving `1/T = 0` (l.267): `D4SolveStmt`. With the rational form of the two means, the identity of
`D4MeansGoal` says that a polynomial in `(r, p, τ)` is of order `τ³`. So its coefficients of order
below three vanish identically, and the identity holds at `p = 1`, where `Δ` vanishes at `r₄`.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

private lemma tauOf_tendsto : Tendsto tauOf atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (2 * d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  exact (tendsto_const_nhds.div_atTop h).congr fun d => rfl

private lemma tauOf_pos : ∀ᶠ d in atTop, 0 < tauOf d := by
  filter_upwards [eventually_ge_atTop 1] with d hd
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold tauOf
  positivity

/-- A polynomial which is `O(τ^n)` along positive `τ → 0` has no terms below the order `n`. -/
private lemma coeff_eq_zero_of_small (τ : ℕ → ℝ) (hτ : Tendsto τ atTop (𝓝 0))
    (hpos : ∀ᶠ d in atTop, 0 < τ d) (C : ℝ) (n : ℕ) (q : Polynomial ℝ)
    (h : ∀ᶠ d in atTop, |q.eval (τ d)| ≤ C * τ d ^ n) : ∀ k < n, q.coeff k = 0 := by
  induction n generalizing q with
  | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    have h0 : q.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have h1 : Tendsto (fun d => q.eval (τ d)) atTop (𝓝 (q.eval 0)) :=
        (q.continuous.tendsto 0).comp hτ
      have h2 : Tendsto (fun d => q.eval (τ d)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' h ?_
        simpa using (hτ.pow (n + 1)).const_mul C
      exact tendsto_nhds_unique h1 h2
    have hq : Polynomial.X * q.divX = q := by
      conv_rhs => rw [← Polynomial.X_mul_divX_add q]
      rw [h0, map_zero, add_zero]
    have h' : ∀ᶠ d in atTop, |q.divX.eval (τ d)| ≤ C * τ d ^ n := by
      filter_upwards [h, hpos] with d hd hd0
      rw [← hq, Polynomial.eval_mul, Polynomial.eval_X, abs_mul, abs_of_pos hd0, pow_succ'] at hd
      exact le_of_mul_le_mul_left (by linarith) hd0
    intro k hk
    cases k with
    | zero => exact h0
    | succ k =>
      rw [← Polynomial.coeff_divX]
      exact ih _ h' k (by omega)

private lemma ev_continuous (P : MvPolynomial (Fin 3) ℝ) :
    Continuous fun x : ℝ × ℝ × ℝ => ev P x.1 x.2.1 x.2.2 := by
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma ev_tendsto (P : MvPolynomial (Fin 3) ℝ) {r τ : ℕ → ℝ} {a p b : ℝ}
    (hr : Tendsto r atTop (𝓝 a)) (hτ : Tendsto τ atTop (𝓝 b)) :
    Tendsto (fun d => ev P (r d) p (τ d)) atTop (𝓝 (ev P a p b)) := by
  have h := Tendsto.comp ((ev_continuous P).tendsto (a, p, b))
    (hr.prodMk_nhds ((tendsto_const_nhds (x := p)).prodMk_nhds hτ))
  exact h

set_option maxHeartbeats 400000 in
-- one proof normalises several long polynomial identities and bounds
theorem D4SolveStmt_holds : D4SolveStmt := by
  intro hMeans _ _ hModel hRoot lam hlam
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by unfold sOf; rw [div_lt_one (by linarith)]; linarith
  have hsu : uOf lam = 1 - sOf lam := rfl
  obtain ⟨Δ, NT, NJ, hΔ0, hNT0, hNJ0, δ, hδ, d₀, hrat⟩ := hModel lam hlam 4 le_rfl
  have hroot := (hRoot lam hlam 4 le_rfl).1
  simp only [Nat.cast_ofNat] at hrat hroot
  set s := sOf lam with hs
  set u := uOf lam with hu
  have hu0 : 0 < u := by rw [hsu]; linarith
  have hu1 : u < 1 := by rw [hsu]; linarith
  have hsu0 : 0 ≤ s * u := mul_nonneg hs0.le hu0.le
  have hsu1 : s * u ≤ 1 := (mul_le_mul hs1.le hu1.le hu0.le zero_le_one).trans_eq (one_mul 1)
  -- the main term and the polynomial
  set main : ℝ → ℝ → ℝ → ℝ := fun r p τ => s - r + s * u * (p ^ 2 * (u + r) * τ
    + (p ^ 3 * (r * s - r * (u + r) + r * (s - r) - u * r)
      + p ^ 4 * ((u ^ 2 + r) * (u + r) + (u + r) ^ 3 + u * (u + r) ^ 2)) * τ ^ 2) with hmain
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Fin 3) ℝ, ∀ r p τ : ℝ,
      ev F r p τ = ev Δ r p τ - (1 - p) * ev NJ r p τ - ev NT r p τ * main r p τ := by
    let x : MvPolynomial (Fin 3) ℝ := .X 0
    let y : MvPolynomial (Fin 3) ℝ := .X 1
    let z : MvPolynomial (Fin 3) ℝ := .X 2
    let S : MvPolynomial (Fin 3) ℝ := .C s
    let U : MvPolynomial (Fin 3) ℝ := .C u
    refine ⟨Δ - (1 - y) * NJ - NT * (S - x + S * U * (y ^ 2 * (U + x) * z
      + (y ^ 3 * (x * S - x * (U + x) + x * (S - x) - U * x)
        + y ^ 4 * ((U ^ 2 + x) * (U + x) + (U + x) ^ 3 + U * (U + x) ^ 2)) * z ^ 2)),
      fun r p τ => ?_⟩
    simp [ev, hmain, x, y, z, S, U]
  -- `F` is of order `τ³` for small `p` and `r` near `s`
  have hsmall : ∀ p : ℝ, 0 < p → p < 1 / 8 → ∃ C η : ℝ, 0 < η ∧ ∀ r, |r - s| ≤ η →
      ∀ᶠ d in atTop, |ev F r p (tauOf d)| ≤ C * tauOf d ^ 3 := by
    intro p hp hp8
    obtain ⟨C, ρ, d₁, hρ, hm⟩ := hMeans lam hlam p hp hp8
    refine ⟨2 * |C|, min ρ (min δ (s / 2)), lt_min hρ (lt_min hδ (by linarith)), fun r hr => ?_⟩
    have hrρ : |r - s| ≤ ρ := hr.trans (min_le_left _ _)
    have hrδ : |r - s| ≤ δ := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrs : |r - s| ≤ s / 2 := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr0 : 0 < r := by linarith [(abs_le.1 hrs).1]
    have hr2 : r < 2 := by linarith [(abs_le.1 hrs).2]
    have hΔpos : 0 < ev Δ r p 0 := by
      rw [hΔ0]
      have : p * (u + r) ≤ 1 / 8 * 3 :=
        mul_le_mul hp8.le (by linarith) (by linarith) (by norm_num)
      linarith
    have hlim : ∀ P : MvPolynomial (Fin 3) ℝ,
        Tendsto (fun d => ev P r p (tauOf d)) atTop (𝓝 (ev P r p 0)) := fun P =>
      ev_tendsto P tendsto_const_nhds tauOf_tendsto
    have e1 := (hlim Δ).eventually_const_lt hΔpos
    have e2 := (hlim NT).eventually_const_lt (show (1 : ℝ) / 2 < ev NT r p 0 by
      rw [hNT0]; norm_num)
    have e3 := (hlim NT).eventually_lt_const (show ev NT r p 0 < 2 by rw [hNT0]; norm_num)
    have e4 := (hlim NJ).eventually_const_lt (show (0 : ℝ) < ev NJ r p 0 by rw [hNJ0]; linarith)
    filter_upwards [e1, e2, e3, e4, tauOf_pos, eventually_ge_atTop d₀,
      eventually_ge_atTop d₁] with d h1 h2 h3 h4 hτ hd0 hd1
    have hI : r ∈ Set.Icc (s - δ) (s + δ) :=
      ⟨by linarith [(abs_le.1 hrδ).1], by linarith [(abs_le.1 hrδ).2]⟩
    obtain ⟨hT, hJ⟩ := ((hrat d hd0).2 r hI p ⟨hp.le, by linarith⟩).2 h1
    have hb := hm d hd1 r hrρ
    have hNT : 0 < ev NT r p (tauOf d) := by linarith
    dsimp only at hb
    simp only [← hs, ← hu] at hb
    rw [hT, hJ, ENNReal.toReal_ofReal (div_nonneg hNT.le h1.le),
      ENNReal.toReal_ofReal (div_nonneg h4.le h1.le)] at hb
    have e : ev F r p (tauOf d)
        = ev NT r p (tauOf d) *
          (1 / (ev NT r p (tauOf d) / ev Δ r p (tauOf d))
            - (1 - p) * (ev NJ r p (tauOf d) / ev Δ r p (tauOf d)
              / (ev NT r p (tauOf d) / ev Δ r p (tauOf d)))
            - (s - r + s * u * (p ^ 2 * (u + r) * tauOf d
              + (p ^ 3 * (r * s - r * (u + r) + r * (s - r) - u * r)
                + p ^ 4 * ((u ^ 2 + r) * (u + r) + (u + r) ^ 3 + u * (u + r) ^ 2))
                  * tauOf d ^ 2))) := by
      rw [hF, hmain]
      have := h1.ne'
      have := hNT.ne'
      field_simp
    rw [e, abs_mul, abs_of_pos hNT]
    have hτ3 : 0 ≤ tauOf d ^ 3 := by positivity
    calc _ ≤ 2 * (C * tauOf d ^ 3) := mul_le_mul h3.le hb (abs_nonneg _) (by norm_num)
      _ ≤ 2 * |C| * tauOf d ^ 3 := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_abs_self _) hτ3) (by norm_num)
  -- as a polynomial in `τ`
  set Q : Polynomial (MvPolynomial (Fin 2) ℝ) :=
    MvPolynomial.finSuccEquiv ℝ 2 (MvPolynomial.rename ![1, 2, 0] F) with hQ
  have hQev : ∀ r p τ : ℝ, ev F r p τ = (Q.map (MvPolynomial.eval ![r, p])).eval τ := by
    intro r p τ
    rw [hQ, ← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename, ev]
    have : (Fin.cons τ ![r, p] : Fin 3 → ℝ) ∘ ![1, 2, 0] = ![r, p, τ] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
  have hQ0 : ∀ k < 3, Q.coeff k = 0 := by
    intro k hk
    have h2 : ∀ p : ℝ, 0 < p → p < 1 / 8 → ∀ r, MvPolynomial.eval ![r, p] (Q.coeff k) = 0 := by
      intro p hp hp8
      obtain ⟨C, η, hη, hb⟩ := hsmall p hp hp8
      have h1 : ∀ r, |r - s| ≤ η → MvPolynomial.eval ![r, p] (Q.coeff k) = 0 := by
        intro r hr
        have := coeff_eq_zero_of_small tauOf tauOf_tendsto tauOf_pos C 3
          (Q.map (MvPolynomial.eval ![r, p]))
          (by simpa only [← hQev] using hb r hr) k hk
        rwa [Polynomial.coeff_map] at this
      set R := (MvPolynomial.finSuccEquiv ℝ 1 (Q.coeff k)).map (MvPolynomial.eval ![p]) with hR
      have hRev : ∀ r, R.eval r = MvPolynomial.eval ![r, p] (Q.coeff k) := by
        intro r
        rw [hR, ← MvPolynomial.eval_eq_eval_mv_eval']
        rfl
      have hR0 : R = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        refine (Set.Icc_infinite (show s - η < s + η by linarith)).mono fun r hr => ?_
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hRev]
        exact h1 r (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      intro r
      rw [← hRev, hR0, Polynomial.eval_zero]
    refine MvPolynomial.funext_set ![Set.univ, Set.Ioo (0 : ℝ) (1 / 8)] ?_ ?_
    · intro i
      fin_cases i
      · exact Set.infinite_univ
      · exact Set.Ioo_infinite (by norm_num)
    · intro x hx
      have hx1 : x 1 ∈ Set.Ioo (0 : ℝ) (1 / 8) := hx 1 (Set.mem_univ _)
      have e : x = ![x 0, x 1] := by
        funext i
        fin_cases i <;> rfl
      rw [map_zero, e]
      exact h2 _ hx1.1 hx1.2 _
  obtain ⟨W, hW⟩ : Polynomial.X ^ 3 ∣ Q := Polynomial.X_pow_dvd_iff.2 hQ0
  set H := (MvPolynomial.finSuccEquiv ℝ 2).symm W with hH
  set G : ℝ → ℝ → ℝ → ℝ := fun r p τ => MvPolynomial.eval (Fin.cons τ ![r, p]) H with hG
  have hFG : ∀ r p τ : ℝ, ev F r p τ = τ ^ 3 * G r p τ := by
    intro r p τ
    have : G r p τ = (W.map (MvPolynomial.eval ![r, p])).eval τ := by
      simp only [hG]
      rw [MvPolynomial.eval_eq_eval_mv_eval', hH, AlgEquiv.apply_symm_apply]
    rw [hQev, hW, this, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  -- at `p = 1`, at the root
  set r4 : ℕ → ℝ := fun d => rh d lam 4 with hr4
  have hG1 : Tendsto (fun d => G (r4 d) 1 (tauOf d)) atTop (𝓝 (G s 1 0)) := by
    have hc : Continuous fun x : ℝ × ℝ => G x.1 1 x.2 := by
      refine (MvPolynomial.continuous_eval H).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_snd
      · exact continuous_fst
      · exact continuous_const
    have h := Tendsto.comp (hc.tendsto (s, 0)) (hroot.prodMk_nhds tauOf_tendsto)
    exact h
  set M := |G s 1 0| + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  set B : ℝ → ℝ := fun r => r * s - r * (u + r) + r * (s - r) - u * r
    + ((u ^ 2 + r) * (u + r) + (u + r) ^ 3 + u * (u + r) ^ 2) with hB
  set KB := |B s| + 1 with hKB
  set K := 2 + KB + 2 * M with hK
  set V := K + KB + 2 * M with hV
  set L := |s + 2 + u ^ 2 + 2 * u| + 4 with hL
  have hKB0 : 0 ≤ KB := by positivity
  have hK0 : 0 ≤ K := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hBlim : Tendsto (fun d => B (r4 d)) atTop (𝓝 (B s)) := by
    have : Continuous B := by rw [hB]; fun_prop
    exact (this.tendsto s).comp hroot
  have he : Tendsto (fun d => r4 d - s) atTop (𝓝 0) := by
    simpa using hroot.sub_const s
  have key : ∀ᶠ d in atTop,
      |r4 d - (s + s * u * tauOf d + s * u * (2 + u - 2 * s * u) * tauOf d ^ 2)|
        ≤ (V + L * K + 2 * M) * tauOf d ^ 3 := by
    have e1 := hG1.abs.eventually_le_const (show |G s 1 0| < M by rw [hM]; linarith)
    have e2 := (ev_tendsto NT (p := 1) hroot tauOf_tendsto).eventually_const_lt
      (show (1 : ℝ) / 2 < ev NT s 1 0 by rw [hNT0]; norm_num)
    have e3 := hBlim.abs.eventually_le_const (show |B s| < KB by rw [hKB]; linarith)
    have e4 := he.abs.eventually_le_const (show |(0 : ℝ)| < 1 by norm_num)
    have e5 := tauOf_tendsto.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [e1, e2, e3, e4, e5, tauOf_pos, eventually_ge_atTop d₀] with d h1 h2 h3 h4 h5 hτ hd
    set τ := tauOf d with hτdef
    have hr : ev Δ (r4 d) 1 τ = 0 := (hrat d hd).1.2
    have hmn : |main (r4 d) 1 τ| ≤ 2 * M * τ ^ 3 := by
      have h6 := hFG (r4 d) 1 τ
      rw [hF, hr, sub_self, zero_mul, sub_zero, zero_sub] at h6
      have hNT : 0 < ev NT (r4 d) 1 τ := by linarith
      have h7 : ev NT (r4 d) 1 τ * |main (r4 d) 1 τ| = τ ^ 3 * |G (r4 d) 1 τ| := by
        rw [← abs_of_pos hNT, ← abs_mul, ← abs_neg, h6, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 3)]
      have h8 : (1 / 2) * |main (r4 d) 1 τ| ≤ τ ^ 3 * M :=
        (mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)).trans
          (h7.le.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
      linarith
    set e := r4 d - s with hedef
    set R := - main (r4 d) 1 τ with hR
    have hRb : |R| ≤ 2 * M * τ ^ 3 := by rwa [hR, abs_neg]
    have heq : e = s * u * (1 + e) * τ + s * u * B (r4 d) * τ ^ 2 + R := by
      have : u + r4 d = 1 + e := by rw [hedef, hsu]; ring
      rw [hR, hmain, hB]
      simp only [one_pow, one_mul]
      rw [← this, hedef]
      ring
    have hτ2 : τ ^ 2 ≤ τ := by
      rw [pow_two]; exact mul_le_of_le_one_left hτ.le h5
    have hτ3 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ.le h5 (by norm_num)
    have he1 : |1 + e| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one]; linarith
    -- first bound
    have heK : |e| ≤ K * τ := by
      have a1 : |s * u * (1 + e) * τ| ≤ 2 * τ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hsu0, abs_of_pos hτ]
        refine mul_le_mul_of_nonneg_right ?_ hτ.le
        exact (mul_le_of_le_one_left (abs_nonneg _) hsu1).trans he1
      have a2 : |s * u * B (r4 d) * τ ^ 2| ≤ KB * τ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hsu0, abs_of_nonneg (sq_nonneg τ)]
        exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hsu1).trans h3) hτ2
          (sq_nonneg _) hKB0
      have a3 : |R| ≤ 2 * M * τ :=
        hRb.trans (mul_le_mul_of_nonneg_left (hτ3.trans hτ2) (by positivity))
      calc |e| = |s * u * (1 + e) * τ + s * u * B (r4 d) * τ ^ 2 + R| := congrArg abs heq
        _ ≤ 2 * τ + KB * τ + 2 * M * τ :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
        _ = K * τ := by rw [hK]; ring
    -- second bound
    have hw : |e - s * u * τ| ≤ V * τ ^ 2 := by
      have e' : e - s * u * τ = s * u * e * τ + s * u * B (r4 d) * τ ^ 2 + R := by
        linear_combination heq
      have a1 : |s * u * e * τ| ≤ K * τ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hsu0, abs_of_pos hτ, pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) hsu1).trans heK) hτ.le
      have a2 : |s * u * B (r4 d) * τ ^ 2| ≤ KB * τ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hsu0, abs_of_nonneg (sq_nonneg τ)]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (abs_nonneg _) hsu1).trans h3) (sq_nonneg _)
      have a3 : |R| ≤ 2 * M * τ ^ 2 := hRb.trans (mul_le_mul_of_nonneg_left hτ3 (by positivity))
      rw [e']
      calc _ ≤ K * τ ^ 2 + KB * τ ^ 2 + 2 * M * τ ^ 2 :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)
        _ = V * τ ^ 2 := by rw [hV]; ring
    have hBd : B (r4 d) - B s = e * (s + 2 + u ^ 2 + 2 * u + (2 + u) * e + e ^ 2) := by
      have : r4 d = s + e := by rw [hedef]; ring
      rw [this, hB, hsu]
      ring
    have hBs : B s = u ^ 2 + 2 - 2 * s * u := by
      rw [hB, hsu]; ring
    have hBL : |B (r4 d) - B s| ≤ L * (K * τ) := by
      rw [hBd, abs_mul, mul_comm L]
      refine mul_le_mul heK ?_ (abs_nonneg _) (mul_nonneg hK0 hτ.le)
      have b1 : |(2 + u) * e| ≤ 3 := by
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 + u)]
        exact (mul_le_mul (by linarith : 2 + u ≤ 3) h4 (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      have b2 : |e ^ 2| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h4
      rw [hL]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      linarith
    have efin : r4 d - (s + s * u * τ + s * u * (2 + u - 2 * s * u) * τ ^ 2)
        = s * u * τ * (e - s * u * τ) + s * u * τ ^ 2 * (B (r4 d) - B s) + R := by
      have h9 : s * u + B s = 2 + u - 2 * s * u := by rw [hBs, hsu]; ring
      have h10 : r4 d = s + e := by rw [hedef]; ring
      rw [← h9]
      linear_combination h10 + heq
    have a1 : |s * u * τ * (e - s * u * τ)| ≤ V * τ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsu0, abs_of_pos hτ]
      calc s * u * τ * |e - s * u * τ| ≤ 1 * τ * (V * τ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsu1 hτ.le) hw (abs_nonneg _)
              (by rw [one_mul]; exact hτ.le)
        _ = V * τ ^ 3 := by ring
    have a2 : |s * u * τ ^ 2 * (B (r4 d) - B s)| ≤ L * K * τ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsu0, abs_of_nonneg (sq_nonneg τ)]
      calc s * u * τ ^ 2 * |B (r4 d) - B s| ≤ 1 * τ ^ 2 * (L * (K * τ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsu1 (sq_nonneg _)) hBL (abs_nonneg _)
              (by rw [one_mul]; exact sq_nonneg _)
        _ = L * K * τ ^ 3 := by ring
    rw [efin]
    calc _ ≤ V * τ ^ 3 + L * K * τ ^ 3 + 2 * M * τ ^ 3 :=
          (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) hRb)
      _ = (V + L * K + 2 * M) * τ ^ 3 := by ring
  obtain ⟨d₂, hd₂⟩ := eventually_atTop.1 key
  exact ⟨_, d₂, hd₂⟩

end ArwHighDim.Seeded
