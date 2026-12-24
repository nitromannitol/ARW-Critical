/-
Two quotients of polynomials in `(z, p, τ)` whose denominators do not vanish at `τ = 0` and which
agree to order `q` in `τ = 1/(2d)` for every fixed `|z| ≤ 2` and `0 < p < 1/8` agree to the same
order at `p = 1`, uniformly in `|z| ≤ 2`.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Proofs.Compat

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded.Lower

/-- The value of the cross difference `N Δ' - N' Δ`. -/
private lemma ev_cross (N Δ N' Δ' : MvPolynomial (Fin 3) ℝ) (z p t : ℝ) :
    ev (N * Δ' - N' * Δ) z p t = ev N z p t * ev Δ' z p t - ev N' z p t * ev Δ z p t := by
  simp only [ev, map_sub, map_mul]

/-- At a fixed point `(z, p)` with nonzero denominators at `τ = 0`, a bound of order `q` on the
difference of the quotients gives a bound of order `q` on the cross difference. -/
private lemma isBigO_cross {q : ℕ} {N Δ N' Δ' : MvPolynomial (Fin 3) ℝ} {z p : ℝ}
    (h0 : ev Δ z p 0 ≠ 0 ∧ ev Δ' z p 0 ≠ 0)
    (h : ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |ev N z p (tauOf d) / ev Δ z p (tauOf d) - ev N' z p (tauOf d) / ev Δ' z p (tauOf d)|
        ≤ C * tauOf d ^ q) :
    (fun d => ev (N * Δ' - N' * Δ) z p (tauOf d)) =O[atTop] fun d => tauOf d ^ q := by
  obtain ⟨C, d₀, H⟩ := h
  have t1 := Compat.tendsto_ev Δ p (x := fun _ => z) tendsto_const_nhds
  have t2 := Compat.tendsto_ev Δ' p (x := fun _ => z) tendsto_const_nhds
  have hg : (fun d => ev N z p (tauOf d) / ev Δ z p (tauOf d)
      - ev N' z p (tauOf d) / ev Δ' z p (tauOf d)) =O[atTop] fun d => tauOf d ^ q := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Compat.tau_nonneg d) _)]
    exact H d hd
  refine (hg.mul ((t1.mul t2).isBigO_one ℝ)).congr' ?_ (Eventually.of_forall fun d => mul_one _)
  filter_upwards [t1.eventually_ne h0.1, t2.eventually_ne h0.2] with d a b
  rw [ev_cross]
  field_simp

/-- Equality to order `q` for small `p` extends to `p = 1`, uniformly in `|z| ≤ 2`. -/
theorem ExtrapStmt_holds : ExtrapStmt := by
  intro q N Δ N' Δ' hΔ hH
  -- The cross difference, as a polynomial in `τ`, is divisible by `τ ^ q`: each coefficient
  -- below `q` is a polynomial in `(z, p)` vanishing on an open set.
  have hdvd : Polynomial.X ^ q ∣ Compat.bi (N * Δ' - N' * Δ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    refine Compat.eq_zero_of_local (s := 0) _ fun p hp hp8 => ⟨2, two_pos, fun r hr => ?_⟩
    rw [sub_zero] at hr
    have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, by linarith⟩
    have h3 : Polynomial.X ^ q ∣
        (Compat.bi (N * Δ' - N' * Δ)).map (MvPolynomial.eval ![r, p]) := by
      refine Compat.dvd_of_isBigO _ _ ?_
      simpa only [Compat.eval_map_bi] using isBigO_cross (hΔ r p hr.le hp1) (hH r p hr.le hp hp8)
    have := Polynomial.X_pow_dvd_iff.1 h3 j hj
    rwa [Polynomial.coeff_map] at this
  obtain ⟨G, hG⟩ := hdvd
  -- The quotient by `τ ^ q` is bounded on the compact set `[-2, 2] × [0, 1]`.
  have hcont : Continuous fun w : ℝ × ℝ => (G.map (MvPolynomial.eval ![w.1, 1])).eval w.2 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.mul ?_ (continuous_snd.pow i)
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun j => ?_)
    fin_cases j
    exacts [continuous_fst, continuous_const]
  have hKc : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
  have hF1 (z t : ℝ) :
      ev (N * Δ' - N' * Δ) z 1 t = t ^ q * (G.map (MvPolynomial.eval ![z, 1])).eval t := by
    rw [← Compat.eval_map_bi, hG]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
  -- The product of the denominators at `p = 1` is bounded away from zero near `τ = 0`.
  set φ : ℝ × ℝ → ℝ := fun w => ev Δ w.1 1 w.2 * ev Δ' w.1 1 w.2
  have hφc : Continuous φ := (Compat.cont_ev Δ 1).mul (Compat.cont_ev Δ' 1)
  have hc0 : Continuous fun z : ℝ => |φ (z, 0)| := continuous_abs.comp
    (hφc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))))
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMinOn
    (Set.nonempty_Icc.2 (by norm_num)) hc0.continuousOn
  set m := |φ (z₀, 0)|
  have hmpos : 0 < m := by
    have := hΔ z₀ 1 (abs_le.2 hz₀) ⟨zero_le_one, le_rfl⟩
    exact abs_pos.2 (mul_ne_zero this.1 this.2)
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hφc.continuousOn) (m / 2) (half_pos hmpos)
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 (tendsto_tauOf.eventually_lt_const hδ)
  refine ⟨B * (2 / m), max d₀ 1, fun d hd z hz => ?_⟩
  set t := tauOf d with ht
  have ht0 : 0 ≤ t := Compat.tau_nonneg d
  have htδ : t < δ := hd₀ d (le_of_max_le_left hd)
  have ht1 : t ≤ 1 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast le_of_max_le_right hd
    rw [ht, tauOf, div_le_one (by linarith)]
    linarith
  have hzt : (z, t) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.mk_mem_prod (abs_le.1 hz) ⟨ht0, ht1⟩
  have hz0 : (z, (0 : ℝ)) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.mk_mem_prod (abs_le.1 hz) ⟨le_rfl, zero_le_one⟩
  have hlow : m / 2 ≤ |ev Δ z 1 t * ev Δ' z 1 t| := by
    have h1 := hU _ hzt _ hz0 (by
      show max (dist z z) (dist t 0) < δ
      rw [dist_self, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact max_lt hδ htδ)
    have h2 : m ≤ |φ (z, 0)| := isMinOn_iff.1 hmin z (abs_le.1 hz)
    have h3 := abs_sub_abs_le_abs_sub (φ (z, 0)) (φ (z, t))
    rw [Real.dist_eq, abs_sub_comm] at h1
    show m / 2 ≤ |φ (z, t)|
    linarith
  have hne := mul_ne_zero_iff.1 (abs_pos.1 (lt_of_lt_of_le (half_pos hmpos) hlow))
  have hup : |ev (N * Δ' - N' * Δ) z 1 t| ≤ t ^ q * B := by
    rw [hF1, abs_mul, abs_of_nonneg (pow_nonneg ht0 q)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht0 q)
    have := hB (z, t) hzt
    rwa [Real.norm_eq_abs] at this
  have e : ev N z 1 t / ev Δ z 1 t - ev N' z 1 t / ev Δ' z 1 t
      = ev (N * Δ' - N' * Δ) z 1 t / (ev Δ z 1 t * ev Δ' z 1 t) := by
    rw [ev_cross]
    field_simp [hne.1, hne.2]
  rw [e, abs_div]
  calc |ev (N * Δ' - N' * Δ) z 1 t| / |ev Δ z 1 t * ev Δ' z 1 t|
      ≤ |ev (N * Δ' - N' * Δ) z 1 t| / (m / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hmpos) hlow
    _ ≤ t ^ q * B / (m / 2) := div_le_div_of_nonneg_right hup (half_pos hmpos).le
    _ = B * (2 / m) * t ^ q := by rw [div_div_eq_mul_div]; ring

end ArwHighDim.Seeded.Lower
