import StoredChipsShape.ProfileFacts

/-!
The equation of the radial profile on the line (S l.387-391 for `d = 1`). The profile and its
derivative vanish at the ends `-r` and `r`; at the origin the derivative jumps by `-2`, which gives
the point mass.
-/

open MeasureTheory Filter
open scoped Classical Topology
open StoredChips.Shape

namespace HeightStacks.Shape

/-- The point of the one dimensional space with the coordinate `s`. -/
private def onLine (s : ℝ) : Pt 1 := WithLp.toLp 2 fun _ => s

private lemma onLine_facts (h0 : CompactnessAndLine) :
    (∀ f : Pt 1 → ℝ, ∫ x, f x = ∫ s : ℝ, f (onLine s)) ∧
    (∀ φ : Pt 1 → ℝ, ContDiff ℝ 2 φ → ∀ s : ℝ,
      Laplacian.laplacian φ (onLine s) = deriv (deriv fun s => φ (onLine s)) s) ∧
    ∀ p φ : ℝ → ℝ, ContDiff ℝ 2 p → ContDiff ℝ 2 φ → ∀ a b : ℝ,
      ∫ s in a..b, p s * deriv (deriv φ) s
        = p b * deriv φ b - p a * deriv φ a - (deriv p b * φ b - deriv p a * φ a)
          + ∫ s in a..b, deriv (deriv p) s * φ s := h0.2.2

private lemma norm_onLine (s : ℝ) : ‖onLine s‖ = |s| := by
  rw [EuclideanSpace.norm_eq]
  simp [onLine, Real.sqrt_sq_eq_abs]

private lemma onLine_zero : onLine 0 = 0 := by
  ext i
  simp [onLine]

private lemma contDiff_onLine : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) onLine := by
  have e : onLine = fun s => s • onLine 1 := by
    funext s
    ext i
    simp [onLine]
  rw [e]
  exact contDiff_id.smul contDiff_const

/-! ### One half of the profile -/

private lemma hasDerivAt_arm (r σ s : ℝ) : HasDerivAt (fun s : ℝ => r - σ * s) (-σ) s := by
  simpa using ((hasDerivAt_id s).const_mul σ).const_sub r

private lemma deriv_half {r : ℝ} (hr : r ≠ 0) (σ : ℝ) :
    (deriv fun s : ℝ => (r - σ * s) ^ 2 / (2 * r)) = fun s => -σ * (r - σ * s) / r := by
  funext s
  refine HasDerivAt.deriv
    (HasDerivAt.congr_deriv (((hasDerivAt_arm r σ s).pow 2).div_const (2 * r)) ?_)
  change ((2 : ℕ) : ℝ) * (r - σ * s) ^ 1 * -σ / (2 * r) = -σ * (r - σ * s) / r
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hr) hr, pow_one, Nat.cast_ofNat]
  ring

private lemma deriv_deriv_half {r : ℝ} (hr : r ≠ 0) {σ : ℝ} (hσ : σ * σ = 1) :
    deriv (deriv fun s : ℝ => (r - σ * s) ^ 2 / (2 * r)) = fun _ => r⁻¹ := by
  rw [deriv_half hr σ]
  funext s
  refine HasDerivAt.deriv
    (HasDerivAt.congr_deriv (((hasDerivAt_arm r σ s).const_mul (-σ)).div_const r) ?_)
  change -σ * -σ / r = r⁻¹
  rw [neg_mul_neg, hσ, one_div]

private lemma contDiff_half (r σ : ℝ) :
    ContDiff ℝ 2 fun s : ℝ => (r - σ * s) ^ 2 / (2 * r) :=
  ((contDiff_const.sub (contDiff_const.mul contDiff_id)).pow 2).div_const _

/-- The two integrations by parts on `[-r, 0]` and `[0, r]`. -/
private lemma two_halves (h0 : CompactnessAndLine) {r : ℝ} (hr : 0 < r) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) :
    (∫ s in (-r)..0, (r - (-1) * s) ^ 2 / (2 * r) * deriv (deriv ψ) s)
      + ∫ s in (0 : ℝ)..r, (r - 1 * s) ^ 2 / (2 * r) * deriv (deriv ψ) s
      = -2 * ψ 0 + r⁻¹ * ∫ s in (-r)..r, ψ s := by
  obtain ⟨-, -, hparts⟩ := onLine_facts h0
  have h1 := hparts _ ψ (contDiff_half r (-1)) hψ (-r) 0
  have h2 := hparts _ ψ (contDiff_half r 1) hψ 0 r
  rw [deriv_deriv_half hr.ne' (σ := -1) (by norm_num), deriv_half hr.ne' (-1),
    intervalIntegral.integral_const_mul] at h1
  rw [deriv_deriv_half hr.ne' (σ := 1) (by norm_num), deriv_half hr.ne' 1,
    intervalIntegral.integral_const_mul] at h2
  rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals
    (hψ.continuous.intervalIntegrable (-r) 0) (hψ.continuous.intervalIntegrable 0 r)]
  have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  simp only [div_eq_mul_inv]
  linear_combination (-2 * ψ 0) * hr1

/-! ### The equation -/

/-- For `d = 1` the profile solves `-ΔF/2 = δ_0 - ρ 1_{F > 0}` on the line. -/
theorem profile_line (h0 : CompactnessAndLine) {ρ : ℝ} (hρ : 0 < ρ) {φ : Pt 1 → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    -(1 / (2 * ((1 : ℕ) : ℝ))) * ∫ x, profile 1 ρ x * Laplacian.laplacian φ x
      = φ 0 - ∫ x, (if 0 < profile 1 ρ x then ρ else 0) * φ x := by
  obtain ⟨hint, hlap, -⟩ := onLine_facts h0
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨r, hrdef⟩ : ∃ r, r = radius 1 ρ := ⟨_, rfl⟩
  have hr : 0 < r := hrdef ▸ radius_pos 1 hρ
  have hrρ : r⁻¹ = 2 * ρ := by rw [hrdef, radius_one, inv_inv]
  let ψ : ℝ → ℝ := fun s => φ (onLine s)
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hφ.comp contDiff_onLine
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hψ'' : Continuous (deriv (deriv ψ)) := (ContDiff.iterate_deriv 2 hψ).continuous
  have hψ0 : ψ 0 = φ 0 := congrArg φ onLine_zero
  have hG : ∀ s, profile 1 ρ (onLine s) = max (r - |s|) 0 ^ 2 / (2 * r) := fun s => by
    rw [profile_one hρ, norm_onLine, ← hrdef]
  have hGc : Continuous fun s : ℝ => max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s :=
    ((((continuous_const.sub continuous_abs).max continuous_const).pow 2).div_const _).mul hψ''
  have hrr : -r ≤ r := by linarith
  have eL : ∫ x, profile 1 ρ x * Laplacian.laplacian φ x
      = -2 * φ 0 + 2 * ρ * ∫ s in (-r)..r, ψ s := by
    have e1 : ∫ x, profile 1 ρ x * Laplacian.laplacian φ x
        = ∫ s, max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s := by
      rw [hint]
      exact integral_congr_ae (ae_of_all _ fun s =>
        congrArg₂ (fun a b : ℝ => a * b) (hG s) (hlap φ hφ2 s))
    have e2 : ∫ s in Set.Ioc (-r) r, max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s
        = ∫ s, max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
      have h : r ≤ |s| := by
        by_contra h
        exact hs ⟨(abs_lt.1 (not_le.1 h)).1, (abs_lt.1 (not_le.1 h)).2.le⟩
      rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero, zero_div, zero_mul]
    have e3 : ∫ s in (-r)..0, max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s
        = ∫ s in (-r)..0, (r - (-1) * s) ^ 2 / (2 * r) * deriv (deriv ψ) s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (neg_nonpos.2 hr.le)] at hs
      have h : 0 ≤ r - -s := by linarith [hs.1]
      change max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s
        = (r - (-1) * s) ^ 2 / (2 * r) * deriv (deriv ψ) s
      rw [abs_of_nonpos hs.2, max_eq_left h, neg_one_mul]
    have e4 : ∫ s in (0 : ℝ)..r, max (r - |s|) 0 ^ 2 / (2 * r) * deriv (deriv ψ) s
        = ∫ s in (0 : ℝ)..r, (r - 1 * s) ^ 2 / (2 * r) * deriv (deriv ψ) s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hr.le] at hs
      rw [abs_of_nonneg hs.1, max_eq_left (sub_nonneg.2 hs.2), one_mul]
    rw [e1, ← e2, ← intervalIntegral.integral_of_le hrr,
      ← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable (-r) 0)
        (hGc.intervalIntegrable 0 r), e3, e4, two_halves h0 hr hψ2, hψ0, hrρ]
  have eR : ∫ x, (if 0 < profile 1 ρ x then ρ else 0) * φ x = ρ * ∫ s in (-r)..r, ψ s := by
    rw [hint, intervalIntegral.integral_of_le hrr, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change (if 0 < profile 1 ρ (onLine s) then ρ else 0) * φ (onLine s)
      = (Set.Ioo (-r) r).indicator (fun s => ρ * ψ s) s
    by_cases h : |s| < r
    · have h1 : 0 < profile 1 ρ (onLine s) :=
        (profile_one_pos hρ _).2 (by rwa [norm_onLine, ← hrdef])
      have h2 : s ∈ Set.Ioo (-r) r := abs_lt.1 h
      rw [ite_eq_left h1, Set.indicator_of_mem h2]
    · have h1 : ¬ 0 < profile 1 ρ (onLine s) := fun h' =>
        h (by rw [← norm_onLine, hrdef]; exact (profile_one_pos hρ _).1 h')
      have h2 : s ∉ Set.Ioo (-r) r := fun h' => h (abs_lt.2 h')
      rw [ite_eq_right h1, Set.indicator_of_notMem h2, zero_mul]
  rw [eL, eR, Nat.cast_one]
  ring

end HeightStacks.Shape
