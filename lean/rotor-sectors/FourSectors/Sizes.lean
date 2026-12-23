import FourSectors.Statements

/-!
Sizes of the visit counts and the interior comparison, from the coarse gradient and the radial profile.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace SizesAux

private theorem norm_toC_eq (y : Z2) : ‖toC y‖ = zdNorm y := WeakEst.norm_toC y

private theorem toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

/-! ### The radial profile on `[r / 3, r]` -/

/-- The profile formula less a multiple of the square of the depth. -/
noncomputable def phi (r κ s : ℝ) : ℝ :=
  (s ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * (Real.log r - Real.log s) - κ * (r - s) ^ 2

theorem hasDerivAt_phi (r κ s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (phi r κ) (s / 2 - r ^ 2 / (2 * s) + 2 * κ * (r - s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s ^ 2 - r ^ 2) / 4) (s / 2) s := by
    have := ((hasDerivAt_pow 2 s).sub_const (r ^ 2)).div_const 4
    refine this.congr_deriv ?_
    push_cast
    ring
  have h2 : HasDerivAt (fun s : ℝ => r ^ 2 / 2 * (Real.log r - Real.log s)) (-(r ^ 2 / (2 * s))) s := by
    have := ((Real.hasDerivAt_log hs).const_sub (Real.log r)).const_mul (r ^ 2 / 2)
    refine this.congr_deriv ?_
    field_simp
  have h3 : HasDerivAt (fun s : ℝ => κ * (r - s) ^ 2) (-(2 * κ * (r - s))) s := by
    have := (((hasDerivAt_id s).const_sub r).pow 2).const_mul κ
    refine this.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring
  have h := (h1.add h2).sub h3
  refine h.congr_deriv ?_
  ring

theorem prof_eq_phi {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s ≤ r) (κ : ℝ) :
    prof r s = phi r κ s + κ * (r - s) ^ 2 := by
  rw [prof, if_pos h, phi, Real.log_div hr.ne' hs.ne']
  ring

theorem prof_sub_ge {r a b : ℝ} (hr : 0 < r) (ha : r / 3 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    ((r - a) ^ 2 - (r - b) ^ 2) / 2 ≤ prof r a - prof r b := by
  have ha0 : 0 < a := by linarith
  have h : AntitoneOn (phi r (1 / 2)) (Set.Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => s / 2 - r ^ 2 / (2 * s) + 2 * (1 / 2) * (r - s))
      (convex_Icc a b) (fun s hs => (hasDerivAt_phi r _ s (ha0.trans_le hs.1).ne').continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hasDerivAt_phi r _ s (ha0.trans hs.1).ne').hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs0 : 0 < s := ha0.trans hs.1
      have e : s / 2 - r ^ 2 / (2 * s) + 2 * (1 / 2) * (r - s) = -((r - s) ^ 2 / (2 * s)) := by
        field_simp
        ring
      rw [e, neg_nonpos]
      positivity
  have h1 := h (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
  rw [prof_eq_phi hr ha0 (hab.trans hb) (1 / 2), prof_eq_phi hr (ha0.trans_le hab) hb (1 / 2)]
  linarith

theorem prof_sub_le {r a b : ℝ} (hr : 0 < r) (ha : r / 3 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    prof r a - prof r b ≤ (r - a) ^ 2 - (r - b) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have h : MonotoneOn (phi r 1) (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => s / 2 - r ^ 2 / (2 * s) + 2 * 1 * (r - s))
      (convex_Icc a b) (fun s hs => (hasDerivAt_phi r _ s (ha0.trans_le hs.1).ne').continuousAt.continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      exact (hasDerivAt_phi r _ s (ha0.trans hs.1).ne').hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs0 : 0 < s := ha0.trans hs.1
      have e : s / 2 - r ^ 2 / (2 * s) + 2 * 1 * (r - s) = (3 * s - r) * (r - s) / (2 * s) := by
        field_simp
        ring
      rw [e]
      have h1 : 0 ≤ 3 * s - r := by linarith [hs.1]
      have h2 : 0 ≤ r - s := by linarith [hs.2]
      positivity
  have h1 := h (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
  rw [prof_eq_phi hr ha0 (hab.trans hb) 1, prof_eq_phi hr (ha0.trans_le hab) hb 1]
  linarith

theorem prof_self (r : ℝ) (hr : r ≠ 0) : prof r r = 0 := by
  rw [prof, if_pos le_rfl, div_self hr, Real.log_one]
  ring

/-! ### Large radii -/

theorem eventually_ceil_log (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, (⌈Real.log r⌉₊ : ℝ) ^ 80 ≤ ε * r := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := 80)).def (c := ε / 2 ^ 80) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1] with r hr h0 hlog
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg h0] at hr
  have h2 : (⌈Real.log r⌉₊ : ℝ) ≤ 2 * Real.log r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log r by linarith)
    linarith
  calc (⌈Real.log r⌉₊ : ℝ) ^ 80 ≤ (2 * Real.log r) ^ 80 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 80
    _ = 2 ^ 80 * Real.log r ^ 80 := mul_pow _ _ _
    _ ≤ 2 ^ 80 * (ε / 2 ^ 80 * r) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = ε * r := by
      field_simp

theorem visits_bounds (G : Agg) (x : Z2) : 4 * G.U x ≤ (visits G x : ℝ) ∧ (visits G x : ℝ) ≤ 4 * G.U x + 1 := by
  have h4 : 4 * G.U x = (G.v x : ℝ) := by
    rw [Agg.U]
    ring
  have h : G.v x ≤ visits G x ∧ visits G x ≤ G.v x + 1 := by
    unfold visits
    by_cases hx : x ∈ G.A <;> simp [hx]
  rw [h4]
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end SizesAux

open SizesAux

theorem size_of (hG : CoarseGradient) : SizeBound := by
  obtain ⟨C0, rG, hC0, hgrad⟩ := hG
  have hlarge : ∀ᶠ r : ℝ in atTop, rG ≤ r ∧ 1 ≤ r ∧ max 1 (12 * C0) ≤ Real.log r := by
    filter_upwards [eventually_ge_atTop rG, eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (12 * C0))] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hlarge
  refine ⟨1, 12 * C0 + 9, r₀, one_pos, by positivity, fun G hr x hx1 hx2 => ?_⟩
  obtain ⟨hrG, hr1, hlog⟩ := hr₀ G.r hr
  have hprof := (hgrad G hrG).2 x (by linarith) hx2
  set k : ℝ := (⌈Real.log G.r⌉₊ : ℝ) with hk
  have hlog1 : 1 ≤ Real.log G.r := (le_max_left _ _).trans hlog
  have hlk : Real.log G.r ≤ k := Nat.le_ceil _
  have hk1 : 1 ≤ k := hlog1.trans hlk
  have hkC : 12 * C0 ≤ k := ((le_max_right _ _).trans hlog).trans hlk
  have hL : (ell G.r : ℝ) = k ^ 4 := by
    rw [ell, Nat.cast_pow]
  have hsq : Real.log G.r ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by linarith) hlk 2
  have hkk : k ≤ k ^ 4 := le_self_pow₀ hk1 (by norm_num)
  have hk24 : k ^ 2 ≤ k ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
  have hL1 : 1 ≤ k ^ 4 := hk1.trans hkk
  have hv := visits_bounds G x
  have herr : ∀ H : ℝ, max (G.r - zdNorm x) 0 ≤ H →
      |G.U x - prof G.r (zdNorm x)| ≤ C0 * (1 + (H + k) * k ^ 2) := by
    intro H hH
    refine hprof.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC0.le)
    have h0 : 0 ≤ H := (le_max_right _ _).trans hH
    exact mul_le_mul (add_le_add hH hlk) hsq (sq_nonneg _) (by linarith)
  have hr0 : 0 < G.r := by linarith
  constructor
  · intro hh
    rw [hL] at hh ⊢
    have hh' := abs_le.1 hh
    have hP : prof G.r (zdNorm x) ≤ (k ^ 4) ^ 2 := by
      by_cases hle : zdNorm x ≤ G.r
      · have h1 := prof_sub_le hr0 (show G.r / 3 ≤ zdNorm x by linarith) hle le_rfl
        rw [prof_self _ hr0.ne', sub_self, sub_zero] at h1
        have h2 : (G.r - zdNorm x) ^ 2 ≤ (k ^ 4) ^ 2 := pow_le_pow_left₀ (by linarith) hh'.2 2
        have h3 : (G.r - zdNorm x) ^ 2 - (0 : ℝ) ^ 2 = (G.r - zdNorm x) ^ 2 := by ring
        linarith
      · rw [prof, if_neg hle]
        positivity
    have h1 := abs_le.1 (herr (k ^ 4) (max_le hh'.2 (by positivity)))
    have h2 : (k ^ 4 + k) * k ^ 2 ≤ 2 * (k ^ 4) ^ 2 := by
      have h3 : (k ^ 4 + k) * k ^ 2 ≤ (2 * k ^ 4) * k ^ 4 :=
        mul_le_mul (by linarith) hk24 (sq_nonneg _) (by positivity)
      have h4 : (2 * k ^ 4) * k ^ 4 = 2 * (k ^ 4) ^ 2 := by ring
      linarith
    have h5 : 1 ≤ (k ^ 4) ^ 2 := one_le_pow₀ hL1
    have h6 : C0 * (1 + (k ^ 4 + k) * k ^ 2) ≤ C0 * (3 * (k ^ 4) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0.le
    have h7 : (12 * C0 + 9) * (k ^ 4) ^ 2 = 12 * C0 * (k ^ 4) ^ 2 + 9 * (k ^ 4) ^ 2 := by ring
    have h8 : C0 * (3 * (k ^ 4) ^ 2) = 3 * C0 * (k ^ 4) ^ 2 := by ring
    linarith [hv.2, h1.2]
  · intro hh
    rw [hL] at hh
    set h := G.r - zdNorm x with hhdef
    have hh1 : 1 ≤ h := hL1.trans hh
    have hle : zdNorm x ≤ G.r := by linarith
    have ha : G.r / 3 ≤ zdNorm x := by linarith
    have hPu := prof_sub_le hr0 ha hle le_rfl
    have hPl := prof_sub_ge hr0 ha hle le_rfl
    rw [prof_self _ hr0.ne', sub_self, sub_zero, ← hhdef] at hPu hPl
    have h0sq : h ^ 2 - (0 : ℝ) ^ 2 = h ^ 2 := by ring
    rw [h0sq] at hPu hPl
    have h1 := abs_le.1 (herr h (max_le le_rfl (by linarith)))
    have hsmall : C0 * (1 + (h + k) * k ^ 2) ≤ h ^ 2 / 4 := by
      have h2 : 1 + (h + k) * k ^ 2 ≤ 3 * (h * k ^ 2) := by
        have h3 : 1 ≤ h * k ^ 2 := one_le_mul_of_one_le_of_one_le hh1 (one_le_pow₀ hk1)
        have h4 : k * k ^ 2 ≤ h * k ^ 2 := mul_le_mul_of_nonneg_right (hkk.trans hh) (sq_nonneg _)
        have h5 : (h + k) * k ^ 2 = h * k ^ 2 + k * k ^ 2 := by ring
        linarith
      have h6 : 12 * C0 * k ^ 2 ≤ h := by
        have h7 : 12 * C0 * k ^ 2 ≤ k ^ 2 * k ^ 2 :=
          mul_le_mul_of_nonneg_right (hkC.trans (le_self_pow₀ hk1 (by norm_num))) (sq_nonneg _)
        have h8 : k ^ 2 * k ^ 2 = k ^ 4 := by ring
        linarith
      have h9 := mul_le_mul_of_nonneg_left h2 hC0.le
      have h10 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ h by linarith)
      have h11 : C0 * (3 * (h * k ^ 2)) = h * (12 * C0 * k ^ 2) / 4 := by ring
      have h12 : h * h = h ^ 2 := by ring
      linarith
    have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh1
    have h13 : (12 * C0 + 9) * h ^ 2 = 12 * C0 * h ^ 2 + 9 * h ^ 2 := by ring
    have h14 : 0 ≤ 12 * C0 * h ^ 2 := by positivity
    constructor
    · rw [one_mul]
      linarith [hv.1, h1.1]
    · linarith [hv.2, h1.2]

theorem interior_of (hG : CoarseGradient) : Interior := by
  intro c hc
  obtain ⟨C0, rG, hC0, hgrad⟩ := hG
  have hlarge : ∀ᶠ r : ℝ in atTop, rG ≤ r ∧ 6 ≤ r ∧
      (⌈Real.log r⌉₊ : ℝ) ^ 80 ≤ min (c / 2) (1 / 36) * r := by
    filter_upwards [eventually_ge_atTop rG, eventually_ge_atTop 6,
      eventually_ceil_log (min (c / 2) (1 / 36)) (lt_min (half_pos hc) (by norm_num))] with r h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hlarge
  refine ⟨C0, r₀, hC0, fun G hr x w hx1 hx2 hw hdir hdepth => ?_⟩
  obtain ⟨hrG, hr6, hlog⟩ := hr₀ G.r hr
  set k : ℝ := (⌈Real.log G.r⌉₊ : ℝ) with hk
  have hL : (ell G.r : ℝ) = k ^ 4 := by
    rw [ell, Nat.cast_pow]
  rw [hL] at hw
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hr0 : 0 < G.r := by linarith
  -- the length of the shift is small
  have hk80 : ((k ^ 4) ^ 10) ^ 2 ≤ min (c / 2) (1 / 36) * G.r := by
    have e : ((k ^ 4) ^ 10) ^ 2 = k ^ 80 := by ring
    rw [e]
    exact hlog
  have hw0 : 0 ≤ zdNorm w := by
    rw [← norm_toC_eq]
    exact norm_nonneg _
  have hw2 : zdNorm w ^ 2 ≤ min (c / 2) (1 / 36) * G.r := (pow_le_pow_left₀ hw0 hw 2).trans hk80
  have hwc : zdNorm w ^ 2 ≤ c / 2 * G.r := hw2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le)
  have hw6 : zdNorm w ≤ G.r / 6 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have h1 := hw2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr0.le)
    have h2 : G.r * 1 ≤ G.r * G.r := mul_le_mul_of_nonneg_left (by linarith) hr0.le
    have h3 : (G.r / 6) ^ 2 = G.r * G.r / 36 := by ring
    linarith
  have hx0 : 0 < zdNorm x := by linarith
  have htri : zdNorm x - zdNorm w ≤ zdNorm (x - w) := by
    rw [← norm_toC_eq, ← norm_toC_eq, ← norm_toC_eq, toC_sub]
    exact norm_sub_norm_le _ _
  have hsq : zdNorm (x - w) ^ 2
      = zdNorm x ^ 2 - 2 * Inner.inner ℝ (toC x) (toC w) + zdNorm w ^ 2 := by
    rw [← norm_toC_eq, ← norm_toC_eq, ← norm_toC_eq, toC_sub]
    exact norm_sub_sq_real _ _
  have hdrop : zdNorm (x - w) ≤ zdNorm x - c / 2 := by
    set a := zdNorm x with ha
    set t := Inner.inner ℝ (toC x) (toC w) / a with ht
    set e := zdNorm w ^ 2 / (2 * a) with he
    have htc : c ≤ t := by
      rw [ht, le_div_iff₀ hx0]
      exact hdir
    have hec : e ≤ c / 2 := by
      rw [he, div_le_iff₀ (by positivity)]
      have h1 : c / 2 * G.r ≤ c / 2 * (2 * a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact hwc.trans h1
    have hte : 0 ≤ a - t + e := by
      have h1 : t ≤ zdNorm w := by
        rw [ht, div_le_iff₀ hx0, ha, ← norm_toC_eq, ← norm_toC_eq, mul_comm]
        exact real_inner_le_norm _ _
      have h2 : 0 ≤ e := by positivity
      linarith
    have h1 : zdNorm (x - w) ≤ a - t + e := by
      refine le_of_sq_le_sq ?_ hte
      have h2 : (a - t + e) ^ 2 = a ^ 2 - 2 * (t * a) + 2 * (e * a) + (t - e) ^ 2 := by ring
      have h3 : t * a = Inner.inner ℝ (toC x) (toC w) := by
        rw [ht, div_mul_cancel₀ _ hx0.ne']
      have h4 : 2 * (e * a) = zdNorm w ^ 2 := by
        rw [he]
        field_simp
      rw [hsq, h2, h3, h4]
      linarith [sq_nonneg (t - e)]
    linarith
  have hlow : G.r / 3 ≤ zdNorm (x - w) := by linarith
  have hhigh : zdNorm (x - w) ≤ G.r := by linarith
  have hprof := prof_sub_ge hr0 hlow (show zdNorm (x - w) ≤ zdNorm x by linarith) (by linarith)
  have hprof' : c / 2 * (G.r - zdNorm x) ≤ prof G.r (zdNorm (x - w)) - prof G.r (zdNorm x) := by
    set d := zdNorm x - zdNorm (x - w) with hd
    set h := G.r - zdNorm x with hh
    have e : G.r - zdNorm (x - w) = h + d := by
      rw [hh, hd]
      ring
    rw [e] at hprof
    have h1 : ((h + d) ^ 2 - h ^ 2) / 2 = h * d + d ^ 2 / 2 := by ring
    have h2 : h * (c / 2) ≤ h * d := mul_le_mul_of_nonneg_left (by linarith) hdepth.le
    linarith [sq_nonneg d]
  have h := (hgrad G hrG).1 (x - w) x hlow (by linarith) (by linarith) hx2
  have e : zdNorm (x - w - x) = zdNorm w := by
    rw [← norm_toC_eq, ← norm_toC_eq, toC_sub, toC_sub, show toC x - toC w - toC x = -toC w by ring,
      norm_neg]
  rw [e] at h
  have h' := abs_le.1 h
  linarith [h'.1]

theorem sizes_of (_hS : ShapeLog) (hG : CoarseGradient) : SizeBound ∧ Interior :=
  ⟨size_of hG, interior_of hG⟩

end AlignedRotor.FourSectors
