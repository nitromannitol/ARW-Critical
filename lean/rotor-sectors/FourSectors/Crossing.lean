import FourSectors.CrossingParts

/-!
The four lemmas inside `Crossing`: a limit direction of the violations, the depth of a violation near that direction,
a path that leaves a cone about it near the circle, and the crossing of the rectangle by that path.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace CrossingProofs

private lemma norm_toC_eq (y : Z2) : ‖toC y‖ = zdNorm y := by
  rw [zdNorm, ← Real.sqrt_sq (norm_nonneg (toC y)), Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
  simp only [toC]; ring_nf

private lemma toC_add (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

private lemma norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  have h : ‖toC (step d)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; fin_cases d <;> simp [toC, step]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

private lemma abs_inner_step (w : ℂ) (hw : ‖w‖ = 1) (d : Fin 4) : |Inner.inner ℝ w (toC (step d))| ≤ 1 := by
  have h := abs_real_inner_le_norm w (toC (step d))
  rwa [hw, norm_toC_step, one_mul] at h

private lemma one_le_ell {r : ℝ} (hr : Real.exp 1 ≤ r) : (1 : ℝ) ≤ ell r := by
  have h1 : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hr)]; exact hr
  have h2 : (1 : ℝ) ≤ ⌈Real.log r⌉₊ := h1.trans (Nat.le_ceil _)
  rw [ell, Nat.cast_pow]; exact one_le_pow₀ h2

private lemma log_pow_le_ell {r : ℝ} (hr : 0 ≤ Real.log r) : Real.log r ^ 4 ≤ ell r := by
  rw [ell, Nat.cast_pow]; exact pow_le_pow_left₀ hr (Nat.le_ceil _) 4

private lemma ell_le_eventually : ∀ᶠ r : ℝ in atTop, (ell r : ℝ) ≤ r / 4 ∧ 1 ≤ (ell r : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 4)).def (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with r hr he
  have hr0 : 0 < r := (Real.exp_pos 1).trans_le he
  have h1 : 1 ≤ Real.log r := by rw [Real.le_log_iff_exp_le hr0]; exact he
  refine ⟨?_, one_le_ell he⟩
  rw [Real.norm_of_nonneg (by positivity), id_eq, Real.norm_of_nonneg hr0.le] at hr
  have h2 : (⌈Real.log r⌉₊ : ℝ) ≤ 2 * Real.log r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log r by linarith)
    linarith
  calc (ell r : ℝ) = (⌈Real.log r⌉₊ : ℝ) ^ 4 := by rw [ell, Nat.cast_pow]
    _ ≤ (2 * Real.log r) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 4
    _ = 16 * Real.log r ^ 4 := by ring
    _ ≤ r / 4 := by linarith

private lemma sq_coords {ν : ℂ} (hν : ‖ν‖ = 1) (y : Z2) :
    zdNorm y ^ 2 = Inner.inner ℝ ν (toC y) ^ 2 + Inner.inner ℝ (Complex.I * ν) (toC y) ^ 2 := by
  have h1 : ν.re * ν.re + ν.im * ν.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hν, one_pow]
  rw [← norm_toC_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im]
  linear_combination -((toC y).re * (toC y).re + (toC y).im * (toC y).im) * h1

private lemma chain_of_reflTransGen {R : Z2 → Z2 → Prop} {a b : Z2} (h : Relation.ReflTransGen R a b) :
    ∃ (n : ℕ) (q : ℕ → Z2), q 0 = a ∧ q n = b ∧ ∀ k < n, R (q k) (q (k + 1)) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | @head a c hac _ ih =>
    obtain ⟨n, q, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun k => Nat.casesOn k a q, rfl, hn, fun k hk => ?_⟩
    cases k with
    | zero => show R a (q 0); rw [h0]; exact hac
    | succ k => exact hs k (by omega)

end CrossingProofs

open CrossingProofs

theorem limitDirection_holds : LimitDirection := by
  intro v η _ hnot
  have h : ∀ n : ℕ, ∃ G : Agg, max (n : ℝ) 1 ≤ G.r ∧ ∃ x : Z2, G.r / 2 ≤ zdNorm x ∧
      η * zdNorm x ≤ Inner.inner ℝ (toC x) (toC v) ∧ x ∈ Dset G v := by
    intro n
    by_contra hc
    exact hnot ⟨max (n : ℝ) 1, fun G hG x hx hxv => le_of_not_gt fun hlt => hc ⟨G, hG, x, hx, hxv, hlt⟩⟩
  choose G hG x hxr hxv hxD using h
  have hx0 : ∀ n, 0 < zdNorm (x n) := fun n => by
    have h1 : (1 : ℝ) ≤ (G n).r := (le_max_right _ _).trans (hG n)
    linarith [hxr n]
  set u : ℕ → ℂ := fun n => (zdNorm (x n))⁻¹ • toC (x n) with hu
  have hmem : ∀ n, u n ∈ Metric.sphere (0 : ℂ) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm, hu]
    simp only [norm_smul, norm_inv, Real.norm_of_nonneg (hx0 n).le, norm_toC_eq]
    exact inv_mul_cancel₀ (hx0 n).ne'
  obtain ⟨ξ, hξ, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hmem
  refine ⟨ξ, mem_sphere_zero_iff_norm.1 hξ, ?_, fun ε hε r₀ => ?_⟩
  · have ht : Tendsto (fun k => Inner.inner ℝ (u (φ k)) (toC v)) atTop (nhds (Inner.inner ℝ ξ (toC v))) :=
      hlim.inner tendsto_const_nhds
    refine ge_of_tendsto' ht fun k => ?_
    simp only [hu, real_inner_smul_left]
    rw [inv_mul_eq_div, le_div_iff₀ (hx0 _)]
    exact hxv _
  · have h1 : ∀ᶠ k in atTop, dist (u (φ k)) ξ < ε := Metric.tendsto_nhds.1 hlim ε hε
    have h2 : ∀ᶠ k : ℕ in atTop, r₀ ≤ (k : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop r₀
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    have hk3 : r₀ ≤ (G (φ k)).r :=
      hk2.trans ((Nat.cast_le.2 hφ.le_apply).trans ((le_max_left _ _).trans (hG _)))
    refine ⟨G (φ k), hk3, x (φ k), hxD _, hxr _, ?_⟩
    have he : toC (x (φ k)) - (zdNorm (x (φ k)) : ℂ) * ξ = zdNorm (x (φ k)) • (u (φ k) - ξ) := by
      rw [smul_sub, hu]
      dsimp only
      rw [smul_inv_smul₀ (hx0 _).ne', Complex.real_smul]
    rw [he, norm_smul, Real.norm_of_nonneg (hx0 _).le, mul_comm ε, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hk1.le (hx0 _).le

theorem arcDepth_of (hS : ShapeLog) (hI : Interior) : ArcDepth := by
  intro v c hc
  obtain ⟨C₁, r₁, _, _, hshape⟩ := hS
  obtain ⟨C₂, r₂, hC₂, hint⟩ := hI c hc
  set V : ℝ := zdNorm v with hV
  have hV0 : 0 ≤ V := by rw [hV, ← norm_toC_eq]; exact norm_nonneg _
  set M : ℝ := max 1 (max C₁ (max V (2 * (2 + C₂ * (1 + V)) / c))) with hM
  refine ⟨max r₁ (max r₂ (Real.exp M)), fun G hG y hy hyr hyv => ?_⟩
  have h1 : r₁ ≤ G.r := (le_max_left _ _).trans hG
  have h2 : r₂ ≤ G.r := (le_max_left _ _).trans ((le_max_right _ _).trans hG)
  have h3 : Real.exp M ≤ G.r := (le_max_right _ _).trans ((le_max_right _ _).trans hG)
  have hr0 : 0 < G.r := (Real.exp_pos _).trans_le h3
  set l : ℝ := Real.log G.r with hl
  have hMl : M ≤ l := by rw [hl, Real.le_log_iff_exp_le hr0]; exact h3
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hMl
  have hlC : C₁ ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hMl)
  have hlV : V ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMl))
  have hlc : 2 * (2 + C₂ * (1 + V)) / c ≤ l :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hMl))
  have hl4 : l ^ 4 ≤ (ell G.r : ℝ) := log_pow_le_ell (by linarith)
  have hll : l ≤ l ^ 4 := le_self_pow₀ hl1 (by norm_num)
  have hL1 : (1 : ℝ) ≤ ell G.r := (hl1.trans hll).trans hl4
  by_contra hcon
  rw [not_le] at hcon
  have hlt : visits G (y - v) < visits G y := hy
  rcases lt_abs.1 hcon with hin | hout
  · have hVL : zdNorm v ≤ (ell G.r : ℝ) ^ 10 :=
      (hlV.trans (hll.trans hl4)).trans (le_self_pow₀ hL1 (by norm_num))
    have hy2 : zdNorm y ≤ 2 * G.r := by linarith
    have h := hint G h2 y v hyr hy2 hVL hyv (by linarith)
    rw [← hl, ← hV] at h
    have hl2 : l ≤ l ^ 2 := le_self_pow₀ hl1 (by norm_num)
    have hk : 2 + C₂ * (1 + V) ≤ c * l ^ 2 / 2 := by
      rw [div_le_iff₀ hc] at hlc
      nlinarith [mul_le_mul_of_nonneg_left hl2 hc.le]
    have hbig : 1 < c / 2 * (G.r - zdNorm y) - C₂ * (1 + V * l ^ 2) := by
      have e1 : (2 + C₂ * (1 + V)) * l ^ 2 ≤ c * l ^ 2 / 2 * l ^ 2 := by gcongr
      have e2 : c / 2 * l ^ 4 ≤ c / 2 * (G.r - zdNorm y) :=
        mul_le_mul_of_nonneg_left (hl4.trans hin.le) (by positivity)
      have e3 : (1 : ℝ) ≤ l ^ 2 := one_le_pow₀ hl1
      nlinarith [mul_le_mul_of_nonneg_left e3 hC₂.le]
    have hU : 1 < G.U (y - v) - G.U y := hbig.trans_le h
    have hv4 : G.v y + 4 < G.v (y - v) := by
      have : (G.v y : ℝ) + 4 < (G.v (y - v) : ℝ) := by
        simp only [Agg.U] at hU; linarith
      exact_mod_cast this
    have e1 : G.v (y - v) ≤ visits G (y - v) := Nat.le_add_right _ _
    have e2 : visits G y ≤ G.v y + 1 := by
      unfold visits
      exact Nat.add_le_add_left (Set.indicator_le_self' (fun _ _ => Nat.zero_le _) y) _
    omega
  · have hyA : y ∉ G.A := by
      intro hyA
      have h : zdNorm y < G.r + C₁ * l := (hshape G h1).2 hyA
      have e1 : C₁ * l ≤ l * l := by gcongr
      have e2 : l * l ≤ l ^ 4 := by
        rw [← sq]; exact pow_le_pow_right₀ hl1 (by norm_num)
      linarith
    have hv0 : G.v y = 0 := by
      by_contra h
      exact hyA (Deviation.mem_of_pos G y (Nat.pos_of_ne_zero h))
    have : visits G y = 0 := by simp [visits, hv0, hyA]
    omega

theorem exitPaths_of (hA : ArcDepth) (hC : CutLemma) : ExitPaths := by
  intro v ξ δ c hξ hδ hδ6 hc hcone
  obtain ⟨r₁, hdepth⟩ := hA v c hc
  obtain ⟨r₂, hell⟩ := eventually_atTop.1 ell_le_eventually
  refine ⟨max r₁ (max r₂ 8), fun G hG x hx hxr hxc => ?_⟩
  have h1 : r₁ ≤ G.r := (le_max_left _ _).trans hG
  have h2 : r₂ ≤ G.r := (le_max_left _ _).trans ((le_max_right _ _).trans hG)
  have h8 : (8 : ℝ) ≤ G.r := (le_max_right _ _).trans ((le_max_right _ _).trans hG)
  have hL := (hell _ h2).1
  obtain ⟨n, p, hp0, hpn, hstep⟩ := chain_of_reflTransGen ((hC G v).2 x hx)
  classical
  have hbad : ∃ k, ¬ InCone ξ δ (p k) ∨ zdNorm (p k) < G.r / 2 := by
    refine ⟨n, Or.inr ?_⟩
    have : zdNorm (0 : Z2) = 0 := by
      rw [← norm_toC_eq, norm_eq_zero]; apply Complex.ext <;> simp [toC]
    rw [hpn, this]; linarith
  set m : ℕ := Nat.find hbad with hm
  have hmn : m ≤ n := by
    refine Nat.find_min' hbad (Or.inr ?_)
    have : zdNorm (0 : Z2) = 0 := by
      rw [← norm_toC_eq, norm_eq_zero]; apply Complex.ext <;> simp [toC]
    rw [hpn, this]; linarith
  have hgood : ∀ k < m, InCone ξ δ (p k) ∧ G.r / 2 ≤ zdNorm (p k) := by
    intro k hk
    have := Nat.find_min hbad hk
    rw [not_or, not_not, not_lt] at this
    exact this
  have hm0 : m ≠ 0 := by
    intro h
    have := Nat.find_spec hbad
    rw [← hm, h, hp0] at this
    rcases this with h | h
    · exact h hxc
    · linarith
  have hmem : ∀ k ≤ m, p k ∈ Dset G v := by
    intro k hk
    cases k with
    | zero => rw [hp0]; exact hx
    | succ k => exact (hstep k (by omega)).1
  have hnear : ∀ k < m, |G.r - zdNorm (p k)| ≤ (ell G.r : ℝ) := fun k hk =>
    hdepth G h1 (p k) (hmem k hk.le) (hgood k hk).2 (hcone _ (hgood k hk).1)
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hjm : j < m := by omega
  obtain ⟨d, hd⟩ := (hstep j (by omega)).2
  rw [← hj] at hd
  have hjr : 3 / 4 * G.r ≤ zdNorm (p j) := by
    have := (abs_le.1 (hnear j hjm)).2
    linarith
  have hfar : G.r / 2 ≤ zdNorm (p m) := by
    have h : ‖toC (p j)‖ ≤ ‖toC (p m)‖ + ‖toC (step d)‖ := by
      have e : toC (p j) = toC (p m) - toC (step d) := by rw [hd, toC_add, add_sub_cancel_right]
      rw [e]; exact norm_sub_le _ _
    rw [norm_toC_step, norm_toC_eq, norm_toC_eq] at h
    linarith
  have hcos : (3 : ℝ) / 4 ≤ Real.cos δ := by
    have h6 : (3 : ℝ) / 4 ≤ Real.cos (Real.pi / 6) := by
      rw [Real.cos_pi_div_six]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    have := Real.pi_pos
    exact h6.trans (Real.cos_le_cos_of_nonneg_of_le_pi hδ.le (by linarith) hδ6)
  have hpos : 0 ≤ Inner.inner ℝ ξ (toC (p m)) := by
    rw [hd, toC_add, inner_add_right]
    have e1 : 3 / 4 * (3 / 4 * G.r) ≤ Real.cos δ * zdNorm (p j) :=
      mul_le_mul hcos hjr (by linarith) (le_trans (by norm_num) hcos)
    have e2 : Real.cos δ * zdNorm (p j) ≤ Inner.inner ℝ ξ (toC (p j)) := (hgood j hjm).1
    have e3 := (abs_le.1 (abs_inner_step ξ hξ d)).1
    linarith
  have hout : ¬ InCone ξ δ (p m) := by
    rcases Nat.find_spec hbad with h | h
    · exact h
    · rw [← hm] at h; linarith
  exact ⟨m, p, ⟨hp0, fun k hk => (hstep k (by omega)).2, hmem, fun k hk => (hgood k hk).1, hnear, hfar, hpos, hout⟩⟩

theorem crossFromPath_holds : CrossFromPath := by
  intro a ha
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1
    (ell_le_eventually.and (eventually_ge_atTop (max 25 ((3 / a) ^ 2))))
  refine ⟨r₀, fun G v x ξ ν δ s m q hG hq hxr hν hs hcone hx hqm => ?_⟩
  obtain ⟨⟨hL, hL1⟩, hbig⟩ := hr₀ _ hG
  have h25 : (25 : ℝ) ≤ G.r := (le_max_left _ _).trans hbig
  have hr0 : 0 ≤ G.r := by linarith
  set R : ℝ := Real.sqrt G.r with hR
  have hRsq : R ^ 2 = G.r := Real.sq_sqrt hr0
  have hR5 : 5 ≤ R := by rw [hR]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hRa : 3 ≤ a * R := by
    have : 3 / a ≤ R := by rw [hR]; exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hbig)
    rwa [div_le_iff₀' ha] at this
  have hgap : R / 2 + 1 ≤ a * (G.r / 2) := by
    have h := mul_le_mul_of_nonneg_right hRa (show 0 ≤ R by linarith)
    rw [show a * R * R = a * G.r by rw [← hRsq]; ring] at h
    linarith
  intro τ hτ
  rw [← hR] at hτ
  set t : ℕ → ℝ := fun k => s * Inner.inner ℝ (Complex.I * ν) (toC (q k)) with ht
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hsτ : |s * τ| ≤ R / 2 := by rw [abs_mul, hs1, one_mul]; exact hτ
  have hIν : ‖Complex.I * ν‖ = 1 := by rw [norm_mul, Complex.norm_I, hν, one_mul]
  have htstep : ∀ k < m, t (k + 1) ≤ t k + 1 := by
    intro k hk
    obtain ⟨d, hd⟩ := hq.next k hk
    have h : |s * Inner.inner ℝ (Complex.I * ν) (toC (step d))| ≤ 1 := by
      rw [abs_mul, hs1, one_mul]; exact abs_inner_step _ hIν d
    have e : t (k + 1) = t k + s * Inner.inner ℝ (Complex.I * ν) (toC (step d)) := by
      simp only [ht]; rw [hd, toC_add, inner_add_right, mul_add]
    have := (abs_le.1 h).2
    linarith
  have ht0 : t 0 < s * τ := by
    have h1 : t 0 ≤ -(a * zdNorm x) := by simp only [ht]; rw [hq.start]; exact hx
    have h2 : a * (G.r / 2) ≤ a * zdNorm x := mul_le_mul_of_nonneg_left hxr ha.le
    have h3 := (abs_le.1 hsτ).1
    linarith
  have htm : s * τ < t m := by
    have h2 : a * (G.r / 2) ≤ a * zdNorm (q m) := mul_le_mul_of_nonneg_left hq.exit_far ha.le
    have h3 := (abs_le.1 hsτ).2
    have h4 : a * zdNorm (q m) ≤ t m := hqm
    linarith
  classical
  have hex : ∃ k, s * τ < t k := ⟨m, htm⟩
  have hfm : Nat.find hex ≤ m := Nat.find_min' hex htm
  have hf0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf0
  have hkm : k < m := by omega
  have hlo : t k ≤ s * τ := le_of_not_gt (Nat.find_min hex (by omega))
  have hhi : s * τ < t (k + 1) := by
    have := Nat.find_spec hex
    rwa [hk] at this
  have hclose : |Inner.inner ℝ (Complex.I * ν) (toC (q k)) - τ| ≤ 1 := by
    have h : |t k - s * τ| ≤ 1 := by
      have := htstep k hkm
      rw [abs_le]; constructor <;> linarith
    simp only [ht] at h
    rwa [← mul_sub, abs_mul, hs1, one_mul] at h
  refine ⟨q k, hq.mem k hkm.le, ?_, hclose⟩
  set N : ℝ := zdNorm (q k) with hN
  set P : ℝ := Inner.inner ℝ ν (toC (q k)) with hP
  set Q : ℝ := Inner.inner ℝ (Complex.I * ν) (toC (q k)) with hQ
  have hNP : N ^ 2 = P ^ 2 + Q ^ 2 := sq_coords hν _
  have hnear := abs_le.1 (hq.near k hkm)
  rw [← hN] at hnear
  have hP2 : N / 2 ≤ P := hcone _ (hq.cone k hkm)
  have hQR : |Q| ≤ R / 2 + 1 := by
    have h := abs_sub_abs_le_abs_sub Q τ
    linarith
  have hQ2 : Q ^ 2 ≤ G.r / 2 := by
    have h : Q ^ 2 ≤ (R / 2 + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hQR 2
    nlinarith
  have hN34 : 3 / 4 * G.r ≤ N := by linarith [hnear.2]
  have hPN : P ≤ N := le_of_sq_le_sq (by linarith [sq_nonneg Q]) (by linarith)
  have hdiff : N - P ≤ 1 := by
    have h1 : (N - P) * (N + P) ≤ 1 * (N + P) := by
      have e : (N - P) * (N + P) = Q ^ 2 := by linear_combination hNP
      rw [e, one_mul]; linarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  rw [abs_le]
  constructor <;> linarith [hnear.1, hnear.2]

end AlignedRotor.FourSectors
