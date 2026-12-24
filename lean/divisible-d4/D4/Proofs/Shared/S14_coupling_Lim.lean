import D4.Proofs.Shared.S14_coupling_Cov

/-!
# Limits of the lattice covariances
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {χ : 𝓢(ℝ, ℝ)} {B C : ℝ} {Nk : ℕ → ℝ}

lemma S14_coupling_cellnorm (N : ℝ) (a : E4) : ‖toE (cell N a) - N • a‖ ≤ 2 := by
  have h : ∀ i : Fin 4, ‖(toE (cell N a) - N • a) i‖ ^ 2 ≤ 1 := by
    intro i
    have e : (toE (cell N a) - N • a) i = (⌊N * a i⌋ : ℝ) - N * a i := by
      simp [toE, cell]
    have h1 := Int.floor_le (N * a i)
    have h2 := Int.lt_floor_add_one (N * a i)
    rw [e, Real.norm_eq_abs, sq_abs]
    nlinarith
  rw [EuclideanSpace.norm_eq]
  have : ∑ i : Fin 4, ‖(toE (cell N a) - N • a) i‖ ^ 2 ≤ 2 ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => h i).trans ?_
    norm_num
  exact (Real.sqrt_le_sqrt this).trans (Real.sqrt_sq (by norm_num)).le

lemma S14_coupling_cell (hN : Tendsto Nk atTop atTop) (a : E4) :
    Tendsto (fun k => (Nk k)⁻¹ • toE (cell (Nk k) a)) atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun k => 2 * (Nk k)⁻¹) atTop (𝓝 0) := by
    simpa using hN.inv_tendsto_atTop.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have e : (Nk k)⁻¹ • toE (cell (Nk k) a) - a
      = (Nk k)⁻¹ • (toE (cell (Nk k) a) - Nk k • a) := by
    rw [smul_sub, inv_smul_smul₀ hk.ne']
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), mul_comm]
  exact mul_le_mul_of_nonneg_right (S14_coupling_cellnorm _ _) (inv_pos.2 hk).le

lemma S14_coupling_toE_sub (x y : Z4) : toE (x - y) = toE x - toE y := by
  unfold toE
  ext i
  simp

/-- The kernel at time `N u` and at sites of order `N` tends to `κ(w / u)`. -/
lemma S14_coupling_Klim (K : S14_coupling_K χ B C) (hN : Tendsto Nk atTop atTop)
    {z : ℕ → Z4} {w : E4} (hz : Tendsto (fun k => (Nk k)⁻¹ • toE (z k)) atTop (𝓝 w))
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun k => Klat χ (Nk k * u) (z k)) atTop (𝓝 (kappa χ (u⁻¹ • w))) := by
  have hNu : Tendsto (fun k => Nk k * u) atTop atTop := hN.atTop_mul_const hu
  have h1 : Tendsto (fun k => kappa χ (u⁻¹ • ((Nk k)⁻¹ • toE (z k)))) atTop
      (𝓝 (kappa χ (u⁻¹ • w))) := (K.kcont.tendsto _).comp (hz.const_smul u⁻¹)
  have h2 : Tendsto (fun k => Klat χ (Nk k * u) (z k)
      - kappa χ (u⁻¹ • ((Nk k)⁻¹ • toE (z k)))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun k => C / (Nk k * u) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hNu)
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hNu.eventually_ge_atTop 1] with k hk
    have e : u⁻¹ • ((Nk k)⁻¹ • toE (z k)) = (Nk k * u)⁻¹ • toE (z k) := by
      rw [smul_smul, mul_inv_rev]
    rw [e, Real.norm_eq_abs]
    exact K.near _ hk _
  simpa using h2.add h1

/-- `∫_1^∞ (1 - κ(w / u)) du/u`. -/
noncomputable def S14_coupling_J (χ : 𝓢(ℝ, ℝ)) (w : E4) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), (1 - kappa χ (u⁻¹ • w)) / u

lemma S14_coupling_Tlim (K : S14_coupling_K χ B C) (hN : Tendsto Nk atTop atTop)
    {z : ℕ → Z4} {w : E4} (hz : Tendsto (fun k => (Nk k)⁻¹ • toE (z k)) atTop (𝓝 w)) :
    Tendsto (fun k => S14_coupling_T χ (Nk k) (z k)) atTop (𝓝 (S14_coupling_J χ w)) ∧
      IntegrableOn (fun u => (1 - kappa χ (u⁻¹ • w)) / u) (Set.Ioi 1) := by
  have C0 := K.C0
  set M := C * (‖w‖ + 1) ^ 2 with hM
  set F : ℕ → ℝ → ℝ := fun k u => (Klat χ (Nk k * u) 0 - Klat χ (Nk k * u) (z k)) / u with hF
  have hbound : Integrable (fun u : ℝ => M * u ^ (-3 : ℝ)) (volume.restrict (Set.Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul M
  have hmeas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi 1)) := fun k =>
    ((((K.meas 0).comp (measurable_const_mul (Nk k))).sub
      ((K.meas (z k)).comp (measurable_const_mul (Nk k)))).div measurable_id).aestronglyMeasurable
  have hev : ∀ᶠ k in atTop, 1 ≤ Nk k ∧ ‖(Nk k)⁻¹ • toE (z k)‖ ≤ ‖w‖ + 1 := by
    refine (hN.eventually_ge_atTop 1).and ?_
    exact hz.norm.eventually (eventually_le_nhds (by linarith))
  have hdom : ∀ᶠ k in atTop, ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ‖F k u‖ ≤ M * u ^ (-3 : ℝ) := by
    filter_upwards [hev] with k hk
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 1 < u) => ?_)
    have upos : 0 < u := one_pos.trans hu
    have Npos : 0 < Nk k := one_pos.trans_le hk.1
    have t1 : 1 ≤ Nk k * u := one_le_mul_of_one_le_of_one_le hk.1 hu.le
    have d := K.diff _ t1 (z k)
    have hz1 : ‖toE (z k)‖ ≤ (‖w‖ + 1) * Nk k := by
      have := hk.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 Npos), inv_mul_eq_div,
        div_le_iff₀ Npos] at this
      exact this
    have h1 : C * ‖toE (z k)‖ ^ 2 / (Nk k * u) ^ 2 ≤ M / u ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : ‖toE (z k)‖ ^ 2 ≤ ((‖w‖ + 1) * Nk k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hz1 2
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 C0) (sq_nonneg u)
      refine h3.trans_eq ?_
      rw [hM]; ring
    have e : M * u ^ (-3 : ℝ) = M / u ^ 2 / u := by
      rw [Real.rpow_neg upos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [e, hF]
    simp only
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg d.1, abs_of_pos upos]
    exact div_le_div_of_nonneg_right (d.2.trans h1) upos.le
  have hlim : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      Tendsto (fun k => F k u) atTop (𝓝 ((1 - kappa χ (u⁻¹ • w)) / u)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 1 < u) => ?_)
    have upos : 0 < u := one_pos.trans hu
    have h0 : Tendsto (fun k => (Nk k)⁻¹ • toE (0 : Z4)) atTop (𝓝 (0 : E4)) := by
      have : toE (0 : Z4) = 0 := by unfold toE; ext i; simp
      simp [this]
    have a := S14_coupling_Klim K hN h0 upos
    rw [smul_zero, K.k0] at a
    exact (a.sub (S14_coupling_Klim K hN hz upos)).div_const u
  refine ⟨?_, ?_⟩
  · have h := tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hmeas) hdom hbound hlim
    refine h.congr' ?_
    filter_upwards [hev] with k hk
    have Npos : 0 < Nk k := one_pos.trans_le hk.1
    have h1 := integral_comp_mul_left_Ioi
      (fun t => (Klat χ t 0 - Klat χ t (z k)) / t) (1 : ℝ) Npos
    rw [mul_one, smul_eq_mul] at h1
    have e : (fun u => F k u) = fun u => Nk k
        * ((Klat χ (Nk k * u) 0 - Klat χ (Nk k * u) (z k)) / (Nk k * u)) := by
      funext u
      simp only [hF]
      rw [← mul_div_assoc, mul_div_mul_left _ _ Npos.ne']
    change ∫ u in Set.Ioi (1 : ℝ), F k u = _
    rw [e, integral_const_mul, h1, mul_inv_cancel_left₀ Npos.ne']
    rfl
  · refine Integrable.mono' hbound ?_ ?_
    · exact aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
    · have hall : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)), ∀ᶠ k in atTop,
          ‖F k u‖ ≤ M * u ^ (-3 : ℝ) := by
        obtain ⟨k0, hk0⟩ := eventually_atTop.1 hdom
        have := (ae_all_iff (μ := volume.restrict (Set.Ioi 1))
          (p := fun u k => k0 ≤ k → ‖F k u‖ ≤ M * u ^ (-3 : ℝ))).2 fun k => by
            by_cases hk : k0 ≤ k
            · exact (hk0 k hk).mono fun u hu _ => hu
            · exact ae_of_all _ fun u h => absurd h hk
        exact this.mono fun u hu => eventually_atTop.2 ⟨k0, fun k hk => hu k hk⟩
      filter_upwards [hlim, hall] with u h1 h2
      exact le_of_tendsto h1.norm h2

/-- The covariance of `F_N` tends to that of the pinned field. -/
lemma S14_coupling_covF_lim (K : S14_coupling_K χ B C) (hN : Tendsto Nk atTop atTop)
    (a b : E4) :
    Tendsto (fun k => covF χ (Nk k) (cell (Nk k) a) (cell (Nk k) b)) atTop
      (𝓝 (pinnedCov χ a b)) := by
  have ha := S14_coupling_cell hN a
  have hb := S14_coupling_cell hN b
  have hab : Tendsto (fun k => (Nk k)⁻¹ • toE (cell (Nk k) a - cell (Nk k) b)) atTop
      (𝓝 (a - b)) := by
    simpa [S14_coupling_toE_sub, smul_sub] using ha.sub hb
  have A := S14_coupling_Tlim K hN ha
  have B' := S14_coupling_Tlim K hN hb
  have D := S14_coupling_Tlim K hN hab
  have lim := (A.1.add B'.1).sub D.1
  have e : pinnedCov χ a b
      = S14_coupling_J χ a + S14_coupling_J χ b - S14_coupling_J χ (a - b) := by
    have i12 : IntegrableOn (fun u => (1 - kappa χ (u⁻¹ • a)) / u
        + (1 - kappa χ (u⁻¹ • b)) / u) (Set.Ioi 1) := A.2.add B'.2
    unfold pinnedCov S14_coupling_J
    rw [← integral_add A.2 B'.2, ← integral_sub i12 D.2]
    congr 1
    funext u
    ring
  rw [e]
  refine lim.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 1] with k hk
  rw [S14_coupling_covF K hk]

/-- The covariance of `h` tends to that of the scale field. -/
lemma S14_coupling_covH_lim (K : S14_coupling_K χ B C) (hN : Tendsto Nk atTop atTop)
    {z : ℕ → Z4} {w : E4} (hz : Tendsto (fun k => (Nk k)⁻¹ • toE (z k)) atTop (𝓝 w))
    {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun k => ∫ t in Set.Ioc (tau χ (Vsc χ (Nk k) - μ)) (Nk k), Klat χ t (z k) / t)
      atTop (𝓝 (∫ r in (0 : ℝ)..μ, kappa χ (Real.exp r • w))) := by
  have C0 := K.C0
  obtain ⟨c, N0, cpos, N01, hbig⟩ := S14_coupling_taubig K μ hμ
  set α : ℕ → ℝ := fun k => tau χ (Vsc χ (Nk k) - μ) / Nk k with hα
  set e0 := Real.exp (-μ) with he0
  have e0pos : 0 < e0 := Real.exp_pos _
  have e01 : e0 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hev : ∀ᶠ k in atTop, N0 ≤ Nk k := hN.eventually_ge_atTop N0
  -- the lower end
  have αlim : Tendsto α atTop (𝓝 e0) := by
    have h1 : Tendsto (fun k => Real.log (α k)) atTop (𝓝 (-μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 : Tendsto (fun k => C / (c * Nk k) ^ 2 + C / (Nk k) ^ 2) atTop (𝓝 0) := by
        have a1 : Tendsto (fun k => C / (c * Nk k) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop two_ne_zero).comp (hN.const_mul_atTop cpos))
        have a2 : Tendsto (fun k => C / (Nk k) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hN)
        simpa using a1.add a2
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [hev] with k hk
      obtain ⟨h0, h1, h2, h4⟩ := hbig _ hk μ hμ le_rfl
      have N1 : 1 ≤ Nk k := N01.trans hk
      have Npos : 0 < Nk k := one_pos.trans_le N1
      set a := tau χ (Vsc χ (Nk k) - μ) with ha
      have apos : 0 < a := one_pos.trans_le h1
      have Va : Vsc χ a = Vsc χ (Nk k) - μ := (K.tau _ h0).2
      have l1 := K.Vlog a h1
      have l2 := K.Vlog (Nk k) N1
      have l3 : C / a ^ 2 ≤ C / (c * Nk k) ^ 2 :=
        div_le_div_of_nonneg_left C0 (by positivity)
          (pow_le_pow_left₀ (mul_pos cpos Npos).le h2 2)
      have eq : Real.log (α k) - -μ = (Vsc χ (Nk k) - Real.log (Nk k) - cstar χ)
          - (Vsc χ a - Real.log a - cstar χ) := by
        simp only [hα, ← ha]
        rw [Real.log_div apos.ne' Npos.ne', Va]
        ring
      rw [Real.norm_eq_abs, eq]
      refine (abs_sub _ _).trans ?_
      linarith
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    refine h2.congr' ?_
    filter_upwards [hev] with k hk
    obtain ⟨-, h1', -, -⟩ := hbig _ hk μ hμ le_rfl
    have Npos : 0 < Nk k := one_pos.trans_le (N01.trans hk)
    exact Real.exp_log (div_pos (one_pos.trans_le h1') Npos)
  -- rescaled integrals over a fixed set
  set I := Set.Ioc (e0 / 2) (1 : ℝ) with hI
  set F : ℕ → ℝ → ℝ := fun k u =>
    (Set.Ioi (α k)).indicator (fun u => Klat χ (Nk k * u) (z k) / u) u with hF
  set f : ℝ → ℝ := fun u =>
    (Set.Ioi e0).indicator (fun u => kappa χ (u⁻¹ • w) / u) u with hf
  have hB : 0 ≤ B := ((K.pos 1 one_pos).le).trans (K.bdd 1 one_pos)
  have hmeas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict I) := fun k =>
    ((((K.meas (z k)).comp (measurable_const_mul (Nk k))).div measurable_id).indicator
      measurableSet_Ioi).aestronglyMeasurable
  have hdom : ∀ᶠ k in atTop, ∀ᵐ u ∂(volume.restrict I), ‖F k u‖ ≤ B / (e0 / 2) := by
    filter_upwards [hev] with k hk
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
    have upos : 0 < u := (half_pos e0pos).trans hu.1
    have Npos : 0 < Nk k := one_pos.trans_le (N01.trans hk)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos upos]
    have tpos := mul_pos Npos upos
    exact div_le_div₀ hB ((K.le0 _ tpos _).trans (K.bdd _ tpos)) (half_pos e0pos) hu.1.le
  have hlim : ∀ᵐ u ∂(volume.restrict I), Tendsto (fun k => F k u) atTop (𝓝 (f u)) := by
    have hne : ∀ᵐ u ∂(volume.restrict I), u ≠ e0 :=
      ae_restrict_of_ae (Measure.ae_ne volume e0)
    have hmem : ∀ᵐ u ∂(volume.restrict I), u ∈ I := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hne, hmem] with u hu huI
    have upos : 0 < u := (half_pos e0pos).trans huI.1
    rcases lt_or_gt_of_ne hu with h | h
    · have e1 : f u = 0 := Set.indicator_of_notMem (fun hh : e0 < u => absurd hh h.not_gt) _
      rw [e1]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [αlim.eventually (eventually_gt_nhds h)] with k hk
      exact (Set.indicator_of_notMem (fun hh : α k < u => absurd hh hk.not_gt)
        (fun u => Klat χ (Nk k * u) (z k) / u)).symm
    · have e1 : f u = kappa χ (u⁻¹ • w) / u := Set.indicator_of_mem (show u ∈ Set.Ioi e0 from h) _
      rw [e1]
      refine ((S14_coupling_Klim K hN hz upos).div_const u).congr' ?_
      filter_upwards [αlim.eventually (eventually_lt_nhds h)] with k hk
      exact (Set.indicator_of_mem (show u ∈ Set.Ioi (α k) from hk)
        (fun u => Klat χ (Nk k * u) (z k) / u)).symm
  have hbound : Integrable (fun _ : ℝ => B / (e0 / 2)) (volume.restrict I) :=
    integrableOn_const (by rw [hI]; exact measure_Ioc_lt_top.ne)
  have dct := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall hmeas) hdom hbound hlim
  -- the limit
  have lim_eq : ∫ u in I, f u = ∫ r in (0 : ℝ)..μ, kappa χ (Real.exp r • w) := by
    have h1 : ∫ u in I, f u = ∫ u in e0..1, kappa χ (u⁻¹ • w) / u := by
      rw [intervalIntegral.integral_of_le e01, hf, setIntegral_indicator measurableSet_Ioi]
      congr 2
      rw [hI, Set.Ioc_inter_Ioi, max_eq_right (by linarith : e0 / 2 ≤ e0)]
    have hg : ContinuousOn (fun u : ℝ => kappa χ (u⁻¹ • w) / u)
        ((fun r => Real.exp (-r)) '' Set.uIcc 0 μ) := by
      have hs : ∀ u ∈ (fun r => Real.exp (-r)) '' Set.uIcc 0 μ, u ≠ 0 := by
        rintro u ⟨r, -, rfl⟩
        exact (Real.exp_pos _).ne'
      exact (K.kcont.comp_continuousOn ((continuousOn_inv₀.mono hs).smul
        continuousOn_const)).div continuousOn_id hs
    have h2 := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := μ)
      (f := fun r => Real.exp (-r)) (f' := fun r => -Real.exp (-r))
      (g := fun u => kappa χ (u⁻¹ • w) / u)
      (fun r _ => by simpa using (hasDerivAt_neg r).exp)
      (by fun_prop) hg
    have e2 : (fun r => ((fun u => kappa χ (u⁻¹ • w) / u) ∘ fun r => Real.exp (-r)) r
        * -Real.exp (-r)) = fun r => -kappa χ (Real.exp r • w) := by
      funext r
      have : (Real.exp (-r))⁻¹ = Real.exp r := by rw [Real.exp_neg, inv_inv]
      simp only [Function.comp_apply, this]
      field_simp [(Real.exp_pos (-r)).ne']
    rw [e2, intervalIntegral.integral_neg, neg_zero, Real.exp_zero, ← he0,
      intervalIntegral.integral_symm e0 1, neg_inj] at h2
    rw [h1, h2]
  rw [lim_eq] at dct
  refine dct.congr' ?_
  filter_upwards [hev, αlim.eventually (eventually_gt_nhds (by linarith : e0 / 2 < e0))]
    with k hk hα2
  obtain ⟨h0, h1, -, h4⟩ := hbig _ hk μ hμ le_rfl
  have Npos : 0 < Nk k := one_pos.trans_le (N01.trans hk)
  set a := tau χ (Vsc χ (Nk k) - μ) with ha
  have ek : α k = a / Nk k := by simp only [hα, ← ha]
  have α1 : α k ≤ 1 := by rw [ek, div_le_one Npos]; exact h4
  have s1 : ∫ u in I, F k u = ∫ u in (α k)..1, Klat χ (Nk k * u) (z k) / u := by
    rw [intervalIntegral.integral_of_le α1, hF]
    simp only
    rw [setIntegral_indicator measurableSet_Ioi]
    congr 2
    rw [hI, Set.Ioc_inter_Ioi, max_eq_right hα2.le]
  have s2 := intervalIntegral.smul_integral_comp_mul_left
    (a := α k) (b := 1) (fun t => Klat χ t (z k) / t) (Nk k)
  have e3 : Nk k * α k = a := by rw [ek]; field_simp
  rw [e3, mul_one, intervalIntegral.integral_of_le h4, smul_eq_mul,
    ← intervalIntegral.integral_const_mul] at s2
  rw [s1, ← s2]
  congr 1
  funext u
  rw [← mul_div_assoc, mul_div_mul_left _ _ Npos.ne']

end D4
