/-
Line 931: the exponential moments of the limit.

At zero input the copies converge in probability to the limit, and their moments are those of the
discrete residual at length `y - x`, so Fatou's lemma gives the bounds. Translation invariance in
the inputs moves the bounds to all inputs.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The number of sites of `(x, y]` at level `j`. -/
private noncomputable def L9b_m (S : Scales) (j : ℕ) (x y : ℚ) : ℕ :=
  (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

/-- The number of sites of `(x, y]`, divided by the spatial unit, tends to `y - x`. -/
private lemma L9b_sites {S : Scales} (hn : Tendsto S.n atTop atTop) (x y : ℚ) (h : x < y) :
    Tendsto (fun j => (L9b_m S j x y : ℝ) / S.n j) atTop (𝓝 ((y : ℝ) - x)) := by
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have bounds : ∀ j, (S.n j : ℝ) * ((y : ℝ) - x) - 1 ≤ L9b_m S j x y ∧
      (L9b_m S j x y : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := by
    intro j
    have hmono : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
    have hm : (L9b_m S j x y : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
      Int.toNat_of_nonneg (by omega)
    have hm' : (L9b_m S j x y : ℝ)
        = (⌊(S.n j : ℚ) * y⌋ : ℝ) - (⌊(S.n j : ℚ) * x⌋ : ℝ) := by exact_mod_cast hm
    have key : ∀ z : ℚ, (S.n j : ℝ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℝ) ∧
        (⌊(S.n j : ℚ) * z⌋ : ℝ) ≤ (S.n j : ℝ) * z := by
      intro z
      have h1 : (S.n j : ℚ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℚ) := (Int.sub_one_lt_floor _).le
      have h2 : (⌊(S.n j : ℚ) * z⌋ : ℚ) ≤ (S.n j : ℚ) * z := Int.floor_le _
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    obtain ⟨hx1, hx2⟩ := key x
    obtain ⟨hy1, hy2⟩ := key y
    constructor <;> rw [hm'] <;> linarith
  have h0 : Tendsto (fun j => ((S.n j : ℝ))⁻¹) atTop (𝓝 0) := hN.inv_tendsto_atTop
  have hlo := (tendsto_const_nhds (x := (y : ℝ) - x)).sub h0
  have hhi := (tendsto_const_nhds (x := (y : ℝ) - x)).add h0
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (bounds j).1
  · filter_upwards [hN.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, add_mul, inv_mul_cancel₀ hj.ne', mul_comm ((y : ℝ) - x)]
    exact (bounds j).2

/-- The units at the length of `(x, y]`: the limit `q (y - x)` is positive. -/
private lemma L9b_units (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (x y : ℚ) (hxy : x < y) :
    0 < q ((y : ℝ) - x) ∧
      Tendsto (fun j => S.Q j (L9b_m S j x y) / S.unit j) atTop (𝓝 (q ((y : ℝ) - x))) ∧
      ∀ᶠ j in atTop, 1 ≤ L9b_m S j x y ∧ 1 ≤ S.n j ∧ 0 < S.unit j := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  have hsites := L9b_sites hS.n_top x y hxy
  have hlim := hS.conv (fun j => L9b_m S j x y) _ hl hsites
  set l : ℝ := (y : ℝ) - x with hldef
  have hB : 0 ≤ B := hS.b_pos.le.trans hS.b_le
  have hev : ∀ᶠ j in atTop, 1 ≤ L9b_m S j x y ∧ 1 ≤ S.n j ∧
      l / 2 ≤ (L9b_m S j x y : ℝ) / S.n j := by
    filter_upwards [hsites.eventually_const_le (half_lt_self hl),
      hS.n_top.eventually_ge_atTop 1] with j hj hn
    refine ⟨?_, hn, hj⟩
    rcases Nat.eq_zero_or_pos (L9b_m S j x y) with h | h
    · rw [h, Nat.cast_zero, zero_div] at hj
      linarith
    · exact h
  refine ⟨?_, hlim, ?_⟩
  · have hmin : 0 < min (l / 2) 1 := lt_min (by linarith) one_pos
    refine (Real.rpow_pos_of_pos hmin B).trans_le (ge_of_tendsto hlim ?_)
    filter_upwards [hev] with j hj
    obtain ⟨hm1, hn1, hmn⟩ := hj
    set m := L9b_m S j x y
    have hu : 0 < S.unit j := hS.pos j _ hn1
    have hnpos : (0 : ℝ) < S.n j := by exact_mod_cast hn1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [le_div_iff₀ hu]
    rcases le_total m (S.n j) with h | h
    · have h1 := (hS.ratio j m (S.n j) hm1 h).1
      change _ ≤ S.Q j m / S.unit j at h1
      have hc : (min (l / 2) 1) ^ B ≤ ((m : ℝ) / S.n j) ^ B :=
        Real.rpow_le_rpow hmin.le ((min_le_left _ _).trans hmn) hB
      exact (le_div_iff₀ hu).1 (hc.trans h1)
    · have h2 := (hS.ratio j (S.n j) m hn1 h).2
      change S.unit j / S.Q j m ≤ _ at h2
      have h3 : ((S.n j : ℝ) / m) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hmpos]
        exact_mod_cast h
      have hnQ : S.unit j ≤ S.Q j m := (div_le_one (hS.pos j m hm1)).1 (h2.trans h3)
      exact (mul_le_of_le_one_left hu.le
        (Real.rpow_le_one hmin.le (min_le_right _ _) hB)).trans hnQ
  · filter_upwards [hev] with j hj
    exact ⟨hj.1, hj.2.1, hS.pos j _ hj.2.1⟩

private lemma L9b_bigger : Continuous bigger := by
  unfold bigger
  fun_prop

private lemma L9b_ratIn (D : ℝ) : ⌊D * (ratIn D 0 : ℝ)⌋ = 0 := by
  have h : ∃ a' : ℚ, ⌊D * a'⌋ = (0 : ℤ) := ⟨0, by simp⟩
  unfold ratIn
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The moment of the copy at zero input is that of the discrete residual at some phase. -/
private lemma L9b_copy (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) {lam : Model} (hlam : lam ∈ 𝓜) {S : Scales} {φ : ℕ → ℕ}
    (r : Rep lam S φ) (x y : ℚ) (hxy : x < y) (P : ℝ) (j : ℕ) (hu : 0 < S.unit (φ j))
    (hQ : 0 < S.Q (φ j) (L9b_m S (φ j) x y)) (b : ℝ≥0∞)
    (hb : ∀ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp
      (P * errZero lam θ ω (L9b_m S (φ j) x y) / S.Q (φ j) (L9b_m S (φ j) x y)))
      ∂lawLeft lam ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (P * bigger (ydisc r j x y 0 0 ω)
      / (S.Q (φ j) (L9b_m S (φ j) x y) / S.unit (φ j)))) ∂r.P ≤ b := by
  obtain ⟨meas, mp, eq⟩ := sh lam hlam
  set k := φ j with hk
  set m := L9b_m S k x y with hmdef
  set z : ℚ := ratIn (S.inUnit k) 0 with hzdef
  set g : (Coord → ℝ) → ℝ≥0∞ := fun Z => ENNReal.ofReal (Real.exp
    (P * bigger (Z (vc x y z z false), Z (vc x y z z true)) / (S.Q k m / S.unit k))) with hgdef
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (Measurable.const_mul ?_ P).div_const _
    exact L9b_bigger.measurable.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hae : AEMeasurable (fun ω => coord lam S k ω) (lawLeft lam) :=
    (L5a_holds 𝓜 sh lam S hlam k).aemeasurable
  have e1 : ∫⁻ ω, g (r.Yd j ω) ∂r.P = ∫⁻ ω, g (coord lam S k ω) ∂lawLeft lam := by
    rw [← lintegral_map hg (r.meas_d j), r.law j, lintegral_map' hg.aemeasurable hae]
  change ∫⁻ ω, g (r.Yd j ω) ∂r.P ≤ b
  rw [e1]
  set u : ℤ := ⌊(S.n k : ℚ) * x⌋ with hudef
  set θ' : ℝ := S.θ k + u * lam.rho with hθ
  set F : LineEnv → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp
    (P * errZero lam θ' ω m / S.Q k m)) with hFdef
  have hF : Measurable F := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (Measurable.const_mul ?_ P).div_const _
    exact L9b_bigger.measurable.comp (meas θ' 0 m 0 0)
  have e2 : ∀ ω, g (coord lam S k ω) = F (trans u ω) := by
    intro ω
    have hco : ∀ s : Bool, coord lam S k ω (vc x y z z s)
        = pick s (discAt lam (S.θ k) S k x y 0 0 ω) := by
      intro s
      have h0 : ⌊S.inUnit k * (z : ℝ)⌋ = 0 := L9b_ratIn _
      refine (ite_eq_left hxy).trans ?_
      rw [h0]
    have hres : resp lam (S.θ k) ω u m 0 0 = resp lam θ' (trans u ω) 0 m 0 0 :=
      eq (S.θ k) ω u m 0 0
    have hd : discAt lam (S.θ k) S k x y 0 0 ω
        = ((resp lam θ' (trans u ω) 0 m 0 0).1 / S.unit k,
          (resp lam θ' (trans u ω) 0 m 0 0).2 / S.unit k) := by
      rw [← hres]
      rfl
    have hbig : bigger (coord lam S k ω (vc x y z z false), coord lam S k ω (vc x y z z true))
        = errZero lam θ' (trans u ω) m / S.unit k := by
      rw [hco, hco, hd]
      simp only [pick, errZero, bigger, Bool.false_eq_true, ite_false, ite_true, abs_div,
        abs_of_pos hu]
      exact max_div_div_right hu.le _ _
    simp only [hgdef, hFdef, hbig]
    congr 2
    field_simp
  simp only [e2]
  rw [(mp u).lintegral_comp hF]
  exact hb θ'

/-- A moment bound on the discrete residuals passes to the limit at zero input. -/
private lemma L9b_zero (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) (pts : PointsStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ}
    {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (r : Rep lam S φ) (x y : ℚ) (hxy : x < y) (P : ℝ) (bd : ℝ≥0∞)
    (hbd : ∀ᶠ k in atTop, ∀ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp
      (P * errZero lam θ ω (L9b_m S k x y) / S.Q k (L9b_m S k x y))) ∂lawLeft lam ≤ bd) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp
      (P * bigger (limF r x y 0 0 ω, limG r x y 0 0 ω) / q ((y : ℝ) - x))) ∂r.P ≤ bd := by
  obtain ⟨hq, hQlim, hev⟩ := L9b_units 𝓜 hS x y hxy
  set f : ℕ → r.Ω → ℝ × ℝ := fun j ω => ydisc r j x y 0 0 ω with hfdef
  set lim : r.Ω → ℝ × ℝ := fun ω => (limF r x y 0 0 ω, limG r x y 0 0 ω) with hlimdef
  have h0 : Tendsto (fun j => (((fun _ => 0 : ℕ → ℤ) j : ℤ) : ℝ) / S.inUnit (φ j)) atTop
      (𝓝 0) := by
    simp
  have hmeas : TendstoInMeasure r.P f atTop lim := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h := (pts lam b B κ q S hS φ hφ r x y hxy 0 0).2 (fun _ => 0) (fun _ => 0) h0 h0
      (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun j => measure_mono fun ω hω => ?_
    have hn : ‖f j ω - lim ω‖ = bigger (f j ω - lim ω) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rfl
    change ε ≤ ‖f j ω - lim ω‖ at hω
    change ε / 2 < bigger (f j ω - lim ω)
    linarith
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have htop : Tendsto (fun i => φ (ns i)) atTop atTop :=
    hφ.tendsto_atTop.comp hns.tendsto_atTop
  set F : ℕ → r.Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (P * bigger (f (ns i) ω)
    / (S.Q (φ (ns i)) (L9b_m S (φ (ns i)) x y) / S.unit (φ (ns i))))) with hFdef
  have hFm : ∀ i, Measurable (F i) := by
    intro i
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine (Measurable.const_mul (L9b_bigger.measurable.comp ?_) P).div_const _
    exact ((measurable_pi_apply _).comp (r.meas_d _)).prodMk
      ((measurable_pi_apply _).comp (r.meas_d _))
  have hF : ∀ᵐ ω ∂r.P, Tendsto (fun i => F i ω) atTop (𝓝 (ENNReal.ofReal (Real.exp
      (P * bigger (lim ω) / q ((y : ℝ) - x))))) := by
    filter_upwards [hae] with ω hω
    refine ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ?_)
    exact (((L9b_bigger.tendsto _).comp hω).const_mul P).div (hQlim.comp htop) hq.ne'
  have hle : ∀ᶠ i in atTop, ∫⁻ ω, F i ω ∂r.P ≤ bd := by
    filter_upwards [htop.eventually hev, htop.eventually hbd] with i hi hb
    obtain ⟨hm1, -, hu⟩ := hi
    exact (L9b_copy 𝓜) sh hS.lam_mem r x y hxy P (ns i) hu (hS.pos _ _ hm1) bd hb
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (P * bigger (lim ω) / q ((y : ℝ) - x))) ∂r.P
      = ∫⁻ ω, liminf (fun i => F i ω) atTop ∂r.P :=
        lintegral_congr_ae (hF.mono fun ω h => h.liminf_eq.symm)
    _ ≤ liminf (fun i => ∫⁻ ω, F i ω ∂r.P) atTop := lintegral_liminf_le hFm
    _ ≤ bd := liminf_le_of_frequently_le' hle.frequently

theorem L9b_holds (𝓜 : Set Model) : L9b 𝓜 := by
  intro ui sh pts sinp lam b B κ q S hS φ hφ r
  -- the residual at any input has the law of the limit at zero input
  have moved : ∀ (x y : ℚ), x < y → ∀ (a c M : ℝ),
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        (M * bigger (resid (limF r) (limG r) x y a c ω) / q ((y : ℝ) - x))) ∂r.P
      = ∫⁻ ω, ENNReal.ofReal (Real.exp
        (M * bigger (limF r x y 0 0 ω, limG r x y 0 0 ω) / q ((y : ℝ) - x))) ∂r.P := by
    intro x y hxy a c M
    set G : ℝ → ℝ → r.Ω → ℝ × ℝ → ℝ × ℝ :=
      fun α γ ω p => resid (limF r) (limG r) x y (p.1 + α) (p.2 + γ) ω with hGdef
    have hG : ∀ α γ, Measurable (G α γ) := by
      intro α γ
      refine Measurable.of_eval fun p => ?_
      have hF : Measurable fun ω => limF r x y (p.1 + α) (p.2 + γ) ω :=
        Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r x y z.1.1 z.1.2 z.2)
          (f := fun ω => ((p.1 + α, p.2 + γ), ω)) (measurable_limF r x y)
          (measurable_const.prodMk measurable_id)
      have hF' : Measurable fun ω => limG r x y (p.1 + α) (p.2 + γ) ω :=
        Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r x y z.1.1 z.1.2 z.2)
          (f := fun ω => ((p.1 + α, p.2 + γ), ω)) (measurable_limG r x y)
          (measurable_const.prodMk measurable_id)
      exact (hF.sub_const _).prodMk (hF'.sub_const _)
    have inv : r.P.map (G a c) = r.P.map (G 0 0) := by
      have h := sinp lam b B κ q S hS φ hφ r x y hxy a c
      have e : G 0 0 = fun ω (p : ℝ × ℝ) => resid (limF r) (limG r) x y p.1 p.2 ω := by
        funext ω p
        simp [hGdef]
      rw [e]
      exact h
    set h : (ℝ × ℝ → ℝ × ℝ) → ℝ≥0∞ := fun H => ENNReal.ofReal (Real.exp
      (M * bigger (H (0, 0)) / q ((y : ℝ) - x))) with hhdef
    have hh : Measurable h := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      refine (Measurable.const_mul ?_ M).div_const _
      exact L9b_bigger.measurable.comp (measurable_pi_apply _)
    have e1 : ∀ ω, h (G a c ω) = ENNReal.ofReal (Real.exp
        (M * bigger (resid (limF r) (limG r) x y a c ω) / q ((y : ℝ) - x))) := by
      intro ω
      simp only [hhdef, hGdef, zero_add]
    have e2 : ∀ ω, h (G 0 0 ω) = ENNReal.ofReal (Real.exp
        (M * bigger (limF r x y 0 0 ω, limG r x y 0 0 ω) / q ((y : ℝ) - x))) := by
      intro ω
      simp [hhdef, hGdef, resid]
    simp only [← e1, ← e2]
    rw [← lintegral_map hh (hG a c), inv, lintegral_map hh (hG 0 0)]
  refine ⟨fun x y hxy a c => ?_, fun M => ?_⟩
  · have h := moved x y hxy a c 1
    simp only [one_mul] at h
    rw [h]
    have h1 := L9b_zero 𝓜 sh pts hS φ hφ r x y hxy 1 2 (by
      filter_upwards [(L9b_units 𝓜 hS x y hxy).2.2] with k hk θ
      simp only [one_mul]
      exact hS.moment k _ hk.1 θ)
    simpa only [one_mul] using h1
  · set P : ℝ := max M 0 with hPdef
    obtain ⟨C, Q0, m0, hC⟩ := ui lam b B P hS.lam_mem hS.b_pos hS.b_le hS.B_lt
      (le_max_right _ _)
    refine ⟨C.toNNReal, fun x y hxy a c => ?_⟩
    obtain ⟨hq, -, hev⟩ := L9b_units 𝓜 hS x y hxy
    have hm0 : ∀ᶠ k in atTop, m0 ≤ L9b_m S k x y := by
      have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
      have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hS.n_top
      have h := Tendsto.atTop_mul_pos hl hN (L9b_sites hS.n_top x y hxy)
      filter_upwards [h.eventually_ge_atTop (m0 : ℝ), hN.eventually_gt_atTop 0] with k hk hn
      rw [mul_div_cancel₀ _ hn.ne'] at hk
      exact_mod_cast hk
    have h1 := L9b_zero 𝓜 sh pts hS φ hφ r x y hxy P (ENNReal.ofReal C) (by
      filter_upwards [hev, hm0, hS.low_top.eventually_ge_atTop Q0] with k hk hm hQ θ
      set m := L9b_m S k x y
      have hsc : ScalesUpTo lam b B (S.Q k) m :=
        ⟨fun i hi _ => hS.pos k i hi, fun i i' h h' _ => hS.ratio k i i' h h',
          fun i hi _ θ => hS.moment k i hi θ⟩
      exact hC m (S.Q k) hsc hQ m hm hk.1 le_rfl θ)
    rw [moved x y hxy a c M]
    refine le_trans (lintegral_mono fun ω => ?_) h1
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ hq.le
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_of_le_left (abs_nonneg _))

end ArwHyper
