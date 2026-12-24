-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma heat (iii), the convergence of the rescaled `Φ_n` (l. 367–368, 415–427).
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.local_clt
import DirectedSandpile.Proofs.WalkBasics
import DirectedSandpile.Proofs.walk_gauss

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `R_n` tends to infinity. -/
private theorem Phi_conv_Rn_atTop (d : ℕ) : Tendsto (fun n : ℕ => Rn d n) atTop atTop := by
  unfold Rn
  exact (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

/-- `R_n^{d+2} = n`. -/
private theorem Phi_conv_Rn_pow (d n : ℕ) : Rn d n ^ (d + 2) = n := by
  unfold Rn
  rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]
  have h : (1 : ℝ) / ((d : ℝ) + 2) * ((d + 2 : ℕ) : ℝ) = 1 := by
    push_cast
    exact one_div_mul_cancel (by positivity)
  rw [h, Real.rpow_one]

/-- The rounding error of the lattice point. -/
private theorem Phi_conv_floor (R : ℝ) (x : Rd d) :
    ‖toRd (fun i => ⌊R * x i⌋) - R • x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have h : ∀ i : Fin d, ‖(toRd (fun i => ⌊R * x i⌋) - R • x) i‖ ^ 2 ≤ 1 := by
    intro i
    have e : (toRd (fun i => ⌊R * x i⌋) - R • x) i = (⌊R * x i⌋ : ℝ) - R * x i := by
      simp [toRd]
    rw [e, Real.norm_eq_abs, sq_abs]
    have h1 := Int.floor_le (R * x i)
    have h2 := Int.lt_floor_add_one (R * x i)
    nlinarith
  calc ∑ i : Fin d, ‖(toRd (fun i => ⌊R * x i⌋) - R • x) i‖ ^ 2
      ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
    _ = d := by simp

set_option maxHeartbeats 1000000 in
-- one long estimate, small and large times
theorem Phi_conv (hd : 1 ≤ d) (K : Set (ℝ × Rd d)) (hK : K ⊆ Dom d) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun n z => PhiN n (latticePt d n z) / Rn d n ^ 2) Phi atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ K, ρ ≤ ‖z‖ := by
    have h0 : (0 : ℝ × Rd d) ∈ Kᶜ := fun h => (hK h).2 rfl
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl 0 h0
    refine ⟨ρ, hρ, fun z hz => ?_⟩
    by_contra h
    exact hsub (by rw [mem_ball_zero_iff]; exact not_le.1 h) hz
  obtain ⟨C, hC, hgauss, -⟩ := DirectedSandpile.walk_gauss hd
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * (d : ℝ) + 1) / (4 * Real.pi) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max C (A ^ ((d : ℝ) / 2)) := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ lt_max_of_lt_left hC
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ρ ^ 2 / (32 * d) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  -- small times
  obtain ⟨u, hu, hsmall⟩ : ∃ u : ℝ, 0 < u ∧ ∀ σ : ℝ, 0 < σ → σ ≤ u →
      (σ⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * σ⁻¹) < ε / B := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) c hc0).comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    have h' := h.eventually_lt_const (div_pos hε hB0)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h'
    exact ⟨u, hu, fun σ h1 h2 => hsub ⟨h1, h2⟩⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min u (ρ / 2) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ lt_min hu (half_pos hρ)
  have hτu : τ ≤ u := hτ ▸ min_le_left _ _
  have hτρ : τ ≤ ρ / 2 := hτ ▸ min_le_right _ _
  -- large times
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = Real.sqrt (τ / 2) := ⟨_, rfl⟩
  have hs00 : 0 < s0 := hs0 ▸ Real.sqrt_pos.2 (half_pos hτ0)
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = s0⁻¹ * (M + Real.sqrt d) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Rd d → ℝ, G = fun p => p.1 ^ (-((d : ℝ) / 2)) * gaussG d p.2 :=
    ⟨_, rfl⟩
  have hGc : ContinuousOn G (Set.Icc (τ / 2) M ×ˢ Metric.closedBall 0 M') := by
    rw [hG]
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuous_fst.continuousOn ?_) ?_
    · intro p hp
      exact Or.inl (lt_of_lt_of_le (half_pos hτ0) hp.1.1).ne'
    · have h : Continuous (gaussG d) := by unfold gaussG; fun_prop
      exact (h.comp continuous_snd).continuousOn
  have hGu := (isCompact_Icc.prod (isCompact_closedBall (0 : Rd d) M'))
    |>.uniformContinuousOn_of_continuous hGc
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuousOn_iff.1 hGu (ε / 2) (half_pos hε)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (τ / 2) ^ (-((d : ℝ) / 2)) := ⟨_, rfl⟩
  have hW0 : 0 < W := hW ▸ Real.rpow_pos_of_pos (half_pos hτ0) _
  obtain ⟨K0, hK0⟩ := eventually_atTop.1
    (DirectedSandpile.local_clt hd (ε / 2 / W) (div_pos (half_pos hε) hW0))
  -- the choice of `n`
  have hR := Phi_conv_Rn_atTop d
  have hR2 : Tendsto (fun n : ℕ => (Rn d n ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hR)
  have hR1 : Tendsto (fun n : ℕ => (Rn d n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have herr : Tendsto (fun n : ℕ => M * ((Rn d n ^ 2)⁻¹ / (τ * s0))
      + s0⁻¹ * (Real.sqrt d * (Rn d n)⁻¹)) atTop (𝓝 0) := by
    have h := ((hR2.div_const (τ * s0)).const_mul M).add
      ((hR1.const_mul (Real.sqrt d)).const_mul s0⁻¹)
    simpa using h
  filter_upwards [hR.eventually_ge_atTop 1, hR.eventually_ge_atTop (2 * Real.sqrt d / ρ),
    hR2.eventually_lt_const (lt_min hδ (half_pos hτ0)),
    ((tendsto_pow_atTop two_ne_zero).comp hR).eventually_ge_atTop (((K0 : ℝ) + 1) / τ),
    herr.eventually_lt_const hδ] with n hn1 hnρ hn2 hnK hne z hz
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Rn d n := ⟨_, rfl⟩
  have hRn : (n : ℝ) = R ^ (d + 2) := by rw [hRdef, Phi_conv_Rn_pow]
  rw [← hRdef] at hn1 hnρ hn2 hne
  replace hnK : ((K0 : ℝ) + 1) / τ ≤ R ^ 2 := by rw [hRdef]; exact hnK
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hn1
  have hR20 : 0 < R ^ 2 := by positivity
  have ht0 : 0 ≤ z.1 := (hK hz).1
  have htM : z.1 ≤ M := by
    have h := (norm_fst_le z).trans (hM z hz)
    exact (le_abs_self _).trans h
  have hxM : ‖z.2‖ ≤ M := (norm_snd_le z).trans (hM z hz)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ⌊R ^ 2 * z.1⌋ :=
    ⟨⌊R ^ 2 * z.1⌋.toNat, Int.toNat_of_nonneg (Int.floor_nonneg.2 (by positivity))⟩
  obtain ⟨y, hy⟩ : ∃ y : Site d, y = fun i => ⌊R * z.2 i⌋ := ⟨_, rfl⟩
  have hkle : (k : ℝ) ≤ R ^ 2 * z.1 := by
    have h := Int.floor_le (R ^ 2 * z.1)
    rw [← hk] at h
    exact_mod_cast h
  have hklt : R ^ 2 * z.1 < k + 1 := by
    have h := Int.lt_floor_add_one (R ^ 2 * z.1)
    rw [← hk] at h
    exact_mod_cast h
  have hfl : ‖toRd y - R • z.2‖ ≤ Real.sqrt d := hy ▸ Phi_conv_floor R z.2
  have hval : PhiN n (latticePt d n z) / Rn d n ^ 2
      = R ^ d * walk d k y / (2 * (d : ℝ) + 1) := by
    have e : latticePt d n z = ((k : ℤ), y) := by
      unfold latticePt
      rw [← hRdef, hk, hy]
    rw [e, PhiN, ite_eq_right (not_lt.2 (Int.natCast_nonneg k)), ← hRdef, hRn]
    simp only [Int.toNat_natCast]
    rw [pow_add]
    field_simp
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (2 * (d : ℝ) + 1) * Phi z := ⟨_, rfl⟩
  have hPhi : Phi z = H / (2 * (d : ℝ) + 1) := by
    rw [hH]; field_simp
  have hHpos : 0 < z.1 → H = A ^ ((d : ℝ) / 2) * (z.1⁻¹) ^ ((d : ℝ) / 2)
      * Real.exp (-(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1)) := by
    intro h
    have e : (2 * (d : ℝ) + 1) / (4 * Real.pi * z.1) = A * z.1⁻¹ := by rw [hA]; ring
    rw [hH, Phi, ite_eq_left h, e, Real.mul_rpow hA0.le (inv_nonneg.2 h.le)]
    field_simp
  have key : |R ^ d * walk d k y - H| < ε := by
    rcases le_or_gt z.1 τ with hsm | hlg
    · have hxρ : ρ ≤ ‖z.2‖ := by
        have h := hball z hz
        rw [Prod.norm_def, le_max_iff] at h
        rcases h with h | h
        · rw [Real.norm_eq_abs, abs_of_nonneg ht0] at h
          linarith
        · exact h
      have hylow : ρ * R / 2 ≤ ‖toRd y‖ := by
        have h1 : ‖R • z.2‖ - ‖toRd y‖ ≤ ‖toRd y - R • z.2‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        rw [norm_smul, Real.norm_of_nonneg hR0.le] at h1
        have h2 : 2 * Real.sqrt d ≤ R * ρ := (div_le_iff₀ hρ).1 hnρ
        have h3 := mul_le_mul_of_nonneg_left hxρ hR0.le
        linarith
      have hyy : y ≠ 0 := by
        intro h
        have h0 : toRd y = 0 := by
          rw [h]; ext i; simp [toRd]
        rw [h0, norm_zero] at hylow
        have : 0 < ρ * R := mul_pos hρ hR0
        linarith
      have hbound : ∀ σ : ℝ, 0 < σ → σ ≤ τ →
          B * ((σ⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * σ⁻¹)) < ε := by
        intro σ h1 h2
        have h := hsmall σ h1 (h2.trans hτu)
        rw [lt_div_iff₀ hB0] at h
        rwa [mul_comm]
      have hw0 : 0 ≤ walk d k y := (DirectedSandpile.walk_basic (d := d) k).1 y
      have h1 : R ^ d * walk d k y < ε := by
        rcases Nat.eq_zero_or_pos k with h0 | hkpos
        · rw [h0, walk, ite_eq_right hyy, mul_zero]
          exact hε
        · obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = k / R ^ 2 := ⟨_, rfl⟩
          have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
          have hσ0 : 0 < σ := hσ ▸ div_pos hk0 hR20
          have hσt : σ ≤ z.1 := by
            rw [hσ, div_le_iff₀ hR20, mul_comm]; exact hkle
          have hkσ : (k : ℝ) = σ * R ^ 2 := by rw [hσ]; field_simp
          have hpow : (k : ℝ) ^ (-(d : ℝ) / 2) * R ^ d = (σ⁻¹) ^ ((d : ℝ) / 2) := by
            have e : (R ^ 2 : ℝ) ^ (-(d : ℝ) / 2) = (R ^ d)⁻¹ := by
              rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R d,
                ← Real.rpow_neg hR0.le]
              congr 1
              push_cast
              ring
            rw [hkσ, Real.mul_rpow hσ0.le hR20.le, e, mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hR0.ne'), mul_one, Real.inv_rpow hσ0.le,
              ← Real.rpow_neg hσ0.le, neg_div]
          have hexp : -‖toRd y‖ ^ 2 / (8 * d * k) ≤ -c * σ⁻¹ := by
            have h2 : (ρ * R / 2) ^ 2 ≤ ‖toRd y‖ ^ 2 :=
              pow_le_pow_left₀ (by positivity) hylow 2
            have e : -c * σ⁻¹ = -(ρ * R / 2) ^ 2 / (8 * d * k) := by
              rw [hc, hkσ]; field_simp; ring
            rw [e]
            exact div_le_div_of_nonneg_right (neg_le_neg h2) (by positivity)
          have h3 := hgauss k hkpos y
          have h4 : R ^ d * walk d k y
              ≤ C * ((σ⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * σ⁻¹)) := by
            calc R ^ d * walk d k y
                ≤ R ^ d * (C * (k : ℝ) ^ (-(d : ℝ) / 2)
                    * Real.exp (-‖toRd y‖ ^ 2 / (8 * d * k))) :=
                  mul_le_mul_of_nonneg_left h3 (pow_nonneg hR0.le _)
              _ = C * (((k : ℝ) ^ (-(d : ℝ) / 2) * R ^ d)
                    * Real.exp (-‖toRd y‖ ^ 2 / (8 * d * k))) := by ring
              _ ≤ C * ((σ⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * σ⁻¹)) := by
                  rw [hpow]
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.2 hexp) ?_) hC.le
                  exact Real.rpow_nonneg (inv_nonneg.2 hσ0.le) _
          have h5 : 0 ≤ (σ⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * σ⁻¹) :=
            mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 hσ0.le) _) (Real.exp_pos _).le
          exact lt_of_le_of_lt (h4.trans (mul_le_mul_of_nonneg_right
            (hB ▸ le_max_left _ _) h5)) (hbound σ hσ0 (hσt.trans hsm))
      have h2 : 0 ≤ H ∧ H < ε := by
        rcases lt_or_eq_of_le ht0 with htp | hz0
        · have hinv : 0 ≤ (z.1⁻¹) ^ ((d : ℝ) / 2) :=
            Real.rpow_nonneg (inv_nonneg.2 ht0) _
          have hAp : 0 ≤ A ^ ((d : ℝ) / 2) := Real.rpow_nonneg hA0.le _
          rw [hHpos htp]
          refine ⟨mul_nonneg (mul_nonneg hAp hinv) (Real.exp_pos _).le, ?_⟩
          have hexp : -(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1) ≤ -c * z.1⁻¹ := by
            have h3 : ρ ^ 2 ≤ ‖z.2‖ ^ 2 := pow_le_pow_left₀ hρ.le hxρ 2
            have h4 : c ≤ (2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / 4 := by
              have h5 : c ≤ ρ ^ 2 / 32 := by
                rw [hc]
                have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
              have h6 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have h7 := mul_le_mul_of_nonneg_right (show (4 : ℝ) / 3 ≤ 2 * d + 1 by linarith)
                (sq_nonneg ‖z.2‖)
              have h8 := sq_nonneg ‖z.2‖
              linarith
            have e : -(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1)
                = -((2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / 4) * z.1⁻¹ := by ring
            rw [e]
            exact mul_le_mul_of_nonneg_right (neg_le_neg h4) (inv_nonneg.2 ht0)
          rw [mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul (hB ▸ le_max_right _ _)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hinv)
            (mul_nonneg hinv (Real.exp_pos _).le) hB0.le) (hbound z.1 htp hsm)
        · have h0 : H = 0 := by
            rw [hH, Phi, ite_eq_right (by rw [← hz0]; exact lt_irrefl _), mul_zero]
          rw [h0]
          exact ⟨le_rfl, hε⟩
      have h3 : 0 ≤ R ^ d * walk d k y := mul_nonneg (pow_nonneg hR0.le _) hw0
      rw [abs_sub_lt_iff]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · have htp : 0 < z.1 := hτ0.trans hlg
      have hδτ : (R ^ 2)⁻¹ < τ / 2 := lt_of_lt_of_le hn2 (min_le_right _ _)
      obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = k / R ^ 2 := ⟨_, rfl⟩
      have hσt : σ ≤ z.1 := by
        rw [hσ, div_le_iff₀ hR20, mul_comm]; exact hkle
      have htσ : z.1 - σ ≤ (R ^ 2)⁻¹ := by
        have h : z.1 < ((k : ℝ) + 1) / R ^ 2 := by
          rw [lt_div_iff₀ hR20, mul_comm]; exact hklt
        rw [add_div, ← hσ, one_div] at h
        linarith
      have hστ : τ / 2 ≤ σ := by linarith
      have hσ0 : 0 < σ := (half_pos hτ0).trans_le hστ
      have hkσ : (k : ℝ) = σ * R ^ 2 := by rw [hσ]; field_simp
      have hkK : K0 ≤ k := by
        have h1 : (K0 : ℝ) + 1 ≤ R ^ 2 * τ := (div_le_iff₀ hτ0).1 hnK
        have h2 := mul_le_mul_of_nonneg_left hlg.le hR20.le
        have h3 : (K0 : ℝ) ≤ k := by linarith
        exact_mod_cast h3
      have hsq : Real.sqrt k = Real.sqrt σ * R := by
        rw [hkσ, Real.sqrt_mul hσ0.le, Real.sqrt_sq hR0.le]
      have hsσ : s0 ≤ Real.sqrt σ := hs0 ▸ Real.sqrt_le_sqrt hστ
      have hsσ0 : 0 < Real.sqrt σ := hs00.trans_le hsσ
      have hsσi : (Real.sqrt σ)⁻¹ ≤ s0⁻¹ := inv_anti₀ hs00 hsσ
      have hst : s0 ≤ Real.sqrt z.1 := hs0 ▸ Real.sqrt_le_sqrt (by linarith)
      have hst0 : 0 < Real.sqrt z.1 := hs00.trans_le hst
      obtain ⟨e, he⟩ : ∃ e : Rd d, e = z.2 - R⁻¹ • toRd y := ⟨_, rfl⟩
      have heR : ‖e‖ ≤ Real.sqrt d * R⁻¹ := by
        have h : e = -(R⁻¹ • (toRd y - R • z.2)) := by
          rw [he, smul_sub, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul, neg_sub]
        rw [h, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hfl (inv_nonneg.2 hR0.le)
      have heR' : ‖e‖ ≤ Real.sqrt d :=
        heR.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ hn1))
      have ha : (Real.sqrt k)⁻¹ • toRd y = (Real.sqrt σ)⁻¹ • (z.2 - e) := by
        rw [he, sub_sub_cancel, smul_smul, hsq, mul_inv]
      have haM : ‖(Real.sqrt σ)⁻¹ • (z.2 - e)‖ ≤ M' := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hsσ0.le, hM']
        exact mul_le_mul hsσi ((norm_sub_le _ _).trans (add_le_add hxM heR'))
          (norm_nonneg _) (inv_nonneg.2 hs00.le)
      have hbM : ‖(Real.sqrt z.1)⁻¹ • z.2‖ ≤ M' := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hst0.le, hM']
        exact mul_le_mul (inv_anti₀ hs00 hst)
          (hxM.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
          (norm_nonneg _) (inv_nonneg.2 hs00.le)
      have hdiff : |(Real.sqrt σ)⁻¹ - (Real.sqrt z.1)⁻¹| ≤ (R ^ 2)⁻¹ / (τ * s0) := by
        have h1 : Real.sqrt σ ≤ Real.sqrt z.1 := Real.sqrt_le_sqrt hσt
        have h2 : (Real.sqrt z.1 - Real.sqrt σ) * Real.sqrt z.1 ≤ z.1 - σ := by
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg σ)
          rw [Real.mul_self_sqrt hσ0.le] at h3
          rw [sub_mul, Real.mul_self_sqrt ht0]
          exact sub_le_sub_left h3 _
        have e : (Real.sqrt σ)⁻¹ - (Real.sqrt z.1)⁻¹
            = (Real.sqrt z.1 - Real.sqrt σ) * Real.sqrt z.1 / (z.1 * Real.sqrt σ) := by
          have e1 := Real.mul_self_sqrt ht0
          field_simp
          linear_combination (Real.sqrt σ - Real.sqrt z.1) * e1
        rw [e, abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 h1) hst0.le)
          (mul_nonneg ht0 hsσ0.le))]
        exact div_le_div₀ (inv_nonneg.2 hR20.le) (h2.trans htσ) (mul_pos hτ0 hs00)
          (mul_le_mul hlg.le hsσ hs00.le ht0)
      have hab : ‖(Real.sqrt σ)⁻¹ • (z.2 - e) - (Real.sqrt z.1)⁻¹ • z.2‖ < δ := by
        have e1 : (Real.sqrt σ)⁻¹ • (z.2 - e) - (Real.sqrt z.1)⁻¹ • z.2
            = ((Real.sqrt σ)⁻¹ - (Real.sqrt z.1)⁻¹) • z.2 - (Real.sqrt σ)⁻¹ • e := by
          rw [smul_sub, sub_smul]; abel
        rw [e1]
        refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hne
        · rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul hxM hdiff (abs_nonneg _) ((norm_nonneg _).trans hxM)
        · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsσ0.le]
          exact mul_le_mul hsσi heR (norm_nonneg _) (inv_nonneg.2 hs00.le)
      have hdist : dist (G (σ, (Real.sqrt σ)⁻¹ • (z.2 - e)))
          (G (z.1, (Real.sqrt z.1)⁻¹ • z.2)) < ε / 2 := by
        have htτ : τ / 2 ≤ z.1 := hστ.trans hσt
        have hm1 : (σ, (Real.sqrt σ)⁻¹ • (z.2 - e))
            ∈ Set.Icc (τ / 2) M ×ˢ Metric.closedBall (0 : Rd d) M' :=
          Set.mk_mem_prod (Set.mem_Icc.2 ⟨hστ, hσt.trans htM⟩) (mem_closedBall_zero_iff.2 haM)
        have hm2 : (z.1, (Real.sqrt z.1)⁻¹ • z.2)
            ∈ Set.Icc (τ / 2) M ×ˢ Metric.closedBall (0 : Rd d) M' :=
          Set.mk_mem_prod (Set.mem_Icc.2 ⟨htτ, htM⟩) (mem_closedBall_zero_iff.2 hbM)
        refine hGδ (σ, (Real.sqrt σ)⁻¹ • (z.2 - e)) hm1 (z.1, (Real.sqrt z.1)⁻¹ • z.2) hm2 ?_
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · change dist σ z.1 < δ
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hσt)]
          exact lt_of_le_of_lt htσ (lt_of_lt_of_le hn2 (min_le_left _ _))
        · change dist ((Real.sqrt σ)⁻¹ • (z.2 - e)) ((Real.sqrt z.1)⁻¹ • z.2) < δ
          rw [dist_eq_norm]; exact hab
      have hGt : G (z.1, (Real.sqrt z.1)⁻¹ • z.2) = H := by
        have h : ‖(Real.sqrt z.1)⁻¹ • z.2‖ ^ 2 = ‖z.2‖ ^ 2 / z.1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hst0.le, mul_pow, inv_pow,
            Real.sq_sqrt ht0, inv_mul_eq_div]
        have e1 : -(2 * (d : ℝ) + 1) * (‖z.2‖ ^ 2 / z.1) / 4
            = -(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1) := by ring
        rw [hHpos htp, hG]
        simp only [gaussG]
        rw [h, e1, ← hA, Real.rpow_neg ht0, ← Real.inv_rpow ht0]
        ring
      have hσW : σ ^ (-((d : ℝ) / 2)) ≤ W :=
        hW ▸ Real.rpow_le_rpow_of_nonpos (half_pos hτ0) hστ (by
          have := hd0.le
          linarith)
      have hGa : |R ^ d * walk d k y - G (σ, (Real.sqrt σ)⁻¹ • (z.2 - e))| ≤ ε / 2 := by
        have hpow : σ ^ (-((d : ℝ) / 2)) * (k : ℝ) ^ ((d : ℝ) / 2) = R ^ d := by
          have e2 : (R ^ 2 : ℝ) ^ ((d : ℝ) / 2) = R ^ d := by
            rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R d]
            congr 1
            push_cast
            ring
          rw [hkσ, Real.mul_rpow hσ0.le hR20.le, e2, ← mul_assoc, ← Real.rpow_add hσ0,
            neg_add_cancel, Real.rpow_zero, one_mul]
        have hclt := hK0 k hkK y
        rw [ha] at hclt
        have e3 : R ^ d * walk d k y - G (σ, (Real.sqrt σ)⁻¹ • (z.2 - e))
            = σ ^ (-((d : ℝ) / 2)) * ((k : ℝ) ^ ((d : ℝ) / 2) * walk d k y
              - gaussG d ((Real.sqrt σ)⁻¹ • (z.2 - e))) := by
          rw [hG, ← hpow]; ring
        have h0 : 0 ≤ σ ^ (-((d : ℝ) / 2)) := Real.rpow_nonneg hσ0.le _
        rw [e3, abs_mul, abs_of_nonneg h0]
        refine (mul_le_mul hσW hclt (abs_nonneg _) hW0.le).trans_eq ?_
        field_simp
      rw [Real.dist_eq, hGt] at hdist
      have h := abs_sub_le (R ^ d * walk d k y) (G (σ, (Real.sqrt σ)⁻¹ • (z.2 - e))) H
      linarith
  rw [hval, hPhi, Real.dist_eq, ← sub_div, abs_div, abs_sub_comm,
    abs_of_pos (show (0 : ℝ) < 2 * d + 1 by positivity)]
  refine lt_of_le_of_lt (div_le_self (abs_nonneg _) ?_) key
  linarith

end DirectedSandpile
