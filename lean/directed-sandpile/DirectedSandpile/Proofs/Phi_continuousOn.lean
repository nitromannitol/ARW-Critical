/-
Lemma heat (iii), continuity of `Φ` on the closed half space without the origin.
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The exponential beats the powers of `1/t`. -/
private theorem Phi_continuousOn_small (p c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => if 0 < t then (t⁻¹) ^ p * Real.exp (-c * t⁻¹) else 0)
      (𝓝 0) (𝓝 0) := by
  suffices H : Tendsto (fun t : ℝ => if 0 < t then (t⁻¹) ^ p * Real.exp (-c * t⁻¹) else 0)
      (𝓝[≤] 0 ⊔ 𝓝[>] 0) (𝓝 0) by rwa [nhdsLE_sup_nhdsGT] at H
  rw [tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ite_eq_right (not_lt.2 (Set.mem_Iic.1 ht))]
  · refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ite_eq_left (Set.mem_Ioi.1 ht), Function.comp_apply]

theorem Phi_continuousOn (hd : 1 ≤ d) : ContinuousOn (Phi (d := d)) (Dom d) := by
  intro z0 hz0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 * (d : ℝ) + 1) / (4 * Real.pi) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]; have := Real.pi_pos; positivity
  rcases lt_or_eq_of_le hz0.1 with ht | ht
  · have hev : (fun z : ℝ × Rd d => 1 / (2 * (d : ℝ) + 1)
          * ((2 * (d : ℝ) + 1) / (4 * Real.pi * z.1)) ^ ((d : ℝ) / 2)
          * Real.exp (-(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1))) =ᶠ[𝓝 z0] Phi := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with z hz
      unfold Phi
      rw [ite_eq_left hz]
    refine (ContinuousAt.congr ?_ hev).continuousWithinAt
    have hpi := Real.pi_pos
    have h4 : 4 * Real.pi * z0.1 ≠ 0 := by positivity
    have h5 : 4 * z0.1 ≠ 0 := by positivity
    have hbase : (2 * (d : ℝ) + 1) / (4 * Real.pi * z0.1) ≠ 0 := div_ne_zero (by positivity) h4
    refine (continuousAt_const.mul ?_).mul ?_
    · exact ContinuousAt.rpow_const (continuousAt_const.div (by fun_prop) h4) (Or.inl hbase)
    · exact Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) h5)
  · have hx : z0.2 ≠ 0 := fun h => hz0.2 (Prod.ext ht.symm h)
    have hr : 0 < ‖z0.2‖ / 2 := by
      have := norm_pos_iff.2 hx
      positivity
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * (d : ℝ) + 1) * (‖z0.2‖ / 2) ^ 2 / 4 := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      have := pow_pos hr 2
      positivity
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (2 * (d : ℝ) + 1) * A ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by
      rw [hK]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hA0.le _)
    have h0 : Phi z0 = 0 := by
      unfold Phi
      rw [ite_eq_right (by rw [← ht]; exact lt_irrefl _)]
    have hlim : Tendsto (fun z : ℝ × Rd d => K * (if 0 < z.1 then
        (z.1⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * z.1⁻¹) else 0)) (𝓝 z0) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ × Rd d => z.1) (𝓝 z0) (𝓝 0) := by
        rw [ht]; exact continuous_fst.tendsto z0
      have h2 := ((Phi_continuousOn_small ((d : ℝ) / 2) c hc0).comp h1).const_mul K
      rwa [mul_zero] at h2
    have hpos : ∀ z : ℝ × Rd d, 0 ≤ Phi z := by
      intro z
      unfold Phi
      split_ifs with h
      · have := Real.pi_pos
        exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
          (Real.exp_pos _).le
      · exact le_rfl
    have hle : ∀ᶠ z in 𝓝 z0, Phi z ≤ K * (if 0 < z.1 then
        (z.1⁻¹) ^ ((d : ℝ) / 2) * Real.exp (-c * z.1⁻¹) else 0) := by
      have hxr : ‖z0.2‖ / 2 < ‖z0.2‖ := by linarith
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_snd)).mem_nhds
        hxr] with z hz
      have hz' : ‖z0.2‖ / 2 < ‖z.2‖ := hz
      unfold Phi
      split_ifs with h
      · have e : (2 * (d : ℝ) + 1) / (4 * Real.pi * z.1) = A * z.1⁻¹ := by
          rw [hA]; ring
        rw [e, Real.mul_rpow hA0.le (inv_nonneg.2 h.le), hK, ← mul_assoc, ← mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hK ▸ hK0)
          (Real.rpow_nonneg (inv_nonneg.2 h.le) _))
        rw [Real.exp_le_exp, hc]
        have h1 : (‖z0.2‖ / 2) ^ 2 ≤ ‖z.2‖ ^ 2 := pow_le_pow_left₀ hr.le hz'.le 2
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * d + 1 by positivity)
        have h3 := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ 4 * z.1 by positivity)
        have e1 : -(2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1)
            = -((2 * (d : ℝ) + 1) * ‖z.2‖ ^ 2 / (4 * z.1)) := by ring
        have e2 : -((2 * (d : ℝ) + 1) * (‖z0.2‖ / 2) ^ 2 / 4) * z.1⁻¹
            = -((2 * (d : ℝ) + 1) * (‖z0.2‖ / 2) ^ 2 / (4 * z.1)) := by ring
        rw [e1, e2]
        exact neg_le_neg h3
      · rw [mul_zero]
    change Tendsto Phi (𝓝[Dom d] z0) (𝓝 (Phi z0))
    rw [h0]
    exact squeeze_zero' (Eventually.of_forall hpos) (hle.filter_mono nhdsWithin_le_nhds)
      (hlim.mono_left nhdsWithin_le_nhds)

end DirectedSandpile
