/-
Activated random walk in dimension one: the discrete increases of the responses are uniformly
small on an interval of proportional length (`critical:pr:limit`, conclusion `discRise`,
lines 907-913 and 969).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- At a length proportional to the spatial unit the response scale is comparable to the unit. -/
private theorem l11a_ratio (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (h : ScaleHyp 𝓜 lam b B κ q S) (j m : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hm : 1 ≤ m)
    (hn : 1 ≤ S.n j) (h₁ : r₁ ≤ (m : ℝ) / S.n j) (h₂ : (m : ℝ) / S.n j ≤ r₂) :
    min 1 (r₁ ^ B) * S.unit j ≤ S.Q j m ∧ S.Q j m ≤ max 1 (r₂ ^ B) * S.unit j := by
  have hU : 0 < S.unit j := h.pos j _ hn
  have hQ : 0 < S.Q j m := h.pos j _ hm
  have hB : 0 ≤ B := (h.b_pos.trans_le h.b_le).le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < S.n j := by exact_mod_cast hn
  have hx : 0 < (m : ℝ) / S.n j := div_pos hm0 hn0
  have hQU : 0 < S.Q j m / S.unit j := div_pos hQ hU
  suffices min 1 (r₁ ^ B) ≤ S.Q j m / S.unit j ∧ S.Q j m / S.unit j ≤ max 1 (r₂ ^ B) from
    ⟨(le_div_iff₀ hU).1 this.1, (div_le_iff₀ hU).1 this.2⟩
  rcases le_total m (S.n j) with hle | hle
  · have hr := h.ratio j m (S.n j) hm hle
    have h1 : (m : ℝ) / S.n j ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hle)
    exact ⟨(min_le_right _ _).trans ((Real.rpow_le_rpow hr₁.le h₁ hB).trans hr.1),
      (hr.2.trans (Real.rpow_le_one hx.le h1 h.b_pos.le)).trans (le_max_left _ _)⟩
  · have hr := h.ratio j (S.n j) m hn hle
    have h1 : 1 ≤ (m : ℝ) / S.n j := (one_le_div hn0).2 (by exact_mod_cast hle)
    have hinv : (S.n j : ℝ) / m = ((m : ℝ) / S.n j)⁻¹ := (inv_div _ _).symm
    have hq : S.Q j (S.n j) / S.Q j m = (S.Q j m / S.unit j)⁻¹ := (inv_div _ _).symm
    rw [hinv, Real.inv_rpow hx.le, Real.inv_rpow hx.le, hq] at hr
    have hlo := (inv_le_inv₀ hQU (Real.rpow_pos_of_pos hx b)).1 hr.2
    have hhi := (inv_le_inv₀ (Real.rpow_pos_of_pos hx B) hQU).1 hr.1
    exact ⟨(min_le_left _ _).trans ((Real.one_le_rpow h1 h.b_pos.le).trans hlo),
      hhi.trans ((Real.rpow_le_rpow hx.le h₂ hB).trans (le_max_right _ _))⟩

/-- A map that preserves the measure does not enlarge the measure of a set, measurable or not. -/
private theorem l11a_preserving {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    (hf : MeasurePreserving f μ μ) {A F : Set α} (h : ∀ ω ∈ A, f ω ∈ F) : μ A ≤ μ F := by
  calc μ A ≤ μ (f ⁻¹' toMeasurable μ F) :=
        measure_mono fun ω hω => subset_toMeasurable μ F (h ω hω)
    _ = μ (toMeasurable μ F) :=
        hf.measure_preimage (measurableSet_toMeasurable μ F).nullMeasurableSet
    _ = μ F := measure_toMeasurable F

/-- The fraction of the input unit that keeps the error term below half of `ε`. -/
private theorem l11a_gamma {b c t ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 4 ∧ c * (γ ^ b * (t + Real.log (2 / γ))) ≤ ε / 2 := by
  have hp : Tendsto (fun γ : ℝ => γ ^ b) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const hb.le).tendsto 0
    rw [Real.zero_rpow hb.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun γ : ℝ => c * (γ ^ b * (t + Real.log 2) - Real.log γ * γ ^ b))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hp.mul_const (t + Real.log 2)).sub
      (tendsto_log_mul_rpow_nhdsGT_zero hb)).const_mul c
  have h4 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨γ, ⟨h1, h2⟩, h3⟩ :=
    (((h0.eventually_le_const (half_pos hε)).and h4).and self_mem_nhdsWithin).exists
  refine ⟨γ, h3, h2, le_of_eq_of_le ?_ h1⟩
  rw [Real.log_div two_ne_zero (ne_of_gt h3)]; ring

theorem L11a_holds (𝓜 : Set Model) : L11a 𝓜 := by
  intro hshift hinc lam b B κ q S h x y hxy θ M ε hε
  obtain ⟨C, hC, HC⟩ := hinc lam b B ⟨h.lam_mem, h.b_pos, h.b_le, h.B_lt⟩
  obtain ⟨r, hr, hrl⟩ : ∃ r : ℝ, 0 < r ∧ (y : ℝ) - x = 2 * r :=
    ⟨((y : ℝ) - x) / 2, half_pos (sub_pos.2 (by exact_mod_cast hxy)), by ring⟩
  obtain ⟨k₁, hk₁, hk₁d⟩ : ∃ k : ℝ, 0 < k ∧ min 1 (r ^ B) = k :=
    ⟨_, lt_min one_pos (Real.rpow_pos_of_pos hr _), rfl⟩
  obtain ⟨k₂, hk₂, hk₂d⟩ : ∃ k : ℝ, 0 < k ∧ max 1 ((4 * r) ^ B) = k :=
    ⟨_, lt_max_of_lt_left one_pos, rfl⟩
  obtain ⟨CL, hCL, HL⟩ := HC (max 1 (M / (r * k₁))) (le_max_left _ _)
  obtain ⟨t, ht1, htC⟩ : ∃ t : ℝ, 1 ≤ t ∧ C * Real.exp (-t) ≤ ε := by
    refine ⟨max 1 (Real.log (C / ε)), le_max_left _ _, ?_⟩
    have he : Real.exp (-max 1 (Real.log (C / ε))) ≤ ε / C := by
      rw [← Real.exp_log (div_pos hε hC), Real.exp_le_exp, ← inv_div C ε, Real.log_inv]
      exact neg_le_neg (le_max_right _ _)
    rw [mul_comm]; exact (le_div_iff₀ hC).1 he
  obtain ⟨γ, hγ, hγ4, hγs⟩ := l11a_gamma (c := CL * k₂) (t := t) h.b_pos hε
  obtain ⟨Q0, m0, HQ⟩ := HL γ hγ hγ4
  refine ⟨ε / 2 * (γ * (r * k₁)) / (CL * k₂), by positivity, ?_⟩
  filter_upwards [h.low_top.eventually_ge_atTop Q0,
    (tendsto_natCast_atTop_atTop.comp h.n_top).eventually_ge_atTop
      (max (1 / r) (((m0 : ℝ) + 1) / r))] with j hQ0 hnj
  simp only [Function.comp_apply, max_le_iff, div_le_iff₀ hr] at hnj
  obtain ⟨hn1, hnm⟩ := hnj
  have hn : 1 ≤ S.n j := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [h0, Nat.cast_zero, zero_mul] at hn1
    linarith
  obtain ⟨u, hu⟩ : ∃ u : ℤ, ⌊(S.n j : ℚ) * x⌋ = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, ⌊(S.n j : ℚ) * y⌋ = v := ⟨_, rfl⟩
  have fx : (u : ℝ) ≤ S.n j * x ∧ (S.n j : ℝ) * x < u + 1 := by
    subst hu
    exact ⟨by exact_mod_cast Int.floor_le ((S.n j : ℚ) * x),
      by exact_mod_cast Int.lt_floor_add_one ((S.n j : ℚ) * x)⟩
  have fy : (v : ℝ) ≤ S.n j * y ∧ (S.n j : ℝ) * y < v + 1 := by
    subst hv
    exact ⟨by exact_mod_cast Int.floor_le ((S.n j : ℚ) * y),
      by exact_mod_cast Int.lt_floor_add_one ((S.n j : ℚ) * y)⟩
  have hlen : (S.n j : ℝ) * y - S.n j * x = 2 * (S.n j * r) := by
    rw [← mul_sub, hrl]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (v - u).toNat = m := ⟨_, rfl⟩
  have hvu : (0 : ℤ) ≤ v - u := by
    have : (0 : ℝ) ≤ (v : ℝ) - u := by linarith [fx.1, fy.2]
    exact_mod_cast this
  have hmr : (m : ℝ) = (v : ℝ) - u := by
    have : (m : ℤ) = v - u := by rw [← hm]; exact Int.toNat_of_nonneg hvu
    exact_mod_cast this
  have hn0 : (0 : ℝ) < S.n j := by exact_mod_cast hn
  have hmlo : (S.n j : ℝ) * r ≤ m := by linarith [fx.1, fy.2]
  have hmhi : (m : ℝ) ≤ 4 * r * S.n j := by linarith [fx.2, fy.1]
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := hn1.trans hmlo
    exact_mod_cast this
  have hmm0 : m0 ≤ m := by
    have : (m0 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := l11a_ratio 𝓜 h j m hr hm1 hn ((le_div_iff₀ hn0).2 (by linarith))
    ((div_le_iff₀ hn0).2 hmhi)
  rw [hk₁d] at hlo
  rw [hk₂d] at hhi
  have hU : 0 < S.unit j := h.pos j _ hn
  have hQm : 0 < S.Q j m := h.pos j _ hm1
  have hin : 0 < S.inUnit j := mul_pos hn0 hU
  have hD : r * k₁ * S.inUnit j ≤ bigD (S.Q j) m := by
    have := mul_le_mul (hmlo.trans (le_add_of_nonneg_right zero_le_one)) hlo
      (by positivity) (by positivity)
    unfold bigD Scales.inUnit
    linarith
  have hD0 : 0 < bigD (S.Q j) m := lt_of_lt_of_le (by positivity) hD
  have hbd : ∀ z : ℤ, |(z : ℝ)| ≤ M * S.inUnit j →
      |(z : ℝ)| ≤ max 1 (M / (r * k₁)) * bigD (S.Q j) m := by
    intro z hz
    calc |(z : ℝ)| ≤ M * S.inUnit j := hz
      _ = M / (r * k₁) * (r * k₁ * S.inUnit j) := by field_simp
      _ ≤ max 1 (M / (r * k₁)) * (r * k₁ * S.inUnit j) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ max 1 (M / (r * k₁)) * bigD (S.Q j) m :=
          mul_le_mul_of_nonneg_left hD (zero_le_one.trans (le_max_left _ _))
  have hs : ScalesUpTo lam b B (S.Q j) m :=
    ⟨fun k hk _ => h.pos j k hk, fun k k' hk hkk _ => h.ratio j k k' hk hkk,
      fun k hk _ θ' => h.moment j k hk θ'⟩
  have key := HQ m (S.Q j) hs hQ0 m hmm0 hm1 le_rfl (θ j + u * lam.rho) t ht1
  obtain ⟨-, hmp, hsh⟩ := hshift lam h.lam_mem
  refine (l11a_preserving (hmp u) ?_).trans (key.trans (ENNReal.ofReal_le_ofReal htC))
  rintro ω ⟨a, c, a', c', ha, hc, ha', hc', haa, hcc, hda, hdc, hgt⟩
  refine ⟨a, c, a', c', hbd a ha, hbd c hc, hbd a' ha', hbd c' hc', haa, hcc, ?_⟩
  simp only [← hsh]
  simp only [discAt, hu, hv, hm, div_sub_div_same, lt_div_iff₀ hU] at hgt
  refine lt_of_le_of_lt ?_ (lt_max_iff.2 hgt)
  have hG : 0 ≤ γ ^ b * (t + Real.log (2 / γ)) := by
    have : 0 ≤ Real.log (2 / γ) := Real.log_nonneg ((one_le_div hγ).2 (by linarith))
    exact mul_nonneg (Real.rpow_nonneg hγ.le _) (by linarith)
  have hΔ : max ((a' : ℝ) - a) ((c' : ℝ) - c) / (γ * bigD (S.Q j) m) ≤ ε / 2 / (CL * k₂) := by
    rw [div_le_iff₀ (mul_pos hγ hD0)]
    calc max ((a' : ℝ) - a) ((c' : ℝ) - c)
        ≤ ε / 2 * (γ * (r * k₁)) / (CL * k₂) * S.inUnit j := max_le hda hdc
      _ = ε / 2 / (CL * k₂) * (γ * (r * k₁ * S.inUnit j)) := by ring
      _ ≤ ε / 2 / (CL * k₂) * (γ * bigD (S.Q j) m) := by gcongr
  calc CL * (max ((a' : ℝ) - a) ((c' : ℝ) - c) / (γ * bigD (S.Q j) m)
          + γ ^ b * (t + Real.log (2 / γ))) * S.Q j m
      ≤ CL * (ε / 2 / (CL * k₂) + γ ^ b * (t + Real.log (2 / γ))) * (k₂ * S.unit j) := by
        refine mul_le_mul ?_ hhi hQm.le (mul_nonneg hCL.le (add_nonneg (by positivity) hG))
        exact mul_le_mul_of_nonneg_left (add_le_add hΔ le_rfl) hCL.le
    _ = (ε / 2 + CL * k₂ * (γ ^ b * (t + Real.log (2 / γ)))) * S.unit j := by
        field_simp
    _ ≤ ε * S.unit j := mul_le_mul_of_nonneg_right (by linarith) hU.le

end ArwHyper
