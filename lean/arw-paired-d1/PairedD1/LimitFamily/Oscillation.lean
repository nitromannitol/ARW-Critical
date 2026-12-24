/-
Activated random walk in dimension one: the oscillation of the responses on a small box.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A small `γ` makes the second term of the increase bound small. -/
private lemma l4c_gamma {b t C η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ g : ℝ, 0 < g ∧ g < 1 / 4 ∧ C * (g ^ b * (t + Real.log (2 / g))) ≤ η := by
  have h0 : Tendsto (fun g : ℝ => g ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hb
  have h2 : Tendsto (fun g : ℝ => C * ((t + Real.log 2) * g ^ b - Real.log g * g ^ b))
      (𝓝[>] 0) (𝓝 (C * ((t + Real.log 2) * 0 - 0))) :=
    ((h0.const_mul _).sub h1).const_mul C
  rw [mul_zero, sub_zero, mul_zero] at h2
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      C * ((t + Real.log 2) * g ^ b - Real.log g * g ^ b) < η := h2.eventually_lt_const hη
  have h4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 / 4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have h5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  obtain ⟨g, ⟨hg3, hg4⟩, hg5⟩ := ((h3.and h4).and h5).exists
  refine ⟨g, hg5, hg4, le_of_eq_of_le ?_ hg3.le⟩
  rw [Real.log_div two_ne_zero hg5.ne']
  ring

theorem L4c_holds (𝓜 : Set Model) : L4c 𝓜 := by
  intro hInc hGap lam b B hc α γ ε hε
  have hb := hc.2.1
  obtain ⟨CI, hCI, hInc⟩ := hInc lam b B hc
  have hL : (1 : ℝ) ≤ |α| + |γ| + 4 := by
    have h1 := abs_nonneg α
    have h2 := abs_nonneg γ
    linarith
  obtain ⟨CL, hCL, hInc⟩ := hInc _ hL
  set t : ℝ := max 1 (Real.log (2 * CI / ε)) with htdef
  have ht1 : 1 ≤ t := le_max_left _ _
  have htp : CI * Real.exp (-t) ≤ ε / 2 := by
    have h1 : 0 < 2 * CI / ε := by positivity
    have h2 : Real.exp (-t) ≤ (2 * CI / ε)⁻¹ := by
      rw [← Real.exp_log h1, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
    refine (mul_le_mul_of_nonneg_left h2 hCI.le).trans_eq ?_
    field_simp
  obtain ⟨g, hg0, hg4, hgs⟩ := l4c_gamma (b := b) (t := t) (C := CL) (η := ε / 6) hb
    (by positivity)
  set δ₁ : ℝ := min 1 (ε * g / (36 * CL)) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
  obtain ⟨δ, QG, mG, hδ, hδle, hGap⟩ := hGap lam b B hc α γ (ε / 3) δ₁ (by positivity) hδ₁
  have hδ1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδ3 : δ ≤ ε * g / (36 * CL) := hδle.trans (min_le_right _ _)
  obtain ⟨QI, mI, hInc⟩ := hInc g hg0 hg4
  refine ⟨δ, max QI QG, max mI mG, hδ, ?_⟩
  intro n Q hQ hQ1 m hm0 hm1 hmn θ
  have hQm : 0 < Q m := hQ.pos m hm1 hmn
  have hD : 0 < bigD Q m := by
    unfold bigD
    positivity
  have hQI : QI ≤ Q 1 := (le_max_left _ _).trans hQ1
  have hQG : QG ≤ Q 1 := (le_max_right _ _).trans hQ1
  have hmI : mI ≤ m := (le_max_left _ _).trans hm0
  have hmG : mG ≤ m := (le_max_right _ _).trans hm0
  have hgap := hGap n Q hQ hQG m hmG hm1 hmn θ
  set G : Set LineEnv := {ω | ¬ ∃ a c a' c' : ℤ,
      |(a : ℝ) - (α - 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
      |(c : ℝ) - (γ - 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
      |(a' : ℝ) - (α + 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
      |(c' : ℝ) - (γ + 2 * δ) * bigD Q m| ≤ δ * bigD Q m ∧
      bigger (resp lam θ ω 0 m a c - resp lam θ ω 0 m a' c') ≤ ε / 3 * Q m} with hGdef
  set I : Set LineEnv := {ω | ∃ a c a' c' : ℤ,
      |(a : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧ |(c : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧
      |(a' : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧ |(c' : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧
      a ≤ a' ∧ c ≤ c' ∧
      CL * (max ((a' : ℝ) - a) ((c' : ℝ) - c) / (g * bigD Q m)
          + g ^ b * (t + Real.log (2 / g))) * Q m
        < max ((resp lam θ ω 0 m a' c').1 - (resp lam θ ω 0 m a c).1)
            ((resp lam θ ω 0 m a' c').2 - (resp lam θ ω 0 m a c).2)} with hIdef
  have hI : lawLeft lam I ≤ ENNReal.ofReal (CI * Real.exp (-t)) :=
    hInc n Q hQ hQI m hmI hm1 hmn θ t ht1
  refine (measure_mono (t := I ∪ G) fun ω hω => ?_).trans ?_
  swap
  · refine (measure_union_le _ _).trans ((add_le_add hI hgap).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hnI, hnG⟩ := hcon
  rw [hGdef, Set.mem_ofPred_eq, not_not] at hnG
  obtain ⟨A, C, A', C', hA, hC, hA', hC', hAA⟩ := hnG
  obtain ⟨a, c, a', c', ha, hcc, ha', hcc', hlt⟩ := hω
  have hδD : δ * bigD Q m ≤ 1 * bigD Q m := mul_le_mul_of_nonneg_right hδ1 hD.le
  have hδD0 : 0 < δ * bigD Q m := mul_pos hδ hD
  have hαD1 : α * bigD Q m ≤ |α| * bigD Q m := mul_le_mul_of_nonneg_right (le_abs_self _) hD.le
  have hαD2 : -|α| * bigD Q m ≤ α * bigD Q m :=
    mul_le_mul_of_nonneg_right (neg_abs_le _) hD.le
  have hγD1 : γ * bigD Q m ≤ |γ| * bigD Q m := mul_le_mul_of_nonneg_right (le_abs_self _) hD.le
  have hγD2 : -|γ| * bigD Q m ≤ γ * bigD Q m :=
    mul_le_mul_of_nonneg_right (neg_abs_le _) hD.le
  have hαD0 : 0 ≤ |α| * bigD Q m := mul_nonneg (abs_nonneg _) hD.le
  have hγD0 : 0 ≤ |γ| * bigD Q m := mul_nonneg (abs_nonneg _) hD.le
  have hbA := abs_le.1 hA
  have hbC := abs_le.1 hC
  have hbA' := abs_le.1 hA'
  have hbC' := abs_le.1 hC'
  -- every point of the box lies between the two anchors
  have key : ∀ x y : ℤ, |(x : ℝ) - α * bigD Q m| ≤ δ * bigD Q m →
      |(y : ℝ) - γ * bigD Q m| ≤ δ * bigD Q m →
      (resp lam θ ω 0 m x y).1 - (resp lam θ ω 0 m A C).1 ≤ ε / 3 * Q m ∧
      (resp lam θ ω 0 m x y).2 - (resp lam θ ω 0 m A C).2 ≤ ε / 3 * Q m ∧
      (resp lam θ ω 0 m A' C').1 - (resp lam θ ω 0 m x y).1 ≤ ε / 3 * Q m ∧
      (resp lam θ ω 0 m A' C').2 - (resp lam θ ω 0 m x y).2 ≤ ε / 3 * Q m := by
    intro x y hx hy
    have hbx := abs_le.1 hx
    have hby := abs_le.1 hy
    have hinc : ∀ p q r s : ℤ,
        |(p : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m → |(q : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m →
        |(r : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m → |(s : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m →
        (p : ℝ) ≤ r → (q : ℝ) ≤ s → (r : ℝ) - p ≤ 6 * δ * bigD Q m →
        (s : ℝ) - q ≤ 6 * δ * bigD Q m →
        max ((resp lam θ ω 0 m r s).1 - (resp lam θ ω 0 m p q).1)
            ((resp lam θ ω 0 m r s).2 - (resp lam θ ω 0 m p q).2) ≤ ε / 3 * Q m := by
      intro p q r s hp hq hr hs hpr hqs h1 h2
      have hfrac : max ((r : ℝ) - p) ((s : ℝ) - q) / (g * bigD Q m) ≤ 6 * δ / g := by
        rw [div_le_div_iff₀ (mul_pos hg0 hD) hg0]
        have := mul_le_mul_of_nonneg_right (max_le h1 h2) hg0.le
        linarith
      have h6 : CL * (6 * δ / g) ≤ ε / 6 := by
        have h7 := (le_div_iff₀ (by positivity : (0 : ℝ) < 36 * CL)).1 hδ3
        rw [← mul_div_assoc, div_le_iff₀ hg0]
        linarith
      have hle : CL * (max ((r : ℝ) - p) ((s : ℝ) - q) / (g * bigD Q m)
          + g ^ b * (t + Real.log (2 / g))) ≤ ε / 3 := by
        refine (mul_le_mul_of_nonneg_left (add_le_add hfrac le_rfl) hCL.le).trans ?_
        rw [mul_add]
        linarith
      refine le_trans (not_lt.1 fun h => hnI ?_) (mul_le_mul_of_nonneg_right hle hQm.le)
      rw [hIdef, Set.mem_ofPred_eq]
      exact ⟨p, q, r, s, hp, hq, hr, hs, by exact_mod_cast hpr, by exact_mod_cast hqs, h⟩
    have Lx : |(x : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m := abs_le.2 ⟨by linarith, by linarith⟩
    have Ly : |(y : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m := abs_le.2 ⟨by linarith, by linarith⟩
    have LA : |(A : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m := abs_le.2 ⟨by linarith, by linarith⟩
    have LC : |(C : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m := abs_le.2 ⟨by linarith, by linarith⟩
    have LA' : |(A' : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m := abs_le.2 ⟨by linarith, by linarith⟩
    have LC' : |(C' : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m := abs_le.2 ⟨by linarith, by linarith⟩
    have low := max_le_iff.1 (hinc A C x y LA LC Lx Ly (by linarith) (by linarith)
      (by linarith) (by linarith))
    have high := max_le_iff.1 (hinc x y A' C' Lx Ly LA' LC' (by linarith) (by linarith)
      (by linarith) (by linarith))
    exact ⟨low.1, low.2, high.1, high.2⟩
  obtain ⟨u1, u2, u3, u4⟩ := key a c ha hcc
  obtain ⟨v1, v2, v3, v4⟩ := key a' c' ha' hcc'
  have hgap1 := abs_le.1 ((le_max_left _ _).trans hAA)
  have hgap2 := abs_le.1 ((le_max_right _ _).trans hAA)
  rw [Prod.fst_sub] at hgap1
  rw [Prod.snd_sub] at hgap2
  refine absurd hlt (not_lt.2 (max_le (abs_le.2 ?_) (abs_le.2 ?_)))
  · rw [Prod.fst_sub]
    constructor <;> linarith [hgap1.1, hgap1.2]
  · rw [Prod.snd_sub]
    constructor <;> linarith [hgap2.1, hgap2.2]

end ArwHyper
