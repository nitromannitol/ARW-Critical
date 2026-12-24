/-
The odometer divided by its mean tends to one almost surely: the Gaussian tail is summable
along sparse times, and monotonicity fills the gaps.
-/
import D4.Stage3.Pieces
import D4.Stage3.Proofs.RT1_l2
import D4.Stage2.All2
import Sandpile.Support.HeightLower

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem RT2_as_holds : RT2_as := by
  intro hT ν hν x
  obtain ⟨c, hc, htail⟩ := hT
  set γ : Measure ℝ := gaussianReal 0 (ν ^ 2).toNNReal with hγ
  have hint : Integrable id γ :=
    (memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
  have hpos : Integrable (fun z => max z 0) γ := hint.pos_part
  have hmean : ∫ z, z ∂γ = 0 := integral_id_gaussianReal
  set M : ℕ → ℝ := fun j => Sandpile.meanOdometer (massesLaw ν) j with hM
  have hmono : Monotone M := Sandpile.meanOdometer_mono (d := 4) (by norm_num) γ hpos
  set n : ℕ → ℕ := Sandpile.scaleTime 2 with hn
  obtain ⟨c₁, hc₁, hlow⟩ := RT1_l2_mean ν hν
  have hlown : ∀ᶠ k in atTop, c₁ * Real.log (n k) ≤ M (n k) :=
    (Sandpile.tendsto_scaleTime 2).eventually hlow
  have hn2 : ∀ k, 2 ≤ n k := fun k => Sandpile.le_scaleTime 2 k
  have hL : ∀ k, 0 < Real.log (n k) := fun k =>
    Real.log_pos (by exact_mod_cast (hn2 k))
  have hBC : ∀ m : ℕ, ∀ᵐ σ ∂massesLaw ν, ∀ᶠ k in atTop,
      |Sandpile.odometer σ (n k) x - M (n k)| < 1 / ((m : ℝ) + 1) * M (n k) := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    set β : ℝ := c * δ ^ 2 * c₁ ^ 2 / ν ^ 2 with hβ
    have hβpos : 0 < β := by positivity
    set s : ℕ → Set (Z4 → ℝ) := fun k => {σ | c₁ * Real.log (n k) ≤ M (n k) ∧
      δ * M (n k) ≤ |Sandpile.odometer σ (n k) x - M (n k)|} with hs
    set g : ℕ → ℝ := fun k => 2 * Real.exp (-(β * (k : ℝ) ^ ((1 : ℝ) / 2))) with hg
    have hbound : ∀ k, massesLaw ν (s k) ≤ ENNReal.ofReal (g k) := by
      intro k
      by_cases hk : c₁ * Real.log (n k) ≤ M (n k)
      swap
      · have : s k = ∅ := Set.eq_empty_of_forall_notMem fun σ h => hk h.1
        simp [this]
      have h0 : 0 ≤ c₁ * Real.log (n k) := mul_nonneg hc₁.le (hL k).le
      have hu : 0 ≤ δ * M (n k) := mul_nonneg hδpos.le (h0.trans hk)
      refine (measure_mono (fun σ h => h.2)).trans
        ((htail ν hν (n k) (hn2 k) x _ hu).trans (ENNReal.ofReal_le_ofReal ?_))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
      have h1 : β * (k : ℝ) ^ ((1 : ℝ) / 2) ≤ β * Real.log (n k) := by
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Sandpile.sqrt_le_log_scaleTime 2 k) hβpos.le
      have h2 : (c₁ * Real.log (n k)) ^ 2 ≤ M (n k) ^ 2 := pow_le_pow_left₀ h0 hk 2
      have h3 : β * Real.log (n k) =
          c * δ ^ 2 * (c₁ * Real.log (n k)) ^ 2 / (ν ^ 2 * Real.log (n k)) := by
        have := (hL k).ne'
        rw [hβ]
        field_simp
      have h4 : c * (δ * M (n k)) ^ 2 = c * δ ^ 2 * M (n k) ^ 2 := by ring
      refine h1.trans (h3.le.trans ?_)
      rw [h4]
      have := hL k
      gcongr
    have hsum : ∑' k, massesLaw ν (s k) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
      have hgs : Summable g :=
        (Sandpile.summable_exp_neg_rpow hβpos (by norm_num : (0 : ℝ) < 1 / 2)).mul_left 2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with σ hσ
    filter_upwards [hσ, hlown] with k h1 h2
    by_contra h
    exact h1 ⟨h2, not_lt.1 h⟩
  filter_upwards [ae_all_iff.2 hBC] with σ hσ
  refine Sandpile.tendsto_ratio_of_scales (u := fun j => Sandpile.odometer σ j x)
    (Sandpile.odometer_mono σ x) hmono (Sandpile.tendsto_scaleTime 2) fun δ hδ => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hratio : ∀ᶠ k in atTop, M (n (k + 1)) ≤ (1 + δ) * M (n k) :=
    Sandpile.meanOdometer_scale_ratio (d := 4) (by norm_num) γ hint hmean hpos 2 hδ
  refine eventually_atTop.1 ?_
  filter_upwards [hσ m, hratio, hlown] with k h1 h2 h3
  have hMpos : 0 < M (n k) := lt_of_lt_of_le (mul_pos hc₁ (hL k)) h3
  have h4 := abs_lt.1 (h1.trans_le (mul_le_mul_of_nonneg_right hm.le hMpos.le))
  exact ⟨hMpos, by linarith [h4.1], by linarith [h4.2], h2⟩

end D4
