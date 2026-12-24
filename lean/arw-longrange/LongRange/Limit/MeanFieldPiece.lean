/-
`MeanFieldPiece`: `θ(ρ_⋆ + δ) ∼ δ / s`. By `eq:loc` at a large exponent `q`, `ρ_⋆ + δ = r_h + δ'`
with `δ' = δ (1 + O(ε))`, and the two survival bounds at `r_h + δ'` give the limit.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

/-- Along `α → 0+` the normalizing constant is positive and tends to `0`. -/
private lemma eps_along (hM : WalkMassPiece) {d : ℕ} (hd : 1 ≤ d) {α : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝[>] 0)) :
    (∀ᶠ m in atTop, 0 < eps d (α m)) ∧ Tendsto (fun m => eps d (α m)) atTop (𝓝 0) := by
  obtain ⟨-, c, C, hc, -, hb⟩ := hM d hd
  obtain ⟨h0, hpos⟩ := tendsto_nhdsWithin_iff.1 hα
  have hmem : ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) := by
    filter_upwards [hpos, h0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with m h1 h2
    exact ⟨h1, h2⟩
  have hp : ∀ᶠ m in atTop, 0 < eps d (α m) := by
    filter_upwards [hmem] with m hm
    exact (mul_pos hc hm.1).trans_le (hb _ hm).1
  refine ⟨hp, squeeze_zero' (g := fun m => C * α m) (hp.mono fun m h => h.le) ?_ ?_⟩
  · filter_upwards [hmem] with m hm
    exact (hb _ hm).2.1
  · simpa using h0.const_mul C

theorem MeanFieldPiece_holds : MeanFieldPiece := by
  intro hM hloc hlow hup d hd lam hlam k hk α δ hα hδ hδpos hδk
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = ⌈k⌉₊ + 2 := ⟨_, rfl⟩
  have hk2 : 2 ≤ k' := by omega
  have hkk : k + 1 ≤ (k' : ℝ) := by
    have := Nat.le_ceil k
    rw [hk']
    push_cast
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = k' + 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 10 * (seedB d k' + k' + 1) + q + 1 := ⟨_, rfl⟩
  have hh' : 10 * (seedB d k' + k' + 1) < h := by omega
  obtain ⟨C, α₁, hC, hα₁, hL⟩ := hloc d hd lam hlam q h (by omega) (by omega)
  obtain ⟨hεpos, hε⟩ := eps_along hM hd hα
  obtain ⟨h0, hαpos⟩ := tendsto_nhdsWithin_iff.1 hα
  have hmem : ∀ a : ℝ, 0 < a → ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) a := fun a ha => by
    filter_upwards [hαpos, h0.eventually_le_const ha] with m h1 h2
    exact ⟨h1, h2⟩
  set s := sOf lam with hs
  have hs0 : 0 < s := by
    rw [hs]
    unfold sOf
    positivity
  set δ' := fun m => δ m + rhoStar d lam (α m) - rCrit d lam (α m) h with hδ'
  -- the shift of the centre is small against `δ`
  have hshift : ∀ᶠ m in atTop, |δ' m - δ m| ≤ C * eps d (α m) * δ m := by
    filter_upwards [hmem α₁ hα₁, hεpos, hε.eventually_le_const one_pos] with m hm hp h1
    have e : δ' m - δ m = rhoStar d lam (α m) - rCrit d lam (α m) h := by
      simp only [hδ']
      ring
    have hpow : eps d (α m) ^ q ≤ eps d (α m) * δ m := by
      have hle : k + 1 ≤ (q : ℝ) := by
        have : (k' : ℝ) ≤ q := by exact_mod_cast (by omega : k' ≤ q)
        linarith
      calc eps d (α m) ^ q = eps d (α m) ^ (q : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ eps d (α m) ^ (k + 1) := Real.rpow_le_rpow_of_exponent_ge hp h1 hle
        _ = eps d (α m) * eps d (α m) ^ k := by
          rw [Real.rpow_add hp, Real.rpow_one, mul_comm]
        _ ≤ eps d (α m) * δ m := mul_le_mul_of_nonneg_left (hδk m) hp.le
    rw [e, mul_assoc]
    exact (hL _ hm).trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hCε : Tendsto (fun m => C * eps d (α m)) atTop (𝓝 0) := by simpa using hε.const_mul C
  have hratio : Tendsto (fun m => δ' m / δ m) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hCε
    filter_upwards [hshift] with m hm
    have hd0 := hδpos m
    rw [Real.norm_eq_abs, div_sub_one hd0.ne', abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    exact hm
  have hδ'0 : Tendsto δ' atTop (𝓝 0) := by
    have := hratio.mul hδ
    rw [one_mul] at this
    exact this.congr fun m => div_mul_cancel₀ _ (hδpos m).ne'
  -- `δ'` is in the range of the two survival bounds
  have hrange : ∀ᶠ m in atTop, eps d (α m) ^ k' ≤ δ' m ∧ 0 < δ' m := by
    filter_upwards [hshift, hεpos, hε.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hCε.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with m hm hp h2 hC2
    have hd0 := hδpos m
    have hhalf : δ m / 2 ≤ δ' m := by
      have h3 := (abs_le.1 (hm.trans (mul_le_mul_of_nonneg_right hC2 hd0.le))).1
      linarith
    have hpow : eps d (α m) ^ k' ≤ δ m / 2 := by
      calc eps d (α m) ^ k' = eps d (α m) ^ (k' : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ eps d (α m) ^ (k + 1) :=
          Real.rpow_le_rpow_of_exponent_ge hp (by linarith) hkk
        _ = eps d (α m) ^ k * eps d (α m) := by rw [Real.rpow_add hp, Real.rpow_one]
        _ ≤ δ m * (1 / 2) := mul_le_mul (hδk m) h2 hp.le hd0.le
        _ = δ m / 2 := by ring
    exact ⟨hpow.trans hhalf, by linarith⟩
  have hmain : Tendsto (fun m => theta d lam (α m) (rhoStar d lam (α m) + δ m) / (δ' m / s))
      atTop (𝓝 1) := by
    have hbound : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop,
        |theta d lam (α m) (rhoStar d lam (α m) + δ m) / (δ' m / s) - 1| ≤ η := by
      intro η hη
      obtain ⟨α₂, δ₂, hα₂, hδ₂, hlo⟩ := hlow d hd lam hlam k' h hk2 hh' η hη
      obtain ⟨α₃, δ₃, hα₃, hδ₃, hhi⟩ := hup d hd lam hlam k' h hk2 hh' η hη
      filter_upwards [hmem α₂ hα₂, hmem α₃ hα₃, hrange, hδ'0.eventually_le_const hδ₂,
        hδ'0.eventually_le_const hδ₃] with m hm₂ hm₃ hr h₂ h₃
      have e : rCrit d lam (α m) h + δ' m = rhoStar d lam (α m) + δ m := by
        simp only [hδ']
        ring
      have h4 := hlo _ hm₂ (δ' m) ⟨hr.1, h₂⟩
      have h5 := hhi _ hm₃ (δ' m) ⟨hr.1, h₃⟩
      rw [e, ← hs] at h4 h5
      have hpos : 0 < δ' m / s := div_pos hr.2 hs0
      rw [mul_div_assoc] at h4 h5
      have h6 := (le_div_iff₀ hpos).2 h4
      have h7 := (div_le_iff₀ hpos).2 h5
      rw [abs_le]
      constructor <;> linarith
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hbound (η / 2) (half_pos hη)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    linarith
  have := hmain.mul hratio
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [hrange] with m hr
  have h1 := (hδpos m).ne'
  have h2 := hr.2.ne'
  have h3 := hs0.ne'
  field_simp

end StageB
end ArwLongrange
