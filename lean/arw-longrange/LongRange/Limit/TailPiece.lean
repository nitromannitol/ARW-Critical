/-
The scaling at `ρ_⋆` (line 301): `eq:tail` at `r_h` for a deep enough lookback, moved to `ρ_⋆` by
`eq:loc`, since `√n |ρ_⋆ - r_h| ≤ C ε^(q - K)` for `n ≤ ε^(-2 K)`.
-/
import LongRange.StageBLimitPieces

open ArwMonotonicity ArwDensity Filter
open scoped Topology ENNReal

namespace ArwLongrange
namespace StageB

theorem TailPiece_holds : TailPiece := by
  intro mass loc root d hd lam hlam k hk α n r a hα hn hsize hr hnear x hx
  obtain ⟨-, c, C, hc, -, heps⟩ := mass d hd
  set K : ℕ := max 3 ⌈k⌉₊ with hK
  set h : ℕ := 10 * (seedB d K + K + 1) + 1 with hh
  have hK3 : 3 ≤ K := le_max_left _ _
  have hkK : k ≤ K := (Nat.le_ceil k).trans (by exact_mod_cast le_max_right _ _)
  obtain ⟨C', α₀, -, hα₀, hloc⟩ := loc d hd lam hlam (K + 1) h (by omega) (by omega)
  have hα0 : Tendsto α atTop (𝓝 0) := hα.mono_right nhdsWithin_le_nhds
  have small : ∀ b : ℝ, 0 < b → ∀ᶠ m in atTop, α m ∈ Set.Ioc 0 b := fun b hb => by
    filter_upwards [hα.eventually self_mem_nhdsWithin, hα0.eventually (Iic_mem_nhds hb)]
      with m h1 h2
    exact ⟨h1, h2⟩
  have hε0 : Tendsto (fun m => eps d (α m)) atTop (𝓝 0) := by
    have hC : Tendsto (fun m => C * α m) atTop (𝓝 0) := by
      simpa using hα0.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
    · filter_upwards [small (1 / 4) (by norm_num)] with m hm
      exact (mul_pos hc hm.1).le.trans (heps _ hm).1
    · filter_upwards [small (1 / 4) (by norm_num)] with m hm
      exact (heps _ hm).2.1
  have good : ∀ᶠ m in atTop, α m ∈ Set.Ioc 0 α₀ ∧ 0 < eps d (α m) ∧ eps d (α m) ≤ 1 := by
    filter_upwards [small α₀ hα₀, small (1 / 4) (by norm_num),
      hε0.eventually (Iic_mem_nhds one_pos)] with m h1 h2 h3
    exact ⟨h1, (mul_pos hc h2.1).trans_le (heps _ h2).1, h3⟩
  have size : ∀ m, 0 < eps d (α m) → eps d (α m) ≤ 1 →
      (n m : ℝ) ≤ (eps d (α m))⁻¹ ^ (2 * K) := by
    intro m h0 h1
    refine (hsize m).trans ?_
    rw [Real.rpow_neg h0.le, ← Real.inv_rpow h0.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ h0).2 h1) ?_
    push_cast
    linarith
  have move : Tendsto (fun m => Real.sqrt (n m) * (rhoStar d lam (α m) - rCrit d lam (α m) h))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun m => C' * eps d (α m)) ?_ (by simpa using hε0.const_mul C')
    filter_upwards [good] with m ⟨h1, h0, h2⟩
    set ε := eps d (α m) with hε
    have hs : Real.sqrt (n m) ≤ ε⁻¹ ^ K := by
      refine Real.sqrt_le_iff.2 ⟨pow_nonneg (inv_nonneg.2 h0.le) _, ?_⟩
      rw [← pow_mul, Nat.mul_comm]
      exact size m h0 h2
    have hC' : 0 ≤ C' * ε ^ (K + 1) := (abs_nonneg _).trans (hloc _ h1)
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
    refine (mul_le_mul hs (hloc _ h1) (abs_nonneg _)
      (pow_nonneg (inv_nonneg.2 h0.le) _)).trans_eq ?_
    rw [← hε, pow_succ, inv_pow]
    field_simp
  have near : Tendsto (fun m => Real.sqrt (n m) * (r m - rCrit d lam (α m) h)) atTop (𝓝 a) := by
    have := hnear.add move
    rw [add_zero] at this
    refine this.congr fun m => ?_
    ring
  obtain ⟨M, hM⟩ := eventually_atTop.1 good
  have shift : Tendsto (fun m : ℕ => m + M) atTop atTop := tendsto_add_atTop_nat M
  have W : Window d lam K h a (fun m => α (m + M)) (fun m => n (m + M)) (fun m => r (m + M)) :=
    ⟨hα.comp shift, hn.comp shift,
      fun m => size _ (hM _ (Nat.le_add_left M m)).2.1 (hM _ (Nat.le_add_left M m)).2.2,
      fun m => hr _, near.comp shift⟩
  have := root d hd lam hlam K h (by omega) (by omega) a _ _ _ W x hx
  exact ⟨(tendsto_add_atTop_iff_nat M).1 this.1, (tendsto_add_atTop_iff_nat M).1 this.2⟩

end StageB
end ArwLongrange
