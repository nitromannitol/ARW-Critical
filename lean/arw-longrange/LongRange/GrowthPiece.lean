/-
The numbers of long jumps at least double from one level to the next, which gives the bounds needed
by the two error terms. The product of the number of boxes of a level and the weight of its
long-jump component is at least `Θ ≥ 8`.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

theorem GrowthPiece_holds : GrowthPiece := by
  intro hsplit d lam c₀ C₀ α hset
  dsimp only
  set sc := scaleOf d lam c₀ α with hsc
  set Θ := bigTheta d lam c₀ α with hΘ
  have h8 : 8 * ((kOf lam : ℝ) + 1) ≤ Θ := hset.2.2.2.2.2.2.2.2.2.2.1
  have hk0 : (0 : ℝ) ≤ kOf lam := Nat.cast_nonneg _
  have hΘ8 : (8 : ℝ) ≤ Θ := by linarith
  have hprod : ∀ n, 1 ≤ n → Θ ≤ (kn sc n : ℝ) * omegaN d sc n := by
    intro n hn
    have h := hsplit d lam c₀ C₀ α hset n hn
    dsimp only at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
    have h1 : (1 : ℝ) ≤ 2 ^ (((n : ℝ) - 1) / 2) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact Real.one_le_rpow one_le_two (by linarith)
    exact (le_mul_of_one_le_right (by linarith) h1).trans h
  have hm1 : ⌈Θ / 4⌉₊ ≤ mOut d sc 1 := by
    change ⌈Θ / 4⌉₊ ≤ ⌈(sc.K : ℝ) * omegaN d sc 1 / 4⌉₊
    have h := hprod 1 le_rfl
    have hk1 : kn sc 1 = sc.K := by simp [kn]
    rw [hk1] at h
    exact Nat.ceil_mono (by linarith)
  have hstep : ∀ m, 2 * mOut d sc (m + 1) ≤ mOut d sc (m + 2) := by
    intro m
    have h := hprod (m + 2) (by omega)
    have h2 : (kn sc (m + 2) : ℝ) * (mOut d sc (m + 1) : ℝ) * omegaN d sc (m + 2) / 4
        ≤ (mOut d sc (m + 2) : ℝ) := Nat.le_ceil _
    have h3 : (8 : ℝ) * mOut d sc (m + 1)
        ≤ (kn sc (m + 2) : ℝ) * omegaN d sc (m + 2) * mOut d sc (m + 1) :=
      mul_le_mul_of_nonneg_right (hΘ8.trans h) (Nat.cast_nonneg _)
    have h4 : (2 : ℝ) * mOut d sc (m + 1) ≤ mOut d sc (m + 2) := by linarith
    exact_mod_cast h4
  have hpow : ∀ m, 2 ^ m * mOut d sc 1 ≤ mOut d sc (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc 2 ^ (m + 1) * mOut d sc 1 = 2 * (2 ^ m * mOut d sc 1) := by ring
        _ ≤ 2 * mOut d sc (m + 1) := Nat.mul_le_mul_left 2 ih
        _ ≤ mOut d sc (m + 2) := hstep m
  have hlow : 2 * kOf lam + 2 ≤ mOut d sc 1 := by
    have h1 : ((2 * kOf lam + 2 : ℕ) : ℝ) ≤ (⌈Θ / 4⌉₊ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      push_cast
      linarith
    exact (Nat.cast_le.1 h1).trans hm1
  refine ⟨(Nat.le_ceil _).trans (by exact_mod_cast hm1), fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm := hpow m
  have hJ1 : jStar d lam c₀ α ≤ mOut d sc 1 / 2 :=
    (min_le_left _ _).trans (Nat.div_le_div_right hm1)
  have hJK : jStar d lam c₀ α ≤ sc.K := min_le_right _ _
  have hJ2 : 2 ^ m * jStar d lam c₀ α * 2 ≤ mOut d sc (m + 1) := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le two_pos).1 hJ1)).trans hm
  have hJm : 2 ^ m * jStar d lam c₀ α ≤ mOut d sc (m + 1) / 2 :=
    (Nat.le_div_iff_mul_le two_pos).2 hJ2
  refine ⟨hstep m, ?_, ?_, ?_⟩
  · change kOf lam ≤ mOut d sc (m + 1) / 2
    have h1 : mOut d sc 1 ≤ mOut d sc (m + 1) :=
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)).trans hm
    omega
  · rw [Nat.add_sub_cancel]
    refine le_min hJm ?_
    change 2 ^ m * jStar d lam c₀ α ≤ 2 ^ (m + 1 + 1 - 1) * sc.K
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) hJK
  · rw [Nat.add_sub_cancel]
    have h := hprod (m + 1 + 1) (by omega)
    have h1 : (2 : ℝ) ^ m * (jStar d lam c₀ α : ℝ) * 2 ≤ (mOut d sc (m + 1) : ℝ) := by
      exact_mod_cast hJ2
    have h3 : (8 : ℝ) * mOut d sc (m + 1)
        ≤ (kn sc (m + 1 + 1) : ℝ) * omegaN d sc (m + 1 + 1) * mOut d sc (m + 1) :=
      mul_le_mul_of_nonneg_right (hΘ8.trans h) (Nat.cast_nonneg _)
    linarith

end Short
end ArwLongrange
