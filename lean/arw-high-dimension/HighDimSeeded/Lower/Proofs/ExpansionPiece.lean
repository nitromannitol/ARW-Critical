/-
The lower and the upper bound on the survival threshold, together with the expansion of the
reference densities `r_h`, give the localization of the threshold near `r_h`, its expansion to
every order in `1/(2d)`, and in particular its expansion to second order.
-/
import HighDimSeeded.Lower.Pieces2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded.Lower

/-- The small parameter `1/(2d)` is nonnegative. -/
lemma tau_nonneg (d : ℕ) : 0 ≤ tauOf d := by
  unfold tauOf
  positivity

/-- The small parameter `1/(2d)` is at most one for `d ≥ 1`. -/
private lemma tau_le_one {d : ℕ} (hd : 0 < d) : tauOf d ≤ 1 := by
  unfold tauOf
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_one (by positivity)]
  linarith

/-- For `0 ≤ τ ≤ 1` a higher power of `τ` with any constant is bounded by a lower power with the
absolute value of the constant. -/
private lemma scale {C τ : ℝ} {m n : ℕ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hmn : m ≤ n) :
    C * τ ^ n ≤ |C| * τ ^ m :=
  calc C * τ ^ n ≤ |C| * τ ^ n := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h0 n)
    _ ≤ |C| * τ ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 hmn) (abs_nonneg C)

/-- The two one-sided bounds with the same `q` and `h` give the two-sided one. -/
private lemma localization (hL : LowerBoundStatement) (hU : UpperBoundStatement) :
    LocalizationStatement := by
  intro lam hlam q h hq hqh
  obtain ⟨C₁, d₁, h₁⟩ := hL lam hlam q h hq hqh
  obtain ⟨C₂, d₂, h₂⟩ := hU lam hlam q h hq hqh
  refine ⟨max C₁ C₂, max d₁ d₂, fun d hd => ?_⟩
  have e₁ := h₁ d (le_of_max_le_left hd)
  have e₂ := h₂ d (le_of_max_le_right hd)
  have ht : 0 ≤ tauOf d ^ q := pow_nonneg (tau_nonneg d) q
  have m₁ := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) ht
  have m₂ := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) ht
  rw [abs_le]
  constructor <;> linarith

/-- The threshold is within `O(τ^(q+4))` of `r_h` with `h = 2(q+4)`, and `r_h` has the
expansion to order `q` (to order one when `q = 0`); together they give the expansion of the
threshold, with the coefficients `c` of the expansion of `r_h`. -/
lemma expansion_of_rh (hLoc : LocalizationStatement) {lam : ℝ} (hlam : 0 < lam) {c : ℕ → ℝ}
    (hc : ∀ q h : ℕ, 1 ≤ q → 4 ≤ h → 2 * q ≤ h → ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rh d lam h - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j| ≤ C * tauOf d ^ (q + 1))
    (q : ℕ) : ∃ C : ℝ, ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      |rhoStar d lam - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j|
        ≤ C * tauOf d ^ (q + 1) := by
  obtain ⟨C₁, d₁, h₁⟩ := hLoc lam hlam (q + 4) (2 * (q + 4)) (by omega) le_rfl
  obtain ⟨C₂, d₂, h₂⟩ := hc (max q 1) (2 * (q + 4)) (le_max_right _ _) (by omega) (by omega)
  refine ⟨|C₁| + |C₂| + |c 1|, d₁ + d₂ + 1, fun d hd => ?_⟩
  have t0 := tau_nonneg d
  have t1 := tau_le_one (d := d) (by omega)
  have e₁ := (h₁ d (by omega)).trans (scale (C := C₁) t0 t1 (show q + 1 ≤ q + 4 by omega))
  have e₂ := h₂ d (by omega)
  have hc1 := mul_nonneg (abs_nonneg (c 1)) (pow_nonneg t0 (q + 1))
  have key : |rh d lam (2 * (q + 4)) - ∑ j ∈ Finset.range (q + 1), c j * tauOf d ^ j|
      ≤ (|C₂| + |c 1|) * tauOf d ^ (q + 1) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [show max 0 1 = 1 by omega] at e₂
      have hs : ∑ j ∈ Finset.range (0 + 1), c j * tauOf d ^ j
          = ∑ j ∈ Finset.range (1 + 1), c j * tauOf d ^ j - c 1 * tauOf d ^ (0 + 1) := by
        simp [Finset.sum_range_succ]
      have e₃ := e₂.trans (scale (C := C₂) t0 t1 (show 0 + 1 ≤ 1 + 1 by omega))
      have e₄ : |c 1 * tauOf d ^ (0 + 1)| = |c 1| * tauOf d ^ (0 + 1) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg t0 _)]
      obtain ⟨a₁, a₂⟩ := abs_le.mp e₃
      obtain ⟨b₁, b₂⟩ := abs_le.mp (le_of_eq e₄)
      rw [hs, abs_le]
      constructor <;> linarith
    · rw [max_eq_left hq] at e₂
      have e₃ := e₂.trans (scale (C := C₂) t0 t1 le_rfl)
      linarith
  obtain ⟨a₁, a₂⟩ := abs_le.mp e₁
  obtain ⟨b₁, b₂⟩ := abs_le.mp key
  rw [abs_le]
  constructor <;> linarith

/-- The expansion of the threshold to every order. -/
private lemma expansion (hLoc : LocalizationStatement) (hR : RhExpansionStatement) :
    ExpansionStatement := by
  intro lam hlam
  obtain ⟨c, h0, h1, h2, hc⟩ := hR lam hlam
  exact ⟨c, h0, h1, h2, expansion_of_rh hLoc hlam hc⟩

/-- The second-order expansion is the case `q = 2` of the expansion, with the known
coefficients. -/
private lemma second_order (hE : ExpansionStatement) : SeedSecondOrderStatement := by
  intro lam hlam
  obtain ⟨c, h0, h1, h2, hc⟩ := hE lam hlam
  obtain ⟨C, d₀, hC⟩ := hc 2
  refine ⟨C, d₀, fun d hd => ?_⟩
  have heq : ∑ j ∈ Finset.range (2 + 1), c j * tauOf d ^ j
      = sOf lam + sOf lam * uOf lam * tauOf d
        + sOf lam * uOf lam * (2 + uOf lam - 2 * sOf lam * uOf lam) * tauOf d ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2]
    ring
  rw [← heq]
  exact hC d hd

/-- From the lower bound, the upper bound and the expansion of `r_h`: the localization of the
threshold near `r_h`, its expansion to every order in `1/(2d)`, and its second-order expansion. -/
theorem ExpansionPiece_holds : ExpansionPiece := by
  intro hL hU hR
  have hLoc := localization hL hU
  have hE := expansion hLoc hR
  exact ⟨hLoc, hE, second_order hE⟩

end ArwHighDim.Seeded.Lower
