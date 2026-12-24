/-
The power-law step law on `ℤ^d`. The weights `|x|^(-d-α)` are summable for every positive
exponent; the normalizing constant `ε` lies between two constant multiples of `α`, uniformly for
`0 < α ≤ 1/4`; and the step law is a symmetric probability whose largest mass is at most `ε`.

The lattice sum is cut into the shells of sites whose largest coordinate has absolute value
`k + 1`. Such a shell has between `2 (k+1)^(d-1)` and `2 d 3^(d-1) (k+1)^(d-1)` sites, and on it the
Euclidean norm lies between `k + 1` and `d (k + 1)`. Hence the sum of the weights lies between
constant multiples of `∑ (k+1)^(-1-α)`, and this series lies between `1/α` and `1 + 1/α`.
-/
import LongRange.ShortPieces
import LongRange.WalkShells

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

open WalkShells

/-! ## Sums over boxes -/

/-- The weights in the box of radius `N` sum to at most a constant times the partial sum of
`∑ (k+1)^(-1-α)` up to `N`. -/
private lemma box_sum_upper (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ x ∈ box d N, weight α x ≤
      2 * d * 3 ^ (d - 1) * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (1 + α) := by
  have hz : -((d : ℝ) + α) ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  induction N with
  | zero => simp [sum_box_zero]
  | succ k ih =>
    have hsh : ∑ x ∈ box d (k + 1) \ box d k, weight α x ≤
        ((box d (k + 1) \ box d k).card : ℝ) * ((k : ℝ) + 1) ^ (-((d : ℝ) + α)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
      rw [weight_of_ne (ne_zero_of_shell hx)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (shell_norm hx).1 hz
    rw [← Finset.sum_sdiff (box_mono d k), Finset.sum_range_succ, mul_add]
    have := shell_upper d k hd α
    linarith

/-- The weights in the box of radius `N` sum to at least a constant times the partial sum of
`∑ (k+1)^(-1-α)` up to `N`. -/
private lemma box_sum_lower (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (N : ℕ) :
    2 * (d : ℝ) ^ (-((d : ℝ) + 1)) * ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ (1 + α) ≤
      ∑ x ∈ box d N, weight α x := by
  have hz : -((d : ℝ) + α) ≤ 0 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  induction N with
  | zero => simp [sum_box_zero]
  | succ k ih =>
    have hsh : ((box d (k + 1) \ box d k).card : ℝ) *
        ((d : ℝ) * ((k : ℝ) + 1)) ^ (-((d : ℝ) + α)) ≤
        ∑ x ∈ box d (k + 1) \ box d k, weight α x := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      rw [weight_of_ne (ne_zero_of_shell hx)]
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) (shell_norm hx).1)
        (shell_norm hx).2 hz
    rw [← Finset.sum_sdiff (box_mono d k), Finset.sum_range_succ, mul_add]
    have := shell_lower d k hd hα1
    linarith

private lemma finset_sum_le {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (u : Finset (Site d)) :
    ∑ x ∈ u, weight α x ≤ 2 * d * 3 ^ (d - 1) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + α) := by
  obtain ⟨N, hN⟩ := exists_box d u
  calc ∑ x ∈ u, weight α x ≤ ∑ x ∈ box d N, weight α x :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun x _ _ => weight_nonneg α x
    _ ≤ _ := box_sum_upper d hd hα N
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Summable.sum_le_tsum _ (fun i _ => by positivity) (pseries_summable hα)) (by positivity)

/-- The sum of the weights lies between two constant multiples of `1/α` for `0 < α ≤ 1/4`. -/
private lemma tsum_weight_bounds {d : ℕ} (hd : 1 ≤ d) : ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), L / α ≤ ∑' x : Site d, weight α x ∧
      ∑' x : Site d, weight α x ≤ K / α := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 < 2 * (d : ℝ) ^ (-((d : ℝ) + 1)) := mul_pos two_pos (Real.rpow_pos_of_pos hd0 _)
  refine ⟨2 * (2 * d * 3 ^ (d - 1)), 2 * (d : ℝ) ^ (-((d : ℝ) + 1)),
    mul_pos two_pos (mul_pos (mul_pos two_pos hd0) (by positivity)), hL0,
    fun α hα => ⟨?_, ?_⟩⟩
  · obtain ⟨hα0, hα1⟩ := hα
    have hsum : Summable fun x : Site d => weight α x :=
      summable_of_sum_le (fun x => weight_nonneg α x) (finset_sum_le hd hα0)
    have hZ : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + α) ≤
        (∑' x : Site d, weight α x) / (2 * (d : ℝ) ^ (-((d : ℝ) + 1))) := by
      refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
      rw [le_div_iff₀ hL0]
      have := (box_sum_lower d hd hα0 (by linarith) N).trans
        (Summable.sum_le_tsum _ (fun x _ => weight_nonneg α x) hsum)
      linarith
    have := pseries_ge hα0 (by linarith)
    calc 2 * (d : ℝ) ^ (-((d : ℝ) + 1)) / α
        = 2 * (d : ℝ) ^ (-((d : ℝ) + 1)) * (1 / α) := by ring
      _ ≤ 2 * (d : ℝ) ^ (-((d : ℝ) + 1)) *
          ((∑' x : Site d, weight α x) / (2 * (d : ℝ) ^ (-((d : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (this.trans hZ) hL0.le
      _ = _ := by field_simp
  · obtain ⟨hα0, hα1⟩ := hα
    refine (Real.tsum_le_of_sum_le (fun x => weight_nonneg α x) (finset_sum_le hd hα0)).trans ?_
    have h1 := pseries_le hα0
    have h2 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
    have hK : (0 : ℝ) ≤ 2 * d * 3 ^ (d - 1) := by positivity
    calc 2 * d * 3 ^ (d - 1) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + α)
        ≤ 2 * d * 3 ^ (d - 1) * (2 * (1 / α)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by ring

/-- The weights are summable for every positive exponent; `ε` is comparable to `α`, uniformly for
`α ≤ 1/4`; and the step law is a symmetric probability with largest mass at most `ε`. -/
theorem WalkMassPiece_holds : WalkMassPiece := by
  intro d hd
  have hsum : ∀ α : ℝ, 0 < α → Summable fun x : Site d => weight α x := fun α hα =>
    summable_of_sum_le (fun x => weight_nonneg α x) (finset_sum_le hd hα)
  refine ⟨hsum, ?_⟩
  obtain ⟨K, L, hK0, hL0, hbd⟩ := tsum_weight_bounds hd
  have hS : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), 0 < ∑' x : Site d, weight α x := fun α hα =>
    (div_pos hL0 hα.1).trans_le (hbd α hα).1
  have heps : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), K⁻¹ * α ≤ eps d α ∧ eps d α ≤ L⁻¹ * α := by
    intro α hα
    have h := hbd α hα
    unfold eps
    constructor
    · calc K⁻¹ * α = (K / α)⁻¹ := by rw [inv_div]; ring
        _ ≤ _ := inv_anti₀ (hS α hα) h.2
    · calc (∑' x : Site d, weight α x)⁻¹ ≤ (L / α)⁻¹ := inv_anti₀ (div_pos hL0 hα.1) h.1
        _ = L⁻¹ * α := by rw [inv_div]; ring
  refine ⟨K⁻¹, L⁻¹, inv_pos.2 hK0, ?_,
    fun α hα => ⟨(heps α hα).1, (heps α hα).2, fun x => ?_, ?_⟩⟩
  · have h := heps (1 / 4) ⟨by norm_num, le_rfl⟩
    have := h.1.trans h.2
    linarith
  · have he : 0 ≤ eps d α := inv_nonneg.2 (hS α hα).le
    simp only [stepP]
    exact ⟨mul_nonneg he (weight_nonneg α x),
      mul_le_of_le_one_right he (weight_le_one hα.1 x), by rw [weight_neg]⟩
  · have := (hsum α hα.1).hasSum.mul_left (eps d α)
    simp only [stepP]
    convert this using 1
    unfold eps
    exact (inv_mul_cancel₀ (hS α hα).ne').symm

end ArwLongrange
