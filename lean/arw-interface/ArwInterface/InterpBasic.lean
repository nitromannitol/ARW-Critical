/-
The piecewise linear interpolation `interp`: it is affine between consecutive nodes, linear in the
node values, it reproduces linear functions, it obeys bounds for the maximum, the Lipschitz
constant and the Hölder seminorm, and it is little Hölder of every exponent below one.
-/
import ArwInterface.SpatialPieces

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ArwInterface

/-- The sum of hat functions, as a function of the rescaled variable `t = (n + 1) x`. -/
private noncomputable def hatSum (n : ℕ) (y : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 2), y i * max 0 (1 - |t - i|)

private lemma interp_eq_hatSum (n : ℕ) (y : ℕ → ℝ) (x : I) :
    interp n y x = hatSum n y (((n : ℝ) + 1) * x) := rfl

/-- On the cell `[k, k + 1]` only the hats of `k` and `k + 1` do not vanish. -/
private lemma hatSum_cell (n : ℕ) (y : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) (t : ℝ)
    (h1 : (k : ℝ) ≤ t) (h2 : t ≤ k + 1) :
    hatSum n y t = y k + (t - k) * (y (k + 1) - y k) := by
  unfold hatSum
  rw [Finset.sum_eq_add_of_mem k (k + 1) (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega)) (by omega)]
  · have e1 : max (0 : ℝ) (1 - |t - k|) = 1 - (t - k) := by
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - k)]
      exact max_eq_right (by linarith)
    have e2 : max (0 : ℝ) (1 - |t - ((k + 1 : ℕ) : ℝ)|) = t - k := by
      push_cast
      rw [abs_of_nonpos (by linarith : t - ((k : ℝ) + 1) ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ 1 - -(t - ((k : ℝ) + 1)))]
      ring
    simp only [e1, e2]
    ring
  · intro i _ hi
    obtain ⟨hik, hik1⟩ := hi
    have key : 1 ≤ |t - i| := by
      rcases (by omega : i + 1 ≤ k ∨ k + 2 ≤ i) with h | h
      · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
        exact (by linarith : (1 : ℝ) ≤ t - i).trans (le_abs_self _)
      · have : (k : ℝ) + 2 ≤ i := by exact_mod_cast h
        exact (by linarith : (1 : ℝ) ≤ -(t - i)).trans (neg_le_abs _)
    have h0 : max (0 : ℝ) (1 - |t - i|) = 0 := max_eq_left (by linarith)
    simp only [h0, mul_zero]

/-- Every point of `[0, 1]` lies in some cell. -/
private lemma exists_cell (n : ℕ) (x : I) :
    ∃ k : ℕ, k ≤ n ∧ (k : ℝ) ≤ ((n : ℝ) + 1) * x ∧ ((n : ℝ) + 1) * x ≤ k + 1 := by
  have h0 : 0 ≤ ((n : ℝ) + 1) * x := mul_nonneg (by positivity) (unitInterval.nonneg x)
  have h1 : ((n : ℝ) + 1) * x ≤ n + 1 :=
    mul_le_of_le_one_right (by positivity) (unitInterval.le_one x)
  by_cases h : ((n : ℝ) + 1) * x < n + 1
  · refine ⟨⌊((n : ℝ) + 1) * x⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    have := (Nat.floor_lt h0).2 (show _ < ((n + 1 : ℕ) : ℝ) by push_cast; exact h)
    omega
  · push Not at h
    exact ⟨n, le_rfl, by linarith, by linarith⟩

private lemma interp_isLinear : InterpIsLinear := fun n y k hk x h1 h2 => by
  rw [interp_eq_hatSum]
  exact hatSum_cell n y k hk _ h1 h2

private lemma interp_linearity : InterpLinearity := by
  intro n v w c x
  refine ⟨?_, ?_⟩
  · simp only [interp_eq_hatSum, hatSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨k, hk, h1, h2⟩ := exists_cell n x
    have hL : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [interp_isLinear n _ k hk x h1 h2]
    push_cast
    field_simp
    ring

/-- A convex combination of two numbers bounded by `M` in absolute value is bounded by `M`. -/
private lemma abs_affine_le (a b s M : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ha : |a| ≤ M)
    (hb : |b| ≤ M) : |a + s * (b - a)| ≤ M := by
  rw [show a + s * (b - a) = (1 - s) * a + s * b by ring]
  calc |(1 - s) * a + s * b| ≤ |(1 - s) * a| + |s * b| := abs_add_le _ _
    _ = (1 - s) * |a| + s * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s), abs_of_nonneg hs0]
    _ ≤ (1 - s) * M + s * M := add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
        (mul_le_mul_of_nonneg_left hb hs0)
    _ = M := by ring

/-- The interpolation is bounded by the largest node value. -/
private lemma interp_bound_sup (n : ℕ) (v : ℕ → ℝ) (M : ℝ) (hv : ∀ i ≤ n + 1, |v i| ≤ M)
    (x : I) : |interp n v x| ≤ M := by
  obtain ⟨k, hk, h1, h2⟩ := exists_cell n x
  rw [interp_isLinear n v k hk x h1 h2]
  exact abs_affine_le _ _ _ M (by linarith) (by linarith) (hv k (by omega))
    (hv (k + 1) (by omega))

/-- Within one cell the slope is the increment of the node values. -/
private lemma hatSum_lip_cell (n : ℕ) (y : ℕ → ℝ) (M : ℝ)
    (hy : ∀ i ≤ n, |y (i + 1) - y i| ≤ M) (k : ℕ) (hk : k ≤ n) (t t' : ℝ)
    (h1 : (k : ℝ) ≤ t) (h2 : t ≤ t') (h3 : t' ≤ k + 1) :
    |hatSum n y t - hatSum n y t'| ≤ M * (t' - t) := by
  rw [hatSum_cell n y k hk t h1 (by linarith), hatSum_cell n y k hk t' (by linarith) h3,
    show y k + (t - k) * (y (k + 1) - y k) - (y k + (t' - k) * (y (k + 1) - y k))
      = -((t' - t) * (y (k + 1) - y k)) by ring, abs_neg, abs_mul,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ t' - t)]
  have := mul_le_mul_of_nonneg_left (hy k hk) (by linarith : (0 : ℝ) ≤ t' - t)
  linarith

/-- The Lipschitz bound on the union of the cells `k, ..., k + j`, by induction on `j`. -/
private lemma hatSum_lip (n : ℕ) (y : ℕ → ℝ) (M : ℝ) (hy : ∀ i ≤ n, |y (i + 1) - y i| ≤ M) :
    ∀ j k : ℕ, k + j ≤ n → ∀ t t' : ℝ, (k : ℝ) ≤ t → t ≤ t' → t' ≤ k + j + 1 →
      |hatSum n y t - hatSum n y t'| ≤ M * (t' - t) := by
  intro j
  induction j with
  | zero =>
    intro k hk t t' h1 h2 h3
    exact hatSum_lip_cell n y M hy k (by omega) t t' h1 h2 (by simpa using h3)
  | succ j ih =>
    intro k hk t t' h1 h2 h3
    have ih' := ih (k + 1) (by omega)
    push_cast at ih' h3
    rcases le_or_gt ((k : ℝ) + 1) t with h | h
    · exact ih' t t' h h2 (by linarith)
    rcases le_or_gt t' ((k : ℝ) + 1) with h' | h'
    · exact hatSum_lip_cell n y M hy k (by omega) t t' h1 h2 h'
    calc |hatSum n y t - hatSum n y t'|
        ≤ |hatSum n y t - hatSum n y ((k : ℝ) + 1)|
          + |hatSum n y ((k : ℝ) + 1) - hatSum n y t'| := abs_sub_le _ _ _
      _ ≤ M * (((k : ℝ) + 1) - t) + M * (t' - ((k : ℝ) + 1)) :=
          add_le_add (hatSum_lip_cell n y M hy k (by omega) t _ h1 h.le le_rfl)
            (ih' _ t' le_rfl h'.le (by linarith))
      _ = M * (t' - t) := by ring

/-- The Lipschitz bound: the slope is at most `n + 1` times the largest increment. -/
private lemma interp_bound_lip (n : ℕ) (v : ℕ → ℝ) (M : ℝ)
    (hv : ∀ i ≤ n, |v (i + 1) - v i| ≤ M) (x y : I) :
    |interp n v x - interp n v y| ≤ ((n : ℝ) + 1) * M * |(x : ℝ) - y| := by
  have hL : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have key : ∀ a b : I, (a : ℝ) ≤ b →
      |interp n v a - interp n v b| ≤ ((n : ℝ) + 1) * M * |(a : ℝ) - b| := by
    intro a b hab
    rw [interp_eq_hatSum, interp_eq_hatSum, abs_of_nonpos (by linarith : (a : ℝ) - b ≤ 0)]
    refine (hatSum_lip n v M hv n 0 (by omega) _ _
      (by rw [Nat.cast_zero]; exact mul_nonneg hL (unitInterval.nonneg a))
      (mul_le_mul_of_nonneg_left hab hL) ?_).trans_eq (by ring)
    rw [Nat.cast_zero, zero_add]
    exact mul_le_of_le_one_right hL (unitInterval.le_one b)
  rcases le_total (x : ℝ) y with h | h
  · exact key x y h
  · rw [abs_sub_comm (interp n v x), abs_sub_comm (x : ℝ)]
    exact key y x h

/-- For `0 ≤ d ≤ 1` and an exponent `γ ≤ 1` one has `d ≤ d ^ γ`. -/
private lemma self_le_rpow_of_unit (d γ : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) (hγ : γ ≤ 1) :
    d ≤ d ^ γ := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact Real.rpow_nonneg le_rfl γ
  · simpa using Real.rpow_le_rpow_of_exponent_ge h h1 hγ

/-- The Hölder bound: the minimum of the bound by the maximum and the Lipschitz bound. -/
private lemma interp_bound_holder (n : ℕ) (v : ℕ → ℝ) (M : ℝ) (hv : ∀ i ≤ n + 1, |v i| ≤ M)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (x y : I) :
    |interp n v x - interp n v y| ≤ 2 * ((n : ℝ) + 1) ^ γ * M * |(x : ℝ) - y| ^ γ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hv 0 (by omega))
  have hL : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hv2 : ∀ i ≤ n, |v (i + 1) - v i| ≤ 2 * M := fun i hi => by
    have h1 := abs_le.1 (hv (i + 1) (by omega))
    have h2 := abs_le.1 (hv i (by omega))
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hlip := interp_bound_lip n v (2 * M) hv2 x y
  have hsx := abs_le.1 (interp_bound_sup n v M hv x)
  have hsy := abs_le.1 (interp_bound_sup n v M hv y)
  have hsup : |interp n v x - interp n v y| ≤ 2 * M :=
    abs_le.2 ⟨by linarith [hsx.1, hsy.2], by linarith [hsx.2, hsy.1]⟩
  rw [show 2 * ((n : ℝ) + 1) ^ γ * M * |(x : ℝ) - y| ^ γ
      = 2 * M * (((n : ℝ) + 1) * |(x : ℝ) - y|) ^ γ by
    rw [Real.mul_rpow hL (abs_nonneg _)]; ring]
  rcases le_total (((n : ℝ) + 1) * |(x : ℝ) - y|) 1 with h | h
  · calc |interp n v x - interp n v y| ≤ ((n : ℝ) + 1) * (2 * M) * |(x : ℝ) - y| := hlip
      _ = 2 * M * (((n : ℝ) + 1) * |(x : ℝ) - y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (self_le_rpow_of_unit _ γ (by positivity) h hγ1) (by linarith)
  · calc |interp n v x - interp n v y| ≤ 2 * M := hsup
      _ = 2 * M * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow h hγ0.le) (by linarith)

/-- A Lipschitz function has Hölder quotient at most a constant times `|x - y| ^ (1 - γ)`. -/
private lemma holderQuot_le (f : I → ℝ) (C γ : ℝ) (hC : 0 ≤ C) (hγ0 : 0 < γ)
    (hf : ∀ a b : I, |f a - f b| ≤ C * |(a : ℝ) - b|) (q : I × I) :
    ‖holderQuot γ f q‖ ≤ C * |(q.1 : ℝ) - q.2| ^ (1 - γ) := by
  rcases (abs_nonneg ((q.1 : ℝ) - q.2)).eq_or_lt with h | h
  · have h0 : holderQuot γ f q = 0 := by
      rw [holderQuot, ← h, Real.zero_rpow hγ0.ne', div_zero]
    rw [h0, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [holderQuot, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos h γ),
      div_le_iff₀ (Real.rpow_pos_of_pos h γ), mul_assoc, ← Real.rpow_add h, sub_add_cancel,
      Real.rpow_one]
    exact hf q.1 q.2

private lemma interp_littleHolder : InterpLittleHolder := by
  intro γ hγ0 hγ1 n y
  obtain ⟨C, hC0, hlip⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : I,
      |interp n y a - interp n y b| ≤ C * |(a : ℝ) - b| :=
    ⟨((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), |y (i + 1) - y i|, by positivity,
      interp_bound_lip n y (∑ i ∈ Finset.range (n + 1), |y (i + 1) - y i|) fun i hi =>
        Finset.single_le_sum (f := fun i => |y (i + 1) - y i|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))⟩
  have hden : ∀ r : ℝ, 0 ≤ r → Continuous fun q : I × I => |(q.1 : ℝ) - q.2| ^ r :=
    fun r hr => ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).abs.rpow_const fun _ => Or.inr hr
  unfold IsLittleHolder
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : (p.1 : ℝ) = p.2
  · have hval : holderQuot γ (interp n y) p = 0 := by
      rw [holderQuot, hp, sub_self, abs_zero, Real.zero_rpow hγ0.ne', div_zero]
    unfold ContinuousAt
    rw [hval]
    refine squeeze_zero_norm (fun q => holderQuot_le _ C γ hC0 hγ0 hlip q) ?_
    have hc : Continuous fun q : I × I => C * |(q.1 : ℝ) - q.2| ^ (1 - γ) :=
      continuous_const.mul (hden _ (sub_pos.2 hγ1).le)
    have e : C * |(p.1 : ℝ) - p.2| ^ (1 - γ) = 0 := by
      rw [hp, sub_self, abs_zero, Real.zero_rpow (sub_pos.2 hγ1).ne', mul_zero]
    simpa only [e] using hc.tendsto p
  · show ContinuousAt
      (fun q : I × I => (interp n y q.1 - interp n y q.2) / |(q.1 : ℝ) - q.2| ^ γ) p
    exact ((((interp n y).continuous.comp continuous_fst).sub
      ((interp n y).continuous.comp continuous_snd)).continuousAt).div
      (hden γ hγ0.le).continuousAt
      (Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hp)) γ).ne'

/-- The basic properties of the interpolation: it is affine on each cell, little Hölder of every
exponent below one, linear in the node values with linear functions reproduced, and it obeys the
bounds for the maximum, the Lipschitz constant and the Hölder seminorm. -/
theorem interp_basic_holds :
    InterpIsLinear ∧ InterpLittleHolder ∧ InterpLinearity ∧ InterpBounds :=
  ⟨interp_isLinear, interp_littleHolder, interp_linearity, fun n v M =>
    ⟨interp_bound_sup n v M, interp_bound_lip n v M,
      fun hv γ h0 h1 => interp_bound_holder n v M hv γ h0 h1⟩⟩

end ArwInterface
