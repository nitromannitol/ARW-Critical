import PeriodicBall.SummedDifferences

/-!
# Row 24: the inner bounds with the logarithmic error

Log lines 51-69 (AI-generated text, unverified). The comparison function `w + G_U (E - p) / K` is
superharmonic in `U`. Its error terms are bounded by row 23 (summation by parts) and row 22. The
first part of the file is also used for the outer bound (row 25).
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open Digraph MeasureTheory Filter

noncomputable section

namespace LogComparison

open SummedDiff

variable {d : ℕ}

/-! ## Neighbours, balls and constants -/

theorem norm_add_step (x : Cell d) (i : Dir d) :
    |‖cellPoint (x + step i)‖ - ‖cellPoint x‖| ≤ 1 := by
  have h := abs_norm_sub_norm_le (cellPoint x + cellPoint (step i)) (cellPoint x)
  rw [add_sub_cancel_left, norm_step] at h
  rw [cellPoint_add]
  exact h

theorem exists_step {A : Set (Cell d)} {y : Cell d} (hy : y ∈ (zd d).outerBoundary A) :
    y ∉ A ∧ ∃ x ∈ A, ∃ i : Dir d, y = x + step i := by
  obtain ⟨h, x, hx, k, hk⟩ := hy
  have h0 : ∀ j : Fin d, step (j, false) = Pi.single j 1 := fun j => by simp [step]
  refine ⟨h, x, hx, ?_⟩
  by_cases hkd : k.val < d
  · have e : (zd d).head x k = x + Pi.single ⟨k.val, hkd⟩ 1 := dif_pos hkd
    exact ⟨(⟨k.val, hkd⟩, false), by rw [← hk, e, h0]⟩
  · have hk2 : k.val - d < d := by
      have : k.val < 2 * d := k.isLt
      omega
    have e : (zd d).head x k = x - Pi.single ⟨k.val - d, hk2⟩ 1 := dif_neg hkd
    exact ⟨(⟨k.val - d, hk2⟩, true), by rw [← hk, e, step_true, h0, sub_eq_add_neg]⟩

theorem rad_zero (y : Cell d) : rad 0 y = ‖cellPoint y‖ := by rw [rad, sub_zero]

theorem exists_ball (R : ℝ) : ∃ U : Finset (Cell d), ∀ y, y ∈ U ↔ ‖cellPoint y‖ < R := by
  classical
  refine ⟨(box 0 ⌈R⌉₊).filter fun y => ‖cellPoint y‖ < R, fun y => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨mem_box ?_, h⟩⟩
  rw [rad_zero]
  exact h.le.trans (Nat.le_ceil R)

theorem bigK_eq (d : ℕ) : (bigK d : ℝ) = 12 * (d : ℝ) ^ 2 + 2 * d := by simp [bigK]

theorem bigK_pos (hd : 2 ≤ d) : (0 : ℝ) < bigK d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [bigK_eq]
  positivity

theorem ratio_le_one (hd : 2 ≤ d) : 2 * (d : ℝ) / bigK d ≤ 1 := by
  rw [div_le_one (bigK_pos hd), bigK_eq]
  nlinarith [sq_nonneg (d : ℝ)]

theorem inv_le_one (hd : 2 ≤ d) : 1 / (bigK d : ℝ) ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_one (bigK_pos hd), bigK_eq]
  nlinarith [sq_nonneg (d : ℝ)]

theorem volume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- For large `n` the radius is large and the central region is small against it. -/
theorem large (hd : 2 ≤ d) (A B ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    B ≤ rn d n ∧ ∀ ℓ : ℕ, (ℓ : ℝ) ≤ A * Real.log n → (2 * (ℓ : ℝ) + 1) ^ d ≤ ε * rn d n := by
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1d : 0 < 1 / (d : ℝ) := by positivity
  have hK := bigK_pos hd
  have hω := volume_pos d
  set κ : ℝ := (1 / (bigK d * unitBallVolume d)) ^ (1 / (d : ℝ)) with hκdef
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  have hrn : ∀ n : ℕ, rn d n = κ * (n : ℝ) ^ (1 / (d : ℝ)) := by
    intro n
    have e : (n : ℝ) / bigK d / unitBallVolume d = 1 / (bigK d * unitBallVolume d) * n := by
      rw [div_div, div_mul_eq_mul_div, one_mul]
    rw [rn, e, Real.mul_rpow (by positivity) (by positivity)]
  set A' : ℝ := 2 * |A| + 1 with hA'
  have hA'0 : 0 < A' := by positivity
  have ev1 := (isLittleO_log_rpow_rpow_atTop (d : ℝ) h1d).bound
    (show 0 < ε * κ / A' ^ d by positivity)
  have ev2 := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have ev3 := ((tendsto_rpow_atTop h1d).const_mul_atTop hκ).eventually_ge_atTop B
  obtain ⟨n₀, h⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually (ev1.and (ev2.and ev3)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h n hn
  rw [hrn n]
  refine ⟨a3, fun ℓ hℓ => ?_⟩
  have hlog : 0 ≤ Real.log (n : ℝ) := by linarith
  have hx : 0 ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by positivity
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog d), Real.norm_of_nonneg hx] at a1
  have b1 : 2 * (ℓ : ℝ) + 1 ≤ A' * Real.log n := by
    have := mul_le_mul_of_nonneg_right (le_abs_self A) hlog
    rw [hA']
    linarith
  calc (2 * (ℓ : ℝ) + 1) ^ d ≤ (A' * Real.log n) ^ d := pow_le_pow_left₀ (by positivity) b1 d
    _ = A' ^ d * Real.log n ^ d := mul_pow _ _ _
    _ ≤ A' ^ d * (ε * κ / A' ^ d * (n : ℝ) ^ (1 / (d : ℝ))) :=
        mul_le_mul_of_nonneg_left a1 (by positivity)
    _ = ε * (κ * (n : ℝ) ^ (1 / (d : ℝ))) := by
        have : A' ^ d ≠ 0 := by positivity
        rw [← mul_assoc, mul_div_cancel₀ _ this, mul_assoc]

/-! ## The function `G_U f` -/

/-- `G_U f (x) = ∑ G_U(x, y) f(y)` (log line 57). -/
def gsum (U : Finset (Cell d)) (f : Cell d → ℝ) (x : Cell d) : ℝ :=
  ∑ y ∈ U, gkill d (U : Set (Cell d)) x y * f y

theorem gsum_off (h21 : Row21) (hd : 2 ≤ d) (U : Finset (Cell d)) (f : Cell d → ℝ) {x : Cell d}
    (hx : x ∉ U) : gsum U f x = 0 := by
  obtain ⟨hs, h0, -⟩ := h21 d hd (U : Set (Cell d)) U.finite_toSet
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [hs x y, h0 y x (fun h => hx (Finset.mem_coe.1 h)), zero_mul]

theorem gsum_sub (U : Finset (Cell d)) (f g : Cell d → ℝ) (x : Cell d) :
    gsum U (fun y => f y - g y) x = gsum U f x - gsum U g x := by
  unfold gsum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => mul_sub _ _ _

theorem lap_gsum (h21 : Row21) (hd : 2 ≤ d) (U : Finset (Cell d)) (f : Cell d → ℝ) {x : Cell d}
    (hx : x ∈ U) : (zd d).laplacian (gsum U f) x = -(2 * d * f x) := by
  obtain ⟨hs, -, hl⟩ := h21 d hd (U : Set (Cell d)) U.finite_toSet
  have h1 : ∀ i : Dir d, gsum U f (x + step i) - gsum U f x = ∑ y ∈ U,
      (gkill d (U : Set (Cell d)) y (x + step i) - gkill d (U : Set (Cell d)) y x) * f y := by
    intro i
    unfold gsum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hs (x + step i) y, hs x y, sub_mul]
  have h2 : ∀ y ∈ U, ∑ i : Dir d, (gkill d (U : Set (Cell d)) y (x + step i) -
      gkill d (U : Set (Cell d)) y x) * f y = if x = y then -(2 * d * f y) else 0 := by
    intro y hy
    rw [← Finset.sum_mul, ← laplacian_eq (gkill d (U : Set (Cell d)) y) x,
      hl y (Finset.mem_coe.2 hy) x (Finset.mem_coe.2 hx)]
    split_ifs <;> ring
  rw [laplacian_eq, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm,
    Finset.sum_congr rfl h2, Finset.sum_ite_eq U x, if_pos hx]

/-- Summation by parts (log line 58). -/
theorem gsum_err (h21 : Row21) (hd : 2 ≤ d) (U : Finset (Cell d)) (F : Cell d → ℤ) (x : Cell d) :
    |gsum U (fun y => (errE F y : ℝ)) x| ≤ ∑ᶠ y, ∑ i : Dir d,
      |gkill d (U : Set (Cell d)) x (y + step i) - gkill d (U : Set (Cell d)) x y| := by
  obtain ⟨-, h0, -⟩ := h21 d hd (U : Set (Cell d)) U.finite_toSet
  unfold gsum
  set G : Cell d → ℝ := gkill d (U : Set (Cell d)) x with hGdef
  have hoff : ∀ y, y ∉ U → G y = 0 := fun y hy => h0 x y fun h => hy (Finset.mem_coe.1 h)
  have hsub : Function.support G ⊆ (U : Set (Cell d)) := fun y hy => by
    by_contra hn
    exact hy (hoff y fun h => hn (Finset.mem_coe.2 h))
  have hG : (Function.support G).Finite := U.finite_toSet.subset hsub
  set b : Cell d → Dir d → ℝ := fun y i => (bitR (F y) i : ℝ) with hb
  have hb01 : ∀ y i, |b y i| ≤ 1 := by
    intro y i
    simp only [hb, bitR]
    split_ifs <;> simp
  set Φ : Cell d → Dir d → ℝ := fun y i => G y * b (y - step i) i with hΦ
  have hΦfin : ∀ i, (Function.support fun y => Φ y i).Finite := fun i =>
    finite_support hG fun y h _ _ => by simp [hΦ, h]
  have e1 : ∑ y ∈ U, G y * (errE F y : ℝ) = ∑ᶠ y, G y * (errE F y : ℝ) := by
    refine (finsum_eq_sum_of_support_subset _ fun y hy => hsub fun h => hy ?_).symm
    simp [h]
  have e2 : ∀ y, G y * (errE F y : ℝ) = ∑ i, G y * b y i - ∑ i, Φ y i := by
    intro y
    simp only [hΦ, hb, errE]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  have hA : (Function.support fun y => ∑ i, G y * b y i).Finite :=
    finite_support hG fun y h _ _ => by simp [h]
  have hB : (Function.support fun y => ∑ i, Φ (y + step i) i).Finite :=
    finite_support hG fun y _ h _ => Finset.sum_eq_zero fun i _ => by simp [hΦ, h i]
  have hB' : (Function.support fun y => ∑ i, Φ y i).Finite :=
    finite_support hG fun y h _ _ => by simp [hΦ, h]
  have e3 : ∑ y ∈ U, G y * (errE F y : ℝ) =
      ∑ᶠ y, ∑ i : Dir d, (G y - G (y + step i)) * b y i := by
    rw [e1, finsum_congr e2, finsum_sub_distrib hA hB', ← finsum_shift Φ hΦfin,
      ← finsum_sub_distrib hA hB]
    refine finsum_congr fun y => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hΦ, add_sub_cancel_right]
    ring
  have hpt : ∀ y, |∑ i : Dir d, (G y - G (y + step i)) * b y i| ≤
      ∑ i : Dir d, |G (y + step i) - G y| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb01 y i)
  have hD : (Function.support fun y => ∑ i : Dir d, |G (y + step i) - G y|).Finite :=
    finite_support hG fun y h h' _ => Finset.sum_eq_zero fun i _ => by simp [h, h' i]
  have hs1 : (Function.support fun y => ∑ i : Dir d, |G (y + step i) - G y|) ⊆
      (hD.toFinset : Set (Cell d)) := by rw [hD.coe_toFinset]
  have hs2 : (Function.support fun y => ∑ i : Dir d, (G y - G (y + step i)) * b y i) ⊆
      (hD.toFinset : Set (Cell d)) := by
    intro y hy
    rw [hD.coe_toFinset]
    intro h
    have h' : ∑ i : Dir d, |G (y + step i) - G y| = 0 := h
    have h'' := hpt y
    rw [h'] at h''
    exact hy (abs_nonpos_iff.1 h'')
  rw [e3, finsum_eq_sum_of_support_subset _ hs1, finsum_eq_sum_of_support_subset _ hs2]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hpt y)

theorem gkill_nonneg (A : Set (Cell d)) (x y : Cell d) : 0 ≤ gkill d A x y := by
  unfold gkill
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- The part of the input in the central region. -/
theorem gsum_input (U : Finset (Cell d)) {p : Cell d → ℤ} {ℓ : ℕ}
    (hp : ∀ x, |p x| ≤ onBall ℓ ((bigD d : ℤ) + 1) x) {M : ℝ} (hM0 : 0 ≤ M) (x : Cell d)
    (hM : ∀ y, ‖cellPoint y‖ ≤ ℓ → gkill d (U : Set (Cell d)) x y ≤ M) :
    |gsum U (fun y => (p y : ℝ)) x| ≤ (2 * (ℓ : ℝ) + 1) ^ d * (((bigD d : ℝ) + 1) * M) := by
  classical
  have hc : 0 ≤ ((bigD d : ℝ) + 1) * M := by positivity
  have hpt : ∀ y ∈ U, |gkill d (U : Set (Cell d)) x y * (p y : ℝ)| ≤
      if y ∈ box (0 : Cell d) ℓ then ((bigD d : ℝ) + 1) * M else 0 := by
    intro y _
    have h := hp y
    unfold onBall at h
    by_cases hy : ‖cellPoint y‖ ≤ ℓ
    · rw [if_pos hy] at h
      have h' : |(p y : ℝ)| ≤ (bigD d : ℝ) + 1 := by exact_mod_cast h
      rw [if_pos (mem_box (by rw [rad_zero]; exact hy)), abs_mul,
        abs_of_nonneg (gkill_nonneg _ x y), mul_comm]
      exact mul_le_mul h' (hM y hy) (gkill_nonneg _ x y) (by positivity)
    · rw [if_neg hy] at h
      have h' : p y = 0 := abs_nonpos_iff.1 h
      rw [h', Int.cast_zero, mul_zero, abs_zero]
      split_ifs
      · exact hc
      · exact le_rfl
  unfold gsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have h1 : ((U ∩ box (0 : Cell d) ℓ).card : ℝ) ≤ ((box (0 : Cell d) ℓ).card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  rw [card_box] at h1
  exact_mod_cast h1

/-- Row 22 at distance at least `a` (log lines 59-62). -/
theorem far_bound (hd : 2 ≤ d) {C g r t a : ℝ} (hC : 0 ≤ C) (ht : 1 ≤ t) (ha : 1 ≤ a) (hr : a ≤ r)
    (b1 : t ≤ r → g ≤ C * t * r ^ (1 - (d : ℝ)))
    (b2 : r < t → 3 ≤ d → g ≤ C * (1 + r) ^ (2 - (d : ℝ)))
    (b3 : r < t → d = 2 → g ≤ C * (1 + Real.log (2 * t / (1 + r)))) :
    g ≤ 2 * C * (t / a) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hr0 : 0 < r := by linarith
  have hCt : 0 ≤ C * (t / a) := by positivity
  rcases le_or_gt t r with h | h
  · have e : r ^ (1 - (d : ℝ)) ≤ a⁻¹ := by
      calc r ^ (1 - (d : ℝ)) ≤ r ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = r⁻¹ := Real.rpow_neg_one r
        _ ≤ a⁻¹ := inv_anti₀ ha0 hr
    have h1 : C * t * r ^ (1 - (d : ℝ)) ≤ C * t * a⁻¹ :=
      mul_le_mul_of_nonneg_left e (by positivity)
    have h2 : C * t * a⁻¹ = C * (t / a) := by rw [div_eq_mul_inv, mul_assoc]
    linarith [b1 h]
  · rcases Nat.lt_or_ge 2 d with h3 | h3
    · have h3' : (3 : ℝ) ≤ d := by exact_mod_cast h3
      have e : (1 + r) ^ (2 - (d : ℝ)) ≤ t / a := by
        calc (1 + r) ^ (2 - (d : ℝ)) ≤ (1 + r) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = (1 + r)⁻¹ := Real.rpow_neg_one _
          _ ≤ a⁻¹ := inv_anti₀ ha0 (by linarith)
          _ = 1 / a := (one_div a).symm
          _ ≤ t / a := div_le_div_of_nonneg_right ht ha0.le
      linarith [b2 h h3, mul_le_mul_of_nonneg_left e hC]
    · have a1 : 0 < 2 * t / (1 + r) := by positivity
      have a2 := Real.log_le_sub_one_of_pos a1
      have a3 : 2 * t / (1 + r) ≤ 2 * t / a :=
        div_le_div_of_nonneg_left (by positivity) ha0 (by linarith)
      have a4 : 1 + Real.log (2 * t / (1 + r)) ≤ 2 * t / a := by linarith
      have a5 : C * (2 * t / a) = 2 * C * (t / a) := by ring
      linarith [b3 h (le_antisymm h3 hd), mul_le_mul_of_nonneg_left a4 hC]

/-- The two error terms, with one constant for all domains (log lines 57-63). -/
theorem err_bounds (hd : 2 ≤ d) (h21 : Row21) (h22 : Row22) (h23 : Row23) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ L : ℝ, 2 ≤ L → ∀ U : Finset (Cell d), (∀ y ∈ U, ‖cellPoint y‖ < L) →
      ∀ x ∈ U, ∀ t : ℝ, t = 1 + L - ‖cellPoint x‖ →
        (∀ F : Cell d → ℤ, |gsum U (fun y => (errE F y : ℝ)) x| ≤ C₀ * t * Real.log (2 + L / t)) ∧
        ∀ (p : Cell d → ℤ) (ℓ : ℕ), (∀ y, |p y| ≤ onBall ℓ ((bigD d : ℤ) + 1) y) →
          |gsum U (fun y => (p y : ℝ)) x| ≤ (2 * (ℓ : ℝ) + 1) ^ d * (C₀ * t) ∧
          ∀ a : ℝ, 1 ≤ a → a + ℓ ≤ ‖cellPoint x‖ →
            |gsum U (fun y => (p y : ℝ)) x| ≤ (2 * (ℓ : ℝ) + 1) ^ d * (C₀ * (t / a)) := by
  obtain ⟨C₁, h₁⟩ := h22 d hd
  obtain ⟨C₂, h₂⟩ := h23 d hd
  set B : ℝ := max C₁ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hCB : C₁ ≤ B := le_max_left _ _
  set C₀ : ℝ := max C₂ (((bigD d : ℝ) + 1) * (2 * B)) with hC₀def
  have hC₀ : 0 ≤ C₀ := le_trans (by positivity) (le_max_right _ _)
  have hD : ((bigD d : ℝ) + 1) * (2 * B) ≤ C₀ := le_max_right _ _
  refine ⟨C₀, hC₀, fun L hL U hUL x hx t ht => ?_⟩
  have hUL' : ∀ y ∈ (U : Set (Cell d)), ‖cellPoint y‖ < L := fun y hy => hUL y (Finset.mem_coe.1 hy)
  have hx' : x ∈ (U : Set (Cell d)) := Finset.mem_coe.2 hx
  have ht1 : 1 ≤ t := by
    have := hUL x hx
    linarith
  have hlog : 0 ≤ Real.log (2 + L / t) :=
    Real.log_nonneg (by linarith [show 0 ≤ L / t by positivity])
  -- row 22 with the larger constant
  have b1 : ∀ y, t ≤ rad x y → gkill d (U : Set (Cell d)) x y ≤ B * t * rad x y ^ (1 - (d : ℝ)) := by
    intro y hy
    obtain ⟨c1, -, -⟩ := h₁ L hL (U : Set (Cell d)) U.finite_toSet hUL' x hx' y
    rw [ht] at hy ⊢
    refine (c1 hy).trans ?_
    rw [← ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by linarith))
      (Real.rpow_nonneg (rad_nonneg x y) _)
  have b2 : ∀ y, rad x y < t → 3 ≤ d →
      gkill d (U : Set (Cell d)) x y ≤ B * (1 + rad x y) ^ (2 - (d : ℝ)) := by
    intro y hy hd3
    obtain ⟨-, c2, -⟩ := h₁ L hL (U : Set (Cell d)) U.finite_toSet hUL' x hx' y
    rw [ht] at hy
    have h0 : 0 ≤ 1 + rad x y := by linarith [rad_nonneg x y]
    exact (c2 hy hd3).trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg h0 _))
  have b3 : ∀ y, rad x y < t → d = 2 →
      gkill d (U : Set (Cell d)) x y ≤ B * (1 + Real.log (2 * t / (1 + rad x y))) := by
    intro y hy hd2
    obtain ⟨-, -, c3⟩ := h₁ L hL (U : Set (Cell d)) U.finite_toSet hUL' x hx' y
    have h0 := rad_nonneg x y
    have h1 : 0 ≤ Real.log (2 * t / (1 + rad x y)) :=
      Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    have h2 : 0 ≤ 1 + Real.log (2 * t / (1 + rad x y)) := by linarith
    rw [ht] at hy h2 ⊢
    exact (c3 hy hd2).trans (mul_le_mul_of_nonneg_right hCB h2)
  refine ⟨fun F => ?_, fun p ℓ hp => ⟨?_, fun a ha hax => ?_⟩⟩
  · have h := h₂ L hL (U : Set (Cell d)) U.finite_toSet hUL' x hx'
    refine (gsum_err h21 hd U F x).trans (h.trans ?_)
    rw [← ht]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      hlog
  · refine (gsum_input U hp (M := 2 * B * t) (by positivity) x fun y _ =>
      crude_bound hd hB0 ht1 (rad_nonneg x y) (b1 y) (b2 y) (b3 y)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((bigD d : ℝ) + 1) * (2 * B * t) = ((bigD d : ℝ) + 1) * (2 * B) * t := by ring
      _ ≤ C₀ * t := mul_le_mul_of_nonneg_right hD (by linarith)
  · have ha0 : 0 < a := by linarith
    refine (gsum_input U hp (M := 2 * B * (t / a)) (by positivity) x fun y hy =>
      far_bound hd hB0 ht1 ha ?_ (b1 y) (b2 y) (b3 y)).trans ?_
    · have h1 := norm_sub_norm_le (cellPoint x) (cellPoint y)
      rw [norm_sub_rev, ← cellPoint_sub] at h1
      unfold rad
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ((bigD d : ℝ) + 1) * (2 * B * (t / a)) = ((bigD d : ℝ) + 1) * (2 * B) * (t / a) := by ring
        _ ≤ C₀ * (t / a) := mul_le_mul_of_nonneg_right hD (by positivity)

/-! ## The comparison function -/

/-- `w + G_U (E - p) / K` with `w = k q / K - γ` (log lines 52-57). -/
def comp (n : ℕ) (p F : Cell d → ℤ) (U : Finset (Cell d)) (x : Cell d) : ℝ :=
  2 * d / bigK d * (full F x : ℝ) - gam d n x +
    1 / bigK d * gsum U (fun y => (errE F y : ℝ) - (p y : ℝ)) x

theorem lap_comb (a b : ℝ) (f g h : Cell d → ℝ) (x : Cell d) :
    (zd d).laplacian (fun y => a * f y - g y + b * h y) x =
      a * (zd d).laplacian f x - (zd d).laplacian g x + b * (zd d).laplacian h x := by
  simp only [laplacian_eq, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lap_comp (h8 : Row08) (h21 : Row21) (hd : 2 ≤ d) {n : ℕ} (p F : Cell d → ℤ)
    (hγ : ∀ x, (zd d).laplacian (gam d n) x =
      2 * d * (1 - (n : ℝ) / bigK d * (if x = 0 then 1 else 0)))
    (U : Finset (Cell d)) {x : Cell d} (hx : x ∈ U) :
    (zd d).laplacian (comp n p F U) x =
      2 * d / bigK d * ((height (point n + p) F x : ℝ) - bigK d) := by
  have h1 : (zd d).laplacian (comp n p F U) x =
      2 * d / bigK d * (zd d).laplacian (fun y => (full F y : ℝ)) x -
        (zd d).laplacian (gam d n) x +
        1 / bigK d * (zd d).laplacian (gsum U fun y => (errE F y : ℝ) - (p y : ℝ)) x :=
    lap_comb _ _ _ _ _ x
  have hp : (((point n + p : Cell d → ℤ) x : ℤ) : ℝ) = (n : ℝ) * (if x = 0 then 1 else 0) + p x := by
    by_cases h : x = 0
    · subst h
      simp [point]
    · simp [point, h]
  have e : 2 * (d : ℝ) / bigK d * bigK d = 2 * d := div_mul_cancel₀ _ (bigK_pos hd).ne'
  rw [h1, ((h8 d hd).2.2 (point n + p) F x).1, hγ, lap_gsum h21 hd U _ hx, Int.cast_add,
    Int.cast_sub, hp]
  linear_combination e

theorem abs_part (hd : 2 ≤ d) (U : Finset (Cell d)) (p F : Cell d → ℤ) (x : Cell d) :
    |1 / (bigK d : ℝ) * gsum U (fun y => (errE F y : ℝ) - (p y : ℝ)) x| ≤
      |gsum U (fun y => (errE F y : ℝ)) x| + |gsum U (fun y => (p y : ℝ)) x| := by
  have hK := bigK_pos hd
  rw [gsum_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (bigK d : ℝ))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one hd)).trans (abs_sub _ _)

theorem full_nonneg {F : Cell d → ℤ} (h : ∀ x, 0 ≤ F x) (x : Cell d) : (0 : ℝ) ≤ full F x := by
  have : 0 ≤ full F x := Int.ediv_nonneg (h x) (by positivity)
  exact_mod_cast this

/-- The minimum principle in the ball of radius `R` (log lines 64-67). -/
theorem lower (h8 : Row08) (h18 : Row18) (h21 : Row21) (hd : 2 ≤ d) {n : ℕ} {p F : Cell d → ℤ}
    {R C : ℝ}
    (hγ : ∀ x, (zd d).laplacian (gam d n) x =
      2 * d * (1 - (n : ℝ) / bigK d * (if x = 0 then 1 else 0)))
    (hshell : ∀ y : Cell d, |‖cellPoint y‖ - R| ≤ 1 → |gam d n y| ≤ C)
    (hF : Done (point n + p) F) (U : Finset (Cell d)) (hU : ∀ y, y ∈ U ↔ ‖cellPoint y‖ < R)
    {x : Cell d} (hx : ‖cellPoint x‖ < R) :
    gam d n x - C - |gsum U (fun y => (errE F y : ℝ)) x| - |gsum U (fun y => (p y : ℝ)) x| ≤
      2 * d / bigK d * (full F x : ℝ) := by
  have hK := bigK_pos hd
  have hF0 : ∀ y, 0 ≤ F y := (h8 d hd).1 _ _ hF.run
  have hxU : x ∈ (U : Set (Cell d)) := Finset.mem_coe.2 ((hU x).2 hx)
  obtain ⟨y, hy, hle⟩ := h18 d (by omega) (U : Set (Cell d)) U.finite_toSet ⟨x, hxU⟩
    (comp n p F U) (fun z hz => by
      rw [lap_comp h8 h21 hd p F hγ U (Finset.mem_coe.1 hz)]
      have h1 : (height (point n + p) F z : ℝ) ≤ bigK d := by exact_mod_cast hF.stop z
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) x hxU
  obtain ⟨hyU, z, hz, i, hyz⟩ := exists_step hy
  have hyU' : y ∉ U := fun h => hyU (Finset.mem_coe.2 h)
  have h1 : R ≤ ‖cellPoint y‖ := not_lt.1 fun h => hyU' ((hU y).2 h)
  have h2 : ‖cellPoint z‖ < R := (hU z).1 (Finset.mem_coe.1 hz)
  have h3 := (abs_le.1 (norm_add_step z i)).2
  rw [← hyz] at h3
  have h4 := (abs_le.1 (hshell y (abs_le.2 ⟨by linarith, by linarith⟩))).2
  have h5 : 0 ≤ 2 * (d : ℝ) / bigK d * (full F y : ℝ) :=
    mul_nonneg (by positivity) (full_nonneg hF0 y)
  have h6 := (abs_le.1 (abs_part hd U p F x)).2
  unfold comp at hle
  rw [gsum_off h21 hd U _ hyU', mul_zero, add_zero] at hle
  linarith

/-- The arithmetic of the first claim of row 24. -/
theorem arith_center {c C₀ C₂ R u q e i : ℝ} (hc : 0 < c) (hC₂ : 0 ≤ C₂) (hR : 1 ≤ R)
    (hu : u ≤ R / 2) (hRB : 16 * (2 * C₂ + 6 * C₀) ≤ c * R)
    (h1 : c * (R - u) ^ 2 - 2 * C₂ - e - i ≤ q) (he : e ≤ C₀ * (2 * R) * 3)
    (hi : i ≤ c / 16 * R ^ 2) : c / 8 * R ^ 2 ≤ q := by
  have h5 : c * (R / 2) ^ 2 ≤ c * (R - u) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hc.le
  have h6 : 16 * (2 * C₂ + 6 * C₀) * R ≤ c * R * R :=
    mul_le_mul_of_nonneg_right hRB (by linarith)
  have h7 : 2 * C₂ ≤ 2 * C₂ * R := le_mul_of_one_le_right (by positivity) hR
  linarith

/-- The arithmetic of the second claim of row 24. -/
theorem arith_shell {c C C₀ C₂ s lam q e i : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hs : 1 ≤ s) (hlam : 1 / 2 ≤ lam) (hsC : C * lam < s) (hCc : 6 * C₀ + 4 * C₂ ≤ c * C)
    (h1 : c * s ^ 2 - 2 * C₂ - e - i ≤ q) (he : e ≤ C₀ * (2 * s) * lam)
    (hi : i ≤ C₀ * (1 + s)) : 0 < q := by
  have hs0 : 0 < s := by linarith
  have a1 : s * (1 / 2) ≤ s * lam := mul_le_mul_of_nonneg_left hlam hs0.le
  have h5 : C₀ * (1 + s) ≤ C₀ * (4 * (s * lam)) := mul_le_mul_of_nonneg_left (by linarith) hC₀
  have h6 : 2 * C₂ ≤ 2 * C₂ * (2 * (s * lam)) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : (6 * C₀ + 4 * C₂) * (s * lam) ≤ c * C * (s * lam) :=
    mul_le_mul_of_nonneg_right hCc (by linarith)
  have h8 : c * s * (C * lam) < c * s * s := mul_lt_mul_of_pos_left hsC (by positivity)
  linarith

theorem half_le_log {R : ℝ} (hR : 0 ≤ R) : 1 / 2 ≤ Real.log (2 + R) := by
  have a := Real.log_two_gt_d9
  have b : Real.log 2 ≤ Real.log (2 + R) := Real.log_le_log (by norm_num) (by linarith)
  linarith

theorem le_quarter (hd : 2 ≤ d) {R ε : ℝ} (hR : 0 ≤ R) (hε : ε ≤ 1 / 4) {ℓ : ℕ}
    (h : (2 * (ℓ : ℝ) + 1) ^ d ≤ ε * R) : (ℓ : ℝ) ≤ R / 4 := by
  have h1 : 2 * (ℓ : ℝ) + 1 ≤ (2 * (ℓ : ℝ) + 1) ^ d :=
    le_self_pow₀ (by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]) (by omega)
  have h2 := mul_le_mul_of_nonneg_right hε hR
  linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]

/-- The input term far from the centre is `O(t)`. -/
theorem input_far {C₀ R ε t P : ℝ} (hC₀ : 0 ≤ C₀) (hR : 0 < R) (hε : ε ≤ 1 / 4) (ht : 0 ≤ t)
    (hP : P ≤ ε * R) : P * (C₀ * (t / (R / 4))) ≤ C₀ * t := by
  have h1 : P ≤ R / 4 := by
    have := mul_le_mul_of_nonneg_right hε hR.le
    linarith
  calc P * (C₀ * (t / (R / 4))) ≤ R / 4 * (C₀ * (t / (R / 4))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C₀ * t := by field_simp

end LogComparison

open SummedDiff LogComparison in
/-- Row 24 from rows 3, 8, 18, 21, 22 and 23. -/
theorem row24_of (h3 : Row03) (h8 : Row08) (h18 : Row18) (h21 : Row21) (h22 : Row22)
    (h23 : Row23) : Row24 := by
  intro d hd A
  obtain ⟨C₁, c₁, n₁, hc₁, h₃⟩ := h3 d hd
  obtain ⟨C₀, hC₀, herr⟩ := err_bounds hd h21 h22 h23
  set C₂ : ℝ := max C₁ 0 with hC₂def
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  set ε : ℝ := min (1 / 4) (c₁ / (32 * (C₀ + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεc : ε * (32 * (C₀ + 1)) ≤ c₁ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set B : ℝ := max 4 (16 * (2 * C₂ + 6 * C₀) / c₁) with hBdef
  obtain ⟨n₂, h₄⟩ := large hd A B ε hε0
  set C : ℝ := 2 + (6 * C₀ + 4 * C₂) / c₁ with hCdef
  have hC2 : 2 ≤ C := by
    have : 0 ≤ (6 * C₀ + 4 * C₂) / c₁ := by positivity
    linarith
  have hCc : 6 * C₀ + 4 * C₂ ≤ c₁ * C := by
    have e : c₁ * C = 2 * c₁ + (6 * C₀ + 4 * C₂) := by
      rw [hCdef, mul_add, mul_div_cancel₀ _ hc₁.ne']
      ring
    linarith
  refine ⟨c₁ / 8, C, max n₁ n₂, by positivity, ?_⟩
  intro n hn ℓ p hp F hF x
  obtain ⟨hB, hsmall⟩ := h₄ n (le_trans (le_max_right _ _) hn)
  have h₃' := h₃ n (le_trans (le_max_left _ _) hn)
  set R : ℝ := rn d n with hRdef
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hB
  have hR0 : 0 < R := by linarith
  have hRB : 16 * (2 * C₂ + 6 * C₀) ≤ c₁ * R := by
    have := (div_le_iff₀ hc₁).1 ((le_max_right _ _).trans hB)
    linarith
  have hsm := hsmall ℓ hp.2.1
  have hℓ := le_quarter hd hR0.le hε4 hsm
  obtain ⟨U, hU⟩ := exists_ball (d := d) R
  have hF0 : ∀ y, 0 ≤ F y := (h8 d hd).1 _ _ hF.run
  have hq0 := full_nonneg hF0 x
  have hq1 : 2 * (d : ℝ) / bigK d * (full F x : ℝ) ≤ full F x :=
    mul_le_of_le_one_left hq0 (ratio_le_one hd)
  -- the comparison at a site of the ball
  have main : ‖cellPoint x‖ < R → ∀ t : ℝ, t = 1 + R - ‖cellPoint x‖ →
      c₁ * (R - ‖cellPoint x‖) ^ 2 - 2 * C₂ - C₀ * t * Real.log (2 + R / t) -
        |gsum U (fun y => (p y : ℝ)) x| ≤ full F x := by
    intro hx t ht
    have h5 := lower h8 h18 h21 hd (fun y => (h₃' y).1)
      (fun y hy => ((h₃' y).2.2.1 hy).trans hC₁₂) hF U hU hx
    have h6 := (h₃' x).2.2.2.1 hx.le
    have h7 := (herr R (by linarith) U (fun y hy => (hU y).1 hy) x ((hU x).2 hx) t ht).1 F
    linarith
  have first : ‖cellPoint x‖ ≤ R / 2 → c₁ / 8 * R ^ 2 ≤ (full F x : ℝ) := by
    intro hx
    have hxR : ‖cellPoint x‖ < R := by linarith
    have hx0 : 0 ≤ ‖cellPoint x‖ := norm_nonneg _
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 + R - ‖cellPoint x‖ := ⟨_, rfl⟩
    have ht0 : 0 < t := by linarith
    have ht2 : t ≤ 2 * R := by linarith
    have h1 := main hxR t ht
    have h2 : Real.log (2 + R / t) ≤ 3 := by
      have a1 : R / t ≤ 2 := (div_le_iff₀ ht0).2 (by linarith)
      have a2 : 0 < R / t := by positivity
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + R / t)]
    have h3 : C₀ * t * Real.log (2 + R / t) ≤ C₀ * (2 * R) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht2 hC₀) h2
        (Real.log_nonneg (by linarith [show 0 < R / t by positivity])) (by positivity)
    have h4 : |gsum U (fun y => (p y : ℝ)) x| ≤ c₁ / 16 * R ^ 2 := by
      refine ((herr R (by linarith) U (fun y hy => (hU y).1 hy) x ((hU x).2 hxR) t ht).2 p ℓ
        hp.2.2).1.trans ?_
      calc (2 * (ℓ : ℝ) + 1) ^ d * (C₀ * t) ≤ ε * R * (C₀ * (2 * R)) :=
            mul_le_mul hsm (mul_le_mul_of_nonneg_left ht2 hC₀) (by positivity) (by positivity)
        _ = ε * (32 * C₀) * (R ^ 2 / 16) := by ring
        _ ≤ c₁ * (R ^ 2 / 16) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : ε * (32 * C₀) ≤ ε * (32 * (C₀ + 1)) :=
              mul_le_mul_of_nonneg_left (by linarith) hε0.le
            linarith
        _ = c₁ / 16 * R ^ 2 := by ring
    exact arith_center hc₁ hC₂ (by linarith) hx hRB h1 h3 h4
  refine ⟨first, fun hx => ?_⟩
  set lam : ℝ := Real.log (2 + R) with hlam
  have hlam2 : 1 / 2 ≤ lam := half_le_log hR0.le
  have hpos : (0 : ℝ) < full F x := by
    rcases le_or_gt ‖cellPoint x‖ (R / 2) with h | h
    · exact lt_of_lt_of_le (by positivity) (first h)
    · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R - ‖cellPoint x‖ := ⟨_, rfl⟩
      have hsC : C * lam < s := by linarith
      have hs1 : 1 ≤ s := by
        have : 2 * (1 / 2) ≤ C * lam := mul_le_mul hC2 hlam2 (by norm_num) (by linarith)
        linarith
      have hxR : ‖cellPoint x‖ < R := by linarith
      have h1 := main hxR (1 + s) (by linarith)
      rw [← hs] at h1
      have h2 : Real.log (2 + R / (1 + s)) ≤ lam :=
        Real.log_le_log (by positivity) (by linarith [div_le_self hR0.le (by linarith : 1 ≤ 1 + s)])
      have h3 : |gsum U (fun y => (p y : ℝ)) x| ≤ C₀ * (1 + s) :=
        (((herr R (by linarith) U (fun y hy => (hU y).1 hy) x ((hU x).2 hxR) (1 + s)
          (by linarith)).2 p ℓ hp.2.2).2 (R / 4) (by linarith) (by linarith)).trans
          (input_far hC₀ hR0 hε4 (by linarith) hsm)
      have h4 : C₀ * (1 + s) * Real.log (2 + R / (1 + s)) ≤ C₀ * (2 * s) * lam :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC₀) h2
          (Real.log_nonneg (by linarith [show 0 < R / (1 + s) by positivity])) (by positivity)
      exact arith_shell hc₁ hC₀ hC₂ hs1 hlam2 hsC hCc h1 h4 h3
  exact_mod_cast hpos

end

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row24_of
