/- The cell bounds for a source at the hub of the cell zero and a large number of chips (row 14). -/
import PeriodicBall.Root
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

variable {d : ℕ}

/-- The point input has finite support. -/
private lemma point_finite (n : ℕ) : (Function.support (point (d := d) n)).Finite :=
  (Set.finite_singleton 0).subset Pi.support_single_subset

/-- The cell zero lies at the origin. -/
private lemma norm_cellPoint_zero : ‖cellPoint (0 : Cell d)‖ = 0 := by
  rw [EuclideanSpace.norm_eq]
  simp [cellPoint]

/-- More chips at the source give pointwise more chips. -/
private lemma source_mono {s : Vertex d} {M N : ℕ} (h : M ≤ N) (v : Vertex d) :
    source s M v ≤ source s N v := by
  unfold source
  by_cases hv : v = s
  · subst hv
    simp only [Pi.single_eq_same]
    exact_mod_cast h
  · simp only [Pi.single_eq_of_ne hv, le_refl]

/-- Every vertex of a cell has toppled at least as often as the full cycles of the cell. -/
private lemma full_le_encode (t F : Cell d → ℤ) (ht : ∀ x, 0 ≤ t x) (x : Cell d) (k' : Kind d) :
    full F x ≤ encode t F (x, k') := by
  cases k' with
  | H =>
    show full F x ≤ t x + full F x
    linarith [ht x]
  | A i l =>
    show full F x ≤ sent (F x) i
    unfold full sent bitR
    split <;> omega
  | B i l j =>
    show full F x ≤ sent (F x) i
    unfold full sent bitR
    split <;> omega

/-- A finished run of the auxiliary rule for `n δ₀` gives the finished sandpile for `D n` chips at
the hub of the cell zero. -/
private lemma pile_encode (h9 : Row09) (h10 : Row10) (hd : 2 ≤ d) (Γ : DetectorGraphs d) (n : ℕ)
    (F : Cell d → ℤ) (hF : Done (point n) F) :
    Pile Γ (source (0, .H) (bigD d * n)) (encode (point n) F) := by
  refine ⟨(h10 d hd Γ).2 n F hF.run, fun v => ?_⟩
  have h := h9 d hd Γ (point n) F
  rw [h.2.2.2.1 n]
  exact h.2.2.2.2 hF v

/-- The cell bounds at the multiples `D n`, with the radius `R` of `n`. -/
private lemma mult_bounds (h8 : Row08) (h12 : Row12) (h13 : Row13) (h24 : Row24) (h25 : Row25)
    (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ F : Cell d → ℤ, Done (point n) F →
      ∀ (x : Cell d) (k' : Kind d),
        (‖cellPoint x‖ < rn d n - C * Real.log (2 + rn d n) → 0 < encode (point n) F (x, k')) ∧
        (0 < encode (point n) F (x, k') → ‖cellPoint x‖ ≤ rn d n + C * Real.log (2 + rn d n)) := by
  obtain ⟨C₁, n₁, h₁⟩ := h12 d hd 2
  obtain ⟨C₂, n₂, h₂⟩ := h13 d hd 2 C₁
  obtain ⟨C₃, n₃, h₃⟩ := h25 d hd 2 C₂
  obtain ⟨c, C₄, n₄, -, h₄⟩ := h24 d hd 2
  refine ⟨|C₃| + |C₄|, add_nonneg (abs_nonneg _) (abs_nonneg _),
    max (max n₁ n₂) (max n₃ (max n₄ 2)), fun n hn F hF' x k' => ?_⟩
  have hn₁ : n₁ ≤ n := by omega
  have hn₂ : n₂ ≤ n := by omega
  have hn₃ : n₃ ≤ n := by omega
  have hn₄ : n₄ ≤ n := by omega
  have hn₅ : 2 ≤ n := by omega
  -- The input `n δ₀` is a signed input with `p = 0` and `ℓ = 1`.
  have hp : Signed (d := d) 2 n 1 0 := by
    refine ⟨le_rfl, ?_, fun y => ?_⟩
    · have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn₅)
      have := Real.log_two_gt_d9
      push_cast
      linarith
    · simp only [Pi.zero_apply, abs_zero]
      unfold onBall
      split <;> positivity
  have hF : Done (point n + 0) F := by rwa [add_zero]
  have crude := h₂ n hn₂ 1 0 hp F hF (h₁ n hn₁ 1 0 hp F hF)
  have outside := h₃ n hn₃ 1 0 hp F hF crude
  have H := (h₄ n hn₄ 1 0 hp F hF x).2
  have hr : 0 ≤ rn d n := by unfold rn unitBallVolume; positivity
  have hlog : 0 ≤ Real.log (2 + rn d n) := Real.log_nonneg (by linarith)
  have hF0 : 0 ≤ F x := (h8 d hd).1 _ _ hF'.run x
  have hpt : ∀ y, 0 ≤ point (d := d) n y := by
    intro y
    unfold point
    by_cases hy : y = 0
    · subst hy; simp
    · simp [Pi.single_eq_of_ne hy]
  have hge := full_le_encode (point n) F hpt x k'
  have e3 := mul_nonneg (abs_nonneg C₃) hlog
  have e4 := mul_nonneg (abs_nonneg C₄) hlog
  constructor
  · intro hx
    have hx' : ‖cellPoint x‖ < rn d n - C₄ * Real.log (2 + rn d n) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self C₄) hlog
      linarith
    have := H hx'
    omega
  · intro hpos
    by_cases hFx : 0 < F x
    · have := outside x hFx
      have := mul_le_mul_of_nonneg_right (le_abs_self C₃) hlog
      linarith
    · -- A cell that never sends has toppled only at the hub of the cell zero.
      have h0 : F x = 0 := by omega
      have hfull : full F x = 0 := by simp [full, h0]
      have hx0 : x = 0 := by
        by_contra hne
        have hpt0 : point (d := d) n x = 0 := by simp [point, Pi.single_eq_of_ne hne]
        cases k' with
        | H =>
          change 0 < point n x + full F x at hpos
          omega
        | A i l =>
          change 0 < sent (F x) i at hpos
          unfold sent bitR at hpos
          rw [h0, Int.zero_ediv, Int.zero_emod] at hpos
          split at hpos <;> omega
        | B i l j =>
          change 0 < sent (F x) i at hpos
          unfold sent bitR at hpos
          rw [h0, Int.zero_ediv, Int.zero_emod] at hpos
          split at hpos <;> omega
      subst hx0
      rw [norm_cellPoint_zero]
      linarith

/-- The radius of `N` lies between the radii of `N / D` and of the next integer, and these two differ
by a bounded amount. -/
private lemma rad_facts (hd : 2 ≤ d) : ∃ b : ℝ, 0 ≤ b ∧ ∀ N : ℕ,
    rn d (N / bigD d) ≤ cellRad d N ∧ cellRad d N ≤ rn d (N / bigD d + 1) ∧
      rn d (N / bigD d + 1) ≤ rn d (N / bigD d) + b := by
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  have hK : (0 : ℝ) ≤ bigK d := Nat.cast_nonneg _
  have hD : 0 < bigD d := by unfold bigD; positivity
  have hDr : (0 : ℝ) < bigD d := by exact_mod_cast hD
  have he : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have he1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < d))]
    exact_mod_cast (by omega : 1 ≤ d)
  have hnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ s / bigK d / unitBallVolume d :=
    fun s hs => div_nonneg (div_nonneg hs hK) hω
  -- The radius is monotone in the number of chips.
  have mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → (s / bigK d / unitBallVolume d) ^ (1 / (d : ℝ)) ≤
      (t / bigK d / unitBallVolume d) ^ (1 / (d : ℝ)) :=
    fun s t hs hst => Real.rpow_le_rpow (hnn s hs)
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hst hK) hω) he
  refine ⟨rn d 1, by unfold rn unitBallVolume; positivity, fun N => ?_⟩
  have hcell : cellRad d N =
      (((N : ℝ) / bigD d) / bigK d / unitBallVolume d) ^ (1 / (d : ℝ)) := by
    have h : (N : ℝ) / ((bigD d : ℝ) * bigK d * unitBallVolume d) =
        (N : ℝ) / bigD d / bigK d / unitBallVolume d := by ring
    unfold cellRad
    rw [Nat.cast_mul, h]
  have ht0 : ((N / bigD d : ℕ) : ℝ) ≤ (N : ℝ) / bigD d := Nat.cast_div_le
  have ht1 : (N : ℝ) / bigD d ≤ ((N / bigD d : ℕ) : ℝ) + 1 := by
    have hdm := Nat.div_add_mod N (bigD d)
    have hml := Nat.mod_lt N hD
    have h : N ≤ bigD d * (N / bigD d + 1) := by
      rw [Nat.mul_succ]
      calc N = bigD d * (N / bigD d) + N % bigD d := hdm.symm
        _ ≤ bigD d * (N / bigD d) + bigD d := Nat.add_le_add_left hml.le _
    have h' : (N : ℝ) ≤ bigD d * (((N / bigD d : ℕ) : ℝ) + 1) := by exact_mod_cast h
    rw [div_le_iff₀ hDr]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hcell]
    exact mono _ _ (Nat.cast_nonneg _) ht0
  · rw [hcell]
    unfold rn
    push_cast
    exact mono _ _ (div_nonneg (Nat.cast_nonneg _) hDr.le) ht1
  · -- The `d`-th root is subadditive.
    unfold rn
    push_cast
    rw [add_div, add_div]
    exact Real.rpow_add_le_add_rpow (hnn _ (Nat.cast_nonneg _)) (hnn _ zero_le_one) he he1

/-- **Row 14.** For a source of `N` chips at the hub of the cell zero and `N` large, every vertex of
a cell within `R_N - C log (2 + R_N)` of the origin topples, and every vertex that topples lies in a
cell within `R_N + C log (2 + R_N)`. -/
theorem row14_of (h8 : Row08) (h9 : Row09) (h10 : Row10) (h11 : Row11) (h12 : Row12) (h13 : Row13)
    (h24 : Row24) (h25 : Row25) : Row14 := by
  intro d hd
  obtain ⟨C₀, hC₀, n₀, hB⟩ := mult_bounds h8 h12 h13 h24 h25 hd
  obtain ⟨b, hb, hR⟩ := rad_facts hd
  have hD : 0 < bigD d := by unfold bigD; positivity
  have hC2 : (0 : ℝ) ≤ 2 * b * (2 + C₀) := mul_nonneg (mul_nonneg zero_le_two hb) (by linarith)
  have hC : (0 : ℝ) ≤ C₀ + 2 * b * (2 + C₀) := add_nonneg hC₀ hC2
  refine ⟨C₀ + 2 * b * (2 + C₀), bigD d * (n₀ + 1),
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hD (Nat.succ_pos _)).ne', fun Γ N hN u hu x k' => ?_⟩
  have hdm := Nat.div_add_mod N (bigD d)
  have hml := Nat.mod_lt N hD
  have hlo : bigD d * (N / bigD d) ≤ N := Nat.le.intro hdm
  have hhi : N ≤ bigD d * (N / bigD d + 1) := by
    rw [Nat.mul_succ]
    calc N = bigD d * (N / bigD d) + N % bigD d := hdm.symm
      _ ≤ bigD d * (N / bigD d) + bigD d := Nat.add_le_add_left hml.le _
  have hn : n₀ ≤ N / bigD d := by
    rw [Nat.le_div_iff_mul_le hD]
    nlinarith
  obtain ⟨F₁, hF₁⟩ := ((h8 d hd).2.1 (point (N / bigD d)) (point_finite _)).1
  obtain ⟨F₂, hF₂⟩ := ((h8 d hd).2.1 (point (N / bigD d + 1)) (point_finite _)).1
  have P₁ := pile_encode h9 h10 hd Γ _ F₁ hF₁
  have P₂ := pile_encode h9 h10 hd Γ _ F₂ hF₂
  have le₁ : ∀ v, encode (point (N / bigD d)) F₁ v ≤ u v :=
    (h11 d hd Γ).2.2.2.2 _ _ _ _ (source_mono hlo) P₁ hu
  have le₂ : ∀ v, u v ≤ encode (point (N / bigD d + 1)) F₂ v :=
    (h11 d hd Γ).2.2.2.2 _ _ _ _ (source_mono hhi) hu P₂
  obtain ⟨hR1, hR2, hR3⟩ := hR N
  have hB₁ := hB _ hn F₁ hF₁ x k'
  have hB₂ := hB _ (by omega) F₂ hF₂ x k'
  have hRn : 0 ≤ rn d (N / bigD d) := by unfold rn unitBallVolume; positivity
  have hRN : 0 ≤ cellRad d N := by unfold cellRad unitBallVolume; positivity
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLn : Real.log 2 ≤ Real.log (2 + rn d (N / bigD d)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hLnN : Real.log (2 + rn d (N / bigD d)) ≤ Real.log (2 + cellRad d N) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLN1 : Real.log (2 + rn d (N / bigD d + 1)) ≤ Real.log (2 + cellRad d N) + b := by
    have e := mul_nonneg hRN hb
    have h1 : 2 + rn d (N / bigD d + 1) ≤ (2 + cellRad d N) * (1 + b) := by nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 + cellRad d N).ne'
      (by linarith : (0 : ℝ) < 1 + b).ne'] at h2
    have h3 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + b)
    linarith
  constructor
  · intro hx
    refine lt_of_lt_of_le (hB₁.1 ?_) (le₁ _)
    have e1 := mul_le_mul_of_nonneg_left hLnN hC
    have e2 := mul_le_mul_of_nonneg_left (hl2.trans hLn) hC2
    have e3 := mul_nonneg hb hC₀
    linarith
  · intro hpos
    have h2 := hB₂.2 (lt_of_lt_of_le hpos (le₂ _))
    have e1 := mul_le_mul_of_nonneg_left hLN1 hC₀
    have e2 := mul_le_mul_of_nonneg_left (hl2.trans (hLn.trans hLnN)) hC2
    have e3 := mul_nonneg hb hC₀
    linarith

end LaplacianGrowth.PeriodicBall
