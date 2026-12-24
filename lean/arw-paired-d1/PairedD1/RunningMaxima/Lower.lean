/-
Step 2 of `records:le:trial` (hyperuniformity.tex, lines 1525 to 1536): the near response of the
whole right side is large at the input `s - W D(R)`. The four intervals `(0, ε R]`,
`(ε R, (ε + τ) R]`, `((ε + τ) R, R]` and `(R, T]` are glued at the normalized positions
`-W, ζ, ζ, 0`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory Set
open scoped Topology

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The two responses of a piece through the normalized residuals: chord slope plus error. -/
lemma LowerPiece_id {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (ω : Ω) (x y : ℚ)
    {D r h s lam u v : ℝ} (hr : 0 < r) (hl : (0 : ℝ) < (y : ℝ) - x)
    (hlam : D / ((y : ℝ) - x) = r / lam) :
    F x y (s - x * h + u * D) (s - y * h + v * D) ω
      = r * (nres F G D r h s x y u v ω).1 + h - r * ((v - u) / lam) ∧
    G x y (s - x * h + u * D) (s - y * h + v * D) ω
      = r * (nres F G D r h s x y u v ω).2 - h + r * ((v - u) / lam) := by
  have hslope : ((s - x * h + u * D) - (s - y * h + v * D)) / ((y : ℝ) - x)
      = h - r * ((v - u) / lam) := by
    have e : ((s - x * h + u * D) - (s - y * h + v * D)) / ((y : ℝ) - x)
        = h - (v - u) * (D / ((y : ℝ) - x)) := by
      field_simp
      ring
    rw [e, hlam]
    ring
  have hslope' : ((s - y * h + v * D) - (s - x * h + u * D)) / ((y : ℝ) - x)
      = -(h - r * ((v - u) / lam)) := by
    rw [← hslope, ← neg_div, neg_sub]
  unfold nres resid
  simp only [hslope, hslope']
  constructor
  · rw [mul_div_cancel₀ _ hr.ne']; ring
  · rw [mul_div_cancel₀ _ hr.ne']; ring

lemma LowerPiece_Lam {C y z : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) (hyz : y ≤ z) :
    C * Lam y ≤ C * Lam z := by
  unfold Lam
  rw [abs_of_nonneg hy, abs_of_nonneg (hy.trans hyz)]
  gcongr

theorem LowerPiece_holds : LowerPiece := by
  intro Ω _ P _ F G q κ hU A₀ c₀ C₄ C₆ C₉ C₃ Wmin hA₀ _ _ hC₆ hC₉ hC₃
  -- `W` first, then `M`
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = max Wmin (4 + 2 * C₆ * Real.log (2 + 4 * C₆) + 2 * A₀) := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log (2 + 4 * C₆) := Real.log_nonneg (by linarith)
  have hWge : 4 + 2 * C₆ * Real.log (2 + 4 * C₆) + 2 * A₀ ≤ W := hW ▸ le_max_right _ _
  have hW0 : 0 < W := by
    have := mul_nonneg (mul_nonneg zero_le_two hC₆.le) hlog
    linarith
  have hWbig : C₆ * Lam (W + 1) + A₀ < W := by
    have h1 := Real.log_le_sub_one_of_pos (x := (2 + (W + 1)) / (2 + 4 * C₆)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 : C₆ * ((2 + (W + 1)) / (2 + 4 * C₆)) ≤ (2 + (W + 1)) / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hC₆.le
    unfold Lam
    rw [abs_of_nonneg (show 0 ≤ W + 1 by linarith)]
    nlinarith
  have hLam0 : ∀ y : ℝ, 0 ≤ C₆ * Lam y := by
    intro y
    have : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by have := abs_nonneg y; linarith)
    unfold Lam
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C₆ * Lam (2 * W + 1) + C₆ * Lam (W + 1) + C₉ + 1 + C₃ * (1 + W)
      + (W + 1) + 1 := ⟨_, rfl⟩
  have hC3W : 0 ≤ C₃ * (1 + W) := mul_nonneg hC₃.le (by linarith)
  have hL1 := hLam0 (2 * W + 1)
  have hL2 := hLam0 (W + 1)
  have hM0 : 0 < M := by linarith
  refine ⟨W, M, hW ▸ le_max_left _ _, hW0, hM0, 1 / 4, by norm_num, fun θ hθq hθ4 => ?_⟩
  refine ⟨max 2 (⌈M⌉₊ + 1), fun L hL j _ => ?_⟩
  have hL2' : 2 ≤ L := (le_max_left _ _).trans hL
  have hLM : M ≤ L := by
    have h1 : ⌈M⌉₊ ≤ L := (Nat.le_succ _).trans ((le_max_right _ _).trans hL)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  filter_upwards [hU.family.glueUp] with ω hglue
  intro r T s b hr1 hr2 hT h hFirst hLarge hThird hTail
  obtain ⟨R, hR⟩ : ∃ R : ℚ, R = dyad j := ⟨_, rfl⟩
  have hR0q : 0 < R := by rw [hR]; unfold dyad; positivity
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR0q
  have hqR : 0 < q R := hU.family.q_pos _ hR0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Dq q (R : ℝ) := ⟨_, rfl⟩
  have hD' : D = (R : ℝ) * q R := hD
  have hRh : (s : ℝ) - R * h = x0 F q A₀ R T s b ω := by
    have : h = (s - x0 F q A₀ R T s b ω) / R := by
      show h0 F q A₀ (dyad j) T s b ω = _
      rw [← hR]; rfl
    rw [this]
    field_simp
    ring
  have hh : h = h0 F q A₀ R T s b ω := by
    show h0 F q A₀ (dyad j) T s b ω = _
    rw [hR]
  unfold First at hFirst
  unfold Third at hThird
  unfold TailCond at hTail
  rw [← hR] at hr1 hr2 hT hFirst hThird hTail hLarge ⊢
  rw [← hD] at hFirst hThird hLarge ⊢
  -- the lengths
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((L : ℝ) ^ 10)⁻¹ := ⟨_, rfl⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε4 : ε ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ^ 10 ≤ (L : ℝ) ^ 10 := by gcongr; exact_mod_cast hL2'
    have h2 : (4 : ℝ) ≤ (L : ℝ) ^ 10 := le_trans (by norm_num) h1
    rw [hε, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hεM : ε * M ≤ 1 := by
    have h1 : M ≤ (L : ℝ) ^ 10 :=
      hLM.trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ L by omega)) (by norm_num))
    rw [hε, inv_mul_le_one₀ (by positivity)]
    exact h1
  have hc1 : (cut1 L j : ℝ) = ε * R := by
    unfold cut1; rw [← hR, hε]; push_cast; ring
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (r : ℝ) / R := ⟨_, rfl⟩
  have hθ4' : (θ : ℝ) ≤ 1 / 4 := hθ4
  have hr1' : (θ : ℝ) / 2 ≤ (r : ℝ) / R := by exact_mod_cast hr1
  have hr2' : (r : ℝ) / R ≤ θ := by exact_mod_cast hr2
  have hτ4 : τ ≤ 1 / 4 := by rw [hτ]; exact hr2'.trans hθ4'
  have hτ0 : 0 < τ := by
    have : (0 : ℝ) < θ := by exact_mod_cast hθq
    rw [hτ]; linarith
  have hrR : (r : ℝ) = τ * R := by rw [hτ, div_mul_cancel₀ _ hR0.ne']
  have hρ : 0 < 1 - ε - τ := by linarith
  have q1 : (0 : ℚ) < cut1 L j := by
    have : (0 : ℝ) < (cut1 L j : ℝ) := by rw [hc1]; positivity
    exact_mod_cast this
  have q2 : cut1 L j < cut1 L j + r := by
    have : (0 : ℝ) < (r : ℝ) := by rw [hrR]; positivity
    have : (0 : ℚ) < r := by exact_mod_cast this
    linarith
  have q3 : cut1 L j + r < R := by
    have : (cut1 L j : ℝ) + r < R := by
      rw [hc1, hrR]
      have := mul_pos hρ hR0
      linarith
    exact_mod_cast this
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = cut1 L j := ⟨_, rfl⟩
  rw [← hc] at q1 q2 q3 hc1 hFirst hLarge hThird
  obtain ⟨d, hd⟩ : ∃ d : ℚ, d = c + r := ⟨_, rfl⟩
  rw [← hd] at q2 q3 hLarge hThird
  -- the normalized position `ζ`
  have hζ : zeta L W M = -W - ε * M := by unfold zeta; rw [hε]
  rw [hζ] at hLarge
  obtain ⟨ζ, hζ'⟩ : ∃ ζ : ℝ, ζ = -W - ε * M := ⟨_, rfl⟩
  rw [← hζ'] at hLarge
  have hεM0 : 0 ≤ ε * M := by positivity
  have hζabs : |ζ| = W + ε * M := by
    rw [hζ', abs_of_nonpos (by linarith)]; ring
  have hWabs : |(-W)| = W := by rw [abs_neg, abs_of_pos hW0]
  -- the three pieces
  have l1 : (0 : ℝ) < ((c : ℚ) : ℝ) - ((0 : ℚ) : ℝ) := by
    rw [Rat.cast_zero, sub_zero]; exact_mod_cast q1
  have l2 : (0 : ℝ) < (d : ℝ) - c := sub_pos.2 (by exact_mod_cast q2)
  have l3 : (0 : ℝ) < (R : ℝ) - d := sub_pos.2 (by exact_mod_cast q3)
  have k1 := LowerPiece_id F G ω 0 c (D := D) (r := q R) (h := h) (s := s) (lam := ε)
    (u := -W) (v := ζ) hqR l1 (by rw [Rat.cast_zero, sub_zero, hc1, hD']; field_simp)
  have k2 := LowerPiece_id F G ω c d (D := D) (r := q R) (h := h) (s := s) (lam := τ)
    (u := ζ) (v := ζ) hqR l2 (by
      have : (d : ℝ) - c = τ * R := by
        rw [hd]; push_cast; rw [hrR]; ring
      rw [this, hD']; field_simp)
  have k3 := LowerPiece_id F G ω d R (D := D) (r := q R) (h := h) (s := s) (lam := 1 - ε - τ)
    (u := ζ) (v := 0) hqR l3 (by
      have : (R : ℝ) - d = (1 - ε - τ) * R := by
        rw [hd]; push_cast; rw [hc1, hrR]; ring
      rw [this, hD']; field_simp)
  have m1 : (ζ - -W) / ε = -M := by
    rw [hζ']; field_simp; ring
  have m3 : (0 - ζ) / (1 - ε - τ) = (W + ε * M) / (1 - ε - τ) := by rw [hζ']; ring
  have m2 : (ζ - ζ) / τ = 0 := by rw [sub_self, zero_div]
  rw [m1] at k1
  rw [m2] at k2
  rw [m3] at k3
  have e0 : (s : ℝ) - ((0 : ℚ) : ℝ) * h + -W * D = s - W * D := by
    rw [Rat.cast_zero]; ring
  have e3 : (s : ℝ) - (R : ℝ) * h + 0 * D = s - R * h := by ring
  rw [e0] at k1
  rw [e3] at k3
  have hslope3 : W ≤ (W + ε * M) / (1 - ε - τ) ∧ (W + ε * M) / (1 - ε - τ) ≤ 2 * (W + 1) := by
    constructor
    · rw [le_div_iff₀ hρ]
      have : W * (1 - ε - τ) ≤ W * 1 := mul_le_mul_of_nonneg_left (by linarith) hW0.le
      linarith
    · rw [div_le_iff₀ hρ]
      have : 2 * (W + 1) * (1 / 2) ≤ 2 * (W + 1) * (1 - ε - τ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  -- the errors
  have split : ∀ a b C : ℝ, |a| + |b| ≤ C → -C ≤ a ∧ -C ≤ b := by
    intro a b C hab
    have := neg_abs_le a
    have := neg_abs_le b
    have := abs_nonneg a
    have := abs_nonneg b
    constructor <;> linarith
  have o1 := split _ _ _ (hFirst (-W) ζ)
  have o3 := split _ _ _ (hThird ζ 0)
  rw [hWabs, hζabs] at o1
  rw [hζabs, abs_zero, add_zero] at o3
  have g1 : C₆ * Lam (W + (W + ε * M)) ≤ C₆ * Lam (2 * W + 1) :=
    LowerPiece_Lam hC₆.le (by linarith) (by linarith)
  have g3 : C₆ * Lam (W + ε * M) ≤ C₆ * Lam (W + 1) :=
    LowerPiece_Lam hC₆.le (by linarith) (by linarith)
  -- the farther portion at the position `0`
  have htail : F R T (s - R * h) b ω = h - q R * A₀ := by
    have h1 : (F R T (x0 F q A₀ R T s b ω + 0 * Dq q R) b ω - h0 F q A₀ R T s b ω) / q R
        = -A₀ := hTail.1
    rw [zero_mul, add_zero, ← hh, ← hRh, div_eq_iff hqR.ne'] at h1
    linarith
  -- gluing
  have hmono : StrictMono (![0, c, d, R, T] : Fin 5 → ℚ) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp <;> assumption
  have hg := (hglue 3 ![0, c, d, R, T] hmono
    ![s - W * D, s - c * h + ζ * D, s - d * h + ζ * D, s - R * h, b] ?_).1
  swap
  · intro i
    fin_cases i
    · show 0 < G 0 c (s - W * D) (s - c * h + ζ * D) ω
        + F c d (s - c * h + ζ * D) (s - d * h + ζ * D) ω
      rw [k1.2, k2.1]
      have h1 : 0 < q R * ((nres F G D (q R) h s 0 c (-W) ζ ω).2
          + (nres F G D (q R) h s c d ζ ζ ω).1 - M) := by
        refine mul_pos hqR ?_
        linarith [o1.2, hLarge.1]
      linarith
    · show 0 < G c d (s - c * h + ζ * D) (s - d * h + ζ * D) ω
        + F d R (s - d * h + ζ * D) (s - R * h) ω
      rw [k2.2, k3.1]
      have h1 : 0 < q R * ((nres F G D (q R) h s c d ζ ζ ω).2
          + (nres F G D (q R) h s d R ζ 0 ω).1 - (W + ε * M) / (1 - ε - τ)) := by
        refine mul_pos hqR ?_
        linarith [o3.1, hLarge.2, hslope3.2]
      linarith
    · show 0 < G d R (s - d * h + ζ * D) (s - R * h) ω + F R T (s - R * h) b ω
      rw [k3.2, htail]
      have h1 : 0 < q R * ((nres F G D (q R) h s d R ζ 0 ω).2
          + (W + ε * M) / (1 - ε - τ) - A₀) := by
        refine mul_pos hqR ?_
        linarith [o3.2, hslope3.1]
      linarith
  replace hg : F 0 c (s - W * D) (s - c * h + ζ * D) ω ≤ F 0 T (s - W * D) b ω := hg
  rw [k1.1] at hg
  rw [lt_div_iff₀ hqR]
  have h1 : q R * (C₉ + 1 + C₃ * (1 + W))
      < q R * ((nres F G D (q R) h s 0 c (-W) ζ ω).1 + M) := by
    refine mul_lt_mul_of_pos_left ?_ hqR
    linarith [o1.1]
  linarith

end ArwHyper.RunningMaxima
