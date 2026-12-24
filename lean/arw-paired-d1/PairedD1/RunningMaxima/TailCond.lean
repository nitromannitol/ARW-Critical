/-
`records:le:tailcond`, lines 1405 to 1435 of the source: at a running maximum where the scale is
regular on both sides, the farther portion of the right side satisfies the tail condition.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- A square of a logarithm is eventually below any multiple of the argument. -/
lemma TailCondPiece_room (K : ℝ) (hK : 0 < K) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → K * (1 + Real.log (2 + y) ^ 2) < y := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < (2 * K)⁻¹ by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.1 h
  refine ⟨max (max U (2 * K + 3)) 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 : U ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have h2 : 2 * K + 3 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have h3 := hU (2 + y) (by linarith)
  rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg (by linarith)] at h3
  have h4 : K * Real.log (2 + y) ^ 2 ≤ (2 + y) / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left h3 hK.le) (le_of_eq ?_)
    field_simp
  nlinarith

set_option maxHeartbeats 1000000 in
theorem TailCondPiece_holds : TailCondPiece := by
  intro hAlong hCross Ω _ P _ F G q κ hU hU' K₁ K₂ hK₁ hK₂ C₀
  obtain ⟨κ', hU'⟩ := hU'
  obtain ⟨C₂, _, _, hC₂, _, _, hA₂⟩ := hAlong Ω P F G q κ hU K₂ hK₂ C₀
  obtain ⟨_, D₃, V₀, _, hD₃, hV₀, hA₁⟩ :=
    hAlong Ω P (reflect G) (reflect F) q κ' hU' K₁ hK₁ C₀
  -- the constants
  obtain ⟨A₀, hA₀⟩ : ∃ A : ℝ, A = 2 * C₂ + 2 := ⟨_, rfl⟩
  obtain ⟨C₅, hC₅⟩ : ∃ A : ℝ, A = 1 + 2 * C₂ + V₀ := ⟨_, rfl⟩
  have hA₀1 : 1 ≤ A₀ := by linarith
  have hC₅0 : 0 < C₅ := by linarith
  obtain ⟨M, hM⟩ : ∃ A : ℝ, A = C₅ * A₀ := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; exact mul_pos hC₅0 (by linarith)
  obtain ⟨K, hK⟩ : ∃ A : ℝ, A = M + 2 + 3 * C₂ + D₃ * (1 + M) := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    have := mul_pos hD₃ (show 0 < 1 + M by linarith)
    linarith
  obtain ⟨Y, hY0, hY⟩ := TailCondPiece_room K hK0
  refine ⟨A₀, max (max 1 (2 * C₂)) (2 * Y), 1 / 4, by linarith,
    le_trans (le_max_left _ _) (le_max_left _ _), by norm_num, ?_⟩
  -- the almost sure events of the right side
  have hpath : ∀ᵐ ω ∂P, ∀ (x y : ℚ), x < y → ∀ a c : ℝ, ∃ p p' : ℝ → ℝ,
      IsPath F G ω x y a c p p' := by
    filter_upwards [hU.family.path] with ω h x y hxy a c
    obtain ⟨p, p', hp, _⟩ := h x y hxy a c
    exact ⟨p, p', hp⟩
  have hdy : ∀ j : ℕ, (0 : ℚ) < dyad j := fun j => by unfold dyad; positivity
  have hcross : ∀ᵐ ω ∂P, ∀ (j : ℕ) (T : ℚ), dyad j < T → ∀ s b : ℝ,
      BddBelow {x : ℝ | s - A₀ * Dq q (dyad j) ≤ x + (dyad j : ℝ) * F (dyad j) T x b ω} ∧
      x0 F q A₀ (dyad j) T s b ω
          + (dyad j : ℝ) * F (dyad j) T (x0 F q A₀ (dyad j) T s b ω) b ω
        = s - A₀ * Dq q (dyad j) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro T
    by_cases hjT : dyad j < T
    · filter_upwards [(hCross Ω P F G q κ hU (dyad j) T (hdy j) hjT A₀).1] with ω h _ s b
      exact (h s b).2
    · exact ae_of_all _ fun ω h => absurd h hjT
  filter_upwards [hA₁] with ω h₁
  filter_upwards [hA₂, hpath, hU.family.glueUp, hcross] with ω' h₂ hp hg hc
  intro j T₁ T₂ a b s z hT₁ hT₂ hsz hzs hH hrm hregL hregR
  -- the left side: `eq:loss`
  have hloss : ∀ w : ℝ, V₀ ≤ w →
      G (-T₁) 0 a s ω - D₃ * (1 + w) * q (dyad j) ≤ G (-T₁) 0 a (s - w * Dq q (dyad j)) ω := by
    intro w hw
    have h := ((h₁ s _ j hregL).2 T₁ a hT₁ (by simp [reflect])).2 w hw
    simpa [reflect] using h
  -- the right side: the bound on the first piece, and a path
  obtain ⟨hbound, hlong⟩ := h₂ z _ j hregR
  obtain ⟨p, p', hIs⟩ := hp 0 T₂ ((hdy j).trans hT₂) z b
  have htan := (hlong T₂ b hT₂ rfl).1 p p' hIs
  have hR0 : (0 : ℝ) < (dyad j : ℝ) := by exact_mod_cast hdy j
  have hQ0 : 0 < q (dyad j) := hU.family.q_pos _ hR0
  have hD : Dq q (dyad j) = (dyad j : ℝ) * q (dyad j) := rfl
  have hD0 : 0 < Dq q (dyad j) := mul_pos hR0 hQ0
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = F 0 T₂ z b ω' := ⟨_, rfl⟩
  rw [← hh] at htan hbound
  have hlow := hIs.lowF (dyad j) T₂ (by exact_mod_cast (hdy j).le) hT₂ le_rfl
  rw [hIs.right] at hlow
  obtain ⟨xR, hxR⟩ : ∃ x : ℝ, x = p (dyad j) := ⟨_, rfl⟩
  rw [← hxR] at hlow htan
  obtain ⟨htan1, htan2⟩ := htan
  have hxRlo := (abs_le.1 htan1).1
  have hxRhi := (abs_le.1 htan1).2
  have hJR : h - C₂ * q (dyad j) ≤ F (dyad j) T₂ xR b ω' := by
    have := (abs_le.1 htan2).2
    linarith
  obtain ⟨hbdd, hx0eq⟩ := hc j T₂ hT₂ s b
  -- the first crossing is before `x_R`
  have hx0le : x0 F q A₀ (dyad j) T₂ s b ω' ≤ xR := by
    refine csInf_le hbdd ?_
    show s - A₀ * Dq q (dyad j) ≤ xR + (dyad j : ℝ) * F (dyad j) T₂ xR b ω'
    have h1 := mul_le_mul_of_nonneg_left hJR hR0.le
    have h2 : (2 * C₂) * Dq q (dyad j) ≤ A₀ * Dq q (dyad j) :=
      mul_le_mul_of_nonneg_right (by linarith) hD0.le
    rw [hD] at h2 hxRlo ⊢
    linarith
  -- the normalized distance of `z` from `s`
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (z - s) / Dq q (dyad j) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (by linarith) hD0.le
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hD0]; exact hzs
  have hz : z = s + δ * Dq q (dyad j) := by
    rw [hδ, div_mul_cancel₀ _ hD0.ne']
    ring
  -- `eq:behind`
  have behind : ∀ y : ℝ, Y ≤ y →
      (z - h * (dyad j : ℝ) - y * Dq q (dyad j))
          + (dyad j : ℝ) * F (dyad j) T₂ (z - h * (dyad j : ℝ) - y * Dq q (dyad j)) b ω'
        ≤ s - (A₀ + Real.log (2 + y) ^ 2) * Dq q (dyad j) := by
    intro y hy
    by_contra hcon
    rw [not_le] at hcon
    have hy0 : 0 ≤ y := hY0.trans hy
    have hroom := hY y hy
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (2 + y) := ⟨_, rfl⟩
    rw [← hl] at hcon hroom
    have hl0 : 0 ≤ l := by rw [hl]; exact Real.log_nonneg (by linarith)
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = C₅ * (A₀ + l ^ 2) := ⟨_, rfl⟩
    have hAl : 1 ≤ A₀ + l ^ 2 := by nlinarith
    have hw0 : 0 < w := by rw [hw]; exact mul_pos hC₅0 (by linarith)
    have hwV : V₀ ≤ w := by
      have h1 : C₅ * 1 ≤ C₅ * (A₀ + l ^ 2) := mul_le_mul_of_nonneg_left hAl hC₅0.le
      linarith
    have hwM : w ≤ M * (1 + l ^ 2) := by
      have h1 : 0 ≤ C₅ * ((A₀ - 1) * l ^ 2) :=
        mul_nonneg hC₅0.le (mul_nonneg (by linarith) (sq_nonneg l))
      rw [hw, hM]
      nlinarith
    have hlsq : 2 + l ≤ 3 * (1 + l ^ 2) := by nlinarith [sq_nonneg (l - 1)]
    have hbig : w + 2 + C₂ * (2 + l) + D₃ * (1 + w) < y := by
      have h1 : C₂ * (2 + l) ≤ C₂ * (3 * (1 + l ^ 2)) := mul_le_mul_of_nonneg_left hlsq hC₂.le
      have h2 : D₃ * (1 + w) ≤ D₃ * ((1 + M) * (1 + l ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg l]) hD₃.le
      have h3 : w + 2 + C₂ * (2 + l) + D₃ * (1 + w) ≤ K * (1 + l ^ 2) := by
        rw [hK]
        nlinarith [sq_nonneg l]
      exact lt_of_le_of_lt h3 hroom
    have hwy : w ≤ y := by
      have h1 : 0 ≤ C₂ * (2 + l) := mul_nonneg hC₂.le (by linarith)
      have h2 : 0 ≤ D₃ * (1 + w) := mul_nonneg hD₃.le (by linarith)
      linarith
    have hwC : A₀ + l ^ 2 + C₂ * (2 + l) ≤ w := by
      have h1 : C₂ * (2 + l) ≤ C₂ * (2 * (A₀ + l ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (l - 1)]) hC₂.le
      have h2 : 0 ≤ V₀ * (A₀ + l ^ 2) := mul_nonneg (by linarith) (by linarith)
      rw [hw, hC₅]
      nlinarith
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = z - h * (dyad j : ℝ) - y * Dq q (dyad j) := ⟨_, rfl⟩
    rw [← hx] at hcon
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = s - w * Dq q (dyad j) := ⟨_, rfl⟩
    -- the bound on `(0, R]` at inputs `(s - w D, x)`
    have hdist : (|a₀ - z| + |x - (z + -h * (dyad j : ℝ))|) / Dq q (dyad j) = δ + w + y := by
      have h1 : a₀ - z = -((δ + w) * Dq q (dyad j)) := by rw [ha₀, hz]; ring
      have h2 : x - (z + -h * (dyad j : ℝ)) = -(y * Dq q (dyad j)) := by rw [hx]; ring
      rw [h1, h2, abs_neg, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) hD0.le),
        abs_of_nonneg (mul_nonneg hy0 hD0.le), div_eq_iff hD0.ne']
      ring
    have hlog : Real.log (2 + (δ + w + y)) ≤ 1 + l := by
      have h1 : Real.log (2 + (δ + w + y)) ≤ Real.log (2 * (2 + y)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith), ← hl] at h1
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hres := hbound a₀ x
    rw [hdist] at hres
    have hres' : bigger (resid F G 0 (dyad j) a₀ x ω') ≤ C₂ * q (dyad j) * (2 + l) :=
      hres.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₂.le hQ0.le))
    simp only [bigger, resid, Rat.cast_zero, sub_zero, max_le_iff] at hres'
    have hnear := (abs_le.1 hres'.1).1
    have hfar := (abs_le.1 hres'.2).1
    have hnearv : (a₀ - x) / (dyad j : ℝ) = h + (y - δ - w) * q (dyad j) := by
      rw [div_eq_iff hR0.ne', ha₀, hx, hz, hD]
      ring
    have hfarv : (x - a₀) / (dyad j : ℝ) = -h + (δ - y + w) * q (dyad j) := by
      rw [div_eq_iff hR0.ne', ha₀, hx, hz, hD]
      ring
    have hJx : h + (y - δ - A₀ - l ^ 2) * q (dyad j) < F (dyad j) T₂ x b ω' := by
      refine lt_of_mul_lt_mul_left ?_ hR0.le
      have e : (dyad j : ℝ) * (h + (y - δ - A₀ - l ^ 2) * q (dyad j))
          = s - (A₀ + l ^ 2) * Dq q (dyad j) - x := by
        rw [hx, hz, hD]
        ring
      rw [e]
      linarith
    have hpos : 0 < G 0 (dyad j) a₀ x ω' + F (dyad j) T₂ x b ω' := by
      have h1 : 0 ≤ (w - A₀ - l ^ 2 - C₂ * (2 + l)) * q (dyad j) :=
        mul_nonneg (by linarith) hQ0.le
      rw [hfarv] at hfar
      linarith
    -- strict gluing of the two pieces
    have hglue : F 0 (dyad j) a₀ x ω' ≤ F 0 T₂ a₀ b ω' := by
      have hmono : StrictMono ![0, dyad j, T₂] := by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        · exact hdy j
        · exact hT₂
      exact (hg 1 ![0, dyad j, T₂] hmono ![a₀, x, b]
        (fun i => by fin_cases i; exact hpos)).1
    -- the running maximum is contradicted
    have hlt : a₀ < z := by
      have h1 := mul_pos hw0 hD0
      linarith
    have hmax := hrm a₀ hlt
    simp only at hmax
    rw [← hh] at hmax
    have hH₂ := hloss w hwV
    rw [← ha₀] at hH₂
    have hfin : 0 < (y - δ - w - C₂ * (2 + l) - D₃ * (1 + w) - 1) * q (dyad j) :=
      mul_pos (by linarith) hQ0
    rw [hnearv] at hnear
    linarith
  -- `eq:tailcond`
  refine ⟨?_, fun X hX => ?_⟩
  · simp only [h0, zero_mul, add_zero]
    have e : (s - x0 F q A₀ (dyad j) T₂ s b ω') / (dyad j : ℝ)
        = F (dyad j) T₂ (x0 F q A₀ (dyad j) T₂ s b ω') b ω' + A₀ * q (dyad j) := by
      rw [div_eq_iff hR0.ne']
      rw [hD] at hx0eq
      linear_combination -hx0eq
    rw [e, div_eq_iff hQ0.ne']
    ring
  · simp only [h0]
    obtain ⟨x₀, hx₀⟩ : ∃ x : ℝ, x = x0 F q A₀ (dyad j) T₂ s b ω' := ⟨_, rfl⟩
    rw [← hx₀] at hx0le ⊢
    have hX1 : 1 ≤ -X := by
      have := le_trans (le_max_left (1 : ℝ) (2 * C₂)) (le_max_left _ (2 * Y))
      linarith
    have hX2 : 2 * C₂ ≤ -X := by
      have := le_trans (le_max_right (1 : ℝ) (2 * C₂)) (le_max_left _ (2 * Y))
      linarith
    have hX3 : 2 * Y ≤ -X := by
      have := le_max_right (max (1 : ℝ) (2 * C₂)) (2 * Y)
      linarith
    have habs : |X| = -X := abs_of_nonpos (by linarith)
    obtain ⟨y, hy⟩ : ∃ y : ℝ,
        y = (z - h * (dyad j : ℝ) - (x₀ + X * Dq q (dyad j))) / Dq q (dyad j) := ⟨_, rfl⟩
    have hylo : -X - C₂ ≤ y := by
      rw [hy, le_div_iff₀ hD0]
      linarith
    have hyX : |X| / 2 ≤ y := by rw [habs]; linarith
    have hbe := behind y (by linarith)
    have e : z - h * (dyad j : ℝ) - y * Dq q (dyad j) = x₀ + X * Dq q (dyad j) := by
      rw [hy, div_mul_cancel₀ _ hD0.ne']
      ring
    rw [e] at hbe
    have hsum : X + (F (dyad j) T₂ (x₀ + X * Dq q (dyad j)) b ω' - (s - x₀) / (dyad j : ℝ))
          / q (dyad j)
        = (x₀ + X * Dq q (dyad j)
            + (dyad j : ℝ) * F (dyad j) T₂ (x₀ + X * Dq q (dyad j)) b ω' - s)
          / Dq q (dyad j) := by
      have hR' := hR0.ne'
      have hQ' := hQ0.ne'
      rw [hD]
      field_simp
      ring
    have hmain : X + (F (dyad j) T₂ (x₀ + X * Dq q (dyad j)) b ω' - (s - x₀) / (dyad j : ℝ))
        / q (dyad j) ≤ -Real.log (2 + y) ^ 2 := by
      rw [hsum, div_le_iff₀ hD0]
      have h1 : 0 ≤ A₀ * Dq q (dyad j) := mul_nonneg (by linarith) hD0.le
      linarith
    have hlogX : Real.log (2 + |X|) ≤ 2 * Real.log (2 + y) := by
      have hX0 := abs_nonneg X
      have h1 : Real.log (2 + |X|) ≤ Real.log ((2 + y) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlX : 0 ≤ Real.log (2 + |X|) := Real.log_nonneg (by linarith [abs_nonneg X])
    have hsq := pow_le_pow_left₀ hlX hlogX 2
    refine hmain.trans ?_
    linarith

end ArwHyper.RunningMaxima
