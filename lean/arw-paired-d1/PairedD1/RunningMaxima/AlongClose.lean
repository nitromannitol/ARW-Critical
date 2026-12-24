import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Steps

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The absorption of the logarithm. -/
lemma AlongClosePiece_absorb (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ d d₀ : ℝ, 0 ≤ d → 0 ≤ d₀ → d ≤ A * d₀ + B * (1 + Real.log (2 + d)) →
      1 + Real.log (2 + d) ≤ Λ * (1 + Real.log (2 + d₀)) := by
  set C' : ℝ := 1 + 2 * B * |Real.log (4 * B)| with hC'
  set M : ℝ := C' + 2 * A + 2 with hM
  have hC0 : 0 ≤ C' := by positivity
  have hM2 : 2 ≤ M := by linarith only [hM, hC0, hA]
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by linarith only [hM2])
  refine ⟨1 + Real.log M, by linarith only [hlM], fun d d₀ hd hd₀ h => ?_⟩
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (2 + d) / (4 * B) by positivity)
  rw [Real.log_div (by linarith only [hd]) (by positivity)] at h1
  have h2 : B * Real.log (2 + d) ≤ (2 + d) / 4 + B * |Real.log (4 * B)| - B := by
    have h3 : Real.log (2 + d) ≤ (2 + d) / (4 * B) + |Real.log (4 * B)| - 1 := by
      have := le_abs_self (Real.log (4 * B))
      linarith only [h1, this]
    have h4 := mul_le_mul_of_nonneg_left h3 hB.le
    have e : B * ((2 + d) / (4 * B)) = (2 + d) / 4 := by
      field_simp
    rw [mul_sub, mul_add, e, mul_one] at h4
    exact h4
  have h5 : d ≤ 2 * A * d₀ + C' := by
    have := mul_nonneg hA hd₀
    have h6 := mul_nonneg hB.le (abs_nonneg (Real.log (4 * B)))
    rw [hC']
    linarith only [h, h2, this, h6]
  have h7 : 2 + d ≤ M * (2 + d₀) := by
    have h8 := mul_nonneg hC0 hd₀
    rw [hM]
    nlinarith only [h5, h8, hC0, hA, hd₀]
  have h9 := Real.log_le_log (by linarith only [hd]) h7
  rw [Real.log_mul (by linarith only [hM2]) (by linarith only [hd₀])] at h9
  have h10 : 0 ≤ Real.log (2 + d₀) := Real.log_nonneg (by linarith only [hd₀])
  have h11 := mul_nonneg hlM h10
  nlinarith only [h9, h10, h11]

/-- The largest deviation of a path from the line at the nodes, in units `D`. -/
lemma AlongClosePiece_sup (p : ℝ → ℝ) (T : ℚ) (hc : ContinuousOn p (Icc ((0 : ℚ) : ℝ) T))
    (α β D : ℝ) (hD : 0 < D) (j : ℕ) (hj : dyad j ≤ T) :
    ∃ d : ℝ, 0 ≤ d ∧ (∀ i : ℕ, j ≤ i → |p (dyad i) - (α + β * dyad i)| ≤ d * D) ∧
      ∀ e : ℝ, (∀ i : ℕ, j ≤ i → |p (dyad i) - (α + β * dyad i)| ≤ e * D) → d ≤ e := by
  have hmem : ∀ i : ℕ, j ≤ i → ((dyad i : ℚ) : ℝ) ∈ Icc ((0 : ℚ) : ℝ) T := by
    intro i hi
    have h1 : (0 : ℚ) ≤ dyad i := by unfold dyad; positivity
    have h2 : dyad i ≤ dyad j := by
      unfold dyad; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.trans hj⟩
  have hf : ContinuousOn (fun u => |p u - (α + β * u)| / D) (Icc ((0 : ℚ) : ℝ) T) :=
    ((hc.sub (continuous_const.add (continuous_const.mul continuous_id)).continuousOn).abs).div_const D
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  set S : Set ℝ := {v | ∃ i : ℕ, j ≤ i ∧ v = |p (dyad i) - (α + β * dyad i)| / D} with hS
  have hne : S.Nonempty := ⟨_, j, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨M, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := hv
    exact hM ⟨_, hmem i hi, rfl⟩
  have hle : ∀ i : ℕ, j ≤ i → |p (dyad i) - (α + β * dyad i)| / D ≤ sSup S :=
    fun i hi => le_csSup hbdd ⟨i, hi, rfl⟩
  refine ⟨sSup S, le_trans (by positivity) (hle j le_rfl), fun i hi => ?_, fun e he => ?_⟩
  · exact (div_le_iff₀ hD).1 (hle i hi)
  · refine csSup_le hne fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := hv
    exact (div_le_iff₀ hD).2 (he i hi)

theorem AlongClosePiece_holds : AlongClosePiece := by
  intro hnodes Ω _ P _ F G q κ hu K hK C₀
  obtain ⟨C₁, hC₁, hN⟩ := hnodes Ω P F G q κ hu K hK C₀
  obtain ⟨Λ, hΛ, habs⟩ := AlongClosePiece_absorb 2 (2 * C₁) zero_le_two (by positivity)
  set C₂ : ℝ := 2 * C₁ * Λ with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C₃ : ℝ := 1 + 4 * C₂ + C₂ ^ 2 with hC₃
  set W₀ : ℝ := 3 + 7 * C₂ + 2 * C₂ * |Real.log (2 * C₂)| with hW₀
  have hW1 : 1 ≤ W₀ := by
    have := mul_nonneg hC₂0.le (abs_nonneg (Real.log (2 * C₂)))
    linarith only [hW₀, this, hC₂0]
  refine ⟨C₂, C₃, W₀, hC₂0, by positivity, hW1, ?_⟩
  filter_upwards [hu.family.toRowPaths.path, hu.family.toRowPaths.glueUp] with ω hpaths hglue
  intro α β j hreg
  have hR0q : (0 : ℚ) < dyad j := by unfold dyad; positivity
  have hR0 : (0 : ℝ) < ((dyad j : ℚ) : ℝ) := by exact_mod_cast hR0q
  set R : ℝ := ((dyad j : ℚ) : ℝ) with hR
  set Q : ℝ := q R with hQ
  have hQ0 : 0 < Q := hu.family.toRowPaths.toRowBase.q_pos _ hR0
  set D : ℝ := Dq q (dyad j) with hD
  have hDR : D = R * Q := rfl
  have hD0 : 0 < D := by rw [hDR]; positivity
  -- what one path gives, with `d` the largest deviation at the nodes
  have core : ∀ (T : ℚ) (a c : ℝ) (p p' : ℝ → ℝ), dyad j ≤ T → IsPath F G ω 0 T a c p p' →
      ∃ d : ℝ, 0 ≤ d ∧ |p R - (α + β * R)| ≤ d * D ∧
        |p' R - p' 0| ≤ C₁ * Q * (1 + Real.log (2 + d)) ∧
        |(p R - p 0) / R - p' 0| ≤ C₁ * Q * (1 + Real.log (2 + d)) ∧
        d ≤ |p 0 - α| / D + (C₁ * Q * (1 + Real.log (2 + d)) + |p' 0 - β|) / Q := by
    intro T a c p p' hjT hpath
    have hpc : ContinuousOn p (Icc ((0 : ℚ) : ℝ) T) :=
      fun u hu' => (hpath.deriv u hu').continuousWithinAt
    obtain ⟨d, hd0, hd, hdmin⟩ := AlongClosePiece_sup p T hpc α β D hD0 j hjT
    have h := hN ω α β j hreg T a c p p' hjT hpath d hd0 hd
    refine ⟨d, hd0, hd j le_rfl, (h j le_rfl).1, (h j le_rfl).2, hdmin _ fun i hi => ?_⟩
    set E : ℝ := C₁ * Q * (1 + Real.log (2 + d)) with hE
    have hi0q : (0 : ℚ) < dyad i := by unfold dyad; positivity
    have hi0 : (0 : ℝ) < ((dyad i : ℚ) : ℝ) := by exact_mod_cast hi0q
    set Ri : ℝ := ((dyad i : ℚ) : ℝ) with hRi
    have hiR : Ri ≤ R := by
      have : dyad i ≤ dyad j := by
        unfold dyad; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
      rw [hRi, hR]; exact_mod_cast this
    have h1 : |(p Ri - p 0) / Ri - p' 0| ≤ E := (h i hi).2
    have e1 : p Ri - (α + β * Ri)
        = (p 0 - α) + Ri * ((p Ri - p 0) / Ri - p' 0) + Ri * (p' 0 - β) := by
      rw [mul_sub, mul_div_cancel₀ _ hi0.ne']
      ring
    have h2 : |p Ri - (α + β * Ri)| ≤ |p 0 - α| + R * E + R * |p' 0 - β| := by
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add le_rfl ?_)) ?_)
      · rw [abs_mul, abs_of_pos hi0]
        exact mul_le_mul hiR h1 (abs_nonneg _) hR0.le
      · rw [abs_mul, abs_of_pos hi0]
        exact mul_le_mul_of_nonneg_right hiR (abs_nonneg _)
    refine h2.trans (le_of_eq ?_)
    rw [hDR]
    have h3 := hR0.ne'
    have h4 := hQ0.ne'
    field_simp
    ring
  -- the whole interval
  have whole : ∀ a c : ℝ, bigger (resid F G 0 (dyad j) a c ω) ≤ C₂ * Q *
      (1 + Real.log (2 + (|a - α| + |c - (α + β * R)|) / D)) := by
    intro a c
    obtain ⟨p, p', hpath, -⟩ := hpaths 0 (dyad j) hR0q a c
    obtain ⟨d, hd0, -, h1, h2, h3⟩ := core (dyad j) a c p p' le_rfl hpath
    have hp0 : p 0 = a := by simpa using hpath.left
    have hpR : p R = c := hpath.right
    set d₀ : ℝ := (|a - α| + |c - (α + β * R)|) / D with hd₀
    have hd₀0 : 0 ≤ d₀ := by positivity
    set E : ℝ := C₁ * Q * (1 + Real.log (2 + d)) with hE
    have hF : F 0 (dyad j) a c ω = -p' 0 := by
      have := hpath.derivLeft
      simp only [Rat.cast_zero] at this
      linarith only [this]
    have hG : G 0 (dyad j) a c ω = p' R := hpath.derivRight.symm
    rw [hp0, hpR] at h2
    have h4 : |(c - a) / R - β| ≤ d₀ * Q := by
      have e1 : (c - a) / R - β = ((c - (α + β * R)) - (a - α)) / R := by
        have := hR0.ne'
        field_simp
        ring
      have e2 : d₀ * Q = (|c - (α + β * R)| + |a - α|) / R := by
        rw [hd₀, hDR]
        have := hR0.ne'
        have := hQ0.ne'
        field_simp
        ring
      rw [e1, e2, abs_div, abs_of_pos hR0]
      exact div_le_div_of_nonneg_right (abs_sub _ _) hR0.le
    have h5 : |p' 0 - β| ≤ E + d₀ * Q := by
      have h6 := abs_sub_le (p' 0) ((c - a) / R) β
      rw [abs_sub_comm (p' 0) ((c - a) / R)] at h6
      linarith only [h6, h2, h4]
    have h7 : |p 0 - α| / D ≤ d₀ := by
      rw [hp0, hd₀]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hD0.le
    have h8 : d ≤ 2 * d₀ + 2 * C₁ * (1 + Real.log (2 + d)) := by
      have h9 : (E + |p' 0 - β|) / Q ≤ 2 * C₁ * (1 + Real.log (2 + d)) + d₀ := by
        rw [div_le_iff₀ hQ0]
        have e3 : (2 * C₁ * (1 + Real.log (2 + d)) + d₀) * Q = 2 * E + d₀ * Q := by
          rw [hE]; ring
        rw [e3]
        linarith only [h5]
      linarith only [h3, h7, h9]
    have h10 := habs d d₀ hd0 hd₀0 h8
    have h11 : 2 * E ≤ C₂ * Q * (1 + Real.log (2 + d₀)) := by
      have := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 2 * C₁ * Q by positivity)
      rw [hE, hC₂]
      refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
    have e4 : ((dyad j : ℚ) : ℝ) - ((0 : ℚ) : ℝ) = R := by rw [Rat.cast_zero, sub_zero]
    unfold bigger resid
    simp only
    rw [e4, hF, hG]
    refine max_le ?_ ?_
    · have e5 : -p' 0 - (a - c) / R = (c - a) / R - p' 0 := by ring
      rw [e5]
      linarith only [h2, h11, hE0]
    · have h12 := abs_sub_le (p' R) (p' 0) ((c - a) / R)
      rw [abs_sub_comm (p' 0) ((c - a) / R)] at h12
      linarith only [h12, h1, h2, h11]
  refine ⟨whole, fun T c hjT hβ => ?_⟩
  -- the tangent estimates
  have tangent : ∀ p p' : ℝ → ℝ, IsPath F G ω 0 T α c p p' →
      |p R - (α + β * R)| ≤ C₂ * D ∧ |p' R - β| ≤ C₂ * Q := by
    intro p p' hpath
    obtain ⟨d, hd0, h0, h1, h2, h3⟩ := core T α c p p' hjT.le hpath
    have hp0 : p 0 = α := by simpa using hpath.left
    have hp'0 : p' 0 = β := by
      have := hpath.derivLeft
      simp only [Rat.cast_zero] at this
      rw [this, hβ]
    have h4 : d ≤ C₁ * (1 + Real.log (2 + d)) := by
      rw [hp0, hp'0, sub_self, sub_self, abs_zero, zero_div, zero_add, add_zero] at h3
      refine h3.trans (le_of_eq ?_)
      have := hQ0.ne'
      field_simp
    have hlog : 0 ≤ Real.log (2 + d) := Real.log_nonneg (by linarith only [hd0])
    have h5 := habs d 0 hd0 le_rfl (by
      have := mul_nonneg hC₁.le (show 0 ≤ 1 + Real.log (2 + d) by linarith only [hlog])
      linarith only [h4, this])
    rw [add_zero] at h5
    have h6 : 1 + Real.log (2 + d) ≤ Λ * 2 := by
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ hΛ.le)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith only [this]
    have h7 : C₁ * (1 + Real.log (2 + d)) ≤ C₂ := by
      have := mul_le_mul_of_nonneg_left h6 hC₁.le
      rw [hC₂]
      exact this.trans (le_of_eq (by ring))
    refine ⟨h0.trans (mul_le_mul_of_nonneg_right (h4.trans h7) hD0.le), ?_⟩
    rw [← hp'0]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_right h7 hQ0.le
    exact le_trans (le_of_eq (by ring)) this
  refine ⟨tangent, fun w hw => ?_⟩
  -- the loss
  have hjT' : dyad j ≤ T := hjT.le
  have hT0 : (0 : ℚ) < T := hR0q.trans hjT
  obtain ⟨p, p', hpath, -⟩ := hpaths 0 T hT0 α c
  obtain ⟨ht1, ht2⟩ := tangent p p' hpath
  set x : ℝ := p R with hx
  have hw0 : 0 ≤ w := by linarith only [hw, hW1]
  set Lw : ℝ := Real.log (2 + w + C₂) with hLw
  have hLw0 : 0 ≤ Lw := Real.log_nonneg (by linarith only [hw0, hC₂0])
  have hF2 : -β - C₂ * Q ≤ F (dyad j) T x c ω := by
    have h1 := hpath.lowF (dyad j) T hR0q.le hjT le_rfl
    rw [hpath.right] at h1
    have h2 := (abs_le.1 ht2).2
    linarith only [h1, h2]
  have hres := whole (α - w * D) x
  have hd₀ : (|α - w * D - α| + |x - (α + β * R)|) / D ≤ w + C₂ := by
    rw [div_le_iff₀ hD0]
    have e1 : α - w * D - α = -(w * D) := by ring
    rw [e1, abs_neg, abs_of_nonneg (mul_nonneg hw0 hD0.le), add_mul]
    linarith only [ht1]
  have hlog : Real.log (2 + (|α - w * D - α| + |x - (α + β * R)|) / D) ≤ Lw := by
    refine Real.log_le_log ?_ (by linarith only [hd₀])
    have : 0 ≤ (|α - w * D - α| + |x - (α + β * R)|) / D := by positivity
    linarith only [this]
  have hres' : bigger (resid F G 0 (dyad j) (α - w * D) x ω) ≤ C₂ * Q * (1 + Lw) :=
    hres.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity))
  have e4 : ((dyad j : ℚ) : ℝ) - ((0 : ℚ) : ℝ) = R := by rw [Rat.cast_zero, sub_zero]
  unfold bigger resid at hres'
  simp only at hres'
  rw [e4] at hres'
  have hU := (abs_le.1 ((le_max_left _ _).trans hres')).1
  have hV := (abs_le.1 ((le_max_right _ _).trans hres')).1
  have hx1 : β - C₂ * Q ≤ (x - α) / R := by
    rw [le_div_iff₀ hR0]
    have h1 := (abs_le.1 ht1).1
    rw [hDR] at h1
    nlinarith only [h1]
  have hx2 : (x - α) / R ≤ β + C₂ * Q := by
    rw [div_le_iff₀ hR0]
    have h1 := (abs_le.1 ht1).2
    rw [hDR] at h1
    nlinarith only [h1]
  have e5 : (x - (α - w * D)) / R = (x - α) / R + w * Q := by
    rw [hDR]
    have := hR0.ne'
    field_simp
    ring
  have e6 : (α - w * D - x) / R = -((x - α) / R + w * Q) := by
    rw [← e5]; ring
  rw [e5] at hV
  rw [e6] at hU
  have hpos : 0 < G 0 (dyad j) (α - w * D) x ω + F (dyad j) T x c ω := by
    have h1 : C₂ * Lw ≤ 1 + w / 2 + C₂ / 2 + C₂ * |Real.log (2 * C₂)| - C₂ := by
      have h2 := Real.log_le_sub_one_of_pos
        (show 0 < (2 + w + C₂) / (2 * C₂) by positivity)
      rw [Real.log_div (by linarith only [hw0, hC₂0]) (by positivity)] at h2
      have h3 : Lw ≤ (2 + w + C₂) / (2 * C₂) + |Real.log (2 * C₂)| - 1 := by
        have := le_abs_self (Real.log (2 * C₂))
        linarith only [h2, this, hLw]
      have h4 := mul_le_mul_of_nonneg_left h3 hC₂0.le
      have e : C₂ * ((2 + w + C₂) / (2 * C₂)) = 1 + w / 2 + C₂ / 2 := by
        have := hC₂0.ne'
        field_simp
      rw [mul_sub, mul_add, e, mul_one] at h4
      exact h4
    have h5 : 0 < w - 3 * C₂ - C₂ * Lw := by
      have := mul_nonneg hC₂0.le (abs_nonneg (Real.log (2 * C₂)))
      linarith only [h1, hw, hW₀, this, hC₂0]
    have h6 := mul_pos hQ0 h5
    nlinarith only [h6, hV, hF2, hx1]
  have hmono : StrictMono (![0, dyad j, T] : Fin 3 → ℚ) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · exact hR0q
    · exact hjT
  have hgl := (hglue 1 ![0, dyad j, T] hmono ![α - w * D, x, c] (fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hpos)).1
  change F 0 (dyad j) (α - w * D) x ω ≤ F 0 T (α - w * D) c ω at hgl
  have hFT : F 0 T α c ω = -β := by linarith only [hβ]
  rw [hFT]
  have h7 : Lw ≤ 2 + w + C₂ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + w + C₂ by linarith only [hw0, hC₂0])
    linarith only [this, hLw, hw0, hC₂0]
  have h8 : Q * (C₂ * (1 + Lw) + C₂ + w) ≤ C₃ * (1 + w) * Q := by
    have h9 := mul_le_mul_of_nonneg_left h7 hC₂0.le
    have h10 : C₂ * (1 + Lw) + C₂ + w ≤ C₃ * (1 + w) := by
      have h11 := mul_nonneg hC₂0.le hw0
      have h12 := mul_nonneg (sq_nonneg C₂) hw0
      rw [hC₃]
      nlinarith only [h9, h11, h12, hC₂0, hw0]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h10 hQ0.le
  change -β - C₃ * (1 + w) * Q ≤ F 0 T (α - w * D) c ω
  nlinarith only [hgl, hU, hx2, h8]

end ArwHyper.RunningMaxima

#print axioms ArwHyper.RunningMaxima.AlongClosePiece_holds
