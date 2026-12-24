/-
Condition (T5) fails with exponentially small probability on small cubes, in every dimension
`d ≥ 1`. The proof follows the public file HighDim/Ident/T5Gen.lean, with `gBound d n` in place
of `log (2 n)`, either of the two laws of the bits, and a bound `α0` on the density `α` of the
small cubes, below which the number of jumps `b R ^ 2` is large enough also on the line.
-/
import SpreadLine.LocalTools

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SpreadLine

/-- The number of jumps `b R ^ 2` is large enough for `high`, and the error term of `high` is
exponentially small in `R`. On the line the side `s` is at most `α R`, and the first claim
uses `2 |C4| α ^ 2 ≤ b`; in higher dimension it uses that `R` is large. -/
private lemma jumps_bounds_one {d : ℕ} (hd : 1 ≤ d) {α b c C4 R k : ℝ} {s : ℕ} (hα : 0 < α)
    (hb : 0 < b) (hc : 0 < c) (hR : 1 ≤ R) (hs1 : 1 ≤ (s : ℝ)) (hsd : (s : ℝ) ^ d ≤ α * R)
    (hR4 : (|C4| * α * (1 + 2 * √α) / b) ^ 2 ≤ R) (hαC : 2 * |C4| * α ^ 2 ≤ b)
    (hbk : b * R ^ 2 ≤ k) :
    C4 * ((s : ℝ) ^ 2 + gBound d s * (s : ℝ) ^ d) ≤ k ∧
      min (c * b / (2 * √α)) (c * b / α) * R ≤ c * k / gBound d s := by
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    rw [gBound_one]
    simp only [pow_one] at hsd ⊢
    have hs0 : 0 < (s : ℝ) := by linarith
    have hR0 : 0 < R := by linarith
    constructor
    · have h1 : (s : ℝ) ^ 2 + s * s ≤ 2 * (α * R) ^ 2 := by
        nlinarith [mul_le_mul hsd hsd hs0.le (by positivity : (0 : ℝ) ≤ α * R)]
      calc C4 * ((s : ℝ) ^ 2 + s * s) ≤ |C4| * ((s : ℝ) ^ 2 + s * s) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C4| * (2 * (α * R) ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = 2 * |C4| * α ^ 2 * R ^ 2 := by ring
        _ ≤ b * R ^ 2 := mul_le_mul_of_nonneg_right hαC (by positivity)
        _ ≤ k := hbk
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le).trans ?_
      rw [le_div_iff₀ hs0]
      have h1 : c * b / α * R * s ≤ c * b / α * R * (α * R) :=
        mul_le_mul_of_nonneg_left hsd (by positivity)
      have e : c * b / α * R * (α * R) = c * (b * R ^ 2) := by
        rw [show c * b / α * R * (α * R) = c * b * R ^ 2 * (α / α) by ring, div_self hα.ne',
          mul_one]
        ring
      exact h1.trans (e.le.trans (mul_le_mul_of_nonneg_left hbk hc.le))
  · rw [gBound_of_two_le h]
    have hs2 : (s : ℝ) ^ 2 ≤ α * R := (pow_le_pow_right₀ hs1 h).trans hsd
    obtain ⟨h1, h2⟩ := jumps_bounds hα hb hc hR hs1 hsd hs2 hR4 hbk
    exact ⟨h1, (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans h2⟩

/-- **Local density.** For a model with the facts used of it, one law of the bits on every set,
the bound of `high` and the covers of the inputs of small cubes, condition (T5) fails with
exponentially small probability, for every small enough density `α` of the small cubes. -/
theorem LocalDensity_holds : LocalDensity := by
  intro d _ hd m hm hnu high cover A M hA hM p ρ _ hconc b γ hb hγ
  have hd0 : d ≠ 0 := NeZero.ne d
  have := hm.prob
  have : IsProbabilityMeasure (poissonInput m p) := by
    unfold poissonInput
    infer_instance
  obtain ⟨c, hc, C4, C5, hhigh⟩ := high
  obtain ⟨c', hc', n0, hn0⟩ := hconc γ hγ
  refine ⟨min 1 (b / (2 * (|C4| + 1))), lt_min one_pos (by positivity), fun α hα hα0 => ?_⟩
  have hαC : 2 * |C4| * α ^ 2 ≤ b := by
    have h1 : α ≤ 1 := hα0.trans (min_le_left _ _)
    have h2 : α ≤ b / (2 * (|C4| + 1)) := hα0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : α ^ 2 ≤ α := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg C4)
    linarith
  set κ : ℝ := min (c' * α / 2 ^ d) (min (c * b / (2 * √α)) (c * b / α)) with hκ
  have hκ0 : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine expSmall_of_eventually _ (c := κ / 2) (by positivity) ?_
  set r : ℝ := (d : ℝ)⁻¹ with hr
  have hd1 : (0 : ℝ) < d := by positivity
  have hr0 : 0 < r := inv_pos.2 hd1
  set ε : ℝ := κ / 8 * α ^ r / (4 * d * α) with hε
  have hε0 : 0 < ε := by
    have := Real.rpow_pos_of_pos hα r
    positivity
  have large : ∀ a : ℝ, ∀ᶠ R : ℕ in atTop, a ≤ (R : ℝ) := fun a =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop a
  filter_upwards [large 1, large (((n0 : ℝ) + 1) ^ d / α),
    large ((|C4| * α * (1 + 2 * √α) / b) ^ 2),
    log_sq_le (2 * A + 3) 1 (κ / 8 / d) (by positivity) one_pos (by positivity),
    log_sq_le (α + 1) 1 (κ / 8 / (2 * d)) (by positivity) one_pos (by positivity),
    log_sq_le (2 * d * M + 3) r ε (by positivity) hr0 hε0,
    log_sq_le (3 + |C5| * α) 1 (κ / 8) (by positivity) one_pos (by positivity)]
    with R hR1 hRn hR4 hlN hls hlK hlC
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1' : 1 ≤ R := by exact_mod_cast hR1
  have hR2 : (R : ℝ) ≤ (R : ℝ) ^ 2 := le_self_pow₀ hR1 two_ne_zero
  rw [Real.rpow_one] at hlN hls hlC
  -- the side of the small cubes
  set s : ℕ := ⌊(α * R) ^ r⌋₊ with hs
  have hsn : n0 + 1 ≤ s := by
    refine Nat.le_floor ?_
    have h : ((n0 : ℝ) + 1) ^ d ≤ α * R := by
      rw [div_le_iff₀ hα] at hRn
      linarith
    have hroot : ((α * R) ^ r) ^ d = α * R := Real.rpow_inv_natCast_pow (by positivity) hd0
    push_cast
    exact le_of_pow_le_pow_left₀ hd0 (Real.rpow_nonneg (by positivity) _) (h.trans_eq hroot.symm)
  have hs1 : 1 ≤ s := le_trans (Nat.le_add_left 1 n0) hsn
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  obtain ⟨hsd, hsd', hslt⟩ := side_bounds_one hd hα hR0.le hs1 hs
  set k : ℕ := ⌈b * (R : ℝ) ^ 2⌉₊ with hk
  obtain ⟨hC4, htail⟩ := jumps_bounds_one (c := c) hd hα hb hc hR1 hs1' hsd hR4 hαC
    (Nat.le_ceil (b * (R : ℝ) ^ 2))
  rw [← hk] at hC4 htail
  have htail' : κ * R ≤ c * k / gBound d s :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le).trans htail
  set β : ℝ := (3 + |C5| * α * R) * Real.exp (-κ * R) with hβ
  set N : ℕ := ⌈A * R⌉₊ with hN
  choose F hF hw using fun z : Site d => cover M hM R s hR1' hs1 z
  have hEv : ∀ (z : Site d) (w : Site d → ℕ), poissonInput m p
      {x | (∀ j : ArwDensity.shift d z (cube d s), (k : ℕ∞) ≤
          m.jumps (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j) ∧
        (fun j : ArwDensity.shift d z (cube d s) =>
          m.occ (ArwDensity.shift d z (cube d s)) (fun y => x.1 y + w y) x.2 j) ∈
        {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}}
      ≤ ENNReal.ofReal β := fun z w =>
    field_cube hm p _ w k _ _ fun h => one_cube hnu hhigh hn0 hc' hα hR0.le hs1
      (by omega) hsd hsd' hC4 (min_le_left _ _) htail' z h
  -- the count
  set X : ℝ := Real.exp (κ / 8 * R) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hcard : ∀ z, ((F z).card : ℝ) ≤ X * X := fun z =>
    (Nat.cast_le.2 (hF z)).trans (count_inputs_one hd hα hR1 hκ0 hε hs1 hsd hslt
      (Nat.floor_le (by positivity)) hls hlK)
  have hcN : ((2 * N + 1 : ℕ) : ℝ) ^ d ≤ X := by
    refine pow_le_exp (y := (2 * A + 3) * (R : ℝ) ^ 2) (by positivity) ?_ ?_
    · have h1 : (N : ℝ) ≤ A * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ 2 * A + 3 by positivity)
      push_cast
      linarith
    · have := mul_le_mul_of_nonneg_left hlN hd1.le
      refine this.trans (le_of_eq ?_)
      field_simp
  have hcC : 3 + |C5| * α * R ≤ X := by
    have h1 : 3 + |C5| * α * R ≤ (3 + |C5| * α) * (R : ℝ) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ |C5| * α by positivity)
      have h3 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
      linarith
    refine h1.trans ?_
    rw [← Real.exp_log (show 0 < (3 + |C5| * α) * (R : ℝ) ^ 2 by positivity)]
    exact Real.exp_le_exp.2 hlC
  have hbox : (nbox (0 : Site d) N).card = (2 * N + 1) ^ d := by
    have : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - N) ((0 : Site d) i + N)).card
        = 2 * N + 1 := fun i => by
      simp only [Pi.zero_apply, Int.card_Icc]
      omega
    rw [nbox, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => this i,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- the union over corners and inputs
  refine (measure_mono (T5_subset hs hs1 hk F hw)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun z _ => (measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun w _ => hEv z w).trans (show _ ≤ ENNReal.ofReal (X * X * β) by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hcard z) (by positivity))))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hbox, Nat.cast_pow]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : β ≤ X * Real.exp (-κ * R) :=
    mul_le_mul_of_nonneg_right hcC (Real.exp_pos _).le
  refine (mul_le_mul hcN (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    hX0.le).trans (le_of_eq ?_)
  rw [hX, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end SpreadLine
