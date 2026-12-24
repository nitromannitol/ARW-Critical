/-
Confinement for the stochastic sandpile: from Poisson input on `B_R` and nothing outside, the
probability that some particle leaves `B_{2R}` decays exponentially in `R`. This is the union bound
over the sites of `B_{3R}` (large odometers) and over the starting sites of long empty paths.
The constants, the case of small `R` and the final computation are adapted from
`lean/arw-spread/Spread/P15.lean`.
-/
import SandpileSpread.Shared
import ArwDensity.Means

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- An event of the woven lists has under the sandpile law at most the probability it has under
the law of the woven lists. -/
private lemma sLaw_woven_le (WM : WovenMapW) (d : ℕ) [NeZero d] (p : ℝ≥0)
    (S : Set (Site d → ℕ → Instr d)) :
    sLaw d p {ω | woven ω.2 ∈ S} ≤ wovenMeasure d S := by
  have := arrowLaw_prob d
  have : IsProbabilityMeasure (arrowMeasure d) := by unfold arrowMeasure; infer_instance
  have h : {ω : SStacks d | woven ω.2 ∈ S} = (Set.univ : Set (Site d → ℕ)) ×ˢ (woven ⁻¹' S) := by
    ext; simp
  rw [h, sLaw, Measure.prod_prod, measure_univ, one_mul, ← (WM d).2]
  exact Measure.le_map_apply (WM d).1.aemeasurable S

/-- Confinement: the union bound over the starting sites. -/
theorem ConfinePiece_holds : ConfinePiece := by
  intro WM det d _ empty tail p hp
  obtain ⟨θ, hθ, c2, hc2, H0, -, C2, hE⟩ := empty
  obtain ⟨C1, c1, hc1, hT⟩ := tail p hp
  have := arrowLaw_prob d
  have : IsProbabilityMeasure (arrowMeasure d) := by unfold arrowMeasure; infer_instance
  have : IsProbabilityMeasure (sLaw d p) := by unfold sLaw; infer_instance
  -- the two rates
  set κ1 : ℝ := c1 * Real.sqrt θ / 10 with hκ1
  set κ2 : ℝ := c2 / 2 with hκ2
  have hκ1p : 0 < κ1 := by have := Real.sqrt_pos.2 hθ; positivity
  have hκ2p : 0 < κ2 := by positivity
  set κ : ℝ := min κ1 κ2 with hκ
  have hκp : 0 < κ := lt_min hκ1p hκ2p
  obtain ⟨P, -, hP⟩ := poly_exp d hκp
  set A1 : ℝ := max C1 0 * Real.exp (c1 * (Real.sqrt θ + 1)) with hA1
  set A2 : ℝ := max C2 0 * Real.exp (c2 * 2) with hA2
  have hA10 : 0 ≤ A1 := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  have hA20 : 0 ≤ A2 := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  -- from `R1` on the geometry and the lengths are in range
  set R1 : ℕ := max (max 8 (10 * H0)) (10 * (⌈1 / Real.sqrt θ⌉₊ + 1)) with hR1
  set C : ℝ := max ((A1 + A2) * P) (Real.exp (κ / 2 * R1)) with hC
  refine ⟨C, κ / 2, by positivity, fun R hR => ?_⟩
  rcases lt_or_ge R R1 with hsmall | hbig
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    have h1 : Real.exp (κ / 2 * R) ≤ C :=
      (Real.exp_le_exp.2 (by
        have : (R : ℝ) ≤ R1 := by exact_mod_cast hsmall.le
        gcongr)).trans (le_max_right _ _)
    calc (1 : ℝ) = Real.exp (κ / 2 * R) * Real.exp (-(κ / 2) * R) := by
          rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      _ ≤ C * Real.exp (-(κ / 2) * R) := by gcongr
  have hR8 : 8 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
  have hRH : 10 * H0 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
  have hRθ : 10 * (⌈1 / Real.sqrt θ⌉₊ + 1) ≤ R := le_trans (le_max_right _ _) hbig
  set H : ℕ := R / 10 with hH
  set a : ℕ := (5 * R + 3) / 4 with ha
  set b : ℕ := 7 * R / 4 with hb
  set l : ℕ := b - a with hl
  set R0 : ℕ := ⌊Real.sqrt θ * H⌋₊ with hR0
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ
  have hHθ : 1 ≤ Real.sqrt θ * H := by
    have h1 : ⌈1 / Real.sqrt θ⌉₊ ≤ H := by omega
    have h2 : 1 / Real.sqrt θ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hsθ] at h2
    linarith
  have hR01 : 1 ≤ R0 := Nat.le_floor (by exact_mod_cast hHθ)
  have hR0sq : (R0 : ℝ) ^ 2 ≤ θ * (H : ℝ) ^ 2 := by
    have h5 : (R0 : ℝ) ≤ Real.sqrt θ * H := Nat.floor_le (by positivity)
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg R0) h5 2
    rwa [mul_pow, Real.sq_sqrt hθ.le] at h6
  -- the two bad events
  let L : Site d → Set (Site d → ℕ → Instr d) := fun x0 =>
    {ins | LongEmptyPath (wovenModel d) θ H l x0 ins}
  let E1 : Set (SStacks d) := ⋃ y ∈ box d (3 * R),
    {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d (box d (3 * R)) ω y}
  let E2 : Set (SStacks d) := ⋃ x0 ∈ box d a, {ω | woven ω.2 ∈ L x0}
  have hsub : {ω : SStacks d | SLeaves d (2 * R) (sCut d R ω)} ⊆ E1 ∪ E2 := by
    intro ω hω
    rcases det d θ hθ R R0 hR8 hR0sq ω hω with ⟨y, hy, h⟩ | ⟨x0, hx0, h⟩
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨y, hy, h⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨x0, hx0, h⟩)
  -- the two bounds
  have hbox : ∀ n : ℕ, n ≤ 3 * R → ((box d n).card : ℝ) ≤ ((6 * R + 1 : ℕ) : ℝ) ^ d := by
    intro n hn
    rw [ArwDensity.card_box]
    push_cast
    have : (n : ℝ) ≤ 3 * R := by exact_mod_cast hn
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hsum : ∀ (n : ℕ), n ≤ 3 * R → ∀ (S : Site d → Set (SStacks d)) (B : ℝ), 0 ≤ B →
      (∀ y, sLaw d p (S y) ≤ ENNReal.ofReal B) →
      sLaw d p (⋃ y ∈ box d n, S y) ≤ ENNReal.ofReal (((6 * R + 1 : ℕ) : ℝ) ^ d * B) := by
    intro n hn S B hB hS
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun y _ => hS y).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbox n hn) hB)
  have hb1 : ∀ y, sLaw d p {ω | ((R0 ^ 2 : ℕ) : ℕ∞) ≤ sOdoV d (box d (3 * R)) ω y}
      ≤ ENNReal.ofReal (A1 * Real.exp (-κ * R)) := by
    intro y
    refine (hT _ (isCube_box d _) y R0 hR01).trans (ENNReal.ofReal_le_ofReal ?_)
    have hR0low : Real.sqrt θ * ((R : ℝ) / 10 - 1) - 1 ≤ R0 := by
      have h1 : Real.sqrt θ * H - 1 ≤ R0 := by
        have := Nat.lt_floor_add_one (Real.sqrt θ * H)
        rw [← hR0] at this
        linarith
      have h2 : (R : ℝ) / 10 - 1 ≤ H := by
        have h3 : R ≤ 10 * H + 10 := by omega
        have h4 : (R : ℝ) ≤ 10 * H + 10 := by exact_mod_cast h3
        linarith
      have := mul_le_mul_of_nonneg_left h2 hsθ.le
      linarith
    have hexp : -c1 * R0 ≤ c1 * (Real.sqrt θ + 1) + -κ * R := by
      have h1 := mul_le_mul_of_nonneg_left hR0low hc1.le
      have h2 : κ * R ≤ κ1 * R :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      have h3 : c1 * (Real.sqrt θ * ((R : ℝ) / 10 - 1) - 1)
          = κ1 * R - c1 * (Real.sqrt θ + 1) := by rw [hκ1]; ring
      linarith
    calc C1 * Real.exp (-c1 * R0)
        ≤ max C1 0 * Real.exp (c1 * (Real.sqrt θ + 1) + -κ * R) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
            (le_max_right _ _)
      _ = A1 * Real.exp (-κ * R) := by rw [Real.exp_add, hA1, mul_assoc]
  have hb2 : ∀ x0 : Site d, sLaw d p {ω | woven ω.2 ∈ L x0}
      ≤ ENNReal.ofReal (A2 * Real.exp (-κ * R)) := by
    intro x0
    have hlR : R ≤ 2 * l + 4 := by omega
    refine (sLaw_woven_le WM d p (L x0)).trans ?_
    change (wovenModel d).μ {ins | LongEmptyPath (wovenModel d) θ H l x0 ins} ≤ _
    refine (hE H (by omega) l (by omega) x0).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : -c2 * l ≤ c2 * 2 + -κ * R := by
      have h1 : (R : ℝ) ≤ 2 * l + 4 := by exact_mod_cast hlR
      have h2 : κ * R ≤ κ2 * R :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h1 hκ2p.le
      have h4 : κ2 * (2 * l + 4) = c2 * l + c2 * 2 := by rw [hκ2]; ring
      linarith
    calc C2 * Real.exp (-c2 * l)
        ≤ max C2 0 * Real.exp (c2 * 2 + -κ * R) :=
          mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
            (le_max_right _ _)
      _ = A2 * Real.exp (-κ * R) := by rw [Real.exp_add, hA2, mul_assoc]
  have h1 := hsum (3 * R) le_rfl _ _ (mul_nonneg hA10 (Real.exp_pos _).le) hb1
  have h2 := hsum a (by omega) _ _ (mul_nonneg hA20 (Real.exp_pos _).le) hb2
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ((6 * R + 1 : ℕ) : ℝ) ^ d * (A1 * Real.exp (-κ * R))
        + ((6 * R + 1 : ℕ) : ℝ) ^ d * (A2 * Real.exp (-κ * R))
      = (A1 + A2) * (((6 * R + 1 : ℕ) : ℝ) ^ d * Real.exp (-κ * R)) := by ring
    _ ≤ (A1 + A2) * (P * Real.exp (-(κ / 2) * R)) :=
        mul_le_mul_of_nonneg_left (hP R) (add_nonneg hA10 hA20)
    _ ≤ C * Real.exp (-(κ / 2) * R) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end SandpileSpread
