import StoredChipsThreshold.BumpLowerTest

/-!
`InnerExpansion`, the expansion at the inner sites `|x| ≤ (1 - β) r`. On `Q_L(x)`, `L = ⌊κ r⌋`,
and its exterior boundary `w_r` is not truncated and at least `C₁ L^2`, so the estimate (response)
applies to the lower test with the exterior counts `⌈w_r⌉`.
-/

open MeasureTheory
open scoped NNReal ENNReal
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Concentration centred)

namespace HeightStacks.Threshold

variable {d : ℕ}

private lemma normSq_le_add {β : ℝ} (hβ : 0 < β) (x y : Site d) :
    normSq y ≤ (1 + β) * normSq x + (1 + 1 / β) * normSq (y - x) := by
  unfold normSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply, Int.cast_sub, ← sub_nonneg]
  have h : (1 + β) * (x i : ℝ) ^ 2 + (1 + 1 / β) * ((y i : ℝ) - x i) ^ 2 - (y i : ℝ) ^ 2
      = (β * x i - ((y i : ℝ) - x i)) ^ 2 / β := by
    field_simp
    ring
  rw [h]
  positivity

/-- `InnerExpansion`. The premise `LowerTest` of the implication in `ThresholdFromClaims` is not
needed: the comparison with the limit is part of `LimitsUnderFixation`. -/
theorem innerExpansion_holds : Iid.ResponseEstimate → Iid.LimitsUnderFixation →
    KilledWalkGreenBounds → HarmonicExtension → Iid.InnerExpansion := by
  intro h4 h6b1 killedWalkGreenBounds h3a R d _ ρ hρ ν p hν hp β N hβ hβ1
  have hν1 := hν.prob
  have hprob : IsProbabilityMeasure (iidLaw R d ν) := testLaw_prob R d ν
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  obtain ⟨C₁, hC₁, h⟩ := h4 d R.B
  obtain ⟨a, haeq⟩ : ∃ a : ℝ, a = ((p : ℝ) - ρ) / 2 := ⟨_, rfl⟩
  have ha : 0 < a := by linarith
  have fewCharacters : (p : ℝ) - ρ = 2 * a := by linarith
  rw [← haeq]
  -- the constants
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * d / β + C₁ / a := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨κ, hκ0, hκ1, hκK⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ K * κ ≤ β / 2 := by
    refine ⟨min 1 (β / (2 * K)), by positivity, min_le_left _ _, ?_⟩
    calc K * min 1 (β / (2 * K)) ≤ K * (β / (2 * K)) := by gcongr; exact min_le_right _ _
      _ = β / 2 := by field_simp
  have hκsq : κ ^ 2 ≤ κ := by nlinarith
  obtain ⟨C, hC⟩ := h R rfl ρ hρ ν p hν (4 * (a + 1) / κ ^ 2) (a / 2) N (half_pos ha)
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (24 / κ ^ 2)
  refine ⟨|(|C| * (2 / κ) ^ N)| + (r₀ : ℝ) ^ N, fun r hr x hx =>
    negligible_of_large hr r₀ fun hr0 => ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h24 : 24 ≤ κ ^ 2 * r := by
    rw [div_le_iff₀ (by positivity)] at hr₀
    have : (r₀ : ℝ) * κ ^ 2 ≤ r * κ ^ 2 := by gcongr
    linarith
  have hκr : κ ^ 2 * r ≤ κ * r := by gcongr
  obtain ⟨hL1, hL2, hL3⟩ := floor_bounds (by linarith : 1 ≤ κ * r)
  set L := ⌊κ * r⌋₊ with hL
  -- the function is not truncated and large on the cube and its boundary
  have hLsq : (L : ℝ) ^ 2 ≤ κ ^ 2 * (r : ℝ) ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hin : ∀ y ∈ centred x L ∪ outerBd (centred x L),
      C₁ * (L : ℝ) ^ 2 ≤ a * ((r : ℝ) ^ 2 - normSq y) := fun y hy => by
    have h1 := normSq_le_add hβ x y
    have h2 := normSq_sub_le hy
    have h3 : (1 + β) * normSq x ≤ (1 - β) * (r : ℝ) ^ 2 := by
      have e : (1 - β) * (r : ℝ) ^ 2 - (1 + β) * ((1 - β) * r) ^ 2
          = (1 - β) * β ^ 2 * (r : ℝ) ^ 2 := by ring
      have e1 : 0 ≤ (1 - β) * β ^ 2 * (r : ℝ) ^ 2 := by
        have : 0 ≤ 1 - β := by linarith
        positivity
      have e2 : (1 + β) * normSq x ≤ (1 + β) * ((1 - β) * r) ^ 2 := by gcongr
      linarith
    have h4 : (1 + 1 / β) * normSq (y - x) ≤ 2 / β * (d * (κ ^ 2 * (r : ℝ) ^ 2)) := by
      have e : 1 + 1 / β ≤ 2 / β := by
        rw [← sub_nonneg, show 2 / β - (1 + 1 / β) = (1 - β) / β by field_simp; ring]
        have : 0 ≤ 1 - β := by linarith
        positivity
      gcongr
      · exact normSq_nonneg _
      · exact h2.trans (by gcongr)
    have h5 : a * K = a * (2 / β * d) + C₁ := by
      rw [hK]
      field_simp
    have h6 : a * K * κ ^ 2 * (r : ℝ) ^ 2 ≤ a * (β / 2) * (r : ℝ) ^ 2 := by
      have : K * κ ^ 2 ≤ β / 2 := (mul_le_mul_of_nonneg_left hκsq hK0.le).trans hκK
      calc a * K * κ ^ 2 * (r : ℝ) ^ 2 = a * (K * κ ^ 2) * (r : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h7 : a * normSq y ≤ a * ((1 - β) * (r : ℝ) ^ 2
        + 2 / β * (d * (κ ^ 2 * (r : ℝ) ^ 2))) := by
      gcongr
      linarith
    have h8 : C₁ * (L : ℝ) ^ 2 ≤ C₁ * (κ ^ 2 * (r : ℝ) ^ 2) := by gcongr
    have h9 : 0 ≤ a * (β / 2) * (r : ℝ) ^ 2 := by positivity
    rw [h5] at h6
    linarith
  have hle : ∀ y ∈ centred x L ∪ outerBd (centred x L), normSq y ≤ (r : ℝ) ^ 2 := fun y hy => by
    have h1 : 0 ≤ a * ((r : ℝ) ^ 2 - normSq y) := le_trans (by positivity) (hin y hy)
    linarith [(mul_nonneg_iff_of_pos_left ha).1 h1]
  have hxQ := self_mem_centred x hL1
  refine (measure_mono ?_).trans (negligible_scale hκ0 hr hL3
    (hC L hL1 x (fun y => ⌈bump a r y⌉₊) fun y hy =>
      ⟨((hin y (Finset.mem_union_right _ hy)).trans (le_max_left _ _)).trans (Nat.le_ceil _),
        ceil_bump_le ha.le hκ0 hr hL3 y⟩))
  -- the test at the centre
  refine fun ω hω => ⟨x, hxQ, ?_⟩
  rintro ⟨n, hn, hb⟩
  refine absurd (test_lt_of_expandFail h6b1 hω hL1 hn) (not_lt.2 ?_)
  obtain ⟨G, -, hG⟩ := gpot_one_le killedWalkGreenBounds d
  have h1 := harm_mono (hG x L hL1).2 (fun y => Nat.le_ceil (bump a r y)) hxQ
  rw [harm_bump h3a ha.le hle hxQ] at h1
  have h2 : a * (L : ℝ) ^ 2 ≤ a * gpot (centred x L) 1 x := by
    gcongr
    exact ((killedWalkGreenBounds d).2.2 x L hL1).1
  rw [fewCharacters] at hb
  have h3 := (abs_le.1 hb).1
  have h4 : 6 * (r : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (κ * r) ^ 2 ≤ (2 * L) ^ 2 := by gcongr
    nlinarith
  have h5 : a * (6 * (r : ℝ)) ≤ a * (L : ℝ) ^ 2 := by gcongr
  refine max_le ?_ (Nat.cast_nonneg n)
  push_cast
  nlinarith

end HeightStacks.Threshold
