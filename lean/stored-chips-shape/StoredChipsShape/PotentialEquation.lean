import StoredChipsShape.WalkConcentration

/-!
`PotentialEquation`, equation (pot) and the polynomial bound for all counts, S l.379-383. The jumps
are the visits of the walks from the origin minus the visits of the walks that carry the terminal
particles on. The premises `KilledWalkGreenBounds`, `VisitDeviation`, `JumpCountEquation`,
`FreshAfterStabilization`, `WalkCompletion` and `ArrivalsAsStacks` are all used. The proof is the
same for every dimension `d ≥ 1`, and of the setting it uses only that the box is not empty.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred)
open StoredChips.Shape (scale source radius ballVol)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-- Powers lose against the exponential, uniformly on the half line. -/
lemma pow_mul_exp_le {c : ℝ} (hc : 0 < c) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ k * Real.exp (-(c * s)) ≤ k.factorial / c ^ k := by
  have h := Real.pow_div_factorial_le_exp (c * s) (by positivity) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hk, mul_pow] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_right_comm, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  calc s ^ k * c ^ k = c ^ k * s ^ k := mul_comm _ _
    _ ≤ Real.exp (c * s) * k.factorial := h
    _ = k.factorial * Real.exp (c * s) := mul_comm _ _

/-- For a fixed tolerance, almost surely both estimates hold at all sites of the box for all large
`n`. -/
lemma ae_walks_good (h0 : KilledWalkGreenBounds) (h10 : VisitDeviation) (h1 : JumpCountEquation)
    (hb : FreshAfterStabilization) (R : Rule) [NeZero d] {J : ℕ}
    (hJ : 1 ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ᶠ n in atTop, ∀ x ∈ killBox d J n,
      ω ∉ firstBad R J n ε x ∧ ω ∉ secondBad R J n ε x := by
  obtain ⟨c, hc, hbad⟩ := walk_bad_le (d := d) h0 h10 h1 hb R hJ hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (d * 3).factorial / c ^ (d * 3) := ⟨_, rfl⟩
  have hsum : ∑' n : ℕ, stackLaw R d (fun _ => 0) {ω | 1 ≤ n ∧ ∃ x ∈ killBox d J n,
      ω ∈ firstBad R J n ε x ∪ secondBad R J n ε x} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (Summable.tsum_ofReal_ne_top
      ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (4 * (2 * ((J : ℝ) + 1)) ^ d * M)))
      (ENNReal.tsum_le_tsum fun n => ?_)
    by_cases hn : 1 ≤ n
    · have hsub : {ω | 1 ≤ n ∧ ∃ x ∈ killBox d J n, ω ∈ firstBad R J n ε x ∪ secondBad R J n ε x}
          ⊆ ⋃ x ∈ killBox d J n, (firstBad R J n ε x ∪ secondBad R J n ε x) := by
        rintro ω ⟨-, x, hx, h⟩
        exact Set.mem_iUnion₂.2 ⟨x, hx, h⟩
      have h₁ : ∀ x ∈ killBox d J n,
          stackLaw R d (fun _ => 0) (firstBad R J n ε x ∪ secondBad R J n ε x)
            ≤ ENNReal.ofReal (4 * Real.exp (-(c * scale d n))) := fun x hx => by
        have e : ENNReal.ofReal (4 * Real.exp (-(c * scale d n)))
            = ENNReal.ofReal (2 * Real.exp (-(c * scale d n)))
              + ENNReal.ofReal (2 * Real.exp (-(c * scale d n))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact congrArg _ (by ring)
        rw [e]
        exact (measure_union_le _ _).trans (add_le_add (hbad n hn x hx).1 (hbad n hn x hx).2)
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum h₁).trans ?_))
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨-, -, -, -, -, -, -, -, hcard⟩ := killBox_facts (d := d) hJ hn
      obtain ⟨hS, hSd, -⟩ := scale_facts (d := d) hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h₂ : (n : ℝ) ^ 3 * Real.exp (-(c * scale d n)) ≤ M := by
        have h := pow_mul_exp_le hc (d * 3) (show 0 ≤ scale d n by linarith)
        rwa [pow_mul, hSd, ← hM] at h
      show ((killBox d J n).card : ℝ) * (4 * Real.exp (-(c * scale d n)))
        ≤ 4 * (2 * ((J : ℝ) + 1)) ^ d * M * (1 / (n : ℝ) ^ 2)
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      calc ((killBox d J n).card : ℝ) * (4 * Real.exp (-(c * scale d n))) * (n : ℝ) ^ 2
          ≤ (2 * ((J : ℝ) + 1)) ^ d * n * (4 * Real.exp (-(c * scale d n))) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity))
              (by positivity)
        _ = 4 * (2 * ((J : ℝ) + 1)) ^ d * ((n : ℝ) ^ 3 * Real.exp (-(c * scale d n))) := by ring
        _ ≤ 4 * (2 * ((J : ℝ) + 1)) ^ d * M := mul_le_mul_of_nonneg_left h₂ (by positivity)
    · have he : {ω : Env R d | 1 ≤ n ∧ ∃ x ∈ killBox d J n,
          ω ∈ firstBad R J n ε x ∪ secondBad R J n ε x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h => hn h.1
      simp only [he, measure_empty, zero_le]
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with n h hn x hx
  exact ⟨fun h' => h ⟨hn, x, hx, Or.inl h'⟩, fun h' => h ⟨hn, x, hx, Or.inr h'⟩⟩

/-- For one outcome with both estimates the jumps are the difference of two finite visit counts that
are close to their means. -/
lemma boxMade_eq_sub (h1 : JumpCountEquation) (hc : WalkCompletion) {R : Rule} [NeZero d] {J n : ℕ}
    {ε : ℝ} {ω : Env R d}
    (hω : FromZero ω.2)
    (h : ∀ x ∈ killBox d J n, ω ∉ firstBad R J n ε x ∧ ω ∉ secondBad R J n ε x) :
    ∀ x ∈ killBox d J n, ∃ r₁ r₂ : ℕ, boxMade J n ω x = (r₁ : ℝ) - r₂ ∧
      |(r₁ : ℝ) - n * greenAt d (killBox d J n) 0 x|
        ≤ ε * (n * greenAt d (killBox d J n) 0 x + scale d n ^ 2) ∧
      |(r₂ : ℝ) - gpot (killBox d J n) (boxEta J n ω) x| ≤ ε * scale d n ^ 2 := by
  have hA : ∀ u ∈ killBox d J n, ∃ r : ℕ, walkVisits (killBox d J n) (source d n) ω.1 u = r ∧
      |(r : ℝ) - n * greenAt d (killBox d J n) 0 u|
        ≤ ε * (n * greenAt d (killBox d J n) 0 u + scale d n ^ 2) := fun u hu => by
    by_contra hcon
    exact (h u hu).1 hcon
  have hB : ∀ u ∈ killBox d J n, ∃ r : ℕ,
      walkVisits (killBox d J n) (fun y => (terminal (killBox d J n) (source d n) ω y : ℕ))
          (after ω.1 (madeJumps (killBox d J n) (source d n) ω)) u = r ∧
        |(r : ℝ) - gpot (killBox d J n) (boxEta J n ω) u| ≤ ε * scale d n ^ 2 := fun u hu => by
    by_contra hcon
    exact (h u hu).2 hcon
  have hfin : ∀ u, jumps (killBox d J n) (source d n) ω.1 ω.2 u ≠ ⊤ := by
    intro u
    by_cases hu : u ∈ killBox d J n
    · obtain ⟨r, hr, -⟩ := hA u hu
      have hle := RawWalks.jumps_le_walk h1 (killBox d J n) (source d n) ω.1 ω.2 hω u
      rw [hr] at hle
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top r) hle
    · rw [((h1 R d).1 (killBox d J n) (source d n) ω.1 ω.2).2 u hu]
      exact ENat.natCast_ne_top 0
  intro x hx
  have hsum := congrFun (hc R d (killBox d J n) (source d n) ω.1 ω.2 hω hfin) x
  obtain ⟨r₁, hr₁, hd₁⟩ := hA x hx
  obtain ⟨r₂, hr₂, hd₂⟩ := hB x hx
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 (hfin x)
  rw [Pi.add_apply, hr₁, ← hu] at hsum
  have hsum' : r₁ = u + r₂ := by
    have := hsum.trans (congrArg (fun a => (u : ℕ∞) + a) hr₂)
    exact_mod_cast this
  refine ⟨r₁, r₂, ?_, hd₁, hd₂⟩
  have hmade : madeJumps (killBox d J n) (source d n) ω x = u := by
    unfold madeJumps
    rw [← hu, ENat.toNat_natCast]
  rw [boxMade, hmade, hsum']
  push_cast
  ring

/-- `PotentialEquation`, equation (pot) and the polynomial bound, S l.379-383. -/
theorem potentialEquation_holds : KilledWalkGreenBounds → VisitDeviation → JumpCountEquation →
    FreshAfterStabilization → WalkCompletion → ArrivalsAsStacks → PotentialEquation := by
  intro h0 h10 h1 hb hc h8 R d _ ρ J hset
  have hJ : 1 ≤ J := by
    obtain ⟨hρ, -, hr⟩ := hset
    have hball : 0 ≤ ballVol d := ENNReal.toReal_nonneg
    have hrad : 0 ≤ radius d ρ := Real.rpow_nonneg (mul_nonneg hball hρ.le) _
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  obtain ⟨CG, hCG, hG⟩ := green_box_le h0 d hJ
  have hzero := (h8 R d).2.1
  have hall : ∀ᵐ ω ∂stackLaw R d fun _ => 0, ∀ j : ℕ, ∀ᶠ n in atTop, ∀ x ∈ killBox d J n,
      ω ∉ firstBad R J n (1 / ((j : ℝ) + 1)) x ∧ ω ∉ secondBad R J n (1 / ((j : ℝ) + 1)) x :=
    ae_all_iff.2 fun j => ae_walks_good h0 h10 h1 hb R hJ (by positivity)
  refine ⟨?_, 3, ?_⟩
  · filter_upwards [hall, hzero] with ω hω hω0 ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [hω j, eventually_ge_atTop 1] with n hn hn1 x hx
    obtain ⟨r₁, r₂, hU, h₁, h₂⟩ := boxMade_eq_sub h1 hc hω0 hn x hx
    have hS2 : 0 < scale d n ^ 2 := pow_pos (lt_of_lt_of_le one_pos (scale_facts hn1).1) 2
    have hw0 : 0 ≤ (n : ℝ) * greenAt d (killBox d J n) 0 x :=
      mul_nonneg (Nat.cast_nonneg n) (hG n hn1 x).1
    have h₃ := mul_le_mul_of_nonneg_right hj.le (add_nonneg hw0 hS2.le)
    have h₄ := mul_le_mul_of_nonneg_right hj.le hS2.le
    have h₅ := mul_nonneg (half_pos hε).le hw0
    have e₁ : boxMade J n ω x / scale d n ^ 2 - (greenS d J n x
          - gpot (killBox d J n) (boxEta J n ω) x / scale d n ^ 2)
        = (boxMade J n ω x - (n * greenAt d (killBox d J n) 0 x
          - gpot (killBox d J n) (boxEta J n ω) x)) / scale d n ^ 2 := by
      rw [greenS]
      ring
    have e₂ : ε * (1 + greenS d J n x) * scale d n ^ 2
        = ε * (n * greenAt d (killBox d J n) 0 x + scale d n ^ 2) := by
      have e : greenS d J n x * scale d n ^ 2 = n * greenAt d (killBox d J n) 0 x := by
        rw [greenS, mul_right_comm, div_mul_cancel₀ _ hS2.ne']
      rw [← e]
      ring
    rw [e₁, abs_div, abs_of_pos hS2, div_le_iff₀ hS2, e₂, hU]
    have h₁' := abs_le.1 h₁
    have h₂' := abs_le.1 h₂
    rw [abs_le]
    constructor <;> linarith [h₁'.1, h₁'.2, h₂'.1, h₂'.2]
  · obtain ⟨N, hN⟩ := exists_nat_ge (2 * CG + 1)
    filter_upwards [ae_walks_good h0 h10 h1 hb R hJ one_pos, hzero] with ω hω hω0
    filter_upwards [hω, eventually_ge_atTop (max 1 N)] with n hn hnN x
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hnN
    by_cases hx : x ∈ killBox d J n
    · obtain ⟨r₁, r₂, hU, h₁, -⟩ := boxMade_eq_sub h1 hc hω0 hn x hx
      obtain ⟨hS, -, hSn⟩ := scale_facts (d := d) hn1
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hNn : (2 * CG + 1 : ℝ) ≤ n := hN.trans (by exact_mod_cast (le_max_right _ _).trans hnN)
      have h₂ : (n : ℝ) * greenAt d (killBox d J n) 0 x ≤ CG * (n : ℝ) ^ 2 :=
        calc (n : ℝ) * greenAt d (killBox d J n) 0 x ≤ n * (CG * n) :=
              mul_le_mul_of_nonneg_left
                ((hG n hn1 x).2.trans (mul_le_mul_of_nonneg_left hSn hCG.le)) hn0
          _ = CG * (n : ℝ) ^ 2 := by ring
      have h₃ : scale d n ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hSn 2
      have h₄ : (2 * CG + 1) * (n : ℝ) ^ 2 ≤ n * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hNn (sq_nonneg _)
      have h₅ : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg _
      have h₆ := (abs_le.1 h₁).2
      calc boxMade J n ω x = (r₁ : ℝ) - r₂ := hU
        _ ≤ (2 * CG + 1) * (n : ℝ) ^ 2 := by linarith
        _ ≤ n * (n : ℝ) ^ 2 := h₄
        _ = (n : ℝ) ^ 3 := by ring
    · have hj := ((h1 R d).1 (killBox d J n) (source d n) ω.1 ω.2).2 x hx
      have e : boxMade J n ω x = 0 := by simp [boxMade, madeJumps, hj]
      rw [e]
      positivity

end HeightStacks.Shape
