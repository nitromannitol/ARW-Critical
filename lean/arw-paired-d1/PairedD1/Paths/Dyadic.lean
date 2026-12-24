/-
The dyadic step of the construction of paths. Values `z` and slopes `v` are given at the dyadic
points of an interval `[x, y]`; on every dyadic cell the slopes at both end points differ from
the slope of the chord of `z` by at most a summable error `η` of the level. Then one continuously
differentiable function has these values and slopes, and the oscillation of its derivative over
the length of a cell of level `j` is at most eight times the tail of `η` from level `j` on.

The derivative is the limit of the slopes at the left end points of the dyadic cells that
contain a point: two consecutive levels differ by at most twice the error of the finer level, so
the limit exists and has the stated modulus of continuity. The function is the integral of the
derivative. On a cell its increment differs from the increment of `z` by at most the length of
the cell times a quantity that tends to zero with the level, and the difference over a cell is
the sum of the differences over its two halves; hence the two increments agree.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- The index of the dyadic point of level `n` at the left end of the cell that contains `s`,
clamped to the points of `[x, y]`. -/
private noncomputable def dyIdx (x y : ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  min ⌊(s - x) / (y - x) * 2 ^ n⌋₊ (2 ^ n)

private lemma dyIdx_le (x y : ℝ) (n : ℕ) (s : ℝ) : dyIdx x y n s ≤ 2 ^ n := min_le_right _ _

/-- At the next level the index is doubled, or doubled and increased by one. -/
private lemma dyIdx_succ (x y : ℝ) (n : ℕ) (s : ℝ) :
    dyIdx x y (n + 1) s = 2 * dyIdx x y n s ∨
      (dyIdx x y (n + 1) s = 2 * dyIdx x y n s + 1 ∧ dyIdx x y n s < 2 ^ n) := by
  have e : (s - x) / (y - x) * 2 ^ (n + 1) / 2 = (s - x) / (y - x) * 2 ^ n := by ring
  have h : ⌊(s - x) / (y - x) * 2 ^ n⌋₊ = ⌊(s - x) / (y - x) * 2 ^ (n + 1)⌋₊ / 2 := by
    rw [← e]
    exact Nat.floor_div_ofNat _ 2
  unfold dyIdx
  rw [h]
  generalize ⌊(s - x) / (y - x) * 2 ^ (n + 1)⌋₊ = F
  rw [pow_succ]
  generalize 2 ^ n = N
  omega

/-- Points at distance at most one cell of level `n` have indices that differ by at most one. -/
private lemma dyIdx_lip {x y : ℝ} (hxy : x < y) {n : ℕ} {s t : ℝ}
    (h : |s - t| ≤ (y - x) / 2 ^ n) : dyIdx x y n s ≤ dyIdx x y n t + 1 := by
  have hL : 0 < y - x := sub_pos.mpr hxy
  have h1 : (s - t) * 2 ^ n ≤ y - x := (le_div_iff₀ (by positivity)).mp ((le_abs_self _).trans h)
  have h2 : (s - x) / (y - x) * 2 ^ n - (t - x) / (y - x) * 2 ^ n = (s - t) * 2 ^ n / (y - x) := by
    ring
  have h3 : (s - t) * 2 ^ n / (y - x) ≤ 1 := (div_le_one hL).mpr h1
  have h4 : ⌊(t - x) / (y - x) * 2 ^ n + 1⌋₊ ≤ ⌊(t - x) / (y - x) * 2 ^ n⌋₊ + 1 := by
    rcases le_or_gt 0 ((t - x) / (y - x) * 2 ^ n) with h0 | h0
    · rw [Nat.floor_add_one h0]
    · rw [Nat.floor_eq_zero.mpr (by linarith : (t - x) / (y - x) * 2 ^ n + 1 < 1)]
      omega
  have h5 := (Nat.floor_mono (by linarith : (s - x) / (y - x) * 2 ^ n ≤
    (t - x) / (y - x) * 2 ^ n + 1)).trans h4
  unfold dyIdx
  omega

/-- The index of a dyadic point of level `n` is its own index. -/
private lemma dyIdx_dy {x y : ℝ} (hxy : x < y) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    dyIdx x y n (dy x y n k) = k := by
  have hL : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have e : (dy x y n k - x) / (y - x) * 2 ^ n = k := by
    unfold dy
    rw [add_sub_cancel_left, mul_div_assoc, mul_div_cancel_left₀ _ hL, div_mul_cancel₀ _ h2]
  unfold dyIdx
  rw [e, Nat.floor_natCast]
  exact min_eq_left hk

private lemma dy_two_mul (x y : ℝ) (n i : ℕ) : dy x y (n + 1) (2 * i) = dy x y n i := by
  unfold dy
  push_cast
  ring

private lemma dy_pow_mul (x y : ℝ) (j m i : ℕ) : dy x y (j + m) (2 ^ m * i) = dy x y j i := by
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have e : ((2 : ℝ) ^ m * i) / 2 ^ (j + m) = i / 2 ^ j := by
    rw [pow_add, mul_comm ((2 : ℝ) ^ j), mul_div_mul_left _ _ h2]
  unfold dy
  push_cast
  rw [mul_div_assoc, e, ← mul_div_assoc]

/-- The integral of `f` over the cell `i` of level `j` minus the increment of `z` over it. -/
private noncomputable def cellErr (x y : ℝ) (f z : ℝ → ℝ) (j i : ℕ) : ℝ :=
  (∫ u in dy x y j i..dy x y j (i + 1), f u) - (z (dy x y j (i + 1)) - z (dy x y j i))

/-- Values and slopes at the dyadic points that agree with the slopes of the dyadic cells up to a
summable error are the values and derivatives of one continuously differentiable function. -/
theorem DyadicStmt_holds : DyadicStmt := by
  intro x y hxy z v η hη0 hη hyp
  have hL : 0 < y - x := sub_pos.mpr hxy
  -- the tails of the errors
  have hsj : ∀ j, Summable fun k => η (j + k) := fun j =>
    ((summable_nat_add_iff j).mpr hη).congr fun k => by rw [add_comm]
  have hT0 : ∀ j, 0 ≤ ∑' k, η (j + k) := fun j => tsum_nonneg fun k => hη0 _
  have hTs : ∀ j, ∑' k, η (j + k) = η j + ∑' k, η (j + 1 + k) := by
    intro j
    rw [(hsj j).tsum_eq_zero_add]
    simp only [add_zero]
    exact congrArg _ (tsum_congr fun k => congrArg η (by ring))
  have hT : Tendsto (fun j => ∑' k, η (j + k)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add η).congr fun j => tsum_congr fun k => congrArg η (add_comm k j)
  -- slopes at neighbouring points of one level
  have adj : ∀ n i, i < 2 ^ n → |v (dy x y n i) - v (dy x y n (i + 1))| ≤ 2 * η n := by
    intro n i hi
    obtain ⟨h1, h2⟩ := hyp n i hi
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have near : ∀ n s t, |s - t| ≤ (y - x) / 2 ^ n →
      |v (dy x y n (dyIdx x y n s)) - v (dy x y n (dyIdx x y n t))| ≤ 2 * η n := by
    intro n s t hst
    have h1 := dyIdx_lip hxy hst
    have h2 := dyIdx_lip hxy (n := n) (s := t) (t := s) (by rwa [abs_sub_comm])
    have h3 := dyIdx_le x y n s
    have h4 := dyIdx_le x y n t
    rcases (by omega : dyIdx x y n s = dyIdx x y n t ∨ dyIdx x y n s = dyIdx x y n t + 1 ∨
      dyIdx x y n t = dyIdx x y n s + 1) with h | h | h
    · rw [h, sub_self, abs_zero]
      linarith [hη0 n]
    · rw [h, abs_sub_comm]
      exact adj n _ (by omega)
    · rw [h]
      exact adj n _ (by omega)
  have step : ∀ s n, dist (v (dy x y n (dyIdx x y n s)))
      (v (dy x y (n + 1) (dyIdx x y (n + 1) s))) ≤ 2 * η (n + 1) := by
    intro s n
    rw [Real.dist_eq]
    rcases dyIdx_succ x y n s with h | ⟨h, hlt⟩
    · rw [h, dy_two_mul, sub_self, abs_zero]
      linarith [hη0 (n + 1)]
    · rw [h, ← dy_two_mul x y n (dyIdx x y n s)]
      exact adj (n + 1) _ (by rw [pow_succ]; omega)
  have hsum2 : Summable fun n => 2 * η (n + 1) := ((summable_nat_add_iff 1).mpr hη).mul_left 2
  -- the derivative as the limit of the slopes at the left end points
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ → ℝ,
      ∀ s, Tendsto (fun n => v (dy x y n (dyIdx x y n s))) atTop (𝓝 (P' s)) :=
    ⟨fun s => limUnder atTop fun n => v (dy x y n (dyIdx x y n s)), fun s =>
      (cauchySeq_of_dist_le_of_summable (f := fun n => v (dy x y n (dyIdx x y n s))) _
        (step s) hsum2).tendsto_limUnder⟩
  have approx : ∀ n s, |v (dy x y n (dyIdx x y n s)) - P' s| ≤ 2 * ∑' k, η (n + 1 + k) := by
    intro n s
    have h := dist_le_tsum_of_dist_le_of_tendsto (f := fun n => v (dy x y n (dyIdx x y n s))) _
      (step s) hsum2 (hP' s) n
    simp only [Real.dist_eq, tsum_mul_left] at h
    refine h.trans_eq ?_
    exact congrArg _ (tsum_congr fun k => congrArg η (by ring))
  have modul : ∀ j s t, |s - t| ≤ (y - x) / 2 ^ j → |P' s - P' t| ≤ 8 * ∑' k, η (j + k) := by
    intro j s t hst
    have h1 := approx j s
    have h2 := approx j t
    have h3 := near j s t hst
    have h4 := hTs j
    have h5 := hT0 (j + 1)
    have h6 := hη0 j
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hval : ∀ j i, i ≤ 2 ^ j → P' (dy x y j i) = v (dy x y j i) := by
    intro j i hi
    refine tendsto_nhds_unique (hP' _) (tendsto_atTop_of_eventually_const (i₀ := j) fun n hn => ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    show v (dy x y (j + m) (dyIdx x y (j + m) (dy x y j i))) = v (dy x y j i)
    rw [← dy_pow_mul x y j m i, dyIdx_dy (n := j + m) (k := 2 ^ m * i) hxy
      (by rw [pow_add, mul_comm (2 ^ j)]; gcongr)]
  have hcont : Continuous P' := by
    rw [Metric.continuous_iff]
    intro b ε hε
    have hε8 : (0 : ℝ) < ε / 8 := div_pos hε (by norm_num)
    obtain ⟨j, hj⟩ := (hT.eventually (gt_mem_nhds hε8)).exists
    refine ⟨(y - x) / 2 ^ j, div_pos hL (by positivity), fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have := modul j s b hs.le
    linarith
  -- the increment of the integral over a cell
  have cellbound : ∀ j i, i < 2 ^ j →
      |cellErr x y P' z j i| ≤ (y - x) / 2 ^ j * (η j + 8 * ∑' k, η (j + k)) := by
    intro j i hi
    have hσ := (hyp j i hi).1
    have hva := hval j i hi.le
    have hab : dy x y j (i + 1) - dy x y j i = (y - x) / 2 ^ j := by
      unfold dy
      push_cast
      ring
    have hpos : 0 < (y - x) / 2 ^ j := div_pos hL (by positivity)
    have he : cellErr x y P' z j i = ∫ u in dy x y j i..dy x y j (i + 1),
        (P' u - (z (dy x y j (i + 1)) - z (dy x y j i)) / ((y - x) / 2 ^ j)) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hab, smul_eq_mul, mul_div_cancel₀ _ hpos.ne']
      rfl
    rw [he]
    set a := dy x y j i
    set b := dy x y j (i + 1)
    set σ := (z b - z a) / ((y - x) / 2 ^ j)
    have hb : ∀ u ∈ Set.uIoc a b, ‖P' u - σ‖ ≤ η j + 8 * ∑' k, η (j + k) := by
      intro u hu
      rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hu
      have hm := modul j u a
        (by rw [abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u - a)]; linarith [hu.2])
      rw [hva] at hm
      rw [Real.norm_eq_abs]
      rw [abs_le] at hm hσ ⊢
      constructor <;> linarith [hm.1, hm.2, hσ.1, hσ.2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, hab, abs_of_pos hpos] at this
    exact this.trans_eq (mul_comm _ _)
  have split : ∀ j i, cellErr x y P' z j i =
      cellErr x y P' z (j + 1) (2 * i) + cellErr x y P' z (j + 1) (2 * i + 1) := by
    intro j i
    have e2 : dy x y (j + 1) (2 * i + 1 + 1) = dy x y j (i + 1) := by
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
      exact dy_two_mul x y j (i + 1)
    have := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (dy x y j i) (dy x y (j + 1) (2 * i + 1)))
      (hcont.intervalIntegrable (μ := volume) (dy x y (j + 1) (2 * i + 1)) (dy x y j (i + 1)))
    unfold cellErr
    rw [dy_two_mul x y j i, e2]
    linarith
  have ind : ∀ m j i, i < 2 ^ j → |cellErr x y P' z j i| ≤
      (y - x) / 2 ^ j * (η (m + j) + 8 * ∑' k, η (m + j + k)) := by
    intro m
    induction m with
    | zero =>
      intro j i hi
      rw [Nat.zero_add]
      exact cellbound j i hi
    | succ m ih =>
      intro j i hi
      have h1 := ih (j + 1) (2 * i) (by rw [pow_succ]; omega)
      have h2 := ih (j + 1) (2 * i + 1) (by rw [pow_succ]; omega)
      rw [show m + (j + 1) = m + 1 + j by ring, pow_succ, ← div_div] at h1 h2
      rw [split j i]
      have h3 := abs_add_le (cellErr x y P' z (j + 1) (2 * i))
        (cellErr x y P' z (j + 1) (2 * i + 1))
      linarith
  have hzero : ∀ j i, i < 2 ^ j → cellErr x y P' z j i = 0 := by
    intro j i hi
    have hc : Tendsto (fun m => (y - x) / 2 ^ j * (η (m + j) + 8 * ∑' k, η (m + j + k))) atTop
        (𝓝 ((y - x) / 2 ^ j * (0 + 8 * 0))) :=
      tendsto_const_nhds.mul ((hη.tendsto_atTop_zero.comp (tendsto_add_atTop_nat j)).add
        (tendsto_const_nhds.mul (hT.comp (tendsto_add_atTop_nat j))))
    have := ge_of_tendsto' hc fun m => ind m j i hi
    simp only [add_zero, mul_zero] at this
    exact abs_nonpos_iff.mp this
  -- the integral agrees with `z` at the dyadic points
  have hint : ∀ j i, i ≤ 2 ^ j → (∫ u in x..dy x y j i, P' u) = z (dy x y j i) - z x := by
    intro j i
    induction i with
    | zero =>
      intro _
      simp [dy]
    | succ i ih =>
      intro hi
      have h0 := hzero j i (by omega)
      unfold cellErr at h0
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) x (dy x y j i))
        (hcont.intervalIntegrable (μ := volume) (dy x y j i) (dy x y j (i + 1)))
      have h2 := ih (by omega)
      linarith
  refine ⟨fun s => z x + ∫ u in x..s, P' u, P', fun s _ => ?_, hcont.continuousOn,
    fun j i hi => ⟨?_, hval j i hi⟩, fun j s _ t _ hst => modul j s t hst⟩
  · exact ((hcont.integral_hasStrictDerivAt x s).hasDerivAt.const_add (z x)).hasDerivWithinAt
  · show z x + ∫ u in x..dy x y j i, P' u = z (dy x y j i)
    rw [hint j i hi]
    ring

end ArwHyper.Paths
