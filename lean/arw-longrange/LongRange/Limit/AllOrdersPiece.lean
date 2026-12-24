/-
`AllOrdersPiece` (line 303): the survival threshold has an expansion in powers of `α` to every
order.

`RootSeries` gives coefficients of the critical density which may depend on the lookback depth.
`DepthEnd` shows that the coefficient of `α ^ k` does not depend on the depth once the depth is at
least `max 4 (k + 1)`, and `eq:loc` transfers the series to the threshold.
-/
import LongRange.StageBLimitPieces

open MeasureTheory Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

/-- A polynomial which is `O(α ^ q)` at `0+` has no terms of degree below `q`. -/
private lemma coeff_eq_zero (a : ℕ → ℝ) (q : ℕ) (C α₀ : ℝ) (hα₀ : 0 < α₀)
    (h : ∀ α ∈ Set.Ioc (0 : ℝ) α₀, |∑ j ∈ Finset.range q, a j * α ^ j| ≤ C * α ^ q) :
    ∀ j < q, a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h1 : Tendsto (fun α : ℝ => |∑ i ∈ Finset.Ico j q, a i * α ^ (i - j)|) (𝓝[>] 0)
        (𝓝 |a j|) := by
      have hc : Continuous fun α : ℝ => |∑ i ∈ Finset.Ico j q, a i * α ^ (i - j)| := by fun_prop
      have h0 : ∑ i ∈ Finset.Ico j q, a i * (0 : ℝ) ^ (i - j) = a j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i hi hij
          rw [Finset.mem_Ico] at hi
          rw [zero_pow (by omega), mul_zero]
        · intro hn
          exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hj⟩) hn
      have := hc.tendsto 0
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun α : ℝ => C * α ^ (q - j)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun α : ℝ => C * α ^ (q - j) := by fun_prop
      have := hc.tendsto 0
      rw [zero_pow (by omega), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : |a j| ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioc_mem_nhdsGT hα₀] with α hα
      have e : ∑ i ∈ Finset.range q, a i * α ^ i
          = α ^ j * ∑ i ∈ Finset.Ico j q, a i * α ^ (i - j) := by
        rw [← Finset.sum_range_add_sum_Ico _ hj.le, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hi.1]
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [ih i hi (hi.trans hj), zero_mul]
      have hpos : 0 < α ^ j := pow_pos hα.1 j
      have := h α hα
      rw [e, abs_mul, abs_of_pos hpos] at this
      refine le_of_mul_le_mul_left (this.trans_eq ?_) hpos
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hj.le]
    exact abs_nonpos_iff.1 h3

private lemma rhoStar_mem (d : ℕ) (lam α : ℝ) : |rhoStar d lam α| ≤ 1 := by
  have h0 : 0 ≤ rhoStar d lam α := Real.sInf_nonneg fun r hr => hr.1.1
  rw [abs_of_nonneg h0]
  unfold rhoStar
  rcases Set.eq_empty_or_nonempty
    {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam α r} with h | ⟨r, hr⟩
  · rw [h, Real.sInf_empty]
    exact zero_le_one
  · exact (csInf_le ⟨0, fun x hx => hx.1.1⟩ hr).trans hr.1.2

theorem AllOrdersPiece_holds : AllOrdersPiece := by
  intro hmass hdepth hseries hloc d hd lam hlam
  obtain ⟨-, c₀, C₀, hc₀, hcC, hm⟩ := hmass d hd
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  have heps : ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ n : ℕ,
      0 ≤ eps d α ^ n ∧ eps d α ^ n ≤ C₀ ^ n * α ^ n := by
    intro α hα n
    obtain ⟨h1, h2, -⟩ := hm α hα
    have h0 : 0 ≤ eps d α := (mul_nonneg hc₀.le hα.1.le).trans h1
    exact ⟨pow_nonneg h0 n, (pow_le_pow_left₀ h0 h2 n).trans_eq (mul_pow _ _ _)⟩
  choose cs hcs using fun h (hh : 1 ≤ h) => hseries d hd lam hlam h hh
  let c : ℕ → ℝ := fun k => cs (max 4 (k + 1)) (by omega) k
  -- the coefficient of `α ^ k` is the same at all depths which are at least `max 4 (k + 1)`
  have same : ∀ (k H : ℕ) (hH : max 4 (k + 1) ≤ H) (hH1 : 1 ≤ H), cs H hH1 k = c k := by
    intro k H hH hH1
    set q := max 4 (k + 1) with hq
    have hq1 : 1 ≤ q := by omega
    obtain ⟨C, α₁, -, hα₁, hD⟩ := hdepth d hd lam hlam q q H (le_max_left _ _) le_rfl hH
    obtain ⟨α₂, C₂, hα₂, -, h2⟩ := hcs q hq1 q hq1
    obtain ⟨α₃, C₃, hα₃, -, h3⟩ := hcs H hH1 q hq1
    have key := coeff_eq_zero (fun j => cs H hH1 j - cs q hq1 j) q
      (C₃ + |C| * C₀ ^ q + C₂) (min α₁ (min α₂ (min α₃ (1 / 4))))
      (lt_min hα₁ (lt_min hα₂ (lt_min hα₃ (by norm_num)))) (fun α hα => by
        have a1 : α ∈ Set.Ioc (0 : ℝ) α₁ := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
        have a' := hα.2.trans (min_le_right _ _)
        have a2 : α ∈ Set.Ioc (0 : ℝ) α₂ := ⟨hα.1, a'.trans (min_le_left _ _)⟩
        have a'' := a'.trans (min_le_right _ _)
        have a3 : α ∈ Set.Ioc (0 : ℝ) α₃ := ⟨hα.1, a''.trans (min_le_left _ _)⟩
        have a4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, a''.trans (min_le_right _ _)⟩
        have e1 := abs_le.1 (h2 α a2)
        have e2 := abs_le.1 (h3 α a3)
        obtain ⟨p0, p1⟩ := heps α a4 q
        have e3 : |rCrit d lam α H - rCrit d lam α q| ≤ |C| * C₀ ^ q * α ^ q := by
          refine (hD α a1).trans ?_
          rw [mul_assoc]
          exact mul_le_mul (le_abs_self C) p1 p0 (abs_nonneg C)
        have e4 := abs_le.1 e3
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [abs_le]
        constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, e4.1, e4.2])
    have := key k (by omega)
    exact (sub_eq_zero.1 this).trans rfl
  refine ⟨c, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, 1, one_pos, one_pos, fun α _ => ?_⟩
    simpa using rhoStar_mem d lam α
  set H := max 4 N with hH
  have hH1 : 1 ≤ H := by omega
  obtain ⟨CL, αL, hCL, hαL, hL⟩ := hloc d hd lam hlam H H (le_max_left _ _) le_rfl
  obtain ⟨αS, CS, hαS, hCS, hS⟩ := hcs H hH1 N hN
  refine ⟨CL * C₀ ^ H + CS, min αL (min αS (1 / 4)), by positivity,
    lt_min hαL (lt_min hαS (by norm_num)), fun α hα => ?_⟩
  have a1 : α ∈ Set.Ioc (0 : ℝ) αL := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  have a' := hα.2.trans (min_le_right _ _)
  have a2 : α ∈ Set.Ioc (0 : ℝ) αS := ⟨hα.1, a'.trans (min_le_left _ _)⟩
  have a3 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, a'.trans (min_le_right _ _)⟩
  have esum : ∑ k ∈ Finset.range N, c k * α ^ k
      = ∑ k ∈ Finset.range N, cs H hH1 k * α ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [same k H (by omega) hH1]
  have e1 : |rhoStar d lam α - rCrit d lam α H| ≤ CL * C₀ ^ H * α ^ N := by
    refine (hL α a1).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((heps α a3 H).2.trans ?_) hCL.le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hα.1.le (a3.2.trans (by norm_num)) (le_max_right _ _))
      (pow_nonneg hC₀.le _)
  rw [esum, add_mul]
  exact (abs_sub_le _ (rCrit d lam α H) _).trans (add_le_add e1 (hS α a2))

end StageB
end ArwLongrange
