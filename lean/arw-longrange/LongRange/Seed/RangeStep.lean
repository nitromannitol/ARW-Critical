/-
The scaling of the range at `r_h` (line 159). `R ≤ 1 + J` holds in every environment. In the other
direction a tree with many vertices and few sites has many repeats inside the ancestor subtree, and
such repeats have an exponential bound.
-/
import LongRange.Seed.RangeGap
import LongRange.Model.FiniteRangePiece
import LongRange.Model.RunPiece
import LongRange.Model.ComparisonPiece
import LongRange.Model.ExtendPiece
import LongRange.Model.LeastActionPiece
import LongRange.Model.BoxPiece
import LongRange.Model.BridgePiece
import LongRange.Model.LeaveOftenPiece
import LongRange.WalkMassPiece

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

open Coinc Reps

variable {d : ℕ}

private lemma ofReal_le_toENNReal (y : ℝ) (j : ℕ∞) :
    ENNReal.ofReal y ≤ (j : ℝ≥0∞) ↔ (⌈y⌉₊ : ℕ∞) ≤ j := by
  cases j with
  | top => simp
  | coe n =>
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _), ENat.natCast_le_natCast, Nat.ceil_le]

/-- **The range has the tail of the number of jumps at `r_h`.** -/
theorem RangeStep_holds : RangeStep := by
  intro hF hC hA hCB d hd
  have hFR := hF RunPiece_holds ComparisonPiece_holds ExtendPiece_holds LeastActionPiece_holds
    BoxPiece_holds BridgePiece_holds WalkMassPiece_holds LeaveOftenPiece_holds
  refine ⟨fun ω => ?_, fun lam hlam k h hk hh a α n r hW x η hx hη => ?_⟩
  · have e : seedInit ω.1 = addInit (Finsupp.single 0 1) (Function.update ω.1 0 false) := by
      funext y
      by_cases hy : y = 0
      · simp [seedInit, addInit, hy]
      · simp [seedInit, addInit, hy]
    have := hFR.1 d ω.2 (Function.update ω.1 0 false) (Finsupp.single 0 1)
    rw [← e, Finsupp.support_single _ one_ne_zero, Finset.card_singleton, Nat.cast_one,
      add_comm] at this
    exact_mod_cast this
  obtain ⟨-, c, C, hc, -, hmass⟩ := WalkMassPiece_holds d hd
  obtain ⟨α₀, hα₀, hcouple⟩ := hC d hd lam hlam k h hk hh
  obtain ⟨α₁, hα₁, hcoin⟩ := hCB d hd lam hlam k h hk hh
  have hα : Tendsto α atTop (𝓝 0) := hW.alpha.mono_right nhdsWithin_le_nhds
  have hαm : ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) (min (min α₀ α₁) (1 / 4)) :=
    hW.alpha.eventually (Ioc_mem_nhdsGT (lt_min (lt_min hα₀ hα₁) (by norm_num)))
  set ε : ℕ → ℝ := fun m => eps d (α m) with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun m => C * α m) atTop (𝓝 0) by
      simpa using hα.const_mul C)
    · filter_upwards [hαm] with m hm
      have h4 := hmass (α m) ⟨hm.1, hm.2.trans (min_le_right _ _)⟩
      exact (mul_pos hc hm.1).le.trans h4.1
    · filter_upwards [hαm] with m hm
      exact (hmass (α m) ⟨hm.1, hm.2.trans (min_le_right _ _)⟩).2.1
  set b : ℝ := η * Real.log 2 / 2 with hb
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb0 : 0 < b := by positivity
  have hn : Tendsto (fun m => (n m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hW.size
  have hlim : Tendsto (fun m => 2 * ε m ^ (k + 1)
      + Real.exp 1 * ((n m : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-b * n m))) atTop (𝓝 0) := by
    have h5 := (hε0.pow (k + 1)).const_mul 2
    have h6 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) b hb0).comp hn).const_mul
      (Real.exp 1)
    have := h5.add h6
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun m =>
    mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg) ?_ hlim
  have hsmall : ∀ t : ℝ, 0 < t → ∀ᶠ m in atTop, ε m ≤ t := fun t ht =>
    hε0.eventually (Iic_mem_nhds ht)
  set q : ℝ := min (1 / 2 ^ (h + 2)) (η * Real.log 2 / (4 * (x + η) * 2 ^ (h + 1))) with hq
  have hq0 : 0 < q := lt_min (by positivity) (by positivity)
  filter_upwards [hαm, hsmall 1 one_pos, hsmall (1 / (x + η)) (by positivity), hsmall q hq0]
    with m hm hε1 hεx hεq
  have hm4 : α m ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hm.1, hm.2.trans (min_le_right _ _)⟩
  obtain ⟨hlo, -, hP, hsum⟩ := hmass (α m) hm4
  have hεpos : 0 < ε m := (mul_pos hc hm.1).trans_le hlo
  have hprob : IsProbabilityMeasure (stepLaw d (α m)) :=
    Short.StepLawFacts.prob (α m) (fun y => (hP y).1) hsum
  have hK : (1 : ℝ) / 2 ≤ (stepLaw d (α m)).real Set.univ := by
    rw [probReal_univ]
    norm_num
  have hcp := (hcouple (α m) ⟨hm.1, hm.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    (r m) (hW.density m) Set.univ hK).2
  have hcb := (hcoin (α m) ⟨hm.1, hm.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    (r m) (hW.density m) Set.univ hK).2
  set N := ⌈(x + η) * n m⌉₊ with hN
  set K := ⌈x * n m⌉₊ with hKdef
  have hnm : (n m : ℝ) ≤ (ε m)⁻¹ ^ (2 * k) := hW.bound m
  have hinv : 1 ≤ (ε m)⁻¹ := (one_le_inv₀ hεpos).2 hε1
  have hNL : N ≤ seedL d k (α m) := by
    refine Nat.ceil_mono ?_
    have hxη : x + η ≤ (ε m)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hεpos, ← one_div]
      exact hεx
    calc (x + η) * (n m : ℝ) ≤ (ε m)⁻¹ * (ε m)⁻¹ ^ (2 * k) := by gcongr
      _ = (ε m)⁻¹ ^ (2 * k + 1) := by rw [pow_succ']
      _ ≤ (ε m)⁻¹ ^ seedB d k := by
        refine pow_le_pow_right₀ hinv ?_
        unfold seedB
        calc 2 * k + 1 ≤ 1 * ((4 * k + 10) + k + 10) := by omega
          _ ≤ 100 * (d + 1) * ((4 * k + 10) + k + 10) := by
            exact Nat.mul_le_mul_right _ (by omega)
  have hevent : {ω : Env d | ENNReal.ofReal ((x + η) * n m) ≤ (J ω : ℝ≥0∞) ∧
      (R ω : ℝ≥0∞) < ENNReal.ofReal (x * n m)}
      = {ω | (N : ℕ∞) ≤ J ω ∧ ¬ (K : ℕ∞) ≤ R ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← not_le, ofReal_le_toENNReal, ← hN, ← hKdef]
  have hgap := gap_le hlam (hW.density m) hd hm4 hA h (seedL d k (α m)) N K hNL (ε m) hεpos.le
    (fun y => ⟨(hP y).1, (hP y).2.1⟩) hprob _ _ hcb hcp
  have hsq : Real.sqrt (n m) ≤ (ε m)⁻¹ ^ k := by
    rw [Real.sqrt_le_left (by positivity), ← pow_mul, mul_comm k]
    exact hnm
  have hfirst : Real.sqrt (n m) * (ε m ^ (2 * k + 1) + ε m ^ (2 * k + 1)) ≤ 2 * ε m ^ (k + 1) := by
    refine (mul_le_mul_of_nonneg_right hsq (by positivity)).trans (le_of_eq ?_)
    have : (ε m)⁻¹ ^ k * ε m ^ (2 * k + 1) = ε m ^ (k + 1) := by
      rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hεpos.ne', one_pow, one_mul]
    rw [mul_add, this, two_mul]
  have hsecond : (1 + 2 ^ (h + 1) * ε m) ^ (2 * N) / 2 ^ (N + 1 - K)
      ≤ Real.exp 1 * Real.exp (-b * n m) := by
    set p := 2 ^ (h + 1) * ε m with hp
    have hp0 : 0 ≤ p := by positivity
    have hnn : (0 : ℝ) ≤ n m := Nat.cast_nonneg _
    have hp2 : 2 * p ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (hεq.trans (min_le_left _ _))
        (show (0 : ℝ) ≤ 2 ^ (h + 2) by positivity)
      rw [mul_one_div_cancel (by positivity)] at this
      calc 2 * p = 2 ^ (h + 2) * ε m := by rw [hp]; ring
        _ ≤ 1 := this
    have hpη : p * (4 * (x + η)) ≤ η * Real.log 2 := by
      have := (le_div_iff₀ (by positivity)).1 (hεq.trans (min_le_right _ _))
      calc p * (4 * (x + η)) = ε m * (4 * (x + η) * 2 ^ (h + 1)) := by rw [hp]; ring
        _ ≤ _ := this
    have hNup : (N : ℝ) ≤ (x + η) * n m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hNlo : (x + η) * n m ≤ N := Nat.le_ceil _
    have hKup : (K : ℝ) ≤ x * n m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hKN : K ≤ N := Nat.ceil_mono (by gcongr; linarith)
    have hB : η * n m ≤ ((N + 1 - K : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      nlinarith
    have h7 : (1 + p) ^ (2 * N) ≤ Real.exp (p * (2 * N)) := by
      refine (pow_le_pow_left₀ (by positivity) (show 1 + p ≤ Real.exp p by linarith [Real.add_one_le_exp p]) _).trans
        (le_of_eq ?_)
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h8 : Real.exp (η * n m * Real.log 2) ≤ 2 ^ (N + 1 - K) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hB hlog.le)
    refine (div_le_div₀ (Real.exp_pos _).le h7 (Real.exp_pos _) h8).trans ?_
    rw [← Real.exp_sub, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h9 : p * (2 * N) ≤ p * (2 * ((x + η) * n m + 1)) := by gcongr
    have h10 := mul_le_mul_of_nonneg_right hpη hnn
    rw [hb]
    nlinarith
  rw [hevent]
  refine (mul_le_mul_of_nonneg_left hgap (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add hfirst ?_
  rw [← Real.sqrt_eq_rpow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hsecond (Real.sqrt_nonneg _)

end StageB
end ArwLongrange
