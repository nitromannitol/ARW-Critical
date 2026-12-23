/-
The union bound over the lists of intervals.

Half of the decay of each interval gives `2^{-m/400}`; the other half is summed over all sets of long intervals,
whether apart or not.
-/
import FinalRotors.G9b

namespace FinalRotors

namespace G9bList

/-- The weights of all long intervals with ends at most `N` add up to little. -/
private theorem weights (C : ℝ) (hC : 0 ≤ C) (N d : ℕ) :
    ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 < p.2 ∧ d ≤ p.2 - p.1),
        C * (1 / 2 : ℝ) ^ (p.2 - p.1) ≤ (N + 1) * (C * (2 * (1 / 2) ^ d)) := by
  set S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 < p.2 ∧ d ≤ p.2 - p.1)
    with hS
  set g : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 - p.1) with hg
  have inj : Set.InjOn g S := by
    intro p hp q hq e
    have a := (Finset.mem_filter.1 hp).2.1
    have b := (Finset.mem_filter.1 hq).2.1
    simp only [hg, Prod.mk.injEq] at e
    exact Prod.ext e.1 (by omega)
  have sub : S.image g ⊆ Finset.range (N + 1) ×ˢ Finset.Ico d (N + 1) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨mem, -, long⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at mem
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    exact ⟨mem.1, long, lt_of_le_of_lt (Nat.sub_le _ _) mem.2⟩
  have tail : ∑ k ∈ Finset.Ico d (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2) ^ d := by
    refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
    ring
  calc ∑ p ∈ S, C * (1 / 2 : ℝ) ^ (p.2 - p.1)
      = ∑ x ∈ S.image g, C * (1 / 2 : ℝ) ^ x.2 := (Finset.sum_image (f := fun x => C * (1 / 2 : ℝ) ^ x.2) inj).symm
    _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ Finset.Ico d (N + 1), C * (1 / 2 : ℝ) ^ x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg hC (by positivity)
    _ = (N + 1) * (C * ∑ k ∈ Finset.Ico d (N + 1), (1 / 2 : ℝ) ^ k) := by
        rw [Finset.sum_product]
        simp [Finset.mul_sum]
    _ ≤ (N + 1) * (C * (2 * (1 / 2) ^ d)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tail hC) (by positivity)

end G9bList

open G9bList in
theorem listSum_holds : listSum := by
  classical
  intro C hC
  have C0 : 0 ≤ C := le_trans zero_le_one hC
  refine ⟨⌈16000 * C⌉₊ + 4, fun D hD m N hm hN => ?_⟩
  set d := D - 4 with hd
  set S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p => p.1 < p.2 ∧ d ≤ p.2 - p.1)
    with hS
  set w : ℕ × ℕ → ℝ := fun p => C * (1 / 2 : ℝ) ^ (p.2 - p.1) with hw
  have w0 : ∀ p, 0 ≤ w p := fun p => mul_nonneg C0 (by positivity)
  have sub : lists D N m ⊆ S.powerset := by
    intro F hF
    rw [lists, Finset.mem_filter, Finset.mem_powerset] at hF
    rw [Finset.mem_powerset]
    exact fun p hp => Finset.mem_filter.2 ⟨hF.1 hp, hF.2.1 p hp⟩
  have one : ∀ F ∈ lists D N m, ∏ p ∈ F, C * (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ)))
      ≤ (2 : ℝ) ^ (-((m : ℝ) / 400)) * ∏ p ∈ F, w p := by
    intro F hF
    rw [lists, Finset.mem_filter] at hF
    have split : ∀ p ∈ F, C * (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ))) = (1 / 2 : ℝ) ^ (p.2 - p.1) * w p := by
      intro p _
      have e : (2 : ℝ) ^ (-(2 * ((p.2 - p.1 : ℕ) : ℤ))) = (1 / 2) ^ (p.2 - p.1) * (1 / 2) ^ (p.2 - p.1) := by
        rw [zpow_neg, mul_comm, zpow_mul, zpow_natCast, zpow_two, mul_inv, one_div, inv_pow]
      rw [e, hw]
      ring
    rw [Finset.prod_congr rfl split, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p _ => w0 p)
    set L := ∑ p ∈ F, (p.2 - p.1) with hL
    have le : m ≤ 400 * L := hF.2.2.2
    have e : (1 / 2 : ℝ) ^ L = (2 : ℝ) ^ (-(L : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    rw [div_le_iff₀ (by norm_num)]
    have : (m : ℝ) ≤ 400 * L := by exact_mod_cast le
    linarith
  have small : ∑ p ∈ S, w p ≤ Real.log 2 * ((m : ℝ) / 800) := by
    refine (weights C C0 N d).trans ?_
    have big : 16000 * C ≤ (d : ℝ) := by
      have h : ⌈16000 * C⌉₊ ≤ d := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h)
    have half : (1 / 2 : ℝ) ^ d ≤ 1 / (16000 * C) := by
      rw [div_pow, one_pow]
      refine one_div_le_one_div_of_le (by linarith) (big.trans ?_)
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    have five : (N : ℝ) + 1 ≤ 5 * m := by exact_mod_cast (show N + 1 ≤ 5 * m by omega)
    have C1 : C * (2 * (1 / 2) ^ d) ≤ 1 / 8000 := by
      have h := mul_le_mul_of_nonneg_left half (show 0 ≤ 2 * C by positivity)
      have e : 2 * C * (1 / (16000 * C)) = 1 / 8000 := by
        have : C ≠ 0 := by linarith
        field_simp
        ring
      rw [e] at h
      linarith
    refine (mul_le_mul five C1 (mul_nonneg C0 (by positivity)) (by positivity)).trans ?_
    have l2 := Real.log_two_gt_d9
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have all : ∑ F ∈ lists D N m, ∏ p ∈ F, w p ≤ (2 : ℝ) ^ ((m : ℝ) / 800) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun F _ _ => Finset.prod_nonneg fun p _ => w0 p).trans ?_
    rw [← Finset.prod_one_add, Real.rpow_def_of_pos two_pos]
    refine le_trans ?_ (Real.exp_le_exp.2 small)
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => add_nonneg zero_le_one (w0 p)) fun p _ => ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left all (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add two_pos]
  congr 1
  ring

end FinalRotors

#print axioms FinalRotors.listSum_holds
