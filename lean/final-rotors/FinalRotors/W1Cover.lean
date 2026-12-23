/-
Symmetry in final rotors, the window step: one failure serves at most `(2R+1)²` sites (`w1_cover`).
-/
import FinalRotors.W1

namespace FinalRotors

open AlignedRotor
open scoped ENNReal

theorem w1_cover_holds : w1_cover := by
  intro B Bad R g hR h
  classical
  rcases Bad.finite_or_infinite with hfin | hinf
  swap
  · rw [hinf.ncard]
    simp
  -- the failure chosen for each bad site
  have h' : ∀ x, ∃ y, x ∈ Bad → y ∈ B ∧ (∀ i, |(y i : ℝ) - x i| ≤ R) ∧ 1 ≤ g y := fun x => by
    by_cases hx : x ∈ Bad
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose f hf using h'
  set S := hfin.toFinset with hS
  set I := S.image f with hI
  have fib : ∀ y ∈ I, ((S.filter fun x => f x = y).card : ℝ) ≤ (2 * R + 1) ^ 2 := by
    intro y _
    have hsub : S.filter (fun x => f x = y)
        ⊆ Fintype.piFinset fun i => Finset.Icc (y i - ⌊R⌋) (y i + ⌊R⌋) := by
      intro x hx
      rw [Finset.mem_filter, hS, Set.Finite.mem_toFinset] at hx
      obtain ⟨hx, rfl⟩ := hx
      rw [Fintype.mem_piFinset]
      intro i
      have := abs_le.1 ((hf x hx).2.1 i)
      have h1 : x i - f x i ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith [this.1])
      have h2 : f x i - x i ≤ ⌊R⌋ := Int.le_floor.2 (by push_cast; linarith [this.2])
      rw [Finset.mem_Icc]
      omega
    have hc := Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at hc
    simp only [Int.card_Icc, Fin.prod_univ_two] at hc
    have e : ∀ a : ℤ, a + ⌊R⌋ + 1 - (a - ⌊R⌋) = 2 * ⌊R⌋ + 1 := fun a => by ring
    rw [e, e] at hc
    have h0 : 0 ≤ ⌊R⌋ := Int.floor_nonneg.2 hR
    set n := (2 * ⌊R⌋ + 1).toNat with hn
    have h1 : (n : ℝ) ≤ 2 * R + 1 := by
      have h2 : (n : ℤ) = 2 * ⌊R⌋ + 1 := Int.toNat_of_nonneg (by omega)
      have h3 : (n : ℝ) = 2 * (⌊R⌋ : ℝ) + 1 := by exact_mod_cast h2
      rw [h3]
      linarith [Int.floor_le R]
    refine (Nat.cast_le.2 hc).trans ?_
    rw [Nat.cast_mul, sq]
    exact mul_le_mul h1 h1 (Nat.cast_nonneg _) (by linarith)
  have hcard : (S.card : ℝ) ≤ (2 * R + 1) ^ 2 * I.card := by
    rw [Finset.card_eq_sum_card_image f S, Nat.cast_sum]
    refine (Finset.sum_le_sum fib).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hIB : ∀ y ∈ I, y ∈ B ∧ 1 ≤ g y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := hf x (by rwa [hS, Set.Finite.mem_toFinset] at hx)
    exact ⟨this.1, this.2.2⟩
  have hsum : (I.card : ℝ≥0∞) ≤ ∑' y : B, g y := by
    calc (I.card : ℝ≥0∞) = ∑ _y ∈ I, 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ y ∈ I, B.indicator g y := Finset.sum_le_sum fun y hy => by
          rw [Set.indicator_of_mem (hIB y hy).1]
          exact (hIB y hy).2
      _ ≤ ∑' y, B.indicator g y := ENNReal.sum_le_tsum I
      _ = ∑' y : B, g y := (tsum_subtype B g).symm
  rw [Set.ncard_eq_toFinset_card Bad hfin, ← hS, ← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal hcard).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_natCast]
  exact mul_le_mul' le_rfl hsum

end FinalRotors

#print axioms FinalRotors.w1_cover_holds
