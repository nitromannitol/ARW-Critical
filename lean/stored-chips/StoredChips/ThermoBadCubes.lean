import StoredChips.Network
import StoredChips.DeletionSteps

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoBadCubes.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
If the density of ones on a large cube is far from `ρ` and few sites lie outside the copies of a
small cube, then the density is far from `ρ` on many copies.
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

private lemma card_cube (d w : ℕ) : (cube d w).card = w ^ d := by
  simp [cube, Fintype.card_piFinset, Finset.prod_const]

private lemma card_copy (d R : ℕ) (k : Site d) : (copy d R k).card = R ^ d := by
  unfold copy ArwDensity.shift
  rw [Finset.card_map, card_cube]

theorem BadCubes_of {Ht : Type} [Alphabet Ht] : BadCubes Ht := by
  intro hB d _ R n hR ρ hρ δ hδ hδ1 hin hsep hrest η hdev
  have hB0 : (0 : ℝ) < topHgt Ht := by exact_mod_cast hB
  set m := n / (R + 1) with hm
  have hd : d ≠ 0 := NeZero.ne d
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    simp [hm0, zero_pow hd]
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [hm, h] at hmpos
  set g : Site d → ℝ := fun x => if h : x ∈ cube d n then bitReal (η ⟨x, h⟩) - ρ else 0 with hg
  have hg1 : ∀ x, |g x| ≤ topHgt Ht := by
    intro x
    simp only [hg]
    split
    · rename_i h
      have h1 : bitReal (η ⟨x, h⟩) ≤ topHgt Ht := by
        unfold bitReal
        exact_mod_cast hgt_le (η ⟨x, h⟩)
      have h0 : 0 ≤ bitReal (η ⟨x, h⟩) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith [hρ.1, hρ.2]
    · simp
  have hsum : ∀ A : Finset (Site d), |∑ x ∈ A, g x| ≤ (A.card : ℝ) * topHgt Ht := fun A => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul A (fun x => |g x|) _ fun x _ => hg1 x
  have hdevg : ∀ (A : Finset (Site d)) (h : A ⊆ cube d n), 0 < A.card →
      ∑ x ∈ A, g x = (A.card : ℝ) * dev d A ρ (res d h η) := by
    intro A h hA
    have h1 : ∑ x ∈ A, g x = (∑ x : A, bitReal (res d h η x)) - (A.card : ℝ) * ρ := by
      rw [← Finset.sum_coe_sort A g]
      have : ∀ x : A, g x = bitReal (res d h η x) - ρ := fun x => by
        simp only [hg, dite_eq_left (h x.2)]
        rfl
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
    have h2 : (A.card : ℝ) ≠ 0 := by positivity
    rw [h1]
    unfold dev
    field_simp
  set I := (cube d m).filter fun k =>
    ∃ h : copy d R k ⊆ cube d n, δ / 2 < |dev d (copy d R k) ρ (res d h η)| with hI
  refine ⟨I, Finset.filter_subset _ _, ?_, fun k hk h => (Finset.mem_filter.1 hk).2.2⟩
  by_contra hcon
  push Not at hcon
  have hRd : 0 < R ^ d := pow_pos hR d
  have hcopy : ∀ k ∈ cube d m, |∑ x ∈ copy d R k, g x|
      ≤ (if k ∈ I then (R : ℝ) ^ d * topHgt Ht else 0) + δ / 2 * (R : ℝ) ^ d := by
    intro k hk
    have hc : ((copy d R k).card : ℝ) = (R : ℝ) ^ d := by rw [card_copy]; push_cast; rfl
    split
    · refine (hsum _).trans ?_
      rw [hc]
      exact le_add_of_nonneg_right (by positivity)
    · rename_i hkI
      have hle : |dev d (copy d R k) ρ (res d (hin k hk) η)| ≤ δ / 2 :=
        not_lt.1 fun hlt => hkI (Finset.mem_filter.2 ⟨hk, hin k hk, hlt⟩)
      rw [hdevg _ (hin k hk) (by rw [card_copy]; exact hRd), abs_mul, Nat.abs_cast, hc, zero_add,
        mul_comm (δ / 2)]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hdisj : (cube d m : Set (Site d)).PairwiseDisjoint (copy d R) := by
    intro k hk k' hk' h
    exact Finset.disjoint_left.2 fun x hx hx' => (hsep k hk k' hk' h x hx x hx').1 rfl
  have hUsub : copies d R m ⊆ cube d n := Finset.biUnion_subset.2 hin
  have hsplit : ∑ x ∈ cube d n, g x
      = (∑ x ∈ cube d n \ copies d R m, g x) + ∑ k ∈ cube d m, ∑ x ∈ copy d R k, g x := by
    rw [← Finset.sum_biUnion hdisj, ← Finset.sum_sdiff hUsub]
    rfl
  have hcopies : |∑ k ∈ cube d m, ∑ x ∈ copy d R k, g x|
      ≤ (I.card : ℝ) * ((R : ℝ) ^ d * topHgt Ht) + (m : ℝ) ^ d * (δ / 2 * (R : ℝ) ^ d) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcopy).trans (le_of_eq ?_))
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (Finset.filter_subset _ _ : I ⊆ cube d m), Finset.sum_const,
      Finset.sum_const, card_cube, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow]
  have hmR : (m : ℝ) ^ d * (R : ℝ) ^ d ≤ (n : ℝ) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    exact_mod_cast (show m * R ≤ n from (Nat.mul_le_mul_left m (Nat.le_succ R)).trans
      (Nat.div_mul_le_self n (R + 1)))
  have hcancel : ∀ y : ℝ, δ / (4 * topHgt Ht) * y * topHgt Ht = δ / 4 * y := fun y => by
    field_simp
  have hIR : (I.card : ℝ) * ((R : ℝ) ^ d * topHgt Ht) ≤ δ / 4 * (n : ℝ) ^ d := by
    refine (mul_le_mul_of_nonneg_right hcon.le (by positivity)).trans ?_
    rw [← mul_assoc, mul_assoc (δ / (4 * topHgt Ht)), hcancel]
    exact mul_le_mul_of_nonneg_left hmR (by positivity)
  have htot : |∑ x ∈ cube d n, g x| ≤ δ * (n : ℝ) ^ d := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have h1 := (hsum (cube d n \ copies d R m)).trans
      ((mul_le_mul_of_nonneg_right hrest hB0.le).trans_eq (hcancel _))
    have h2 := mul_le_mul_of_nonneg_left hmR (show 0 ≤ δ / 2 by positivity)
    linarith
  have hcn : (cube d n).card = n ^ d := card_cube d n
  rw [hdevg _ (Finset.Subset.refl _) (by rw [hcn]; exact pow_pos hn d), abs_mul, Nat.abs_cast,
    hcn, Nat.cast_pow, mul_comm δ] at htot
  exact absurd (le_of_mul_le_mul_left htot (by positivity)) (not_le.2 hdev)

end Th

end HeightStacks
