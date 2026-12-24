/-
Facts on the Green function of a centred box: it is nonnegative, its total mass and largest value,
and its sum over a smaller box, shell by shell.
-/
import ArwPoint.PiecesB

open Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

variable {d : ℕ}
lemma mem_nbox_zero (L : ℕ) (y : Site d) :
    y ∈ nbox (0 : Site d) L ↔ ∀ i, -(L : ℤ) ≤ y i ∧ y i ≤ L := by
  simp [nbox, Fintype.mem_piFinset]

/-- The box of `nbox` around the origin is the centred box. -/
lemma nbox_eq_box (L : ℕ) : nbox (0 : Site d) L = box d L := by
  simp [nbox, box]

/-- The centred box is a ball of the maximum norm. -/
lemma mem_box_iff_supNorm (L : ℕ) (x : Site d) : x ∈ box d L ↔ supNorm x ≤ L := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, Finset.sup_le_iff,
    Finset.mem_univ, true_implies]
  exact forall_congr' fun i => by omega

/-- The number of points of a centred box. -/
lemma card_box (L : ℕ) : (box d L).card = (2 * L + 1) ^ d := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

/-- A sum over a centred box of a function of the maximum norm, shell by shell. -/
private lemma sum_shells (hd : 1 ≤ d) (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (M : ℕ) :
    ∑ x ∈ box d M, f (supNorm x)
      ≤ 2 * d * 3 ^ (d - 1) * ∑ s ∈ Finset.range (M + 1), ((s : ℝ) + 1) ^ (d - 1) * f s := by
  have hc : (1 : ℝ) ≤ 2 * d * 3 ^ (d - 1) := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ 3 ^ (d - 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h2
  induction M with
  | zero =>
    have h : ∀ x ∈ box d 0, f (supNorm x) = f 0 := fun x hx => by
      rw [Nat.le_zero.1 ((mem_box_iff_supNorm 0 x).1 hx)]
    rw [Finset.sum_congr rfl h, Finset.sum_const, card_box]
    simpa using le_mul_of_one_le_left (hf 0) hc
  | succ M ih =>
    have hsub : box d M ⊆ box d (M + 1) := fun x hx =>
      (mem_box_iff_supNorm _ _).2 (((mem_box_iff_supNorm _ _).1 hx).trans (Nat.le_succ M))
    have hsh : ∀ x ∈ box d (M + 1) \ box d M, f (supNorm x) = f (M + 1) := by
      intro x hx
      rw [Finset.mem_sdiff, mem_box_iff_supNorm, mem_box_iff_supNorm] at hx
      rw [show supNorm x = M + 1 by omega]
    have hcard : (((box d (M + 1) \ box d M).card : ℕ) : ℝ)
        ≤ 2 * d * 3 ^ (d - 1) * ((M : ℝ) + 2) ^ (d - 1) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), card_box,
        card_box]
      have h := abs_pow_sub_pow_le (2 * (M : ℝ) + 3) (2 * M + 1) d
      rw [show 2 * (M : ℝ) + 3 - (2 * M + 1) = 2 by ring, abs_two,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * M + 3),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * M + 1), max_eq_left (by linarith)] at h
      have h' : (2 * (M : ℝ) + 3) ^ (d - 1) ≤ 3 ^ (d - 1) * ((M : ℝ) + 2) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]) _
      have h'' := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ 2 * d)
      push_cast
      rw [show 2 * ((M : ℝ) + 1) + 1 = 2 * M + 3 by ring]
      refine (le_abs_self _).trans (h.trans ?_)
      linarith
    rw [← Finset.sum_sdiff hsub, Finset.sum_range_succ _ (M + 1), mul_add, add_comm]
    refine add_le_add ih ?_
    rw [Finset.sum_congr rfl hsh, Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (hf _)).trans (le_of_eq ?_)
    push_cast
    ring

/-- `nbox` around the origin is a shifted cube. -/
lemma nbox_eq_shift (L : ℕ) :
    nbox (0 : Site d) L = ArwDensity.shift d (fun _ => -(L : ℤ)) (cube d (2 * L + 1)) := by
  ext y
  rw [mem_nbox_zero, ArwDensity.shift, Finset.mem_map_equiv, cube, Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply, Finset.mem_Ico]
  push_cast
  omega

lemma box_subset_shift (L : ℕ) :
    box d L ⊆ ArwDensity.shift d (fun _ => -(L : ℤ)) (cube d (2 * L + 1)) := by
  rw [← nbox_eq_box, nbox_eq_shift]

/-- The killed Green function of a centred box is nonnegative. -/
lemma greenAt_nonneg_box (hg : GreenBasic) (hd : 2 ≤ d) (L : ℕ) (x y : Site d) :
    0 ≤ greenAt d (box d L) x y := by
  obtain ⟨C, _, hG⟩ := hg d hd
  have hsh := box_subset_shift (d := d) L
  unfold greenAt
  split_ifs
  · exact ((hG _ (by omega) _ _ hsh).2 _ _).1
  · exact le_rfl

/-- The total mass and the largest value of the Green function of a centred box. -/
lemma green_basic_box (hg : GreenBasic) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      ∑ x ∈ box d L, greenAt d (box d L) 0 x ≤ C * ((2 * L + 1 : ℕ) : ℝ) ^ 2 ∧
      ∀ x, greenAt d (box d L) 0 x ≤ C * Real.log (2 * ((2 * L + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hG⟩ := hg d hd
  refine ⟨C, hC, fun L => ?_⟩
  have hsh := box_subset_shift (d := d) L
  have h := hG (2 * L + 1) (by omega) _ _ hsh
  have h0 : (0 : Site d) ∈ box d L := (mem_box_iff_supNorm _ _).2 (by simp [supNorm])
  constructor
  · refine le_of_eq_of_le ?_ (h.1 ⟨0, h0⟩)
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [greenAt, dite_eq_left ⟨h0, x.2⟩, mul_one]
  · intro x
    unfold greenAt
    split_ifs with hx
    · exact (h.2 _ _).2.1.trans (h.2 ⟨x, hx.2⟩ ⟨x, hx.2⟩).2.2
    · exact mul_nonneg hC.le (Real.log_nonneg (by
        have h1 : (1 : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (2 * L)
        linarith))

private lemma posLog_le_sqrt (y : ℝ) (hy : 0 < y) : max (Real.log y) 0 ≤ 2 * Real.sqrt y := by
  refine max_le ?_ (by positivity)
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h
  linarith

/-- The sum of the Green function of a box over a smaller box. -/
lemma near_sum (hpt : GreenPointwise) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ L M : ℕ, 2 ≤ L → ∑ x ∈ box d M, greenAt d (box d L) 0 x
      ≤ C * (((M : ℝ) + 1) ^ 2
        + if d = 2 then ((M : ℝ) + 1) * Real.sqrt (L * ((M : ℝ) + 1)) else 0) := by
  obtain ⟨_, C, _, hC, hP⟩ := hpt d hd
  refine ⟨C * (2 * d * 3 ^ (d - 1)) * 2, by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity, fun L M hL => ?_⟩
  set f : ℕ → ℝ := fun s => if d = 2 then C * (1 + max (Real.log ((L : ℝ) / (1 + (s : ℝ)))) 0)
    else C * (1 + (s : ℝ)) ^ ((2 : ℤ) - d) with hf
  have hf0 : ∀ s, 0 ≤ f s := fun s => by
    simp only [hf]
    split_ifs
    · exact mul_nonneg hC.le (add_nonneg zero_le_one (le_max_right _ _))
    · exact mul_nonneg hC.le (zpow_nonneg (by positivity) _)
  have h1 : ∀ x ∈ box d M, greenAt d (box d L) 0 x ≤ f (supNorm x) := by
    intro x _
    by_cases hx : x ∈ box d L
    swap
    · rw [greenAt, dite_eq_right fun h => hx h.2]
      exact hf0 _
    have h := (hP L hL).1 x hx
    simp only [hf]
    split_ifs with h2
    · exact h.1 h2
    · exact h.2 (by omega)
  have hM : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  have h2 : ∑ s ∈ Finset.range (M + 1), ((s : ℝ) + 1) ^ (d - 1) * f s
      ≤ C * 2 * (((M : ℝ) + 1) ^ 2
        + if d = 2 then ((M : ℝ) + 1) * Real.sqrt (L * ((M : ℝ) + 1)) else 0) := by
    set T : ℝ := ((M : ℝ) + 1)
      + if d = 2 then 2 * Real.sqrt (L * ((M : ℝ) + 1)) else 0 with hT
    have h3 : ∀ s ∈ Finset.range (M + 1), ((s : ℝ) + 1) ^ (d - 1) * f s ≤ C * T := by
      intro s hs
      have hsM : (s : ℝ) + 1 ≤ (M : ℝ) + 1 := by
        have : s ≤ M := Nat.le_of_lt_succ (Finset.mem_range.1 hs)
        exact_mod_cast Nat.add_le_add_right this 1
      have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      simp only [hf, hT]
      split_ifs with h2
      · have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
        have h4 := posLog_le_sqrt ((L : ℝ) / (1 + s)) (by positivity)
        have h5 : ((s : ℝ) + 1) * Real.sqrt ((L : ℝ) / (1 + s))
            = Real.sqrt (L * ((s : ℝ) + 1)) := by
          rw [add_comm (1 : ℝ)]
          conv_lhs => arg 1; rw [← Real.sqrt_sq hs0.le]
          rw [← Real.sqrt_mul (sq_nonneg _)]
          congr 1
          field_simp
        have h6 : Real.sqrt (L * ((s : ℝ) + 1)) ≤ Real.sqrt (L * ((M : ℝ) + 1)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsM hLr.le)
        rw [show d - 1 = 1 by omega, pow_one]
        have h7 := mul_le_mul_of_nonneg_left h4 hs0.le
        have h8 : ((s : ℝ) + 1) * (1 + max (Real.log ((L : ℝ) / (1 + s))) 0)
            ≤ (M : ℝ) + 1 + 2 * Real.sqrt (L * ((M : ℝ) + 1)) := by
          rw [mul_add, mul_one]
          refine add_le_add hsM (h7.trans ?_)
          rw [mul_left_comm, h5]
          linarith
        have h9 := mul_le_mul_of_nonneg_left h8 hC.le
        linarith
      · have h4 : ((s : ℝ) + 1) ^ (d - 1) * (C * (1 + (s : ℝ)) ^ ((2 : ℤ) - d))
            = C * ((s : ℝ) + 1) := by
          rw [add_comm (1 : ℝ), mul_left_comm, ← zpow_natCast ((s : ℝ) + 1),
            ← zpow_add₀ hs0.ne', show ((d - 1 : ℕ) : ℤ) + (2 - d) = 1 by omega, zpow_one]
        rw [h4, add_zero]
        exact mul_le_mul_of_nonneg_left hsM hC.le
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one]
    have h0 : (0 : ℝ) ≤ C * ((M : ℝ) + 1) ^ 2 := mul_nonneg hC.le (sq_nonneg _)
    simp only [hT]
    split_ifs
    · linarith
    · linarith
  refine (Finset.sum_le_sum h1).trans ((sum_shells (by omega) f hf0 M).trans ?_)
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

end ArwPoint
