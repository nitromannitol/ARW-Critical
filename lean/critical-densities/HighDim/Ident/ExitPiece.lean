/-
With two particles at every site of a box, some site of it makes `r / d` jumps: count the particles
which leave the box.
-/
import HighDim.Ident.Pieces

open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical

namespace ArwHighDim

private lemma exit_mem_nbox {d : ℕ} (L : ℕ) (y : Site d) :
    y ∈ nbox (0 : Site d) L ↔ ∀ i, -(L : ℤ) ≤ y i ∧ y i ≤ L := by
  simp [nbox, Fintype.mem_piFinset]

private lemma exit_card_nbox (d L : ℕ) : (nbox (0 : Site d) L).card = (2 * L + 1) ^ d := by
  have h : ((L : ℤ) + 1 + (L : ℤ)).toNat = 2 * L + 1 := by omega
  simp [nbox, Fintype.card_piFinset, Int.card_Icc, h]

/-- A jump from the box of radius `r - 1` stays in the box of radius `r`. -/
private lemma exit_nbr_mem {d : ℕ} {r : ℕ} (hr : 1 ≤ r) {y : Site d}
    (hy : y ∈ nbox (0 : Site d) (r - 1)) (p : Fin d × Bool) : nbr y p ∈ nbox (0 : Site d) r := by
  rw [exit_mem_nbox] at hy ⊢
  intro i
  have h1 := hy i
  unfold nbr
  rcases eq_or_ne i p.1 with h | h
  · subst h
    rw [Function.update_self]
    split_ifs <;> omega
  · rw [Function.update_of_ne h]
    omega

private lemma exit_arith (d r m : ℕ) (hr : 1 ≤ r) (hm : d * m ≤ r - 1) :
    ((2 * r + 1) ^ d - (2 * (r - 1) + 1) ^ d) * m < (2 * r + 1) ^ d := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hm ⊢
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp
  have hle : (2 * s + 1) ^ d ≤ (2 * (s + 1) + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have key : (2 * (s + 1) + 1) ^ d - (2 * s + 1) ^ d ≤ 2 * d * (2 * s + 3) ^ (d - 1) := by
    have h := abs_pow_sub_pow_le (2 * (s : ℤ) + 3) (2 * (s : ℤ) + 1) d
    have e1 : |(2 * (s : ℤ) + 3) - (2 * (s : ℤ) + 1)| = 2 := by
      rw [show (2 * (s : ℤ) + 3) - (2 * (s : ℤ) + 1) = 2 by ring]
      norm_num
    have e2 : max |2 * (s : ℤ) + 3| |2 * (s : ℤ) + 1| = 2 * (s : ℤ) + 3 := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact max_eq_left (by omega)
    rw [e1, e2] at h
    have h' := (le_abs_self _).trans h
    rw [show 2 * (s + 1) + 1 = 2 * s + 3 by ring] at hle ⊢
    zify [hle]
    exact h'
  refine lt_of_le_of_lt (Nat.mul_le_mul_right m key) ?_
  have e : (2 * (s + 1) + 1) ^ d = (2 * s + 3) * (2 * s + 3) ^ (d - 1) := by
    rw [show 2 * (s + 1) + 1 = 2 * s + 3 by ring, ← pow_succ']
    congr 1
    omega
  rw [e, show 2 * d * (2 * s + 3) ^ (d - 1) * m = 2 * (d * m) * (2 * s + 3) ^ (d - 1) by ring]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)

theorem ExitPiece_holds : ExitPiece := by
  intro hbasic d _ r hr h a h2 hfin
  by_contra hcon
  push Not at hcon
  set B := nbox (0 : Site d) r with hB
  set u : Site d → ℕ := fun y => (sOdoV d B (h, a) y).toNat with hu
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hsmall : ∀ y ∈ B, u y ≤ (r - 1) / d := by
    intro y hy
    have h1 := hcon y hy
    rw [← ENat.natCast_toNat (hfin y)] at h1
    have h3 : d * u y < r := by exact_mod_cast h1
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    omega
  have hbal := (hbasic d).balance B h a hfin
  have hsum : ∑ x ∈ B, h x + ∑ x ∈ B, arrivals a u B x ≤ ∑ x ∈ B, u x + B.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 := (hbal x).2 hx
    change h x + arrivals a u B x - u x ≤ 1 at h1
    omega
  have htwo : 2 * B.card ≤ ∑ x ∈ B, h x := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => h2 x hx
  have hin : ∑ x ∈ B, arrivals a u B x
      = ∑ y ∈ B, ((Finset.range (u y)).filter fun k => nbr y (a y k) ∈ B).card := by
    unfold arrivals
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_eq_sum_card_fiberwise (f := fun k => nbr y (a y k)) (t := B)]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.filter_filter]
      congr 1
      refine Finset.filter_congr fun k _ => ?_
      exact ⟨fun e => ⟨e ▸ hx, e⟩, fun e => e.2⟩
    · intro k hk
      exact (Finset.mem_filter.1 hk).2
  have hsplit : ∑ y ∈ B, u y
      = ∑ y ∈ B, ((Finset.range (u y)).filter fun k => nbr y (a y k) ∈ B).card
        + ∑ y ∈ B, ((Finset.range (u y)).filter fun k => nbr y (a y k) ∉ B).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hsub : nbox (0 : Site d) (r - 1) ⊆ B := by
    intro y hy
    rw [hB, exit_mem_nbox]
    rw [exit_mem_nbox] at hy
    intro i
    have := hy i
    omega
  have hout : ∑ y ∈ B, ((Finset.range (u y)).filter fun k => nbr y (a y k) ∉ B).card
      ≤ (B \ nbox (0 : Site d) (r - 1)).card * ((r - 1) / d) := by
    have hzero : ∀ y ∈ nbox (0 : Site d) (r - 1),
        ((Finset.range (u y)).filter fun k => nbr y (a y k) ∉ B).card = 0 := by
      intro y hy
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      exact hk (exit_nbr_mem hr hy _)
    rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hzero, add_zero, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_range]
    exact hsmall y (Finset.mem_sdiff.1 hy).1
  have hcard : (B \ nbox (0 : Site d) (r - 1)).card
      = (2 * r + 1) ^ d - (2 * (r - 1) + 1) ^ d := by
    rw [Finset.card_sdiff_of_subset hsub, hB, exit_card_nbox, exit_card_nbox]
  have hBc : B.card = (2 * r + 1) ^ d := by rw [hB, exit_card_nbox]
  have har := exit_arith d r ((r - 1) / d) hr (Nat.mul_div_le _ _)
  rw [hcard] at hout
  omega

end ArwHighDim
