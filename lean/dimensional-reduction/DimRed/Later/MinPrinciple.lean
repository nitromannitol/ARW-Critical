/-
The discrete minimum principle on a finite set of sites.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem minPrinciple_holds : MinPrinciple := by
  intro d hd V g hsuper hbdry x hx
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image V g ⟨x, hx⟩
  set m := g y with hm
  have hm0 : m < 0 := lt_of_le_of_lt (hymin x hx) hneg
  -- among the minimisers, one with the largest first coordinate
  set S := V.filter (fun z => g z = m) with hS
  have hSne : S.Nonempty := ⟨y, by rw [hS]; exact Finset.mem_filter.mpr ⟨hy, hm.symm⟩⟩
  set i0 : Fin d := ⟨0, hd⟩
  obtain ⟨z, hz, hzmax⟩ := Finset.exists_max_image S (fun z => z i0) hSne
  obtain ⟨hzV, hzm⟩ := Finset.mem_filter.mp hz
  have hlow : ∀ i : Fin d, m ≤ g (z + unit i) ∧ m ≤ g (z - unit i) := by
    intro i
    constructor
    · by_cases h : z + unit i ∈ V
      · exact hymin _ h
      · exact le_of_lt (lt_of_lt_of_le hm0 ((hbdry z hzV i).1 h))
    · by_cases h : z - unit i ∈ V
      · exact hymin _ h
      · exact le_of_lt (lt_of_lt_of_le hm0 ((hbdry z hzV i).2 h))
  -- the neighbour sum of the excess over the minimum vanishes
  have hsum : ∑ i : Fin d, ((g (z + unit i) - m) + (g (z - unit i) - m)) ≤ 0 := by
    have h := hsuper z hzV
    unfold nbrSumR at h
    rw [hzm] at h
    have e : ∑ i : Fin d, ((g (z + unit i) - m) + (g (z - unit i) - m))
        = (∑ i : Fin d, (g (z + unit i) + g (z - unit i))) - 2 * (d : ℝ) * m := by
      have : ∀ i : Fin d, (g (z + unit i) - m) + (g (z - unit i) - m)
          = (g (z + unit i) + g (z - unit i)) - 2 * m := fun i => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hterm : (g (z + unit i0) - m) + (g (z - unit i0) - m) ≤ 0 :=
    le_trans (Finset.single_le_sum
      (f := fun i => (g (z + unit i) - m) + (g (z - unit i) - m))
      (fun i _ => add_nonneg (sub_nonneg.mpr (hlow i).1) (sub_nonneg.mpr (hlow i).2))
      (Finset.mem_univ i0)) hsum
  have hstep : g (z + unit i0) = m := by
    have h1 := (hlow i0).1
    have h2 := (hlow i0).2
    linarith
  have hmem : z + unit i0 ∈ V := by
    by_contra h
    have := (hbdry z hzV i0).1 h
    linarith
  have hmax := hzmax (z + unit i0) (by rw [hS]; exact Finset.mem_filter.mpr ⟨hmem, hstep⟩)
  have : (z + unit i0) i0 = z i0 + 1 := by simp [unit]
  omega

end DimRed.Later
