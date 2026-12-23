/-
The contradiction: the growth of `G` against its upper bound.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem gapVanishes_holds : GapPropagates → GapGrowth → RadFacts → GapVanishes := by
  intro hP hG _
  refine ⟨40, fun n S a hSR hJ0 hA ha haS hF s hs => ?_⟩
  set J := S / 2 with hJ
  have hJS : J ≤ S := Nat.div_le_self _ _
  by_contra hne
  have hsJ : s < J := by omega
  obtain ⟨has, hgap⟩ := hP n S a hSR hA ha haS hF s hsJ hne
  have haJ : 2 * a + 1 ≤ J := by omega
  obtain ⟨t, ht, h⟩ := hG n J a (by omega) ha haJ hF hgap
  have hZ : ((J : ℤ) - 2 * a - 1) * ((J : ℤ) - 2 * a)
      ≤ 4 * (tri t - pu n t ((J : ℤ) - t)) - 2 * t := by
    have h' : ((J : ℝ) - 2 * a - 1) * ((J : ℝ) - 2 * a)
        ≤ 4 * ((tri t - pu n t ((J : ℤ) - t) : ℤ) : ℝ) - 2 * t := by linarith
    exact_mod_cast h'
  set m := J / 2 with hm
  have htri : ∀ i : ℕ, i ≤ m → tri i ≤ tri m := by
    intro i hi
    have h1 := point_two_tri (i : ℤ)
    have h2 := point_two_tri (m : ℤ)
    have h3 : (i : ℤ) ≤ m := by exact_mod_cast hi
    nlinarith
  have hbound : tri t - pu n t ((J : ℤ) - t) ≤ tri m + J := by
    rcases le_or_gt t m with htm | htm
    · have h1 := htri t htm
      have h2 := point_pu_nonneg n t ((J : ℤ) - t)
      omega
    · have h1 := htri (J - t) (by omega)
      have h2 := point_asc hA (s := t) (by omega) (Nat.zero_le (J - t))
      have hc : ((J - t : ℕ) : ℤ) = (J : ℤ) - t := by omega
      rw [hc] at h1 h2
      simp only [Nat.cast_zero, point_tri_zero, add_zero] at h2
      have h3 := hF t ht
      omega
  have h2m := point_two_tri (m : ℤ)
  have hm2 : 2 * (m : ℤ) ≤ J := by omega
  have ha20 : 20 * (a : ℤ) ≤ J := by omega
  have hJ40 : (40 : ℤ) ≤ J := by exact_mod_cast hJ0
  have ht0 : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have h1 : 9 * (J : ℤ) ≤ 10 * ((J : ℤ) - 2 * a) := by omega
  have h2 : (9 * (J : ℤ) - 10) * (9 * J)
      ≤ (10 * ((J : ℤ) - 2 * a - 1)) * (10 * ((J : ℤ) - 2 * a)) :=
    mul_le_mul (by omega) h1 (by omega) (by omega)
  have h3 : 2 * ((m : ℤ) * (m + 1)) * 2 ≤ (J : ℤ) * (J + 2) := by
    nlinarith [mul_le_mul hm2 (show 2 * (m : ℤ) + 2 ≤ J + 2 by omega) (by omega) (by omega)]
  nlinarith

end DimRed.Later
