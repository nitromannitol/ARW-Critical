/-
On the block near the far corner the counts of the large cube are at most those of the
small cube, up to the hitting time.
-/
module

public import DimRed.Later.WeightedUpper

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem upperComparison_holds (hW : WeightedUpper) : UpperComparison := by
  intro d k N j hj hjM t ht x hx hblock
  have h := hW d k N j hj hjM t x hx
  have hD : projDelay ((sideHalf N : ℤ) - j) x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hblock i
    omega
  have hπ : projSite ((sideHalf N : ℤ) - j) x = fun i => x i - ((sideHalf N : ℤ) - (j : ℤ)) := by
    funext i
    have := hblock i
    simp only [projSite]
    omega
  rwa [hD, hπ, Nat.add_zero, contP_of_le ht] at h

end DimRed.Later
