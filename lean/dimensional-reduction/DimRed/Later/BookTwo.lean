/-
The assembly of the statement for the plane: on the outer part of the axis the heights are
three except at one pair of sites, and on the line they are one.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem dimReductionBookTwo_holds : OuterAxis → LineSource → SigInvariant → RadFacts →
    DimReductionBookTwo := by
  intro hO hL _ _
  obtain ⟨ε, hε0, hε1, R0, h⟩ := hO
  refine ⟨1 - ε, by linarith, by linarith, 2 * R0 + 3, fun n _ => ?_⟩
  set R := rad 2 n with hR
  refine ⟨2 * max R 1, by omega, ?_⟩
  rcases le_or_gt R0 R with hR0 | hR0
  · obtain ⟨p, hp⟩ := h n hR0
    refine le_trans (Set.ncard_le_ncard (t := {p, -p}) ?_ (Set.toFinite _)) ?_
    · rintro x ⟨hxR, hx, hne⟩
      by_contra hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      have h0 : (0 : ℝ) ≤ (1 - ε) * (R : ℝ) := mul_nonneg (by linarith) (by positivity)
      have hx0 : x ≠ 0 := by
        intro h1
        rw [h1] at hx
        simp at hx
        linarith
      have h1x : 1 ≤ |x| := Int.one_le_abs hx0
      have hR1 : max R 1 = R := by omega
      apply hne
      have h3 := hp x hx hxR hc.1 hc.2
      have h1 := hL R (fun _ => x)
      rw [ite_eq_left ⟨h1x, hxR⟩] at h1
      rw [h3, hR1, h1]
      norm_num
    · have h1 := Set.ncard_insert_le p ({-p} : Set ℤ)
      rw [Set.ncard_singleton] at h1
      omega
  · refine le_trans (Set.ncard_le_ncard (t := ↑(Finset.Icc (-(R0 : ℤ)) R0)) ?_
      (Finset.finite_toSet _)) ?_
    · rintro x ⟨hxR, _, _⟩
      rw [Finset.coe_Icc, Set.mem_Icc]
      have h1 := abs_le.1 hxR
      omega
    · rw [Set.ncard_coe_finset, Int.card_Icc]
      omega

end DimRed.Later
