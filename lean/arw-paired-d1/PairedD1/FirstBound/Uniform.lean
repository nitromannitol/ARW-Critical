/-
The uniform estimate, `scale:le:uniform`, lines 472-481: induction on the length about
the origin (bounded lengths apart), then the box is moved.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

namespace ArwHyper

theorem P1_Uniform_holds (𝓜 : Set Model) : P1_Uniform 𝓜 := by
  intro hSmall hStep hMove lam hlam β hβ hβ1
  obtain ⟨θ, C0, A1, hθ, hθ1, hC0, hA1, hstep⟩ := hStep lam hlam β hβ hβ1
  obtain ⟨Cm, hCm, hmove⟩ := hMove
  have hC0' : 0 < C0 := lt_of_lt_of_le one_pos hC0
  refine ⟨Cm * C0, mul_pos hCm hC0', fun B hB => ?_⟩
  obtain ⟨A2, _, hsmall⟩ := hSmall lam hlam β hβ hβ1 C0 θ hC0 hθ hθ1
  obtain ⟨A3, _, hm⟩ := hmove lam hlam β hβ hβ1 C0 hC0 B hB
  refine ⟨max A1 (max A2 A3), le_trans hA1 (le_max_left _ _),
    fun A hA N hind n hn hnN t p ht hp1 hp2 => ?_⟩
  have hA1' : A1 ≤ A := le_trans (le_max_left _ _) hA
  have hA2' : A2 ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA3' : A3 ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
  have horig : ∀ m, 1 ≤ m → m ≤ N → OriginPow lam β A C0 m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm1 hmN
      by_cases h : (m : ℝ) < 2 / θ
      · exact hsmall A hA2' m hm1 h
      · exact hstep A hA1' N m hind (not_lt.1 h) hmN
          fun r hr hrm => ih r hrm hr (le_trans hrm.le hmN)
  exact hm A hA3' n hn (horig n hn hnN) t p ht hp1 hp2

end ArwHyper
