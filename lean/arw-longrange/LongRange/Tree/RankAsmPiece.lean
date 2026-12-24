/-
Lines 107-112: the two halves of the rank identities, taken together on the smaller neighbourhood
with the sum of the two constants.
-/
import LongRange.StageBTree

namespace ArwLongrange
namespace StageB

theorem RankAsmPiece_holds : RankAsmPiece := by
  intro hPow hMean h hh lam hlam
  obtain ⟨δ₁, ρ₁, C₁, hδ₁, hρ₁, hC₁, H₁⟩ := hPow h hh lam hlam
  obtain ⟨δ₂, ρ₂, C₂, hδ₂, hρ₂, hC₂, H₂⟩ := hMean h hh lam hlam
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_min hρ₁ hρ₂, add_pos hC₁ hC₂, ?_⟩
  intro G _ _ P δ hP hδ r p hnear
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have mono : ∀ ρ, min ρ₁ ρ₂ ≤ ρ → NearPar lam ρ r p := fun ρ hρ => by
    obtain ⟨hr, x, hx, hp⟩ := hnear
    exact ⟨hr.trans hρ, x, hx, hp.trans hρ⟩
  have h1 := H₁ G P δ hP (hδ.trans (min_le_left _ _)) r p (mono _ (min_le_left _ _))
  obtain ⟨hnu, hMW, hW⟩ :=
    H₂ G P δ hP (hδ.trans (min_le_right _ _)) r p (mono _ (min_le_right _ _))
  have le₁ : C₁ * δ ≤ (C₁ + C₂) * δ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂.le) hδ0
  have le₂ : C₂ * δ ≤ (C₁ + C₂) * δ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hδ0
  refine ⟨fun f B hf => ?_, fun t => (hMW t).trans le₂, hW.trans le₂⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hf fun _ => blank)
  exact ⟨fun t => (h1 f B hf t).trans (mul_le_mul_of_nonneg_right le₁ hB),
    (hnu f B hf).trans (mul_le_mul_of_nonneg_right le₂ hB)⟩

end StageB
end ArwLongrange
