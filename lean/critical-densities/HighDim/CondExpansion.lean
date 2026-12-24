/-
The expansion of a conditional probability (piece `CondExpansion` of Pieces.lean).
-/
import HighDim.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim
namespace CondExp

variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}

/-- A nonempty family, seen from the set of its sites, is connected. -/
theorem connTo_self (F : Finset (Spec V ℓ)) : ConnTo (fverts F) [F] := by
  have hU : tunion [F] = F := by simp [tunion]
  unfold ConnTo
  rw [hU]
  intro T hT hne
  have hsub : ∀ S ∈ F, sverts S.1 ⊆ fverts F := by
    intro S hS v hv
    have h : ∀ a ∈ S.1, a ∈ slots F := fun a ha => Finset.mem_biUnion.2 ⟨S, hS, ha⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (h a ha))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (h a ha))
  have hmeet : ∀ Y ∈ insert (fverts F) (F.image fun S => sverts S.1), Y ≠ fverts F →
      ¬ Disjoint (fverts F) Y := by
    intro Y hY hne' hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ((Finset.mem_insert.1 hY).resolve_left hne')
    obtain ⟨a, ha⟩ := S.2.nonempty
    have hv : a.1 ∈ sverts S.1 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
    exact Finset.disjoint_left.1 hd (hsub S hS hv) hv
  obtain ⟨B, hB, hBT⟩ := Finset.exists_of_ssubset hT
  by_cases hW : fverts F ∈ T
  · exact ⟨fverts F, hW, B, Finset.mem_sdiff.2 ⟨hB, hBT⟩,
      hmeet B hB (fun h => hBT (h ▸ hW))⟩
  · obtain ⟨A, hA⟩ := hne
    refine ⟨A, hA, fverts F, Finset.mem_sdiff.2 ⟨Finset.mem_insert_self _ _, hW⟩, fun hd => ?_⟩
    exact hmeet A (hT.subset hA) (fun h => hW (h ▸ hA)) hd.symm

/-- Depth `0`: no terms, and the whole conditional probability is in the remainder. -/
theorem depth_zero (ℓ B : ℕ) : DepthExp ℓ 0 B B 2 := by
  intro V _ _ G F hF _ hFB
  have hB : 1 ≤ B := (Finset.card_pos.2 hF).trans_le hFB
  refine ⟨⟨∅, {[F]}, fun _ => 0, fun _ => 2⟩, ⟨?_, fun _ => by norm_num, ?_⟩, ?_⟩
  · intro τ hτ
    have hτ' : τ = [F] := by simpa using hτ
    subst hτ'
    refine ⟨by simpa using hB, by simpa using hFB, by simp [tunion], connTo_self F⟩
  · intro τ hτ
    have hτ' : τ = [F] := by simpa using hτ
    subst hτ'
    simp [tevents]
  · intro β _ x t _ hs
    have h := (hs.1 G F hFB).2
    have h0 : 0 ≤ condP β x t G F := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    unfold Exp.Approx
    simp only [Finset.sum_empty, sub_zero, Finset.sum_singleton]
    rw [abs_of_nonneg h0]
    simpa [tval] using h

end CondExp

open CondExp in
theorem CondExpansion_holds : CondExpansion := by
  intro hfac hstep hbon halg hdepth ℓ hℓ
  have key : ∀ k ≤ 2 ^ ℓ, ∀ B : ℕ, ∃ M : ℕ, ∃ C : ℝ, DepthExp ℓ k B M C := by
    intro k
    induction k with
    | zero => exact fun _ B => ⟨B, 2, depth_zero ℓ B⟩
    | succ k ih =>
      intro hk B
      obtain ⟨M, C, h⟩ := ih (by omega) (B + 2 ^ ℓ)
      exact hdepth hfac hstep hbon halg ℓ hℓ k (by omega) B M C h
  obtain ⟨M, C, h⟩ := key (2 ^ ℓ) le_rfl ℓ
  refine ⟨M, max C 0, fun V _ _ G F hF hFℓ => ?_⟩
  by_cases hd : Disjoint F G
  · obtain ⟨E, ⟨hshape, hco, hev⟩, happ⟩ := h V G F hF hd hFℓ
    refine ⟨E, ⟨hshape, fun τ => ?_, fun τ hτ => (Nat.le_add_left _ _).trans (hev τ hτ)⟩, happ⟩
    obtain ⟨h1, h2, h3⟩ := hco τ
    exact ⟨h1.trans (le_max_left _ _), h2, h3.trans (le_max_left _ _)⟩
  · obtain ⟨S, hSF, hSG⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨⟨∅, ∅, fun _ => 0, fun _ => 0⟩, ⟨by simp, ?_, by simp⟩, ?_⟩
    · intro τ
      simp
    · intro β _ x t _ _
      have hempty : inter F ∩ avoid G = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        have h1 : ω ∈ Elem S := Set.mem_iInter₂.1 hω.1 S hSF
        exact Set.mem_iInter₂.1 hω.2 S hSG h1
      simp [Exp.Approx, condP, hempty]

end ArwHighDim
