-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The count of slopes over a set cut into `B` and the sets `A_j` (l. 870–879 and l. 889).
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs
import DirectedSandpile.Proofs.volume_slopes_eq_sum

namespace DirectedSandpile

open LatticeProb (Site unit)
open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The same count for any function `u` and any bounds `m j` on the slopes of `u` in `A_j`. -/
private theorem sum_slopes_ge_aux (u : Pt d → ℝ) (B : Finset (Pt d)) {n : ℕ}
    (Aj : Fin n → Finset (Pt d)) (m : Fin n → ℝ≥0∞)
    (hm : ∀ j, volume (slopes u (Aj j)) ≤ m j) :
    volume (slopes u (B ∪ Finset.univ.biUnion Aj)) ≤
      (∑ z ∈ B, volume (slopeAt u z (B ∪ Finset.univ.biUnion Aj))) + ∑ j, m j := by
  set U := B ∪ Finset.univ.biUnion Aj with hU
  set g : Pt d → ℝ≥0∞ := fun z => volume (slopeAt u z U) with hg
  have hunion : ∀ s t : Finset (Pt d), ∑ z ∈ s ∪ t, g z ≤ ∑ z ∈ s, g z + ∑ z ∈ t, g z := by
    intro s t
    rw [← Finset.sum_union_inter]
    exact le_self_add
  have hbi : ∀ J : Finset (Fin n), ∑ z ∈ J.biUnion Aj, g z ≤ ∑ j ∈ J, ∑ z ∈ Aj j, g z := by
    intro J
    induction J using Finset.induction with
    | empty => simp
    | insert j J hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      exact (hunion _ _).trans (add_le_add le_rfl ih)
  have hA : ∀ j, ∑ z ∈ Aj j, g z ≤ m j := by
    intro j
    have hsub : Aj j ⊆ U := fun z hz =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)
    refine le_trans ?_ (hm j)
    rw [volume_slopes_eq_sum]
    exact Finset.sum_le_sum fun z hz =>
      measure_mono ((slopes_restrict u U (Aj j)).1 hsub z hz)
  rw [volume_slopes_eq_sum]
  calc ∑ z ∈ U, g z ≤ ∑ z ∈ B, g z + ∑ z ∈ Finset.univ.biUnion Aj, g z := hunion _ _
    _ ≤ ∑ z ∈ B, g z + ∑ j, m j :=
      add_le_add le_rfl ((hbi _).trans (Finset.sum_le_sum fun j _ => hA j))

theorem sum_slopes_ge (ζ f : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (B : Finset (Pt d)) {n : ℕ}
    (Aj : Fin n → Finset (Pt d)) (hf : Subsol (B ∪ Finset.univ.biUnion Aj) ζ f) :
    let u : Pt d → ℝ := fun z => (f z : ℝ) - quadQ M h z + s * quadP z
    volume (slopes u (B ∪ Finset.univ.biUnion Aj)) ≤
      (∑ z ∈ B, volume (slopeAt u z (B ∪ Finset.univ.biUnion Aj))) +
        ∑ j, mu (Aj j) ζ M h s := by
  intro u
  refine sum_slopes_ge_aux u B Aj _ fun j => ?_
  have hj : Subsol (Aj j) ζ f := fun z hz =>
    hf z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩))
  exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Subsol (Aj j) ζ g) =>
    volume (slopes (fun z => (g z : ℝ) - quadQ M h z + s * quadP z) (Aj j))) f hj

theorem sum_slopes_ge_star (ζ f : Pt d → ℤ) (M : SymMat d) (h s : ℝ) (B : Finset (Pt d)) {n : ℕ}
    (Aj : Fin n → Finset (Pt d)) (hf : Supersol (B ∪ Finset.univ.biUnion Aj) ζ f) :
    let u : Pt d → ℝ := fun z => -((f z : ℝ) - quadQ M h z + s * quadP z)
    volume (slopes u (B ∪ Finset.univ.biUnion Aj)) ≤
      (∑ z ∈ B, volume (slopeAt u z (B ∪ Finset.univ.biUnion Aj))) +
        ∑ j, muStar (Aj j) ζ M h s := by
  intro u
  refine sum_slopes_ge_aux u B Aj _ fun j => ?_
  have hj : Supersol (Aj j) ζ f := fun z hz =>
    hf z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩))
  exact le_iSup₂ (f := fun (g : Pt d → ℤ) (_ : Supersol (Aj j) ζ g) =>
    volume (slopes (fun z => -((g z : ℝ) - quadQ M h z + s * quadP z)) (Aj j))) f hj

end DirectedSandpile
