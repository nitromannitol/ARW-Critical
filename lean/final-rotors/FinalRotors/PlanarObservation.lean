/-
The planar observation on a rectangle: from the four steps of its construction.
-/
import FinalRotors.X1a
import FinalRotors.X1b
import FinalRotors.X1c
import FinalRotors.X1d

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit X1a

/-- On a rectangle of acyclic arrows there is a field `η = ±1/2` with the two circuit exclusions such that the
error field minus `η` is a gradient with a potential bounded on the rim. -/
theorem planarObservation_holds : planarObservation := by
  obtain ⟨C, hC⟩ := eta_potential_holds
  refine ⟨C, fun p q u hpq hac => ?_⟩
  obtain ⟨hbig, -, par, η, hD, hO⟩ := ring_trees_holds p q u hpq hac
  obtain ⟨g, hg, hrim⟩ := hC p q u hpq hac par η hD hO
  have hsub : ∀ x ∈ Set.Icc p q, x ∈ Set.Icc (p - 1) (q + 1) := by
    intro x hx
    rw [mem_box] at hx ⊢
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    omega
  have hmem : ∀ i x, x ∈ Set.Icc p q → x + unitStep i ∈ Set.Icc p q → ((i, x) : Fin 2 × Z2) ∈
      edges (p - 1) (q + 1) := fun i x hx hy => mem_edges.2 ⟨hsub _ hx, hsub _ hy⟩
  have herr : ∀ i x, x ∈ Set.Icc p q → x + unitStep i ∈ Set.Icc p q →
      errField u i x = errField (ringCounts p q u) i x := by
    intro i x hx hy
    have h : ∀ y ∈ Set.Icc p q, ringCounts p q u y = u y := fun y hy => if_pos (Finset.mem_Icc.2 hy)
    unfold errField cur
    rw [h x hx, h _ hy]
  refine ⟨η, g, ⟨?_, ⟨g, ?_⟩, ?_, ?_⟩, fun e he => ⟨hO.1 e he, hg e he⟩, hrim⟩
  · intro i x hx hy
    exact (abs_eq (by norm_num)).1 (hO.1 (i, x) (hmem i x hx hy))
  · intro i x hx hy
    rw [herr i x hx hy]
    exact hg (i, x) (hmem i x hx hy)
  · rintro ⟨n, l, hl, hpos⟩
    exact eta_no_ccw_holds _ _ _ _ _ hD hO ⟨n, l, fun k => hsub _ (hl k), hpos⟩
  · rintro ⟨n, l, hl, hneg⟩
    refine eta_no_cw_holds _ _ _ _ _ hbig hO ⟨n, l, fun k => ?_, hneg⟩
    obtain ⟨h0, -, -, h3⟩ := hl k
    rw [mem_box] at h0 h3 ⊢
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply]
    simp [unitStep] at h3
    omega

end FinalRotors

#print axioms FinalRotors.planarObservation_holds
