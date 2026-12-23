import OdometerGrowth.Statements

/-!
# Slopes at a strict maximum

If `f` on a finite set `D` of the lattice exceeds its values on the boundary by `δ` at one site
`x`, then every slope `p` with `‖p‖ < δ / R`, where `R` bounds the diameter, touches `f` from above
at some site of `D`, namely at a maximum of `f - p · (y - x)`.
-/

noncomputable section

namespace OdometerGrowth

/-- Slopes at a strict maximum. -/
theorem slopeLemma : SlopeLemma := by
  intro d D hD f δ R _ hR hdiam x hx hbd p hp
  have hfin : (dClosure D).Finite := by
    refine hD.union ((hD.biUnion fun a _ => Set.finite_iUnion fun i : Fin d =>
      (Set.toFinite ({a + unit i, a - unit i} : Set (Site d)))).subset ?_)
    rintro y ⟨-, a, ha, i, h | h⟩
    · exact Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion.mpr ⟨i, Or.inr (eq_sub_of_add_eq h.symm)⟩⟩
    · exact Set.mem_iUnion₂.mpr ⟨a, ha, Set.mem_iUnion.mpr ⟨i, Or.inl h⟩⟩
  have hxc : x ∈ dClosure D := Or.inl hx
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image (dClosure D)
    (fun y => f y - inner ℝ p (toE y - toE x)) hfin ⟨x, hxc⟩
  have h1 : f x - inner ℝ p (toE x - toE x) ≤ f z - inner ℝ p (toE z - toE x) := hmax x hxc
  rw [sub_self, inner_zero_right, sub_zero] at h1
  have hip : ∀ y ∈ dClosure D, |inner ℝ p (toE y - toE x)| ≤ ‖p‖ * R := fun y hy =>
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hdiam y hy x hxc) (norm_nonneg _))
  have hpR : ‖p‖ * R < δ := (lt_div_iff₀ hR).mp hp
  have hzD : z ∈ D := by
    rcases hz with h | h
    · exact h
    · have h2 := hbd z h
      have h3 := abs_le.mp (hip z (Or.inr h))
      linarith [h3.2]
  refine ⟨z, hzD, ?_, fun y hy => ?_⟩
  · have h3 := abs_le.mp (hip z hz)
    linarith [h3.1]
  · have h : f y - inner ℝ p (toE y - toE x) ≤ f z - inner ℝ p (toE z - toE x) := hmax y hy
    have he : inner ℝ p (toE y - toE z) =
        inner ℝ p (toE y - toE x) - inner ℝ p (toE z - toE x) := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    linarith

end OdometerGrowth

#print axioms OdometerGrowth.slopeLemma
