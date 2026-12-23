import Square.Cap

/-!
A statement exposing the four edges, cap, quadratic convention, growth error,
boundary in the three real entries, and all the lowering quantifiers.
-/

theorem square_lattice_counterexample :
    let capped := fun u : ℤ × ℤ → ℤ =>
      ∀ z : ℤ × ℤ, u (z.1+1,z.2) + u (z.1-1,z.2) +
        u (z.1,z.2+1) + u (z.1,z.2-1) - 4*u z ≤ 0
    let growth := fun (u : ℤ × ℤ → ℤ) (B : ℝ × ℝ × ℝ) =>
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ (z.1:ℝ)^2 + (z.2:ℝ)^2 →
        |(u z : ℝ) -
           (B.1 * (z.1:ℝ)^2 + 2 * B.2.1 * z.1 * z.2 + B.2.2 * (z.2:ℝ)^2) / 2|
          ≤ ε * ((z.1:ℝ)^2 + (z.2:ℝ)^2)
    let Γ := {B : ℝ × ℝ × ℝ | ∃ u, capped u ∧ growth u B}
    let A : ℝ × ℝ × ℝ := (-1/6, -Real.sqrt 2/6, -1/3)
    A ∈ Γ ∧ A ∈ frontier Γ ∧
      (∀ t : ℝ, |t| < 1/6 → A + (t,t * Real.sqrt 2,t * 2) ∈ frontier Γ) ∧
      (∀ z : ℤ × ℤ, z ≠ 0 →
        Irrational (A.1*z.1 + A.2.1*z.2) ∨ Irrational (A.2.1*z.1 + A.2.2*z.2)) ∧
      ∀ u, capped u → growth u A → ∀ o : ℤ × ℤ, ∀ N : ℤ, 1 ≤ N →
        ∃ v, capped v ∧ (∀ z, v z ≤ u z) ∧ {z | v z ≠ u z}.Finite ∧ v o = u o - N := by
  intro capped growth Γ A
  letI wt : Square.Weights := Square.Weights.ones
  have hcap : capped = Square.Capped := by
    funext u
    apply propext
    unfold capped Square.Capped
    apply forall_congr'
    intro z
    have he : Square.lap u z = u (z.1+1,z.2) + u (z.1-1,z.2) +
        u (z.1,z.2+1) + u (z.1,z.2-1) - 4*u z := by
      rw [Square.lap,show wt.a z = 1 from rfl,show wt.b z = 1 from rfl]
      rcases z with ⟨x,y⟩
      simp [Square.e₁,Square.e₂,Prod.mk_add_mk,Prod.mk_sub_mk]
      ring
    rw [he]
  rw [show Γ = Square.Γ by unfold Γ; rw [hcap]; rfl, hcap]
  obtain ⟨hadm,hbd,hi,hl,_⟩ := Square.explicit_example
  refine ⟨hadm,hbd,?_,hi,?_⟩
  · intro t ht
    have he : (t,t * Real.sqrt 2,t * 2) = Square.rankOne (1,Real.sqrt 2) t := by
      simp [Square.rankOne,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [he]
    exact (Square.explicit_segment t ht).2.1
  intro u h g o N hn
  obtain ⟨v,hv,ho⟩ := hl u h g o N hn
  exact ⟨v,hv.1,hv.2.1,hv.2.2.2,ho⟩

#print axioms square_lattice_counterexample
#print axioms Square.unit_family
#print axioms Square.segment
#print axioms Square.all_unit_boundary
#print axioms Square.counterexample
#print axioms Square.Cap.any_cap

