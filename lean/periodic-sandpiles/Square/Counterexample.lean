import Square.Components

/-! An irrational boundary matrix, the lowering of its heights, and the absence of a physical one. -/

noncomputable section
namespace Square

open scoped Classical in
def raiseComponent (g : Height) (o : Site) (x : Site) : ℤ :=
  if Reach g o x then 1 else g x

variable {g u : Height} {o x : Site}

lemma raised_ge (g : Height) (o x : Site) : g x ≤ raiseComponent g o x := by
  unfold raiseComponent
  split
  · rename_i h
    have := h.le
    omega
  · exact le_rfl

lemma raised_neighbor (hx : Reach g o x) {y : Site} (hxy : Adj x y) :
    1 ≤ raiseComponent g o y := by
  unfold raiseComponent
  split
  · exact le_rfl
  · rename_i h
    by_contra! hn
    exact h (Reach.step hx hxy (by omega))

lemma raised_subH [wt : Weights] (h : SubH g) (o : Site) : SubH (raiseComponent g o) := by
  intro x
  by_cases hx : Reach g o x
  · have hu : raiseComponent g o x = 1 := if_pos hx
    have hn₁ : 1 ≤ raiseComponent g o (x+e₁) := raised_neighbor hx (by simp [Adj,e₁])
    have hn₂ : 1 ≤ raiseComponent g o (x-e₁) := raised_neighbor hx (by simp [Adj,e₁])
    have hn₃ : 1 ≤ raiseComponent g o (x+e₂) := raised_neighbor hx (by simp [Adj,e₂])
    have hn₄ : 1 ≤ raiseComponent g o (x-e₂) := raised_neighbor hx (by simp [Adj,e₂])
    apply lap_at_min <;> omega
  · have hl : raiseComponent g o x = g x := if_neg hx
    exact (h x).trans (lap_mono hl.symm (raised_ge _ _ _) (raised_ge _ _ _)
      (raised_ge _ _ _) (raised_ge _ _ _))

variable [D : Parameters]

/-- There is no restriction on the error of u beyond the stated growth. -/
theorem prescribed_lowering [wt : Weights] (hi : Irrational α) (hu : Capped u) (hg : Growth u A)
    (o : Site) (N : ℤ) (hN : 1 ≤ N) :
    ∃ v, FiniteLowering u v ∧ v o = u o - N := by
  obtain ⟨m,hm⟩ := all_levels hi ((shape_iff u).mpr hg) (subH_neg hu)
  let c := (-u) o - shift m o + N - 1
  let g := tilt (-u) m c
  let f := raiseComponent g o
  let w : Height := fun z => f z + shift m z + c
  have hw : tilt w m c = f := by ext; simp [tilt,w]; omega
  have hsub : SubH w := by
    have hf : SubH f := raised_subH (tilt_subH (subH_neg hu) m c) o
    intro z
    rw [← lap_shift m c w z]
    change 0 ≤ lap (tilt w m c) z
    rw [hw]
    exact hf z
  have ho : g o = 1-N := by unfold g tilt c; omega
  have hr : Reach g o o := Reach.start (by omega)
  have he : (-w) o = u o - N := by
    have hf : f o = 1 := if_pos hr
    simp only [Pi.neg_apply,w,hf,c]
    omega
  refine ⟨-w,⟨cap_neg hsub,?_,?_,?_⟩,he⟩
  · intro z
    have hl : g z ≤ f z := raised_ge g o z
    simp only [Pi.neg_apply,w]
    simp only [g,tilt,Pi.neg_apply] at hl
    omega
  · intro hw'
    rw [hw'] at he
    omega
  · apply (hm c o).subset
    intro z hz
    change (-w) z ≠ u z at hz
    by_contra hn
    have hf : f z = g z := if_neg hn
    simp only [Pi.neg_apply,w,hf,g,tilt] at hz
    omega

/-- The matrix sends every nonzero integer vector outside ℚ². -/
theorem irrational_image (hirr : Irrational α) (z : Site) (hz : z ≠ 0) :
    Irrational (A.1 * z.1 + A.2.1 * z.2) ∨ Irrational (A.2.1 * z.1 + A.2.2 * z.2) := by
  have hs : s z ≠ 0 := by
    by_cases h : z.2 = 0
    · have hn : z.1 ≠ 0 := fun hh => hz (Prod.ext hh h)
      simpa [s,S,h] using hn
    · exact ((hirr.mul_intCast h).intCast_add z.1).ne_zero
  have he : A.1 * z.1 + A.2.1 * z.2 = -s z/M := by
    simp [A,s,S]; ring
  have hf : A.2.1 * z.1 + A.2.2 * z.2 = α*(-s z/M) := by
    simp [A,s,S]; ring
  rw [he,hf]
  by_cases hi : Irrational (-s z/M)
  · exact Or.inl hi
  obtain ⟨q,hq⟩ := exists_rat_of_not_irrational hi
  have hn : q ≠ 0 := by
    intro hh
    rw [hh,Rat.cast_zero] at hq
    exact (div_ne_zero (neg_ne_zero.mpr hs) M_pos.ne') hq
  rw [hq]
  exact Or.inr (hirr.mul_ratCast hn)

/-- A boundary matrix with no physical height on the ordinary square lattice. -/
theorem counterexample [wt : Weights] (hi : Irrational α) :
    A ∈ frontier Γ ∧ ¬ ∃ u : Height, Growth u A ∧ Physical u := by
  refine ⟨boundary,?_⟩
  rintro ⟨u,hg,hp⟩
  obtain ⟨v,hv,_⟩ := prescribed_lowering hi hp.1 hg 0 1 le_rfl
  exact hp.2 ⟨v,hv⟩

end Square

