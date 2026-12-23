import Square.Contact

noncomputable section
namespace Square
open Filter Topology

variable {x : Site} {y : Point} {g : Height} {r s : ℤ}

lemma step₁ (g : Height) (y : Point) (x : Site) (hr : AxisSign r) :
    term g y (x+(r,0)) - term g y x =
    2 * ((g (x+(r,0)) - g x : ℤ) : ℝ) - 1 - 2 * r * ((x.1:ℝ)-y.1) := by
  simp [term,dot,r2]
  linear_combination - hr.sq

lemma step₂ (g : Height) (y : Point) (x : Site) (hs : AxisSign s) :
    term g y (x+(0,s)) - term g y x =
    2 * ((g (x+(0,s)) - g x : ℤ) : ℝ) - 1 - 2 * s * ((x.2:ℝ)-y.2) := by
  simp [term,dot,r2]
  linear_combination - hs.sq

/-- Choose the maximizing site so that neither backward move is active. -/
lemma extreme (hg : Small g) (y : Point) (hr : AxisSign r) (hs : AxisSign s) :
    ∃ x, Active g y x ∧
      Bounds x.1 y.1 r (g (x+(r,0)) - g x) (g (x+(-r,0)) - g x) ∧
      Bounds x.2 y.2 s (g (x+(0,s)) - g x) (g (x+(0,-s)) - g x) := by
  obtain ⟨A,hA⟩ := hg.active_fin y
  obtain ⟨z,hz⟩ := hg.exists_active y
  obtain ⟨x,hx,hmin⟩ := A.exists_min_image (shift (r,s)) ⟨z,(hA _).mpr hz⟩
  have ha := (hA _).mp hx
  have hp (p : Site) (h : shift (r,s) p < shift (r,s) x) :
      term g y p < term g y x := by
    refine (ha p).lt_of_ne ?_
    intro eq
    have hact : Active g y p := fun w => (ha w).trans_eq eq.symm
    exact (not_lt_of_ge (hmin _ ((hA _).mpr hact))) h
  have h₁ := hp (x+(-r,0)) (by rcases hr with rfl | rfl <;> simp [shift]; omega)
  have h₂ := hp (x+(0,-s)) (by rcases hs with rfl | rfl <;> simp [shift]; omega)
  have hs₁ := step₁ g y x (r := -r) (by rcases hr with rfl | rfl <;> simp [AxisSign])
  have hs₂ := step₂ g y x (s := -s) (by rcases hs with rfl | rfl <;> simp [AxisSign])
  rw [Int.cast_neg] at hs₁ hs₂
  refine ⟨x,ha,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [ha (x+(r,0)), step₁ g y x hr]
  · linarith only [hs₁,h₁]
  · linarith only [ha (x+(0,s)), step₂ g y x hs]
  · linarith only [hs₂,h₂]

lemma lap_by_axes [wt : Weights] (g : Height) (x : Site) (hr : AxisSign r) (hs : AxisSign s) :
    lap g x = wt.a x * (g (x+(r,0)) - g x + (g (x+(-r,0)) - g x)) +
              wt.b x * (g (x+(0,s)) - g x + (g (x+(0,-s)) - g x)) := by
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;>
    simp [lap, e₁, e₂, sub_eq_add_neg] <;> ring

lemma term_line (g : Height) (y a : Point) (t : ℝ) (x : Site) :
    term g (y + t • a) x = term g y x + 2*t*dot (pt x) a := by
  simp [term,dot]
  ring

/-- The sum of changes of the two affine terms beats the corresponding
sum for the nearest lattice sites, including a simultaneous crossing. -/
lemma mid_bounds (hg : Small g) (ha : Active g y x) (a : Point)
    (k j : Site) (hk : Near y.1 k.1) (hk' : Near y.2 k.2)
    (h₁ : term g y (x+(j.1-k.1,0)) = term g y x)
    (h₂ : term g y (x+(0,j.2-k.2)) = term g y x)
    (hj : Near y.1 j.1) (hj' : Near y.2 j.2)
    (t : ℝ) (hl : Near (y.1-t*a.1) j.1) (hl' : Near (y.2-t*a.2) k.2)
    (hu : Near (y.1+t*a.1) k.1) (hu' : Near (y.2+t*a.2) j.2) :
    2 * F g y ≤ F g (y+(-t) • a) + F g (y+t • a) := by
  have hL := hg.le_H (y + (-t) • a) (x+(j.1-k.1,0))
  have hR := hg.le_H (y + t • a) (x+(0,j.2-k.2))
  have l : Active 0 (y+(-t) • a) (j.1,k.2) := active_base
    (by simpa [sub_eq_add_neg] using hl) (by simpa [sub_eq_add_neg] using hl')
  have u : Active 0 (y+t • a) (k.1,j.2) := active_base
    (by simpa using hu) (by simpa using hu')
  have l0 : Active 0 y (j.1,k.2) := active_base hj hk'
  have u0 : Active 0 y (k.1,j.2) := active_base hk hj'
  rw [term_line,h₁] at hL
  rw [term_line,h₂] at hR
  unfold F
  rw [ha.eq,l.eq,u.eq,term_line,term_line,← l0.eq,← u0.eq]
  have hdot : dot (pt (x+(0,j.2-k.2))) a - dot (pt (x+(j.1-k.1,0))) a =
      dot (pt (k.1,j.2)) a - dot (pt (j.1,k.2)) a := by simp [dot]; ring
  linarith only [hL,hR,congrArg (fun b => t*b) hdot]

lemma local_mid [wt : Weights] (hg : Small g) (hc : ∀ x, Active g y x → 0 ≤ lap g x) (a : Point) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * F g y ≤ F g (y+(-t) • a) + F g (y+t • a) := by
  obtain ⟨r, hr, hr'⟩ := step_sign (-a.1)
  obtain ⟨s, hs, hs'⟩ := step_sign a.2
  obtain ⟨x, ha, h₁, h₂⟩ := extreme hg y hr hs
  have he := hc _ ha
  rw [lap_by_axes g x hr hs] at he
  have eq₁ := h₁.sum.eq_or_lt.resolve_right (fun h =>
    (not_lt_of_ge he) (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (wt.ha _) h)
      (mul_nonpos_of_nonneg_of_nonpos (wt.hb _).le h₂.sum)))
  have eq₂ := h₂.sum.eq_or_lt.resolve_right (fun h =>
    (not_lt_of_ge he) (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (wt.ha _).le h₁.sum)
      (mul_neg_of_pos_of_neg (wt.hb _) h)))
  obtain ⟨k₁,j₁,hk₁,hj₁,he₁,hn₁⟩ := axis_rule hr hr' h₁ eq₁
  obtain ⟨k₂,j₂,hk₂,hj₂,he₂,hn₂⟩ := axis_rule hs hs' h₂ eq₂
  have hc₁ : term g y (x+(j₁-k₁,0)) = term g y x := by
    rcases he₁ with rfl | ⟨rfl,he₁⟩
    · simp [show ((0,0) : Site) = 0 from rfl]
    · rw [add_sub_cancel_left]
      linarith only [step₁ g y x hr, he₁]
  have hc₂ : term g y (x+(0,j₂-k₂)) = term g y x := by
    rcases he₂ with rfl | ⟨rfl,he₂⟩
    · simp [show ((0,0) : Site) = 0 from rfl]
    · rw [add_sub_cancel_left]
      linarith only [step₂ g y x hs, he₂]
  filter_upwards [hn₁,hn₂] with t ht₁ ht₂
  exact mid_bounds hg ha a (k₁,k₂) (j₁,j₂) hk₁ hk₂ hc₁ hc₂ hj₁ hj₂ t
    (by simpa [sub_eq_add_neg] using ht₁.2) ht₂.1
    (by simpa using ht₁.1) ht₂.2

end Square

