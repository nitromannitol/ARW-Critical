import Square.Slopes
import Square.Rays

/-! After tilting, no nonpositive component can be infinite. -/

noncomputable section
namespace Square
variable {g u v : Height} {o x : Site}

lemma transform_comparison (hg : Small g) (hu : Small u) (hv : Small v)
    (h : ∀ x, g x ≤ max (u x) (v x)) (k : Site) :
    F g (pt k) ≤ max (F u (pt k)) (F v (pt k)) := by
  obtain ⟨x,hx⟩ := hg.exists_active (pt k)
  rw [active_at_site k hx]
  rcases le_max_iff.mp (h x) with h | h
  · have he : (g x:ℝ) ≤ u x := by exact_mod_cast h
    exact le_max_of_le_left (by linarith [hu.lower k x])
  · have he : (g x:ℝ) ≤ v x := by exact_mod_cast h
    exact le_max_of_le_right (by linarith [hv.lower k x])

variable [D : Parameters]

theorem no_high [wt : Weights] (h : Shape g) (hc : SubH g) (hu : Up g) : ¬High g o := by
  intro hh
  obtain ⟨u,v,h₁,h₂,he⟩ := split_path hc hh
  obtain ⟨A,T,hA⟩ := h₁.bounded h (Or.inl rfl)
  obtain ⟨B,U,hB⟩ := h₂.bounded h (Or.inr rfl)
  obtain ⟨k,hs,hk,hg⟩ := arbitrarily_high h.small hc hu (max A B) (max T U)
  have hl := transform_comparison h.small (h₁.dom.small h) (h₂.dom.small h) he k
  obtain ⟨ht,hu⟩ := max_lt_iff.mp hk
  exact (not_lt_of_ge (hl.trans (max_le_max (hA k hs ht) (hB k hs hu)))) hg

omit D in
lemma Reach.flip_path (h : Reach g o x) : Reach (flip g) (-o) (-x) := by
  induction h with
  | start h => exact Reach.start (by simpa [flip])
  | step _ he hz ih =>
    exact Reach.step ih (by simp only [Adj,Prod.fst_neg,Prod.snd_neg]; unfold Adj at he; omega)
      (by simpa [flip])

theorem bounded_Y [wt : Weights] (h : Shape g) (hc : SubH g) (hu : Up g) (hd : Down g) (o : Site) :
    ∃ M : ℝ, ∀ x, Reach g o x → (x.2:ℝ)^2 ≤ M := by
  have h₁ := no_high (o := o) h hc hu
  have h₂ := no_high (wt := wt.reverse) (o := -o) (g := flip g) h.flip (flip_subH hc) hd.flip_up
  unfold High at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨i,hi⟩ := h₁
  obtain ⟨j,hj⟩ := h₂
  refine ⟨max ((i:ℝ)^2) ((j:ℝ)^2),fun x hx => ?_⟩
  have ht : (x.2:ℝ) ≤ i := by exact_mod_cast hi x hx
  have hb : -(x.2:ℝ) ≤ j := by
    have hm := hj _ hx.flip_path
    simp only [Prod.snd_neg] at hm
    exact_mod_cast hm
  rcases le_total 0 (x.2:ℝ) with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ h ht 2)
  · exact le_max_of_le_right (by simpa using pow_le_pow_left₀ (neg_nonneg.mpr h) hb 2)

theorem component_finite [wt : Weights] (h : Shape g) (hc : SubH g) (hu : Up g) (hd : Down g) (o : Site) :
    {x | Reach g o x}.Finite := by
  obtain ⟨M,hM⟩ := bounded_Y h hc hu hd o
  obtain ⟨C,hC⟩ := h.zero_bound (δ := 1) zero_lt_one le_rfl
  apply (finite_ball (2*K*(2*M+C))).subset
  intro x hx
  change Reach g o x at hx
  change r2 (pt x) ≤ _
  have hupper : r2 (pt x) ≤ 2*K*(s x ^ 2 + (x.2:ℝ)^2) := r2_upper (pt x)
  exact hupper.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hM x hx,hC x hx.le]) (by have := K_pos; positivity))

theorem all_levels [wt : Weights] (hi : Irrational α) (h : Shape g) (hc : SubH g) :
    ∃ m : Site, ∀ c : ℤ, ∀ o : Site, {x | Reach (tilt g m c) o x}.Finite := by
  obtain ⟨m,hm⟩ := both_signs hi h hc
  exact ⟨m,fun c => component_finite (h.tilt m c) (tilt_subH hc m c)
    (hm c).1 (hm c).2⟩

end Square

