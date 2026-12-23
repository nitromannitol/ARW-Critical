import Square.Cone

/-! Uniform control on the side away from the retained positive sites. -/

noncomputable section
namespace Square
variable [D : Parameters] {g v : Height} {o k : Site} {δ T d : ℝ}

lemma Shape.zero_bound (hg : Shape g) (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ C : ℝ, ∀ a, g a ≤ 0 → s a ^ 2 ≤ δ * (a.2:ℝ)^2 + C := by
  obtain ⟨C,hC⟩ := hg.bound (δ/2) (by positivity)
  refine ⟨2*C,fun a ha => ?_⟩
  have ht : (g a:ℝ) ≤ 0 := by exact_mod_cast ha
  linarith only [mul_nonpos_of_nonneg_of_nonpos M_pos.le ht,
    (abs_le.mp (hC a)).1,mul_le_mul_of_nonneg_right hu (sq_nonneg (s a))]

omit D in
lemma side_mul {X Y Z : ℝ} (h : d * Y < 0) (h' : 0 ≤ d * (X-Z)) :
    Y * X ≤ Y * Z := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have hy : 0 ≤ Y := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hd.le hn.le)) h
    have hx : X ≤ Z := by
      by_contra! hn
      exact (not_lt_of_ge h') (mul_neg_of_neg_of_pos hd (sub_pos.mpr hn))
    exact mul_le_mul_of_nonneg_left hx hy
  · subst d; simp at h
  · have hy : Y ≤ 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hd.le hn.le)) h
    have hx : Z ≤ X := by
      by_contra! hn
      exact (not_lt_of_ge h') (mul_neg_of_pos_of_neg hd (sub_neg.mpr hn))
    exact mul_le_mul_of_nonpos_left hx hy

lemma side_estimate {X Y Z u t C : ℝ} (hδ : 0 < δ) (hu : δ ≤ σ/32)
    (h₁ : Y*X ≤ Y*Z) (h₂ : Z^2 ≤ δ*u^2+C) (h₃ : 72*δ*t^2 ≤ Y^2) :
    X^2 + δ*(X^2+u^2) - ((1+σ)*(X-Y)^2+σ*(u-t)^2) ≤ 8*C-Y^2/4 := by
  have hp := σ_pos
  have hσ : (1+σ)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity) (by linarith [σ_le]) 2
  have he : 9*δ*u^2 ≤ 18*δ*((u-t)^2+t^2) := by
    linarith only [mul_nonneg hδ.le (sq_nonneg (u-2*t))]
  have hxy : 2*(1+σ)*Y*X ≤ Y^2/2 + 8*Z^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+σ),
      sq_nonneg (2*(1+σ)*Z-Y),mul_le_mul_of_nonneg_right hσ (sq_nonneg Z)]
  linarith only [he,hxy,h₂,h₃,mul_nonneg hp.le (sq_nonneg Y),
    mul_le_mul_of_nonneg_right (show δ ≤ σ by linarith) (sq_nonneg X),
    mul_le_mul_of_nonneg_right (show 18*δ ≤ σ by linarith) (sq_nonneg (u-t))]

lemma Piece.away [wt : Weights] (h : Piece g v o d) (hg : Shape g) (ht : Localized o v T)
    (hδ : 0 < δ) (hu : δ ≤ σ/32) :
    ∃ B : ℝ, ∀ k : Site, Cone T (pt k) → d*s k < 0 →
      72*δ*(k.2:ℝ)^2 ≤ s k ^ 2 → B < s k ^ 2 → F v (pt k) ≤ 0 := by
  obtain ⟨C,hC⟩ := hg.zero_bound hδ (by linarith [σ_le])
  obtain ⟨E,hE⟩ := h.dom.upper hg δ hδ
  refine ⟨32*C+4*E,fun k hk hsign hratio hbig => ?_⟩
  obtain ⟨x,hx⟩ := (h.dom.small hg).exists_active (pt k)
  rw [active_at_site k hx]
  by_cases hp : 0 < v x
  · obtain ⟨a,ha,ha',ha''⟩ := h.side x (ht _ hk x hx) hp
    have hz := hC a ha
    rw [ha'] at hz
    have he := side_estimate hδ hu (side_mul hsign ha'') hz hratio
    have hdist := distance_cost x (pt k)
    change (1+σ)*(s x-s k)^2+σ*((x.2:ℝ)-k.2)^2 ≤ _ at hdist
    apply (mul_le_mul_iff_right₀ M_pos).mp
    linarith only [hE x,hdist,he,hbig]
  · have hn : (v x:ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hp)
    linarith [r2_nn (pt x-pt k)]

end Square

