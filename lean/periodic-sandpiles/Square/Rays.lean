import Square.Sides

/-! Extend a segment through k to a distant lattice point on the other side. -/

noncomputable section
namespace Square

variable {g v : Height} {o k l : Site} {d T : ℝ}

def extend (k l : Site) (j : ℤ) : Site :=
  (k.1+j*(k.1-l.1), k.2+j*(k.2-l.2))

lemma extend_Y (k l : Site) (j : ℤ) :
    ((extend k l j).2:ℝ) = (k.2:ℝ)+j*((k.2:ℝ)-l.2) := by simp [extend]

variable [D : Parameters]

lemma extend_s (k l : Site) (j : ℤ) :
    s (extend k l j) = s k + j*(s k-s l) := by simp [s,S,extend]; ring

omit D in
lemma extend_dot (p : Point) (k l : Site) (j : ℤ) :
    dot p (pt (extend k l j) - pt k) = -(j:ℝ)*dot p (pt l - pt k) := by
  simp [extend,dot]; ring

lemma choose_lower (T : ℝ) (hd : d = 1 ∨ d = -1) :
    ∃ l : Site, Cone T (pt l) ∧ 200 < σ*(l.2:ℝ) ∧
        5/2 ≤ d*s l ∧ d*s l ≤ 7/2 := by
  obtain ⟨j,hj⟩ := exists_int_gt (max T (200/σ))
  obtain ⟨hj₁,hj₂⟩ := max_lt_iff.mp hj
  have hj₃ := (div_lt_iff₀ σ_pos).mp hj₂
  let l := center j (3*d)
  have h := abs_le.mp (center_S j (3*d))
  change -(1/2) ≤ s l - 3*d ∧ s l - 3*d ≤ 1/2 at h
  refine ⟨l,⟨hj₁.le,?_⟩,(by rw [mul_comm]; exact hj₃),?_,?_⟩
  · change 20 * |s l| ≤ σ*(j:ℝ)
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 20), ← abs_mul, abs_le]
    rcases hd with rfl | rfl <;> constructor <;> linarith [h.1,h.2]
  · rcases hd with rfl | rfl <;> linarith [h.1,h.2]
  · rcases hd with rfl | rfl <;> linarith [h.1,h.2]

lemma extend_bounds {j : ℤ} (hd : d = 1 ∨ d = -1)
    (hl : 5/2 ≤ d*s l ∧ d*s l ≤ 7/2)
    (hk : |s k| ≤ 1) (hj : 2 < (j:ℝ)) :
    d*s (extend k l j) < 0 ∧ (j:ℝ) ≤ |s (extend k l j)| ∧
    |s (extend k l j)| ≤ 6*(j:ℝ) := by
  have hk' : |d*s k| ≤ 1 := by
    rw [abs_mul]
    rcases hd with rfl | rfl <;> simpa
  obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk'
  have h₁ := mul_le_mul_of_nonneg_left
    (show d*s k - d*s l ≤ -3/2 by linarith [hl.1]) (show 0 ≤ (j:ℝ) by linarith)
  have h₂ := mul_le_mul_of_nonneg_left
    (show -(9/2) ≤ d*s k - d*s l by linarith [hl.2]) (show 0 ≤ (j:ℝ) by linarith)
  have hu : d*s (extend k l j) ≤ -(j:ℝ) := by rw [extend_s]; linarith
  have hn : -(6*(j:ℝ)) ≤ d*s (extend k l j) := by rw [extend_s]; linarith
  have he : |s (extend k l j)| = -(d*s (extend k l j)) := by
    rw [← abs_of_nonpos (show d*s (extend k l j) ≤ 0 by linarith),abs_mul]
    rcases hd with rfl | rfl <;> simp
  rw [he]
  exact ⟨by linarith,by linarith,by linarith⟩

lemma across (hd : d = 1 ∨ d = -1) (hc : Cone T (pt l))
    (h₁ : 200 < σ*(l.2:ℝ)) (h₂ : 5/2 ≤ d*s l ∧ d*s l ≤ 7/2)
    (hs : |s k| ≤ 1) (hk : 2*(l.2:ℝ) < k.2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ σ/32 ∧ ∀ B : ℝ, ∃ j : ℤ, 0 < (j:ℝ) ∧
      Cone T (pt (extend k l j)) ∧ d*s (extend k l j) < 0 ∧
      72*δ*((extend k l j).2:ℝ)^2 ≤ s (extend k l j)^2 ∧
      B < s (extend k l j)^2 := by
  have hp := σ_pos
  have hl : 0 < (l.2:ℝ) := pos_of_mul_pos_right (by linarith : 0 < σ*(l.2:ℝ)) hp.le
  let L := 2*(k.2:ℝ)
  have hL : 0 < L := by unfold L; linarith
  let δ := min (σ/32) (1/(72*L^2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,min_le_left ..,fun B => ?_⟩
  obtain ⟨j,hj⟩ := exists_int_gt (max 2 B)
  obtain ⟨hj₁,hj₂⟩ := max_lt_iff.mp hj
  obtain ⟨hsgn,hmin,hmax⟩ := extend_bounds hd h₂ hs hj₁
  have hjp : (0:ℝ) < j := by linarith
  have hkl : 2*(σ*(l.2:ℝ)) < σ*(k.2:ℝ) := by
    linarith only [mul_lt_mul_of_pos_left hk hp]
  have hlo : (k.2:ℝ) ≤ (extend k l j).2 := by
    rw [extend_Y]
    exact le_add_of_nonneg_right (mul_nonneg hjp.le (by linarith))
  have hlo' : σ*(k.2:ℝ) + (j:ℝ)*200 ≤ σ*((extend k l j).2:ℝ) := by
    rw [extend_Y]
    linarith only [mul_le_mul_of_nonneg_left
      (show 200 ≤ σ*(k.2:ℝ) - σ*(l.2:ℝ) by linarith) hjp.le]
  have hup : ((extend k l j).2:ℝ) ≤ L*j := by
    rw [extend_Y]
    unfold L
    nlinarith
  have ht : T ≤ (l.2:ℝ) := hc.1
  have hsq : (j:ℝ)^2 ≤ s (extend k l j)^2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by linarith : (0:ℝ)<j)]; exact hmin)
  refine ⟨j,by linarith,⟨?_,?_⟩,hsgn,?_,?_⟩
  · change T ≤ ((extend k l j).2:ℝ)
    linarith
  · change 20 * |s (extend k l j)| ≤ σ*((extend k l j).2:ℝ)
    linarith
  · have he := pow_le_pow_left₀ (by linarith) hup 2
    have hf : 72*δ*(L*(j:ℝ))^2 ≤ (j:ℝ)^2 := by
      have he' : δ * (72*L^2) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (min_le_right ..)
      linarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg (j:ℝ))]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 72*δ)).trans (hf.trans hsq)
  · nlinarith

lemma Piece.bounded [wt : Weights] (h : Piece g v o d) (hg : Shape g) (hd : d = 1 ∨ d = -1) :
    ∃ C T : ℝ, ∀ k : Site, |s k| ≤ 1 → T < k.2 → F v (pt k) ≤ C := by
  obtain ⟨t,ht⟩ := h.localized hg
  obtain ⟨l,hl,h₁,h₂⟩ := choose_lower t hd
  have hv := h.dom.small hg
  refine ⟨F v (pt l),2*(l.2:ℝ),fun k hs hk => ?_⟩
  have kcone : Cone t (pt k) := by
    have hh : t ≤ (l.2:ℝ) := hl.1
    change t ≤ (k.2:ℝ) ∧ 20*|s k| ≤ σ*(k.2:ℝ)
    have hp := σ_pos
    have hpos := pos_of_mul_pos_right (by linarith : 0 < σ*(l.2:ℝ)) hp.le
    constructor <;> linarith [mul_lt_mul_of_pos_left hk hp]
  obtain ⟨δ,hδ,hu,hj⟩ := across hd hl h₁ h₂ hs hk
  obtain ⟨B,hB⟩ := h.away hg ht hδ hu
  obtain ⟨j,hp,hc,hsg,hr,hy⟩ := hj B
  have hz := hB _ hc hsg hr hy
  obtain ⟨x,hx⟩ := hv.exists_active (pt k)
  have top := cone_support hv (h.localCap ht) kcone hx hc
  have bot := cone_support hv (h.localCap ht) kcone hx hl
  rw [extend_dot] at top
  by_contra! hbad
  have hlo := hv.F_nonneg (fun u => (h.dom u).1) l
  have hneg : dot (pt x-pt k) (pt l-pt k) < 0 := by linarith
  linarith only [top,hz,hlo,hbad,mul_neg_of_pos_of_neg hp hneg]

end Square

