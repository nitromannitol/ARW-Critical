import Square.Boundary

noncomputable section
namespace Square

variable [D : Parameters]

/-- The vertical component of an active slope, in the coordinates (S,Y). -/
def Up (g : Height) := ∃ k x : Site, Active g (pt k) x ∧ 0 < tang (x-k)
def Down (g : Height) := ∃ k x : Site, Active g (pt k) x ∧ tang (x-k) < 0
def tilt (g : Height) (m : Site) (c : ℤ) : Height := fun z => g z - shift m z - c
def flip (g : Height) : Height := fun z => g (-z)

variable {g : Height}

omit D in
lemma tilt_subH [wt : Weights] (h : SubH g) (m : Site) (c : ℤ) : SubH (tilt g m c) := by
  intro x
  unfold tilt
  rw [lap_shift]
  exact h x

omit D in
lemma flip_subH [wt : Weights] (h : SubH g) : @SubH wt.reverse (flip g) := by
  intro x
  have hx := h (-x)
  unfold lap flip
  rw [show wt.reverse.a x = wt.a (-x) from rfl,
    show wt.reverse.b x = wt.b (-x) from rfl]
  simp only [neg_add,sub_eq_add_neg,neg_neg]
  simp only [lap,sub_eq_add_neg] at hx
  linarith

omit D in
lemma active_tilt {k x : Site} (hx : Active g (pt k) x) (m : Site) (c : ℤ) :
    Active (tilt g m c) (pt (k+m)) x := by
  have he (z : Site) : term (tilt g m c) (pt (k+m)) z = term g (pt k) z - 2*c := by
    simp [term,tilt,dot,shift]
    ring
  intro z
  rw [he,he]
  linarith [hx z]

omit D in
lemma active_flip {k x : Site} (hx : Active g (pt k) x) :
    Active (flip g) (pt (-k)) (-x) := by
  have he (z : Site) : term (flip g) (pt (-k)) z = term g (pt k) (-z) := by
    simp [term,flip,dot,r2]
  intro z
  rw [he,he,neg_neg]
  exact hx _

lemma Down.flip_up (h : Down g) : Up (flip g) := by
  obtain ⟨k,x,hx,hx'⟩ := h
  refine ⟨-k,-x,active_flip hx,?_⟩
  rw [show -x - -k = -(x-k) by simp [sub_eq_add_neg, add_comm],tang_neg]
  linarith

lemma two_gradients [wt : Weights] (hg : Shape g) (hc : SubH g) :
    ∃ k x l y : Site, Active g (pt k) x ∧ Active g (pt l) y ∧ x-k ≠ y-l := by
  obtain ⟨x,hx⟩ := hg.small.exists_active (pt 0)
  by_contra! hn
  have upper (l : Site) : 2*(g l:ℝ) ≤ F g 0 + 2*dot (pt x) (pt l) := by
    obtain ⟨y,hy⟩ := hg.small.exists_active (pt l)
    have eq : pt y - pt l = pt x := by rw [← pt_sub,← hn 0 x l y hx hy,sub_zero]
    have hs := global_support hg.small hc hy 0
    have hl := hg.small.lower l l
    rw [eq,pt_zero] at hs
    rw [sub_self,show r2 0 = 0 by simp [r2]] at hl
    simp only [zero_sub,dot,Prod.fst_neg,Prod.snd_neg] at hs ⊢
    linarith
  obtain ⟨C,hC⟩ := hg (1/2) (by norm_num)
  obtain ⟨j,hj⟩ := high_square 1 (2*M * F g 0 + 2*C) zero_lt_one
  let l : Site := (j,0)
  have ha := upper l
  have hb := upper (-l)
  have he := (abs_le.mp (hC l)).1
  have hf := (abs_le.mp (hC (-l))).1
  simp only [pt_neg,r2_neg,s_neg,neg_sq,dot,Prod.fst_neg,Prod.snd_neg] at ha hb he hf
  have hsl : s l = j := by simp [s,S,l]
  have hrl : r2 (pt l) = (j:ℝ)^2 := by simp [r2,l]
  rw [hsl,hrl] at he hf
  linarith only [mul_le_mul_of_nonneg_left ha M_pos.le,
    mul_le_mul_of_nonneg_left hb M_pos.le,he,hf,hj]

theorem both_signs [wt : Weights] (hi : Irrational α) (hg : Shape g) (hc : SubH g) :
    ∃ m, ∀ c, Up (tilt g m c) ∧ Down (tilt g m c) := by
  have ordered (k x l y : Site) (hx : Active g (pt k) x) (hy : Active g (pt l) y)
      (h : tang (x-k) < tang (y-l)) :
      ∃ m, ∀ c, Up (tilt g m c) ∧ Down (tilt g m c) := by
    obtain ⟨m,h₁,h₂⟩ := tang_between hi _ _ h
    refine ⟨m,fun c => ⟨⟨l+m,y,active_tilt hy m c,?_⟩,⟨k+m,x,active_tilt hx m c,?_⟩⟩⟩
    · rw [← sub_sub,tang_sub]
      linarith
    · rw [← sub_sub,tang_sub]
      linarith
  obtain ⟨k,x,l,y,hx,hy,he⟩ := two_gradients hg hc
  rcases (ne_iff_lt_or_gt.mp ((tang_inj hi).ne he)) with h | h
  · exact ordered k x l y hx hy h
  · exact ordered l y k x hy hx h

lemma arbitrarily_high [wt : Weights] (hg : Small g) (hc : SubH g) (hup : Up g) (C T : ℝ) :
    ∃ k : Site, |s k| ≤ 1 ∧ T < k.2 ∧ C < F g (pt k) := by
  obtain ⟨b,x,hx,ht⟩ := hup
  let p := x-b
  let c := F g (pt b) - 2 * dot (pt p) (pt b)
  have hd : 0 < 2*tang p := mul_pos (by norm_num) ht
  obtain ⟨j,hj⟩ := exists_int_gt (max T ((C-c+2*|(p.1:ℝ)|) / (2*tang p)))
  obtain ⟨hj₁,hj₂⟩ := max_lt_iff.mp hj
  have hh := (div_lt_iff₀ hd).mp hj₂
  let k := center j 0
  have hk : |s k| ≤ 1 := center_strip _
  have hs := global_support hg hc hx k
  rw [← pt_sub,show pt (x-b) = pt p from rfl] at hs
  have he : dot (pt p) (pt k - pt b) = tang p * j + p.1 * s k - dot (pt p) (pt b) := by
    rw [show dot (pt p) (pt k-pt b) = dot (pt p) (pt k) - dot (pt p) (pt b)
       by simp [dot]; ring, dot_s p (pt k)]
    rfl
  rw [he] at hs
  have hl : -(p.1:ℝ)*s k ≤ |(p.1:ℝ)| := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul,abs_neg]
    simpa using mul_le_mul_of_nonneg_left hk (abs_nonneg (p.1:ℝ))
  refine ⟨k,hk,hj₁,?_⟩
  unfold c at hh
  linarith only [hh,hl,hs]

end Square

