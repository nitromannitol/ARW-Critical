import Square.Support
import Square.Admission

/-! Exclusion of positive definite uplifts and topological boundary membership. -/

noncomputable section
namespace Square

variable [D : Parameters]

def uplift (δ : ℝ) : Sym := (A.1+δ,A.2.1,A.2.2+δ)

lemma uplift_Q (δ : ℝ) (x : Site) :
    2*M * Q (uplift δ) x = -s x ^2 + M*δ*r2 (pt x) := by
  rw [← Q_A]
  simp [uplift,Q,r2]
  ring

def center (j : ℤ) (a : ℝ) : Site := (round (a - α*j), j)

@[simp] lemma center_Y (j : ℤ) (a : ℝ) : (center j a).2 = j := rfl

lemma center_S (j : ℤ) (a : ℝ) : |s (center j a) - a| ≤ 1/2 := by
  simp [s,S,center]
  rw [show (round (a-α*j):ℝ) + α*j - a = -(a-α*j-round (a-α*j)) by ring,abs_neg]
  simpa using abs_sub_round (a - α*j)

lemma center_strip (j : ℤ) : |s (center j 0)| ≤ 1 := by
  have h := center_S j 0
  rw [sub_zero] at h
  linarith

lemma s_sq (x : Site) : s x ^ 2 ≤ K*r2 (pt x) := S_sq _

lemma diff_sq (x k : Site) (hk : |s k| ≤ 1) :
    s x ^2 ≤ (M-σ)*r2 (pt x - pt k) + (1 + 1/σ) := by
  have hp := σ_pos
  have h := S_sq (pt x - pt k)
  rw [S_sub] at h
  change (s x - s k)^2 ≤ _ at h
  have he : s x ^2 ≤ (1+σ)*(s x - s k)^2 + (1+1/σ)*s k^2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_add,← mul_assoc σ (1+1/σ),mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [sq_nonneg (σ*(s x - s k) - s k)]
  have hu : s k ^2 ≤ (1:ℝ)^2 := sq_le_sq.mpr (by simpa using hk)
  linarith only [he,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+σ),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+1/σ),
    mul_le_mul_of_nonneg_right σ_gap (r2_nn (pt x-pt k))]

omit D in
lemma norm_triangle (x k : Point) : r2 k ≤ 2*(r2 x + r2 (x-k)) := by
  simp [r2]
  linarith [sq_nonneg (2*x.1-k.1),sq_nonneg (2*x.2-k.2)]

omit D in
lemma norm_Y (x : Site) : (x.2:ℝ)^2 ≤ r2 (pt x) := by
  simp [r2]
  exact sq_nonneg _

omit D in
lemma high_square (δ B : ℝ) (hd : 0 < δ) :
    ∃ j : ℤ, B < δ*(j:ℝ)^2 := by
  obtain ⟨j,hj⟩ := exists_int_gt (B/δ+1)
  refine ⟨j,?_⟩
  rw [mul_comm,← div_lt_iff₀ hd]
  nlinarith [sq_nonneg ((j:ℝ)-1/2)]

omit D in
lemma support_opposite [wt : Weights] {g : Height} (hg : Small g) (hc : SubH g) (k : Site) :
    2*F g 0 ≤ F g (pt k) + F g (pt (-k)) := by
  obtain ⟨x,hx⟩ := hg.exists_active (pt 0)
  have h₁ := global_support hg hc hx k
  have h₂ := global_support hg hc hx (-k)
  simp only [pt_zero,sub_zero,pt_neg,dot,Prod.fst_neg,Prod.snd_neg] at *
  linarith

lemma excluded [wt : Weights] (δ : ℝ) (hd : 0 < δ) : uplift δ ∉ Γ := by
  rintro ⟨u,hc,h⟩
  obtain ⟨C,hC⟩ := (growth_iff u _).mp h (δ/4) (by positivity)
  let g := -u
  have hp := M_pos
  let d := min σ (M*δ/2)
  have hdp : 0 < d := lt_min σ_pos (by positivity)
  have upper (x : Site) : 2*M * (g x:ℝ) ≤ s x ^2 - d*r2 (pt x) + 2*M*C := by
    simp only [g,Pi.neg_apply,Int.cast_neg]
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (hC x)).1 hp.le
    linarith only [he,uplift_Q δ x,mul_le_mul_of_nonneg_right
      (min_le_right σ (M*δ/2)) (r2_nn (pt x))]
  have hg : Small g := by
    refine small_of_gap K_lt (C := 2*M*C) (fun x => ?_)
    linarith only [s_sq x,upper x,mul_nonneg hdp.le (r2_nn (pt x))]
  let B := 2*M*C + (1 + 1/σ)
  have bound (k : Site) (hk : |s k| ≤ 1) :
      M * F g (pt k) ≤ B - d/2 * r2 (pt k) := by
    obtain ⟨x,hx⟩ := hg.exists_active (pt k)
    rw [active_at_site k hx]
    have hd₂ := mul_le_mul_of_nonneg_left (norm_triangle (pt x) (pt k)) hdp.le
    have hd₃ := mul_le_mul_of_nonneg_right (show d ≤ σ from min_le_left ..)
      (r2_nn (pt x - pt k))
    unfold B
    linarith only [upper x,diff_sq x k hk,hd₂,hd₃]
  obtain ⟨j,hj⟩ := high_square d (2*B - 2*M*F g 0) hdp
  let k := center j 0
  have hk : |s k| ≤ 1 := center_strip _
  have hm := bound (-k) (by simpa using hk)
  rw [pt_neg,r2_neg] at hm
  have hn : d*(j:ℝ)^2 ≤ d*r2 (pt k) := mul_le_mul_of_nonneg_left (norm_Y k) hdp.le
  have hpair := support_opposite hg (subH_neg hc) k
  rw [pt_neg] at hpair
  linarith only [mul_le_mul_of_nonneg_left hpair hp.le,hm,bound k hk,hn,hj]

theorem boundary [wt : Weights] : A ∈ frontier Γ := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure admitted,Metric.mem_closure_iff.mpr ?_⟩
  intro ε hε
  let δ := min (ε/2) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have hl : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨uplift δ,excluded δ hd,?_⟩
  simp [uplift,Prod.dist_eq,Real.dist_eq,abs_of_pos hd,hl,hε]

end Square

