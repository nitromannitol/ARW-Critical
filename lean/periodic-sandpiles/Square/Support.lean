import Square.Midpoint

/-! Propagation of a supporting affine function from a lattice center. -/

noncomputable section
namespace Square
open Filter Set Topology

theorem extend_support (f : ℝ → ℝ) (p : ℝ) (hc : Continuous f)
    (h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, f 0 + p*t ≤ f t)
    (hm : ∀ s : ℝ, 0 < s → s < 1 →
         ∀ᶠ t : ℝ in 𝓝[>] 0, 2*f s ≤ f (s-t) + f (s+t)) :
    f 0 + p ≤ f 1 := by
  by_contra! he
  let d := (f 0 + p - f 1)/2
  have hd : 0 < d := by unfold d; linarith
  let g (t : ℝ) := f t - p*t + d*t^2
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hg.continuousOn
  obtain ⟨u,hu,hu'⟩ := (h₀.and (show ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo (0:ℝ) 1
     from Ioo_mem_nhdsGT zero_lt_one)).exists
  have hstart : f 0 < g s := by
    apply lt_of_lt_of_le _ (hmax (mem_Icc_of_Ioo hu'))
    unfold g
    linarith [mul_pos hd (sq_pos_of_pos hu'.1)]
  have hs₀ : 0 < s := by
    refine hs.1.lt_of_ne ?_
    intro h
    rw [← h] at hstart
    simp [g] at hstart
  have hs₁ : s < 1 := by
    refine hs.2.lt_of_ne ?_
    intro h
    rw [h] at hstart
    unfold g d at hstart
    linarith
  obtain ⟨t,ht,ht'⟩ := ((hm s hs₀ hs₁).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min s (1-s)) from
      Ioo_mem_nhdsGT (lt_min hs₀ (by linarith)))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'.2
  have hp := ht'.1
  have hl : g (s-t) ≤ g s := hmax (show s-t ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  have hr : g (s+t) ≤ g s := hmax (show s+t ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  unfold g at hl hr
  linarith only [ht,hl,hr,mul_pos hd (sq_pos_of_pos hp)]

lemma near_at_site (k : Site) (a : Point) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Active 0 (pt k + t • a) k := by
  have h (b : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, |t*b| < 1/2 := by
    have hc : Continuous (fun t : ℝ => |t*b|) := by fun_prop
    exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h a.1,h a.2] with t h₁ h₂
  exact active_base (by simpa [Near] using h₁.le) (by simpa [Near] using h₂.le)

/-- The cap is only required at maximizers over the given segment. -/
theorem support [Weights] {g : Height} (hg : Small g) {k x : Site} (hx : Active g (pt k) x)
    (l : Site) (ha : ∀ t : ℝ, 0 < t → t < 1 → ∀ z,
      Active g (pt k + t • (pt l - pt k)) z → 0 ≤ lap g z) :
    F g (pt k) + 2 * dot (pt x - pt k) (pt l - pt k) ≤ F g (pt l) := by
  let a := pt l - pt k
  let f (s : ℝ) := F g (pt k + s • a)
  have hc : Continuous f := by
    apply hg.F_cont.comp (f := fun s : ℝ => pt k + s • a)
    unfold a
    fun_prop
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f 0 + 2 * dot (pt x - pt k) a * t ≤ f t := by
    filter_upwards [near_at_site k a] with t ht
    simp only [f,zero_smul,add_zero,F]
    rw [hx.eq,(active_zero k).eq,ht.eq,term_line]
    have hl := hg.le_H (pt k + t • a) x
    rw [term_line] at hl
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at *
    linarith only [hl]
  have hm (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, 2*f s ≤ f (s-t) + f (s+t) := by
    filter_upwards [local_mid hg (ha s hs hs') a] with t ht
    simpa only [f,a,sub_eq_add_neg,add_smul,add_assoc] using ht
  have hl := extend_support f _ hc hstart hm
  simpa [f,a] using hl

theorem global_support [Weights] {g : Height} (hg : Small g) (hc : SubH g)
    {k x : Site} (hx : Active g (pt k) x) (l : Site) :
    F g (pt k) + 2 * dot (pt x - pt k) (pt l - pt k) ≤ F g (pt l) :=
  support hg hx l (fun _ _ _ z _ => hc z)

end Square

