/-
`R07_shift`: eq:shift, the two increasing limits agree.
-/
import D4.Pieces.Removal
import D4.Pieces.Heat
import D4.Pieces.Scales
import D4.Proofs.Shared.SourceFacts

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem R07_shift_holds (h1 : H01_finitePoints) (h2 : H02_finiteContinuous)
    (h3 : H03_comparison) (h5 : H05_exists) (h6 : H06_stable) (h13 : S13_pinnedGrowth) :
    R07_shift := by
  intro χ hχ J Jlim hJ Jinf hJinf hlim Ω _ P _ X F D hin _ hgood hmon A _ v z hv hz T _
  have hle : ∀ x, Jlim x ≤ Jinf := fun x => hJ.lim_monotone.ge_of_tendsto hlim x
  have h0 : ∀ x, 0 ≤ Jlim x := by
    intro x
    have h := (hJ.lim_uniform |x|).tendsto_at (show x ∈ Set.Icc (-|x|) |x| from
      ⟨neg_abs_le x, le_abs_self x⟩)
    exact ge_of_tendsto' h fun k => hJ.nonneg (2 ^ k) Nat.one_le_two_pow x
  have hlaw : ∀ (f : E4 → ℝ),
      lawSource ((A : ℝ) + Real.log Jinf / 2) f
        = fun y w => Real.exp (2 * ((A : ℝ) + f y - w)) * Jinf := by
    intro f
    funext y w
    have he : 2 * ((A : ℝ) + Real.log Jinf / 2 + f y - w)
        = 2 * ((A : ℝ) + f y - w) + Real.log Jinf := by ring
    rw [lawSource, he, Real.exp_add, Real.exp_log hJinf]
  have hvs : ∀ᵐ ω ∂P, ∀ b : ℕ, 1 ≤ b →
      Solves (D b ω) (cutSource Jlim b A fun x => F x ω) (v b ω) := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [(hv b hb).2] with ω h _
      exact h
    · exact ae_of_all _ fun ω h => absurd h hb
  have hzs : ∀ᵐ ω ∂P, ∀ b : ℕ, 1 ≤ b →
      Solves (D b ω) (lawSource ((A : ℝ) + Real.log Jinf / 2) fun x => F x ω) (z b ω) := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [(hz b hb).2] with ω h _
      exact h
    · exact ae_of_all _ fun ω h => absurd h hb
  filter_upwards [hgood, hmon, h13 χ hχ Ω P X F hin, hvs, hzs] with ω hg hm hF hsv hsz
  obtain ⟨C, hFC⟩ := hF
  set f : E4 → ℝ := fun x => F x ω with hf
  have hfc : Continuous f := hin.pinned.continuous ω
  set gl : E4 → ℝ → ℝ := lawSource ((A : ℝ) + Real.log Jinf / 2) f with hgl
  set g : ℕ → E4 → ℝ → ℝ := fun b => cutSource Jlim b A f with hgdef
  have hsl : IsSource gl := by
    have := isSource_exp_mul (fun _ => Jinf) continuous_const monotone_const
      (fun _ => hJinf.le) Jinf (fun _ => le_rfl) f hfc C hFC A 0
    rw [hgl, hlaw]
    exact this
  have hs : ∀ b : ℕ, IsSource (g b) := fun b =>
    isSource_exp_mul Jlim hJ.lim_continuous hJ.lim_monotone h0 Jinf hle f hfc C hFC A b
  have hcmp : ∀ (b : ℕ) y w, g b y w ≤ gl y w := by
    intro b y w
    rw [hgl, hlaw]
    exact mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le
  have hae : ∀ᵐ x : E4, ∀ b : ℕ, 1 ≤ b → FinitePot (D b ω) x := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [(h1 _ (hg b hb)).1] with x hx _
      exact hx
    · exact ae_of_all _ fun x h => absurd h hb
  filter_upwards [hae] with x hx
  refine le_antisymm (iSup_mono fun b => ?_) (iSup_le fun n => ?_)
  · have hb : 1 ≤ b + 1 := by omega
    have h := h3 _ _ (hg _ hb) (hg _ hb) le_rfl (g (b + 1)) gl (hs _) hsl 0 le_rfl
      (fun y w _ => by rw [add_zero]; exact hcmp _ y w) T (v (b + 1) ω) (z (b + 1) ω)
      ((solves_iff_upTo _ _ _).1 (hsv _ hb) T) ((solves_iff_upTo _ _ _).1 (hsz _ hb) T)
      T le_rfl x (hx _ hb)
    simpa using h
  · have hb0 : 1 ≤ n + 1 := by omega
    set μ : Measure E4 := D (n + 1) ω with hμ
    have hμg : GoodMeasure μ := hg _ hb0
    have hex : ∀ j : ℕ, ∃ u : ℝ → E4 → ℝ≥0∞, Solves μ (g (n + 1 + j)) u := fun j =>
      h5 μ hμg _ (hs _)
    choose u hu using hex
    have hbound : ∃ (C' : ℝ) (k : ℕ), ∀ (j : ℕ) y w, 0 ≤ w →
        g (n + 1 + j) y w ≤ C' * (1 + ‖y‖) ^ k := by
      obtain ⟨C', k, h⟩ := hsl.growth
      exact ⟨C', k, fun j y w hw => (hcmp _ y w).trans (h y w hw)⟩
    have hunif : ∀ y, ∀ V : ℝ, TendstoUniformlyOn (fun j w => g (n + 1 + j) y w) (gl y)
        atTop (Set.Icc 0 V) := by
      intro y V
      have hat : Tendsto (fun j : ℕ => ((n + 1 + j : ℕ) : ℝ) + ((A : ℝ) + f y - V))
          atTop atTop := by
        refine tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp ?_)
        exact tendsto_atTop_mono (fun j => Nat.le_add_left j (n + 1)) tendsto_id
      have hz0 : Tendsto (fun j : ℕ => Real.exp (2 * ((A : ℝ) + f y)) *
          (Jinf - Jlim (((n + 1 + j : ℕ) : ℝ) + ((A : ℝ) + f y - V)))) atTop (𝓝 0) := by
        have := ((hlim.comp hat).const_sub Jinf).const_mul (Real.exp (2 * ((A : ℝ) + f y)))
        simpa using this
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hz0.eventually (gt_mem_nhds hε)] with j hj w hw
      refine lt_of_le_of_lt ?_ hj
      have hd : gl y w - g (n + 1 + j) y w = Real.exp (2 * ((A : ℝ) + f y - w)) *
          (Jinf - Jlim (((n + 1 + j : ℕ) : ℝ) + ((A : ℝ) + f y - w))) := by
        rw [hgl, hlaw, mul_sub]
        rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hcmp _ y w)), hd]
      refine mul_le_mul (Real.exp_le_exp.2 (by linarith [hw.1])) ?_
        (sub_nonneg.2 (hle _)) (Real.exp_pos _).le
      exact sub_le_sub_left (hJ.lim_monotone (by linarith [hw.2])) _
    have hst := h6 μ hμg (fun j => g (n + 1 + j)) gl (fun j => hs _) hsl hbound
      (ae_of_all _ hunif) u (z (n + 1) ω) hu (hsz _ hb0) T x (hx _ hb0)
    have hzfin : z (n + 1) ω T x ≠ ∞ :=
      (h2 μ hμg gl hsl (z (n + 1) ω) (hsz _ hb0) x (hx _ hb0)).1 T
    by_cases hS : (⨆ b, v (b + 1) ω T x) = ∞
    · rw [hS]
      exact le_top
    refine (ENNReal.toReal_le_toReal hzfin hS).1 (le_of_tendsto' hst fun j => ?_)
    refine ENNReal.toReal_mono hS ?_
    have hb : 1 ≤ n + 1 + j := by omega
    have h := h3 μ (D (n + 1 + j) ω) hμg (hg _ hb) (hm _ _ hb0 (Nat.le_add_right _ _))
      (g (n + 1 + j)) (g (n + 1 + j)) (hs _) (hs _) 0 le_rfl
      (fun y w _ => by rw [add_zero]) T (u j) (v (n + 1 + j) ω)
      ((solves_iff_upTo _ _ _).1 (hu j) T) ((solves_iff_upTo _ _ _).1 (hsv _ hb) T)
      T le_rfl x (hx _ hb)
    rw [ENNReal.ofReal_zero, add_zero] at h
    refine h.trans ?_
    have he : n + 1 + j = n + j + 1 := by omega
    rw [he]
    exact le_iSup (fun b => v (b + 1) ω T x) (n + j)

end D4
