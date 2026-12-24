/-
Where a nonnegative weak solution of `-½ U'' = g` vanishes, `g` vanishes almost everywhere.
-/
import PairedD1.Density.WeakConvex

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

theorem ZeroSet_holds : ZeroSet := by
  intro a b K U g hU h0 hg hK hw
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  rcases le_or_gt b a with hab | hab
  · exact ae_of_all _ fun x hx => absurd (hx.1.trans hx.2) (not_lt.2 hab)
  set m : ℝ := (a + b) / 2 with hm
  obtain ⟨p, q, hr⟩ := WeakConvex_repr hab hU hg hK hw m
  have hgl := WeakConvex_locInt hg hK
  set G : ℝ → ℝ := fun t => ∫ s in m..t, g s with hG
  have hGc : Continuous G :=
    intervalIntegral.continuous_primitive (WeakConvex_intble hg hK) m
  have hGc2 : Continuous (fun t => 2 * G t) := continuous_const.mul hGc
  set Z : Set ℝ := {x | x ∈ Set.Ioo a b ∧ U x = 0} with hZ
  have hGZ : ∀ x ∈ Z, G x = q / 2 := by
    intro x hx
    have hnhds : Set.Ioo a b ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx.1
    have hmin : IsLocalMin U x := by
      filter_upwards [hnhds] with y hy
      rw [hx.2]
      exact h0 y hy
    have hd : HasDerivAt (fun y => p + q * y - ∫ t in m..y, 2 * G t) (q - 2 * G x) x := by
      have h1 := (((hasDerivAt_id x).const_mul q).const_add p).sub
        (hGc2.integral_hasStrictDerivAt m x).hasDerivAt
      rwa [mul_one] at h1
    have hd' : HasDerivAt U (q - 2 * G x) x :=
      hd.congr_of_eventuallyEq (by
        filter_upwards [hnhds] with y hy
        exact hr y hy)
    have := hmin.hasDerivAt_eq_zero hd'
    linarith
  have hcount : {x | x ∈ Z ∧ ¬ AccPt x (𝓟 Z)}.Countable := by
    refine Set.Countable.mono (s₂ := {x | x ∈ Z ∧ 𝓝[Z ∩ Set.Ioi x] x = ⊥})
      (fun x hx => ⟨hx.1, ?_⟩) countable_setOfPred_isolated_right_within
    by_contra hne
    refine hx.2 (accPt_principal_iff_nhdsWithin.2 ?_)
    have : NeBot (𝓝[Z ∩ Set.Ioi x] x) := ⟨hne⟩
    exact this.mono (nhdsWithin_mono x fun y hy => ⟨hy.1, ne_of_gt hy.2⟩)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hgl, hcount.ae_notMem volume]
    with x h1 h2 hx hUx
  have hxZ : x ∈ Z := ⟨hx, hUx⟩
  have hacc : AccPt x (𝓟 Z) := by
    by_contra h
    exact h2 ⟨hxZ, h⟩
  have d1 : HasDerivWithinAt G (g x) Z x := (h1 m).hasDerivWithinAt
  have d2 : HasDerivWithinAt G 0 Z x :=
    (hasDerivWithinAt_const x Z (q / 2)).congr hGZ (hGZ x hxZ)
  exact hacc.uniqueDiffWithinAt.eq_deriv _ d1 d2

end ArwPaired
