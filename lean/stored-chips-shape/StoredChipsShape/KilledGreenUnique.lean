import StoredChipsShape.KilledGreenIntegral
import ArwPoint.BoundedNear0
import ArwPoint.PuncturedMax
import ArwPoint.WeakMax

/-!
# The equation with the point mass has one solution off the origin (S l.376)
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d J : ℕ}

/-- Two solutions: the first is at most the second off the origin. -/
lemma greenLimit_le_of_pole [NeZero d] (hd : 2 ≤ d) (hJ : 1 ≤ J) {S T : Pt d → ℝ}
    (hS : PoleGreen d J S) (hT : PoleGreen d J T) (x : Pt d) (hx : x ≠ 0) : S x ≤ T x := by
  have := greenLimit_nontriv (d := d)
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨hSc, hS0, hSi, hSe⟩ := hS
  obtain ⟨hTc, hT0, hTi, hTe⟩ := hT
  by_cases hxO : x ∈ bigCube d J
  swap
  · rw [hS0 x hxO, hT0 x hxO]
  set w : Pt d → ℝ := fun y => S y - T y with hw
  have hwc : ContinuousOn w {0}ᶜ := hSc.sub hTc
  have heq : ∀ φ : Pt d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ bigCube d J → ∫ y, w y * Laplacian.laplacian φ y = 0 := by
    intro φ h1 h2 h3
    obtain ⟨hψc, hψs, hψ0⟩ := greenLimit_lap_facts h1 h2
    obtain ⟨B, hB⟩ := hψs.exists_bound_of_continuous hψc
    have i1 : IntegrableOn (fun y => S y * Laplacian.laplacian φ y) (bigCube d J) :=
      hSi.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall hB)
    have i2 : IntegrableOn (fun y => T y * Laplacian.laplacian φ y) (bigCube d J) :=
      hTi.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall hB)
    have hd0 : (2 * (d : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      positivity
    have h := (hSe φ h1 h2 h3).trans (hTe φ h1 h2 h3).symm
    rw [div_left_inj' hd0, neg_inj] at h
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := bigCube d J) fun y hy => by
      rw [hψ0 y fun hh => hy (h3 hh), mul_zero]]
    simp only [hw, sub_mul]
    rw [integral_sub i1 i2, h, sub_self]
  have hball : Metric.ball (0 : Pt d) 1 ⊆ bigCube d J := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    refine greenLimit_mem_bigCube.2 fun i => ?_
    have := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs] at this
    linarith
  have hwO : ∀ y ∉ bigCube d J, w y = 0 := fun y hy => by
    simp only [hw]
    rw [hS0 y hy, hT0 y hy, sub_self]
  have hwi : IntegrableOn w (Metric.ball 0 1) := (hSi.mono_set hball).sub (hTi.mono_set hball)
  obtain ⟨B, hB⟩ := ArwPoint.BoundedNear0_holds d hd1 w (fun _ => 0) 1 one_pos hwi
    (hwc.mono fun y hy => hy.2) measurable_const ⟨0, fun _ => abs_zero.le⟩ fun φ h1 h2 h3 => by
      rw [heq φ h1 h2 (h3.trans hball)]
      simp
  have hK : IsCompact (closure (bigCube d J) \ Metric.ball (0 : Pt d) (1 / 2)) :=
    greenLimit_bigCube_bounded.isCompact_closure.diff Metric.isOpen_ball
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hwc.mono fun y hy h => by
    rw [Set.mem_singleton_iff] at h
    exact hy.2 (h ▸ Metric.mem_ball_self (by norm_num)))
  have hbound : ∀ y ∈ bigCube d J, y ≠ 0 → w y ≤ max B B2 := by
    intro y hy hy0
    by_cases hyb : y ∈ Metric.ball (0 : Pt d) (1 / 2)
    · exact (le_abs_self _).trans ((hB y hyb hy0).trans (le_max_left _ _))
    · exact (le_abs_self _).trans
        ((hB2 y ⟨subset_closure hy, hyb⟩).trans (le_max_right _ _))
  have h := ArwPoint.PuncturedMax_holds ArwPoint.WeakMax_holds d hd (bigCube d J)
    greenLimit_bigCube_open greenLimit_bigCube_bounded w (hwc.mono fun y hy => hy.2)
      ⟨max B B2, hbound⟩
    (fun φ h1 h2 h3 _ => (heq φ h1 h2 (h3.trans Set.sdiff_subset)).ge)
    (fun y hy _ => (hwO y fun hh => by
      rw [greenLimit_bigCube_open.frontier_eq] at hy
      exact hy.2 hh).le) x hxO hx
  simp only [hw] at h
  linarith

end HeightStacks.Shape
