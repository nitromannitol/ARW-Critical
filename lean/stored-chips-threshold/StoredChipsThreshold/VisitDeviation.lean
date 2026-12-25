/-
The concentration of the visits of independent killed walks in a cube.
-/
import StoredChipsThreshold.VisitTails

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace HeightStacks.Threshold

theorem visitDeviation_holds (killedWalkGreenBounds : KilledWalkGreenBounds)
    (h8 : LegalListSupremum) : VisitDeviation := by
  intro d _
  obtain ⟨⟨C, -, hb⟩, -, -⟩ := killedWalkGreenBounds d
  set K := max C 2 with hK
  have hK2 : (2 : ℝ) ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  refine ⟨1 / (100 * K), by positivity, fun m hm z => ?_⟩
  intro Q h x hx s hs w
  have hgb : (1 : ℝ) / 2 ≤ gBound d m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    unfold gBound
    split
    · linarith
    · have h2 : Real.log 2 ≤ Real.log (2 * (m : ℝ)) :=
        Real.log_le_log two_pos (by linarith)
      linarith [Real.log_two_gt_d9]
  set g := K * gBound d m with hg
  have hg1 : 1 ≤ g := by
    have := mul_le_mul hK2 hgb (by norm_num) hK0.le
    linarith
  have hG := (hb m hm z Q subset_rfl).2
  have hGx : greenAt d Q x x ≤ g :=
    (hG x x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hw : w = meanVisits d Q h ⟨x, hx⟩ := gpot_eq_meanVisits Q h hx
  have hw0 : 0 ≤ meanVisits d Q h ⟨x, hx⟩ := by
    unfold meanVisits pot Matrix.mulVec dotProduct
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    have := (hG x j).1
    rwa [greenAt, dite_eq_left ⟨hx, j.2⟩] at this
  obtain ⟨hfin, hmgf⟩ := walk_mgf Q h ⟨x, hx⟩ g hg1 (hG x x).1 hGx hw0
  have htail := tail_of_mgf (arrowMeasure d) _ (measurable_visits Q h x) g _ s hg1 hw0 hs hmgf
  have hexp : 1 / (100 * K) * s ^ 2 / (gBound d m * (w + s))
      = s ^ 2 / (100 * g * (meanVisits d Q h ⟨x, hx⟩ + s)) := by
    rw [hw, hg, one_div_mul_eq_div, div_div]
    congr 1
    ring
  rw [hexp, dirLaw_eq_arrowMeasure]
  refine (measure_mono_ae ?_).trans htail
  filter_upwards [hfin] with a ha hbad
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 ha
  rw [← hr, ENat.toNat_natCast, ← hw]
  by_contra hcon
  exact hbad ⟨r, (walkVisits_eq_walkOdo h8 Q h a x).trans hr.symm, not_lt.1 hcon⟩

end HeightStacks.Threshold
