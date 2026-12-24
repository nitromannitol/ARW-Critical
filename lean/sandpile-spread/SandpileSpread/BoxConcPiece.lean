/-
From the cubes `{0, ..., n-1}^d` to the centred boxes `B_R`: the driven chain of the stochastic
sandpile on a box has exactly one stationary law, and the concentration of the density for large
cubes gives the concentration on every box with `R ≥ 1`.
-/
import SandpileSpread.Shared
import Thermodynamic.Sandpile.StatInvariant
import Thermodynamic.Sandpile.Unique

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim SandpilePoint
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- The box `B_R` is not empty: it contains the origin. -/
private lemma box_nonempty (d R : ℕ) : (box d R).Nonempty :=
  ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 ⟨by simp, by simp⟩⟩

/-- The number of sites of `B_R` is `(2R + 1)^d`. -/
private lemma card_box_real (d R : ℕ) :
    ((box d R).card : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ d := by
  rw [← shift_cube, card_shift_cube, Nat.cast_pow]

/-- The set of patterns with density further than `δ` from `ρ`, written with the number of
occupied sites. -/
private lemma set_eq {d R : ℕ} (δ ρ : ℝ) :
    {η : box d R → Bool | δ < |(∑ x, bitReal (η x)) / ((box d R).card : ℝ) - ρ|}
      = ↑(Finset.univ.filter
          (fun x : box d R → Bool => δ < |(occ x : ℝ) / ((box d R).card : ℝ) - ρ|)) := by
  ext x
  have e : (∑ i, bitReal (x i)) = (occ x : ℝ) := by simp [bitReal, occ, Finset.sum_boole]
  rw [Finset.mem_coe, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]
  change δ < |(∑ i, bitReal (x i)) / ((box d R).card : ℝ) - ρ| ↔ _
  rw [e]

/-- The concentration of the stationary density on the large cubes gives part (i) on the
centred boxes. -/
theorem BoxConcPiece_holds : BoxConcPiece := by
  intro d _ ρ hconc
  have hst := fun R => (ArwThermodynamic.Sandpile.statInvariant_holds d (box d R)
    (box_nonempty d R)).2
  refine ⟨fun R => ⟨ArwThermodynamic.Sandpile.statVec d (box d R), hst R,
      fun p hp => ArwThermodynamic.Sandpile.stationaryUnique_holds d _ p _ hp (hst R)⟩,
    fun δ hδ => ?_⟩
  obtain ⟨c, hc, n0, h⟩ := hconc δ hδ
  refine ⟨Real.exp (c * ((2 * n0 + 1 : ℕ) : ℝ) ^ d), c, hc, fun R _ p hp => ?_⟩
  rw [ArwThermodynamic.Sandpile.stationaryUnique_holds d _ p _ hp (hst R)]
  by_cases hR : n0 ≤ 2 * R + 1
  · have := (ArwThermodynamic.Sandpile.statInvariant_holds d (box d R) (box_nonempty d R)).1
    have hm := conc_shift_par ρ δ c (2 * R + 1) (fun _ => -(R : ℤ)) (h _ hR)
    rw [shift_cube, set_eq, ← sum_measure_singleton] at hm
    have h2 := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hm
    rw [ENNReal.toReal_sum fun x _ => measure_ne_top _ _] at h2
    rw [card_box_real]
    rw [card_box_real] at h2
    refine le_trans h2 (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
    exact Real.one_le_exp (by positivity)
  · have hs := hst R
    have h1 : ∑ x ∈ Finset.univ.filter
        (fun x : box d R → Bool => δ < |(occ x : ℝ) / ((box d R).card : ℝ) - ρ|),
          ArwThermodynamic.Sandpile.statVec d (box d R) x ≤ 1 := by
      rw [← hs.2.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun y _ _ => hs.1 y
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [card_box_real]
    have : ((2 * R + 1 : ℕ) : ℝ) ^ d ≤ ((2 * n0 + 1 : ℕ) : ℝ) ^ d := by
      gcongr
      omega
    nlinarith

end SandpileSpread
