/-
The bound for the cubes `{0, ..., n-1}^d` gives the bound for the centred boxes `B_R`, all `R ≥ 1`
(`spread.tex`, l.363): a box is a translate of a cube, and the wired laws are covariant.
-/
import Spread.Pieces
import ArwDensity.Means
import ArwDensity.FamilyWired

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- The number of occupied sites does not change under a relabelling of the sites. -/
private lemma occ_comp {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W) (y : W → Bool) :
    occ (fun v => y (e v)) = occ y := by
  unfold occ
  refine Finset.card_equiv e fun v => ?_
  simp

/-- A sum of the wired law over patterns defined by their number of occupied sites is the same on
a translate. -/
private lemma sum_shift {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (z : Site d)
    (V : Finset (Site d)) (P : ℕ → Prop) [DecidablePred P] :
    ∑ y ∈ Finset.univ.filter (fun y : ArwDensity.shift d z V → Bool => P (occ y)),
        wired d lam (ArwDensity.shift d z V) y
      = ∑ x ∈ Finset.univ.filter (fun x : V → Bool => P (occ x)), wired d lam V x := by
  let e : V ≃ ArwDensity.shift d z V :=
    (Equiv.addRight z).subtypeEquiv fun a => (Finset.mem_map' _).symm
  refine Finset.sum_equiv (e.arrowCongr (Equiv.refl Bool)).symm (fun y => ?_) (fun y _ => ?_)
  · have h : occ ((e.arrowCongr (Equiv.refl Bool)).symm y) = occ y := occ_comp e y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  · exact (family_wired hd hlam).cov z V y

private lemma shift_cube (d R : ℕ) :
    ArwDensity.shift d (fun _ => -(R : ℤ)) (cube d (2 * R + 1)) = box d R := by
  ext w
  have hm : w ∈ ArwDensity.shift d (fun _ => -(R : ℤ)) (cube d (2 * R + 1)) ↔
      w - (fun _ => -(R : ℤ)) ∈ cube d (2 * R + 1) := by
    simp [ArwDensity.shift, Finset.mem_map_equiv, sub_eq_add_neg]
  rw [hm]
  simp only [cube, box, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_Icc, Pi.sub_apply]
  refine forall_congr' fun i => ?_
  push_cast
  omega

theorem BallTransfer_holds : BallTransfer := by
  intro d lam hd hlam m δ ⟨c, hc, n0, h⟩
  refine ⟨Real.exp (c * ((2 * n0 + 1 : ℕ) : ℝ) ^ d), c, hc, fun R _ => ?_⟩
  have hcard : ((box d R).card : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ d := by
    rw [card_box]
    push_cast
    ring
  by_cases hR : n0 ≤ 2 * R + 1
  · have e : boxFluct d lam R m δ
        = ∑ x ∈ Finset.univ.filter (fun x : cube d (2 * R + 1) → Bool =>
            δ < |(occ x : ℝ) / ((2 * R + 1 : ℕ) : ℝ) ^ d - m|),
          wired d lam (cube d (2 * R + 1)) x := by
      have := sum_shift (by omega : 1 ≤ d) hlam (fun _ => -(R : ℤ)) (cube d (2 * R + 1))
        (fun k => δ < |(k : ℝ) / ((2 * R + 1 : ℕ) : ℝ) ^ d - m|)
      rw [shift_cube] at this
      rw [← this]
      unfold boxFluct
      rw [hcard]
    rw [e, hcard]
    refine (h _ hR).trans (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
    exact Real.one_le_exp (by positivity)
  · have hf := family_wired (by omega : 1 ≤ d) hlam
    have h1 : boxFluct d lam R m δ ≤ 1 := by
      unfold boxFluct
      rw [← hf.sum_one (box d R)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun y _ _ => hf.nonneg _ y
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [hcard]
    have : ((2 * R + 1 : ℕ) : ℝ) ^ d ≤ ((2 * n0 + 1 : ℕ) : ℝ) ^ d := by
      gcongr
      exact_mod_cast (show R ≤ n0 by omega)
    nlinarith

end ArwSpread
