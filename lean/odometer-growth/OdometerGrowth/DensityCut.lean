import OdometerGrowth.Statements
import RandomSandpile.Proofs.Sec9.RecurrentCommonZero
import RandomSandpile.Proofs.Sec9.RecurrentMonotone
import RandomSandpile.Proofs.Sec9.RecurrentInteriorMax
import RandomSandpile.Proofs.Sec9.RecurrentLowerConvergence
import RandomSandpile.Proofs.Sec9.OpenBoundaryMaxPrinciple

/-!
# The cut between the two cases

The recurrent upper and lower densities of the library have a common zero `l` at the matrix `0`.
If `l ≥ 0`, the upper density vanishes at `0`, so recurrent functions have small sets of slopes
from above. If `l < 0`, the lower density vanishes at `l`, so nonnegative stabilizing functions
have small sets of slopes from below.

The definitions of `Statements` used here are those of the library up to unfolding.
-/

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace OdometerGrowth

variable {d : ℕ}

/-- The field as a random environment of the library. -/
def envOf (P : Measure (Config d)) (M : ℤ) (h : IsErgodicField P M) :
    RandomSandpile.RandomEnvironment d where
  P := P
  isProb := h.prob
  ηmin := -M
  ηmax := M
  bounded x := by
    filter_upwards [h.bounded x] with η hη
    exact abs_le.mp hη
  stationary := h.stationary
  ergodic := h.ergodic

private theorem le_ofReal_of_ratio {m : ℝ≥0∞} (hm : m ≠ ⊤) {n : ℕ} (hn : 0 < n) {κ : ℝ}
    (h : m.toReal / (n : ℝ) ^ d < κ) : m ≤ ENNReal.ofReal (κ * (n : ℝ) ^ d) := by
  have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hn) d
  rw [← ENNReal.ofReal_toReal hm]
  exact ENNReal.ofReal_le_ofReal ((div_lt_iff₀ hnd).mp h).le

private theorem qMZ_zero (y : Site d) :
    RandomSandpile.qMZ (0 : Matrix (Fin d) (Fin d) ℝ) y = 0 := by
  simp [RandomSandpile.qMZ, RandomSandpile.qM]

private theorem upper_of_density (hd : 2 ≤ d) (E : RandomSandpile.RandomEnvironment d)
    (hμ : RandomSandpile.muRecurrentBar E 0 0 = 0) : ∀ᵐ η ∂E.P, UpperVanish 0 η := by
  filter_upwards [RandomSandpile.ae_recurrent_ball_mass_vanishing hd E 0 0 hμ] with η hη
  intro a r κ hr hκ
  obtain ⟨hfin, hlim⟩ := hη a r hr
  filter_upwards [hlim.eventually (Iio_mem_nhds hκ), eventually_gt_atTop 0] with n hn hn0
  intro u hu
  have hmem : (fun y => (u y : ℝ) - ql 0 (toE y)) ∈
      RandomSandpile.recurrentPerturbed (discretize (ball a r) n) η 0 0 := by
    refine ⟨u, hu, ?_⟩
    funext y
    show (u y : ℝ) - (RandomSandpile.qlZ 0 y + RandomSandpile.qMZ 0 y) =
      (u y : ℝ) - ql 0 (toE y)
    rw [qMZ_zero, add_zero]
    rfl
  have hle : volume (⋃ x ∈ discretize (ball a r) n,
        supGrad (fun y => (u y : ℝ) - ql 0 (toE y)) x (discretize (ball a r) n)) ≤
      RandomSandpile.muRecurrent (discretize (ball a r) n) η 0 0 :=
    le_iSup₂_of_le _ hmem le_rfl
  exact hle.trans (le_ofReal_of_ratio (hfin n) hn0 hn)

private theorem lower_of_density (hd : 2 ≤ d) (E : RandomSandpile.RandomEnvironment d) (l : ℝ)
    (hμ : RandomSandpile.muStarRecurrentBar E l 0 = 0) : ∀ᵐ η ∂E.P, LowerVanish l η := by
  filter_upwards [RandomSandpile.muStarRecurrent_convergence hd E l 0 Matrix.isSymm_zero]
    with η hη
  intro a r κ hr hκ
  have hW := RandomSandpile.StrictConcavityBall.isLipschitzDomain_ball a hr
  obtain ⟨hfin, hlim⟩ := hη (ball a r) hW
  rw [hμ] at hlim
  have hempty : RandomSandpile.muStarRecurrent (∅ : Set (Site d)) η l 0 = 0 := by
    simp [RandomSandpile.muStarRecurrent, RandomSandpile.subGradSet]
  have hdiv := RandomSandpile.OpenMaxPrinciple.div_pow_tendsto_zero (by omega : 1 ≤ d) hr
    (fun A => RandomSandpile.muStarRecurrent A η l 0) hempty hlim strictMono_id
  filter_upwards [hdiv.eventually (Iio_mem_nhds hκ), eventually_gt_atTop 0] with n hn hn0
  intro v hv0 hv
  have hfinB : (discretize (ball a r) n).Finite := RandomSandpile.discretizeFinite d _ hW.1 n
  set B := discretize (ball a r) n with hB
  set v' : Site d → ℤ := (RandomSandpile.dClosure B).indicator v with hv'
  have hstab : v' ∈ RandomSandpile.stabilizing η B := by
    refine ⟨⟨fun y => Set.indicator_nonneg (fun z _ => hv0 z) y,
      fun y hy => Set.indicator_of_notMem hy _⟩, fun x hx => ?_⟩
    rw [RandomSandpile.lap_eq_of_eqOn_dClosure (v := v)
      (fun y hy => Set.indicator_of_mem hy _) hx]
    exact hv x hx
  have hsub : (⋃ x ∈ B, subGrad (fun y => (v y : ℝ) - ql l (toE y)) x B) ⊆
      RandomSandpile.subGradSet
        (fun x => (v' x : ℝ) - (RandomSandpile.qlZ l x + RandomSandpile.qMZ 0 x)) B := by
    intro p hp
    obtain ⟨x, hx, hp⟩ := Set.mem_iUnion₂.mp hp
    refine Set.mem_iUnion₂.mpr ⟨x, hx, fun y hy => ?_⟩
    have h := hp y hy
    have hx' : x ∈ RandomSandpile.dClosure B := Or.inl hx
    simp only [hv', Set.indicator_of_mem hy, Set.indicator_of_mem hx', qMZ_zero, add_zero]
    exact h
  have hle : volume (⋃ x ∈ B, subGrad (fun y => (v y : ℝ) - ql l (toE y)) x B) ≤
      RandomSandpile.muStarRecurrent B η l 0 := by
    rw [RandomSandpile.recurrentMuStarEquality d hd B hfinB η l 0]
    exact (measure_mono hsub).trans
      (le_iSup₂_of_le _ (RandomSandpile.mem_perturbedSuper.mpr ⟨v', hstab, rfl⟩) le_rfl)
  exact hle.trans (le_ofReal_of_ratio (hfin n) hn0 hn)

/-- The cut between the two cases. -/
theorem densityCut : DensityCut := by
  intro d hd P M h
  obtain ⟨l, ⟨hup, hlow⟩, -⟩ := RandomSandpile.recurrent_common_zero d hd (envOf P M h) 0
  by_cases hl : 0 ≤ l
  · left
    refine upper_of_density hd (envOf P M h) (le_antisymm ?_ ENNReal.toReal_nonneg)
    exact (RandomSandpile.muRecurrentBar_mono hd (envOf P M h) 0 hl).trans_eq hup
  · right
    exact ⟨l, lt_of_not_ge hl, lower_of_density hd (envOf P M h) l hlow⟩

end OdometerGrowth

#print axioms OdometerGrowth.densityCut
