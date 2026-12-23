import ArwHockey.Root

/-!
The boxes `{1, ..., L}^d`, and the limiting curve.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

lemma vbox_card (d L : ℕ) : (vbox d L).card = L ^ d := by
  simp [vbox, Pi.card_Icc, Int.card_Icc]

lemma vbox_nonempty (d : ℕ) {L : ℕ} (hL : 1 ≤ L) : (vbox d L).Nonempty := by
  rw [← Finset.card_pos, vbox_card]
  exact pow_pos hL _

lemma curve_sub_curve_le (d : ℕ) (lam a b : ℝ) :
    |curve d lam a - curve d lam b| ≤ |a - b| := by
  unfold curve
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

/-- The sides tend to infinity, hence so do the numbers of sites. -/
lemma tendsto_volume {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ d) atTop atTop :=
  (tendsto_pow_atTop (Nat.one_le_iff_ne_zero.mp hd)).comp tendsto_natCast_atTop_atTop

end ArwHockey
