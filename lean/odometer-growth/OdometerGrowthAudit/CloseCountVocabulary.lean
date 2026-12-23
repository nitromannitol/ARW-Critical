/-
The definitions on `CloseCount` and the two statements about it, with Mathlib only. They are those
of `OdometerGrowth/CloseCount.lean`, word for word. 'Close to a recurrent configuration', counted in
sites, is read as `CloseCount` or `CloseCountOpen`.

They are in a file of their own, as in the library, so that the helper proofs which Lean generates
inside them have the same names on both sides: the comparator compares the definitions with these
names.
-/
import OdometerGrowthAudit.Vocabulary

noncomputable section

open MeasureTheory Metric Filter
open scoped Pointwise

namespace OdometerGrowth

variable {d : ℕ}

/-- Close to recurrent, counted in sites near the boundary, with grains lost at the boundary: for
every `κ > 0` and all large `n`, the stabilized `W_n` passes the burning test after at most
`κ n^d` sites are removed, all of them within distance `κ n` of the boundary of `nW`. The removed
sites may depend on `n` and on `η`. For `d = 2` these are `o(n^2)` sites; for `d ≥ 3` the
condition allows `o(n^d)` sites, which is more than `o(n^2)`. -/
def CloseCount (W : Set (Rd d)) (η : Site d → ℤ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Site d), (R.card : ℝ) ≤ κ * (n : ℝ) ^ d ∧
    (∀ x ∈ R, x ∈ discretize (cthickening κ (frontier W)) n) ∧
    BurnTest (sSink η (discretize W n)) {x | x ∈ discretize W n ∧ x ∉ R}

/-- The same for the open odometer: topplings in all of `ℤ^d` (the paper of 2021 calls this the
free boundary). -/
def CloseCountOpen (W : Set (Rd d)) (η : Site d → ℤ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ᶠ n : ℕ in atTop, ∃ R : Finset (Site d), (R.card : ℝ) ≤ κ * (n : ℝ) ^ d ∧
    (∀ x ∈ R, x ∈ discretize (cthickening κ (frontier W)) n) ∧
    BurnTest (sOpen η (discretize W n)) {x | x ∈ discretize W n ∧ x ∉ R}

/-- Under quadratic growth both conditions hold for every bounded `W` whose boundary has volume
zero. -/
def CloseCountOfQuad : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (η : Config d) (c : ℝ), 0 < c → Quad c η →
    ∀ W : Set (Rd d), Bornology.IsBounded W → volume (frontier W) = 0 →
      CloseCount W η ∧ CloseCountOpen W η

/-- If the conclusion of `CloseCountOfQuad` fails with positive probability, the growth is almost
surely subquadratic. -/
def SubqOfNotCloseCount : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (P : Measure (Config d)) (M : ℤ), IsErgodicField P M →
    ¬ (∀ᵐ η ∂P, ∀ W : Set (Rd d), Bornology.IsBounded W → volume (frontier W) = 0 →
      CloseCount W η ∧ CloseCountOpen W η) → ∀ᵐ η ∂P, Subq η

end OdometerGrowth
