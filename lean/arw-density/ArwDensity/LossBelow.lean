import ArwDensity.Key
import ArwDensity.LossOfFixates
/-
Below the critical mean the box of side `2n + 1` loses no mass per site in the limit.
-/

namespace ArwDensity

theorem lossOfFixates_holds : LossOfFixates := lossOfFixates_of keyBound_holds

theorem lossBelow_holds (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) : LossBelow d lam :=
  lossBelow_of_key keyBound_holds hd hlam

end ArwDensity
