/-
The centred value of one bit of a product of coins averages to zero against every function which
does not read that bit.
-/
import HighDimSeeded.Lower.Proofs.Shared.TreeLaw
import HighDimSeeded.Proofs.Shared.Counts

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.Centred

open Counts LowerCut TreeLaw

/-- One bit of independent coins of bias `r`. -/
lemma integral_centred_pi {V : Type} [Finite V] [DecidableEq V] {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (j : V) (h : (V → Bool) → ℝ)
    (hh : ∀ b t, h (Function.update b j t) = h b) :
    ∫ b, ((if b j = true then (1 : ℝ) else 0) - r) * h b
      ∂Measure.infinitePi (fun _ : V => coin r) = 0 := by
  have hc := isProbabilityMeasure_coin hr
  have U : MeasurePreserving (fun q : (V → Bool) × Bool => Function.update q.1 j q.2)
      ((Measure.infinitePi fun _ : V => coin r).prod (coin r))
      (Measure.infinitePi fun _ : V => coin r) := mp_update (fun _ : V => coin r) j
  rw [← U.map_eq, integral_map U.measurable.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_prod _ Integrable.of_finite]
  refine integral_eq_zero_of_ae (ae_of_all _ fun b => ?_)
  simp only [Function.update_self, hh, Pi.zero_apply]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, coin_real hr, coin_real hr]
  simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
  ring

/-- The same for the initial bits on the torus. -/
lemma integral_centred_bitLaw {d n : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (j : Torus d n)
    (h : (Torus d n → Bool) → ℝ) (hh : ∀ b t, h (Function.update b j t) = h b) :
    ∫ b, ((if b j = true then (1 : ℝ) else 0) - r) * h b ∂bitLaw d n r = 0 := by
  have hc := isProbabilityMeasure_coin hr
  rw [bitLaw, ← coin_eq_coin01 hr, ← Measure.infinitePi_eq_pi]
  exact integral_centred_pi hr j h hh

end ArwHighDim.Seeded.Lower.Centred
