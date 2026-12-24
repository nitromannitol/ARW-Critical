/-
`le:parity` from the single statements, and the form of it that the avalanche uses.
-/
import PairedD1.Parity.Statements

open MeasureTheory
open scoped ENNReal

namespace ArwPaired

open Av Parity

theorem parity_of
    (h1 : WalkBranching) (h2 : ParityUpper) (h3 : IterateOne) (h4 : ExtinctionPiece)
    (h5 : RoundedPath) (h6 : TiltMean) (h7 : InverseMeanPiece) (h8 : LogCostPiece)
    (h9 : ParityLowerPiece) (h10 : ParityLemmaPiece) : ParityDomination :=
  h10 h1 h2 (h9 (h4 h3) h5 (h8 h3 h6 (h7 h3 (h4 h3))))

theorem parityComparison_of (hb : BridgePiece) (hw : WalkFresh) (hJ : ParityDomination) :
    ParityComparison := by
  obtain ⟨C, hC, h⟩ := hJ
  refine ⟨C, C, hC, hC, fun a v t σ hav ht => ?_⟩
  have hL := hb hw
  have hr : 1 ≤ (v - a).toNat := by omega
  have hcast : (((v - a).toNat : ℕ) : ℝ) = (v : ℝ) - a := by
    have : (((v - a).toNat : ℕ) : ℤ) = v - a := by omega
    exact_mod_cast this
  have hk : (if Even t then 2 else 1) = (if Odd t then 1 else 2) := by
    rcases Nat.even_or_odd t with h | h
    · rw [ite_eq_left h, ite_eq_right (Nat.not_odd_iff_even.2 h)]
    · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), ite_eq_left h]
  have hm := h (v - a).toNat t hr ht (revPar σ)
  rw [hk, hcast] at hm
  rw [hL a v t σ hav, hL a v _ σ hav]
  have : IsProbabilityMeasure stepLaw := by unfold stepLaw fairCoin; infer_instance
  have hfin : parityLaw (v - a).toNat (if Odd t then 1 else 2) (revPar σ) ≠ ⊤ := by
    unfold parityLaw; exact measure_ne_top _ _
  have hpos : 0 ≤ C * ((v : ℝ) - a) ^ C := by
    have : (a : ℝ) < v := by exact_mod_cast hav
    exact mul_nonneg hC.le (Real.rpow_nonneg (by linarith) _)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hm
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos] at this

end ArwPaired

#print axioms ArwPaired.parity_of
#print axioms ArwPaired.parityComparison_of
