-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Shared lemma: the rescaled odometers converge along the subsequence of a limit (eq. odometer-limit,
used at l. 1121-1125, l. 1188-1212 and in the critical example).

-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.Phi_conv

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem odometerLimit_Rn_tendsto (d : ℕ) : Tendsto (fun n => Rn d n) atTop atTop := by
  have h : (0 : ℝ) < 1 / ((d : ℝ) + 2) := by positivity
  exact (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop

theorem odometerLimit (hd : 1 ≤ d) (η : Config d) (m : ℕ → ℕ) (hm : StrictMono m)
    (w : ℝ × Rd d → ℝ) (hw : ConvergesLocally η m w) (K : Set (ℝ × Rd d)) (hK : K ⊆ Dom d)
    (hKc : IsCompact K) :
    TendstoUniformlyOn (fun k z => (odo η (m k) (latticePt d (m k) z) : ℝ) / Rn d (m k) ^ 2)
      (fun z => w z + Phi z) atTop K := by
  have h2 : TendstoUniformlyOn
      (fun k z => PhiN (m k) (latticePt d (m k) z) / Rn d (m k) ^ 2) Phi atTop K :=
    fun u hu => hm.tendsto_atTop.eventually (Phi_conv hd K hK hKc u hu)
  refine ((hw K hK hKc).add h2).congr (Eventually.of_forall fun k z _ => ?_)
  simp only [Pi.add_apply, wbar]
  ring

end DirectedSandpile
