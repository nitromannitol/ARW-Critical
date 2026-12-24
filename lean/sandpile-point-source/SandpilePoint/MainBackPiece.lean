/-
The shape theorem for the point source of the stochastic sandpile follows from the shape theorem
for activated random walk on the woven lists: the weaving carries the law of the directions to the
law of the woven lists, and it keeps the odometer of jumps and the visited sites.
-/
import SandpilePoint.Pieces

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- The theorem for the woven lists gives the theorem for the sandpile. Every event of the
sandpile is the preimage under the weaving of the corresponding event of the woven lists, so its
probability is at most that of the event of the woven lists. -/
theorem MainBackPiece_holds : MainBackPiece := by
  intro hW hR d _ ρ hM
  obtain ⟨h1, h2, h3⟩ := hM
  obtain ⟨hm, hmap⟩ := hW d
  have hae : AEMeasurable (woven (d := d)) (arrowMeasure d) := hm.aemeasurable
  -- The measure of a preimage under the weaving is at most the measure of the image law.
  have key : ∀ T : Set (Site d → ℕ → Instr d),
      arrowMeasure d (woven ⁻¹' T) ≤ wovenMeasure d T := by
    intro T
    rw [← hmap]
    exact Measure.le_map_apply hae T
  refine ⟨fun n => ?_, fun ε hε hε1 => ?_, fun K hK h0 δ hδ => ?_⟩
  · have h1' : ∀ᵐ ω ∂(arrowMeasure d).map woven,
        (visited d n ω).Finite ∧ ∀ x, jumps d n ω x ≠ ⊤ := by
      rw [hmap]
      exact h1 n
    filter_upwards [ae_of_ae_map hae h1'] with a ha
    obtain ⟨hfin, htop⟩ := ha
    refine ⟨?_, fun x => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact (hR d 0 a).2.2
      · rwa [(hR d n a).2.1 hn] at hfin
    · have hx := htop x
      rwa [(hR d n a).1 x] at hx
  · obtain ⟨c, hc, C, hC⟩ := h2 ε hε hε1
    refine ⟨c, hc, C, fun n hn => le_trans (le_of_eq ?_) ((key _).trans (hC n hn))⟩
    congr 1
    exact Set.ext fun a => by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, (hR d n a).2.1 hn]
  · obtain ⟨c, hc, C, hC⟩ := h3 K hK h0 δ hδ
    refine ⟨c, hc, C, fun n hn => le_trans (le_of_eq ?_) ((key _).trans (hC n hn))⟩
    congr 1
    exact Set.ext fun a => by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, (hR d n a).1]

end SandpilePoint
