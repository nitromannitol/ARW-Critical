/-
Proposition `high` (l.667-676) for activated random walk on the woven lists: the constants are those
of the sandpile, and the event is carried back along the weaving, where the jumps agree always and
the occupation agrees when the odometer is finite.
-/
import SandpilePoint.Pieces
import ArwPoint.EventMeas

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped NNReal ENNReal

namespace SandpilePoint

variable {d : ℕ} [NeZero d]

/-- The event of `p:high` for the woven lists is measurable. -/
private lemma measurableSet_high (Q : Finset (Site d)) (h : Site d → ℕ) (E : Set (Q → Bool))
    (k : ℕ) :
    MeasurableSet {ω : Site d → ℕ → Instr d |
      (∀ j : Q, (k : ℕ∞) ≤ (arwModel d 1).jumps Q h ω j) ∧
        (fun j : Q => (arwModel d 1).occ Q h ω j) ∈ E} := by
  have hin : Measurable fun ω : Site d → ℕ → Instr d => (h, ω) :=
    measurable_const.prodMk measurable_id
  have hj : ∀ x, Measurable fun ω : Site d → ℕ → Instr d => (arwModel d 1).jumps Q h ω x :=
    fun x => by
      have := (measurable_jumps (lam := 1) Q x).comp hin
      exact this
  have ho : ∀ x, Measurable fun ω : Site d → ℕ → Instr d => (arwModel d 1).occ Q h ω x := by
    intro x
    refine measurable_to_countable' fun b => ?_
    have e : (fun ω : Site d → ℕ → Instr d => (arwModel d 1).occ Q h ω x) ⁻¹' {b}
        = (fun ω => (h, ω)) ⁻¹' {ω : Stacks d | b = (arwModel d 1).occ Q ω.1 ω.2 x} := by
      ext ω
      exact eq_comm
    rw [e]
    have := hin (measurableSet_occ (lam := 1) Q x b)
    exact this
  have hA : MeasurableSet {ω : Site d → ℕ → Instr d |
      ∀ j : Q, (k : ℕ∞) ≤ (arwModel d 1).jumps Q h ω j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hj j (MeasurableSet.of_discrete (s := Set.Ici (k : ℕ∞)))
  have hocc : Measurable fun ω : Site d → ℕ → Instr d =>
      fun j : Q => (arwModel d 1).occ Q h ω j := Measurable.of_eval fun j => ho j
  exact hA.inter (hocc (MeasurableSet.of_discrete (s := E)))

/-- Proposition `high` for the woven lists. -/
theorem HighWPiece_holds : HighWPiece := by
  intro hweave hbasic hmap hssm d _ hd
  obtain ⟨c, hc, C4, C5, H⟩ := hssm d hd
  refine ⟨c, hc, C4, C5, fun n hn z h => ?_⟩
  intro Q E k hk
  obtain ⟨-, -, hj, ho⟩ := hweave d 1 one_pos
  set S : Set (Site d → ℕ → Instr d) := {ω |
    (∀ j : Q, (k : ℕ∞) ≤ (arwModel d 1).jumps Q h ω j) ∧
      (fun j : Q => (arwModel d 1).occ Q h ω j) ∈ E} with hS
  set T : Set (Site d → ℕ → Fin d × Bool) := {a |
    (∀ j : Q, (k : ℕ∞) ≤ (ssmModel d).jumps Q h a j) ∧
      (fun j : Q => (ssmModel d).occ Q h a j) ∈ E} with hT
  have e : woven ⁻¹' S =ᵐ[arrowMeasure d] T := by
    filter_upwards [(hbasic d).finite Q h] with a ha
    have h1 : ∀ x, (arwModel d 1).jumps Q h (woven a) x = (ssmModel d).jumps Q h a x :=
      fun x => (hj Q h a x).symm
    have h2 : ∀ x, (arwModel d 1).occ Q h (woven a) x = (ssmModel d).occ Q h a x :=
      fun x => (ho Q h a (fun y _ => ha y) x).symm
    change (woven a ∈ S) = (a ∈ T)
    simp only [hS, hT, Set.mem_ofPred_eq, h1, h2]
  change wovenMeasure d S ≤ _
  rw [← (hmap d).2, Measure.map_apply (hmap d).1 (measurableSet_high Q h E k), measure_congr e]
  exact H n hn z h E k hk

end SandpilePoint
