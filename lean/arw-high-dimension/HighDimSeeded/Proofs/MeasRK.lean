/-
The range and the number of jumps of the walk with retention on `ℤ^d` are measurable functions of
the environment. The range is the number of sites in the visited set, whose membership events are
measurable by the measurability of weak stabilization without held sites. The number of jumps is
a supremum over the countably many finite lists of topplings; for a fixed list the state after the
topplings is a measurable function of the environment.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.RunK
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Group.Arithmetic

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace MeasRK

variable {d : ℕ}

/-- The state of one site carries the discrete structure. -/
private local instance instOptNat : MeasurableSpace (Option ℕ) := ⊤

private local instance instOptNatDiscrete : DiscreteMeasurableSpace (Option ℕ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private local instance instInstrDiscrete (d : ℕ) : DiscreteMeasurableSpace (Instr d) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Without held sites and with the whole lattice as domain, weak stabilization is the plain
dynamics: both have the same visited set. -/
private lemma visited_eq (α : Site d →₀ ℕ) (κ : KEnv d) :
    VisitedK nbr α κ = VisitedW nbr Set.univ ∅ α κ := by
  ext x
  simp [VisitedK, VisitedW, LegalK, LegalW, keepsW]

/-- Legality of a fixed list is a measurable event. -/
private lemma meas_legal (α : Site d →₀ ℕ) (l : List (Site d)) :
    MeasurableSet {κ : KEnv d | LegalK nbr α κ l} := by
  refine measurableSet_setOfPred.2 ?_
  show Measurable fun κ : KEnv d =>
    ∀ (k : ℕ) (h : k < l.length), 0 < actives ((runListK nbr α κ (l.take k)).1 l[k])
  exact Measurable.forall fun k => Measurable.forall fun h =>
    (Measurable.of_discrete (f := fun o : Option ℕ => 0 < actives o)).comp
      ((measurable_pi_apply l[k]).comp (RunK.measurable_run (l.take k)))

/-- The number of jumps among the instructions used by a fixed list is measurable. -/
private lemma meas_jump (l : List (Site d)) : Measurable fun κ : KEnv d => jumpCountK κ l := by
  have : MeasurableAdd₂ ℕ := ⟨measurable_from_prod_countable_right fun _ => measurable_from_nat⟩
  simp only [jumpCountK, Finset.card_filter]
  exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun j _ =>
    (Measurable.of_discrete (f := fun i : Instr d => if i ≠ none then 1 else 0)).comp
      ((measurable_pi_apply j).comp ((measurable_pi_apply x).comp
        (measurable_snd.comp measurable_fst)))

/-- A countable supremum of measurable functions with values in `ℕ∞` is measurable: the event
that it equals `c` is that it is at most `c` and at most no smaller value. -/
private lemma meas_iSup {ι β : Type*} [Countable ι] [MeasurableSpace β] {f : ι → β → ℕ∞}
    (hf : ∀ i, Measurable (f i)) : Measurable fun b => ⨆ i, f i b := by
  have hle : ∀ c : ℕ∞, MeasurableSet {b | ⨆ i, f i b ≤ c} := fun c => by
    simp only [iSup_le_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hf i (MeasurableSet.of_discrete (s := Set.Iic c))
  refine measurable_to_countable' fun c => ?_
  have e : (fun b => ⨆ i, f i b) ⁻¹' {c} =
      {b | ⨆ i, f i b ≤ c} \ ⋃ c' ∈ Set.Iio c, {b | ⨆ i, f i b ≤ c'} := by
    ext b
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_Iio, exists_prop, not_exists, not_and]
    constructor
    · intro h
      exact ⟨h.le, fun c' hc' h' => (h'.trans_lt hc').ne h⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 _ (lt_of_le_of_ne h1 hne) le_rfl
  rw [e]
  exact (hle c).diff (MeasurableSet.biUnion (Set.to_countable _) fun c' _ => hle c')

end MeasRK

/-- The range and the number of jumps of the walk with retention are measurable. -/
theorem MeasRKStmt_holds : MeasRKStmt := by
  intro hW d α
  refine ⟨?_, ?_⟩
  · have hV : Measurable fun κ : KEnv d => VisitedK nbr α κ := by
      refine measurable_set_iff.2 fun x => ?_
      have h := ((hW (Site d) d nbr Set.univ ∅ α).2 x).1
      simp_rw [MeasRK.visited_eq]
      exact measurableSet_setOfPred.1 h
    exact measurable_encard.comp hV
  · classical
    have e : (JK nbr α : KEnv d → ℕ∞) = fun κ => ⨆ l : List (Site d),
        if LegalK nbr α κ l then (jumpCountK κ l : ℕ∞) else ⊥ := by
      funext κ
      simp only [JK, iSup_eq_if]
    rw [e]
    exact MeasRK.meas_iSup fun l => Measurable.ite (MeasRK.meas_legal α l)
      ((measurable_from_nat (f := fun n : ℕ => (n : ℕ∞))).comp (MeasRK.meas_jump l))
      measurable_const

end ArwHighDim.Seeded
