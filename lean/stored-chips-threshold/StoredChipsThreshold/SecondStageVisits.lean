import StoredChipsThreshold.StoredStabilizationFinite

/-!
`SecondStageVisits`: the visits of the second stage are almost surely finite and independent of what
the first stage reads. Both claims are the third clause of `StoredStabilizationFinite` for the first
stage: the second stage is a function of the directions that the first one leaves.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

theorem secondStageVisits_holds : StoredStabilizationFinite → SecondStageVisits := by
  intro hA d _ V B h
  have hc := (hA d V B fun x => h x / 2).2.2
  have hw : ∀ x, Measurable fun e : DirSt d => walkVisits V (fun y => (h y + 1) / 2) e x :=
    fun x => measurable_jumps_store V (fun y => (h y + 1) / 2) 0 x
  refine ⟨?_, fun S A hS hAm => ?_⟩
  · have h0 : dirLaw d {e | ¬ ∀ x, walkVisits V (fun y => (h y + 1) / 2) e x ≠ ⊤} = 0 :=
      ae_iff.1 (hA d V 0 fun y => (h y + 1) / 2).1
    have hm : MeasurableSet {e : DirSt d |
        ∀ x, walkVisits V (fun y => (h y + 1) / 2) e x ≠ ⊤} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun x =>
        hw x (MeasurableSet.of_discrete (s := {c : ℕ∞ | c ≠ ⊤}))
    have h1 := hc Set.univ {e | ¬ ∀ x, walkVisits V (fun y => (h y + 1) / 2) e x ≠ ⊤} .univ
      hm.compl
    rw [h0, mul_zero] at h1
    refine ae_iff.2 ((congrArg _ (Set.ext fun e => ?_)).trans h1)
    exact ⟨fun he => ⟨trivial, he⟩, fun he => he.2⟩
  · have hD : Measurable fun e : DirSt d =>
        fun x => (walkVisits V (fun y => (h y + 1) / 2) e x).toNat := by
      refine Measurable.of_eval fun x => ?_
      have h2 := (measurable_of_countable ENat.toNat).comp (hw x)
      exact h2
    have h1 := hc S _ hS (hD hAm)
    exact h1

end HeightStacks.Threshold
