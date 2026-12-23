/-
Independent, identically distributed, bounded heights form an ergodic field. A translation is a
permutation of the coordinates, and the translation by one unit vector moves every finite set of
sites off itself in the end.
-/
import OdometerGrowth.Statements
import AhlbergHoffman.Infra.Ergodic.IIDPermutation

noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace OdometerGrowth

theorem iidIsErgodic : IidIsErgodic := by
  intro d hd P M hP hind hsame hbound
  set ν : Measure ℤ := P.map (fun η : Config d => η 0) with hν
  have hνP : IsProbabilityMeasure ν := by
    have := hP
    rw [hν]
    infer_instance
  have hmeas : ∀ x : Site d, Measurable (fun η : Config d => η x) := fun x =>
    measurable_pi_apply x
  have hlaw : ∀ x : Site d, HasLaw (fun η : Config d => η x) ν P := fun x =>
    ⟨(hmeas x).aemeasurable, hsame x⟩
  refine ⟨hP, fun x => ?_, fun y => ?_, fun S hS hinv => ?_⟩
  · have hm : MeasurableSet {k : ℤ | |k| ≤ M} := MeasurableSet.of_discrete
    have h0 : ∀ᵐ k ∂ν, |k| ≤ M :=
      (ae_map_iff (hmeas 0).aemeasurable hm).2 hbound
    rw [← (hlaw x).map_eq] at h0
    exact (ae_map_iff (hmeas x).aemeasurable hm).1 h0
  · exact AhlbergHoffman.measurePreserving_comp_perm hind hlaw (Equiv.addLeft y)
  · set j : Fin d := ⟨0, hd⟩ with hj
    have hmove : ∀ s : Finset (Site d),
        ∀ᶠ n in atTop, Disjoint ((Equiv.addLeft (unit j))^[n] '' (s : Set (Site d))) s := by
      intro s
      have h : ∀ᶠ n : ℕ in atTop, ∀ a ∈ s, ∀ b ∈ s, n • unit j + a ≠ b := by
        refine s.eventually_all.2 fun a _ => s.eventually_all.2 fun b _ => ?_
        filter_upwards [eventually_gt_atTop (b j - a j).toNat] with n hn hab
        have h1 := congrFun hab j
        simp [unit] at h1
        omega
      filter_upwards [h] with n hn
      rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ hb
      rw [Equiv.coe_addLeft, add_left_iterate] at hb
      exact hn a ha _ hb rfl
    exact (AhlbergHoffman.ergodic_comp_perm hind hlaw hmove).toPreErgodic.prob_eq_zero_or_one hS
      (hinv (unit j))

end OdometerGrowth

#print axioms OdometerGrowth.iidIsErgodic
