import StoredChips.Claims.TwoSidedChain
import StoredChips.InvariantProbability
import StoredChips.SiteLaw

/-!
The two-sided stationary chain of a rule exists and its law is invariant under shifts,
since its shift is again a site law with the same invariant probability. Independent copies at the
sites of any law invariant under shifts are a stationary law of the heights.
-/

open MeasureTheory

namespace HeightStacks

open StoredChips (Rule)

variable {R : Rule}

theorem measurable_seq_move (m : ℤ) :
    Measurable (Seq.move (Ht := Fin (R.B + 1)) m) :=
  measurable_comap_iff.2 (Measurable.of_eval fun k =>
    (measurable_pi_apply (m + k)).comp measurable_seq_val)

/-- Independent copies at the sites of a law invariant under shifts are a stationary law of the
heights. -/
theorem stationary_prodLaw {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht]
    {κ : Measure (Seq Ht)} (h : SiteStationary κ) (V : Type) [Fintype V] [DecidableEq V] :
    Stationary (prodLaw κ V) := by
  have := h.prob
  refine ⟨by unfold prodLaw; infer_instance, fun n => ?_⟩
  have hm : Measurable (shiftBits (Ht := Ht) n) := Measurable.of_eval fun i =>
    (h.shift (n i)).measurable.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  change (Measure.infinitePi fun _ : V => κ).map (fun b i => (b i).move (n i))
    = Measure.infinitePi fun _ : V => κ
  rw [Measure.infinitePi_map_pi _ fun i => (h.shift (n i)).measurable]
  simp only [fun i => (h.shift (n i)).map_eq]

/-- Proof of `P3a1`. -/
theorem P3a1_holds : P3a1 := by
  refine ⟨fun R => ?_, fun Ht _ _ _ _ κ h V _ _ => stationary_prodLaw h V⟩
  obtain ⟨nu, hnu⟩ := (P1_holds R).1
  obtain ⟨κ₀, h₀⟩ := exists_isSiteLaw hnu
  have hex : ∃ κ, ∃ mu, IsSiteLaw R mu κ := ⟨κ₀, nu, h₀⟩
  have hsite : ∃ mu, IsSiteLaw R mu (siteLaw R) := by
    rw [siteLaw, dite_eq_left hex]
    exact hex.choose_spec
  have hstat : SiteStationary (siteLaw R) := by
    obtain ⟨mu, h⟩ := hsite
    have := h.prob
    have hshift : ∀ m : ℤ, (siteLaw R).map (Seq.move m) = siteLaw R := by
      intro m
      refine IsSiteLaw.unique h.invariant ⟨h.invariant, ?_, fun a n g => ?_⟩ h
      · exact (Measure.isProbabilityMeasure_map_iff (measurable_seq_move m).aemeasurable).2
          inferInstance
      · have hs : MeasurableSet
            {s : Seq (Fin (R.B + 1)) | ∀ i : Fin (n + 1), s.1 (a + (i : ℕ)) = g i} := by
          rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i =>
            (measurableSet_singleton (g i)).preimage
              ((measurable_pi_apply _).comp measurable_seq_val)
        rw [Measure.map_apply (measurable_seq_move m) hs, ← h.window (m + a) n g]
        refine congrArg (siteLaw R) (Set.ext fun s => forall_congr' fun i => ?_)
        change s.1 (m + (a + (i : ℕ))) = g i ↔ s.1 (m + a + (i : ℕ)) = g i
        rw [add_assoc]
    exact ⟨h.prob, fun m => ⟨measurable_seq_move m, hshift m⟩⟩
  exact ⟨hsite, hstat⟩

end HeightStacks

#print axioms HeightStacks.P3a1_holds
