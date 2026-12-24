/-
The number of visited sites is measurable.
-/
import HighDimSeeded.Lower.Proofs.Shared.KeepAll

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

theorem MeasRAStmt_holds : MeasRAStmt := by
  intro d _ α
  have hge : ∀ n : ℕ, MeasurableSet {ω : Env d | (n : ℕ∞) ≤ RA α ω} := by
    intro n
    have e : {ω : Env d | (n : ℕ∞) ≤ RA α ω} =
        ⋃ F : Finset (Site d), ⋃ _ : F.card = n, ⋂ x ∈ F, {ω : Env d | x ∈ VisitedA α ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      constructor
      · intro h
        obtain ⟨t, ht, hc⟩ := Set.exists_subset_encard_eq h
        have hf : t.Finite := Set.finite_of_encard_eq_coe hc
        refine ⟨hf.toFinset, ?_, fun x hx => ht (hf.mem_toFinset.1 hx)⟩
        rw [hf.encard_eq_coe_toFinset_card] at hc
        exact_mod_cast hc
      · rintro ⟨F, rfl, hF⟩
        rw [← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard fun x hx => hF x hx
    rw [e]
    exact .iUnion fun F => .iUnion fun _ =>
      .biInter F.countable_toSet fun x _ => measurableSet_visitedA α x
  refine measurable_to_countable' fun c => ?_
  cases c with
  | top =>
    have e : (RA α : Env d → ℕ∞) ⁻¹' {⊤} = ⋂ n : ℕ, {ω : Env d | (n : ℕ∞) ≤ RA α ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h n
        rw [h]
        exact le_top
      · intro h
        by_contra hne
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
        have := h (m + 1)
        rw [← hm, Nat.cast_le] at this
        omega
    rw [e]
    exact .iInter hge
  | coe n =>
    have e : (RA α : Env d → ℕ∞) ⁻¹' {(n : ℕ∞)} =
        {ω : Env d | (n : ℕ∞) ≤ RA α ω} \ {ω : Env d | ((n + 1 : ℕ) : ℕ∞) ≤ RA α ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      generalize RA α ω = a
      cases a with
      | top => simp
      | coe m =>
        simp only [Nat.cast_inj, Nat.cast_le]
        omega
    rw [e]
    exact (hge n).diff (hge (n + 1))

#print axioms MeasRAStmt_holds

end ArwHighDim.Seeded.Lower
