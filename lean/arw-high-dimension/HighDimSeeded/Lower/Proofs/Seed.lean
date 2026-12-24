/-
Lower half of the seeded theorem: the single seed is below one arrival at the origin of the
i.i.d. environment (o.501). The two runs use the same instructions, and a topple which is legal
in the smaller state stays legal in the larger one and keeps the order.
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.StateOrder

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

private lemma run_le {d : ℕ} (ω : Env d) (l : List (Site d)) (hl : Legal ω l) :
    (∀ x, rank ((ArwThreshold.runList ω l).1 x) ≤ rank ((runListA (Finsupp.single 0 1) ω l).1 x)) ∧
      (ArwThreshold.runList ω l).2 = (runListA (Finsupp.single 0 1) ω l).2 ∧
      LegalA (Finsupp.single 0 1) ω l := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun x => ?_, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    change rank (initState ω.1 x) ≤ rank (initStateA (Finsupp.single 0 1) ω.1 x)
    unfold initState initStateA
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ite_eq_left rfl, Finsupp.single_eq_same]
      cases ω.1 0 <;> simp [rank, arrive]
    · rw [ite_eq_right hx, Finsupp.single_eq_of_ne hx]
      rfl
  | append_singleton l a ih =>
    have hpre : Legal ω l := by
      intro k hk
      have h := hl k (by rw [List.length_append]; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at h
    have ha : 0 < actives ((ArwThreshold.runList ω l).1 a) := by
      have h := hl l.length (by simp)
      simpa using h
    obtain ⟨h1, h2, h3⟩ := ih hpre
    have haA : 0 < actives ((runListA (Finsupp.single 0 1) ω l).1 a) := by
      obtain ⟨_, k, _, hk, _⟩ := rank_actives (h1 a) ha
      rw [hk]
      exact Nat.succ_pos k
    have hstep : ArwThreshold.runList ω (l ++ [a])
        = toppleAt d (stk ω) (ArwThreshold.runList ω l) a := by
      simp [ArwThreshold.runList]
    have hstepA : runListA (Finsupp.single 0 1) ω (l ++ [a])
        = toppleAt d (stk ω) (runListA (Finsupp.single 0 1) ω l) a := by
      simp [runListA]
    refine ⟨fun x => ?_, ?_, fun k hk => ?_⟩
    · rw [hstep, hstepA]
      unfold toppleAt
      rw [← h2]
      exact rank_use a _ h1 ha x
    · rw [hstep, hstepA]
      unfold toppleAt
      rw [h2]
    · rcases lt_or_ge k l.length with hkl | hkl
      · rw [List.take_append_of_le_length hkl.le, List.getElem_append_left hkl]
        exact h3 k hkl
      · have hk' : k = l.length := by
          rw [List.length_append, List.length_singleton] at hk
          omega
        subst hk'
        simpa using haA

theorem SeedStmt_holds : SeedStmt := by
  intro d ω
  refine Set.encard_le_encard fun x hx => ?_
  obtain ⟨l, hl, hx⟩ := hx
  obtain ⟨h1, _, h3⟩ := run_le ω l hl
  obtain ⟨_, k, _, hk, _⟩ := rank_actives (h1 x) hx
  exact ⟨l, h3, by rw [hk]; exact Nat.succ_pos k⟩

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.SeedStmt_holds
