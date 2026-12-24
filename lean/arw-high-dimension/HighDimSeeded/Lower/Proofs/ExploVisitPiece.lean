/-
o.418: at the end of the exploration the used sites are the visited sites of the ordinary
stabilization. A used site has been toppled, so it was visited; a visited site which is not used
has not been toppled, so it still has an active particle, but the final state is stable.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Explo
import HighDimSeeded.Proofs.Shared.Counts

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- An accepted delivery topples the site, so a used site has a positive count. -/
private lemma visit_cnt (deliver : ExploDeliverStmt) (ghost : ExploGhostStmt) (H : ℕ)
    (κ : KEnvV (Torus d n) d) (hJ : ExploJumps κ) (α : Torus d n →₀ ℕ) (k : ℕ) :
    ∀ x, (exploRun κ H α k).used x → (exploRun κ H α k).cnt x ≠ 0 := by
  classical
  induction k with
  | zero =>
    rintro x ⟨w, hw⟩
    exact absurd hw List.not_mem_nil
  | succ k ih =>
    have hstab := (ghost d n H κ hJ α k).1
    have hs : exploRun κ H α (k + 1) = Exp.step κ H (exploRun κ H α k) :=
      Function.iterate_succ_apply' _ _ _
    rw [hs]
    generalize exploRun κ H α k = E at ih hstab ⊢
    intro x hx
    rcases hq : E.queue with _ | ⟨⟨y, w⟩, rest⟩
    · have h : (Exp.step κ H E).acc = E.acc ∧ (Exp.step κ H E).cnt = E.cnt := by
        unfold Exp.step
        rw [hq]
        dsimp only
        split_ifs <;> exact ⟨rfl, rfl⟩
      rw [h.2]
      exact ih x (by simpa only [Exp.used, h.1] using hx)
    · obtain ⟨-, hy, hne, -⟩ := deliver d n κ hJ E.conf E.cnt y hstab
      set t := localW tstep κ ∅ y (Function.update E.conf y (arrive (E.conf y)), E.cnt) with ht
      have hpos : t.1.2 y ≠ 0 := by omega
      have hmono : ∀ z, E.cnt z ≠ 0 → t.1.2 z ≠ 0 := by
        intro z hz
        by_cases h : z = y
        · rw [h]
          exact hpos
        · rwa [hne z h]
      unfold Exp.step at hx ⊢
      rw [hq] at hx ⊢
      dsimp only at hx ⊢
      rw [← ht] at hx ⊢
      split_ifs at hx ⊢ with hf ha
      · obtain ⟨w', hw'⟩ := hx
        change (x, w') ∈ E.acc ++ [(y, w)] at hw'
        change t.1.2 x ≠ 0
        rcases List.mem_append.1 hw' with h | h
        · exact hmono x (ih x ⟨w', h⟩)
        · rw [List.mem_singleton, Prod.mk.injEq] at h
          rw [h.1]
          exact hpos
      · exact ih x hx
      · exact hmono x (ih x hx)

/-- A site which is not toppled keeps an active particle once it has one. -/
private lemma visit_keeps (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d) (x : Torus d n)
    (l m : List (Torus d n)) (hm : x ∉ m) (h : 0 < actives ((runListK tstep α κ l).1 x)) :
    0 < actives ((runListK tstep α κ (l ++ m)).1 x) := by
  induction m using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton m y ih =>
    rw [List.mem_append, not_or, List.mem_singleton] at hm
    rw [← List.append_assoc, Counts.run_fst_append, Counts.useK_off hm.2]
    split_ifs
    · generalize (runListK tstep α κ (l ++ m)).1 x = o
      cases o <;> simp [arrive, actives]
    · exact ih hm.1

theorem ExploVisitPiece_holds : ExploVisitPiece := by
  intro leastW deliver ghost used d n H κ α hJ N hN x
  have hcount := visit_cnt deliver ghost H κ hJ α N x
  obtain ⟨hstab, hdfr, hgh⟩ := ghost d n H κ hJ α N
  have husd := (used d n H κ α N).2 x
  generalize exploRun κ H α N = E at hN hcount hstab hdfr hgh husd ⊢
  obtain ⟨hq, hf, hb⟩ := hN
  have hfull : exploFull E = E.conf := by
    funext z
    unfold exploFull exploPend
    rw [hq, hdfr hf, hb]
    rfl
  obtain ⟨L, hL, hrun⟩ := hgh
  rw [hfull] at hrun
  have hSt : StableW tstep Set.univ ∅ α κ L := by
    intro z _
    rw [hrun]
    exact (hstab z).le.trans (Nat.zero_le _)
  obtain ⟨-, -, hvis⟩ := leastW (Torus d n) d tstep Set.univ ∅ α κ L hL hSt
  have hc : E.cnt x = L.count x := by
    rw [← explo_runListK_count α κ L x, hrun]
  have hv : κ ∈ visT α ∅ x ↔ x ∈ VisitedW tstep Set.univ ∅ α κ := by
    simp [visT]
  rw [hv, hvis]
  constructor
  · intro hx
    have hmem : x ∈ L := List.count_pos_iff.1 (by
      have := hcount hx
      omega)
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
    refine ⟨trivial, i, hi.le, ?_⟩
    have h := (hL i hi).2
    rw [he] at h
    exact (Nat.zero_le _).trans_lt h
  · rintro ⟨-, k, -, hpos⟩
    by_contra hnu
    have h0 : L.count x = 0 := by
      rw [← hc]
      by_contra h
      exact hnu (husd h)
    have hnot : x ∉ L.drop k := fun h =>
      List.count_eq_zero.1 h0 (List.mem_of_mem_drop h)
    have hend := visit_keeps α κ x (L.take k) (L.drop k) hnot hpos
    rw [List.take_append_drop, hrun] at hend
    exact hend.ne' (hstab x)

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.ExploVisitPiece_holds
