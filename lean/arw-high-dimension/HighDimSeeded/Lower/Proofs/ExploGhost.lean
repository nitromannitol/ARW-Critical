/-
Along the exploration the state is stable, and with the pending deliveries made it is reached by a
legal list of topplings.
-/
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- Only the number of pending deliveries at each site matters. -/
private lemma full_eq (E : Exp d n) (c : Torus d n → ℕ) (f : Torus d n → Option ℕ)
    (h : ∀ x, (exploPend E).count x = c x) (e : E.conf = f) :
    exploFull E = fun x => arrive^[c x] (f x) := by
  funext x
  unfold exploFull
  rw [h x, e]

theorem ExploGhostPiece_holds : ExploGhostPiece := by
  classical
  intro deliver d n H κ hj α k
  have main : ∀ k, (∀ x, actives ((exploRun κ H α k).conf x) = 0) ∧
      ExploGhost α κ (exploFull (exploRun κ H α k)) (exploRun κ H α k).cnt := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun x => ?_, [], fun k hk => absurd hk (Nat.not_lt_zero _), ?_⟩
      · change actives (if κ.1.1 x then none else some 0) = 0
        split <;> rfl
      · refine Prod.ext (funext fun x => ?_) rfl
        change arrive^[α x] (if κ.1.1 x then none else some 0)
          = arrive^[(Finsupp.toMultiset α).toList.count x] (if κ.1.1 x then none else some 0)
        rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
    | succ k ih =>
      have I := exploInv_run κ H α k
      rw [exploRun_succ]
      set E := exploRun κ H α k with hE
      obtain ⟨hst, hgh⟩ := ih
      -- one delivery to `y`, with `c` counting the other pending ones
      have step : ∀ y (c : Torus d n → ℕ),
          (∀ x, (exploPend E).count x = c x + if x = y then 1 else 0) →
          (∀ x, actives ((exploT κ E y).1.1 x) = 0) ∧
            ExploGhost α κ (fun x => arrive^[c x + (exploT κ E y).2.count x]
              ((exploT κ E y).1.1 x)) (exploT κ E y).1.2 := by
        intro y c hc
        have h := deliver d n κ hj E.conf E.cnt y hst
        refine ⟨h.1, h.2.2.2.2 α c ?_⟩
        rw [full_eq E (fun x => c x + if x = y then 1 else 0) E.conf hc rfl] at hgh
        exact hgh
      have one : ∀ (x y : Torus d n) (l : List (Torus d n)),
          (y :: l).count x = l.count x + if x = y then 1 else 0 := by
        intro x y l
        by_cases h : x = y
        · subst h
          simp
        · simp [h, Ne.symm h]
      have head : ∀ y (w : Vtx) rest, E.queue = (y, w) :: rest → ∀ x, (exploPend E).count x
          = (rest.map Prod.fst ++ E.dfr ++ E.bdry).count x + if x = y then 1 else 0 := by
        intro y w rest hq x
        simp only [exploPend, hq, List.map_cons, List.cons_append, one]
      -- a move which only moves deliveries around
      have same : ∀ E' : Exp d n, E'.conf = E.conf → E'.cnt = E.cnt →
          (∀ x, (exploPend E').count x = (exploPend E).count x) →
          (∀ x, actives (E'.conf x) = 0) ∧ ExploGhost α κ (exploFull E') E'.cnt := by
        intro E' h1 h2 h3
        refine ⟨by rw [h1]; exact hst, ?_⟩
        rw [full_eq E' (fun x => (exploPend E).count x) E.conf h3 h1, h2]
        exact hgh
      refine explo_step_cases κ H E
        (fun E' => (∀ x, actives (E'.conf x) = 0) ∧ ExploGhost α κ (exploFull E') E'.cnt)
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro y w rest hq _ _
        obtain ⟨h1, h2⟩ := step y _ (head y w rest hq)
        refine ⟨h1, ?_⟩
        rw [full_eq _ (fun x => (rest.map Prod.fst ++ E.dfr ++ E.bdry).count x
          + (exploT κ E y).2.count x) (exploT κ E y).1.1 (fun x => ?_) rfl]
        · exact h2
        · have e : ((exploT κ E y).2.mapIdx fun i z => (z, ((w.1, w.2 ++ [i]) : Vtx))).map
              Prod.fst = (exploT κ E y).2 :=
            List.ext_getElem (by simp) fun i _ _ => by simp
          simp only [exploPend, List.map_append, e, List.count_append]
          omega
      · intro y w rest hq _ _
        refine same _ rfl rfl fun x => ?_
        rw [head y w rest hq x]
        have e : [y].count x = if x = y then 1 else 0 := by
          rw [one, List.count_nil, Nat.zero_add]
        simp only [exploPend, List.count_append, e]
        omega
      · intro y w rest hq _
        obtain ⟨h1, h2⟩ := step y _ (head y w rest hq)
        refine ⟨h1, ?_⟩
        rw [full_eq _ (fun x => (rest.map Prod.fst ++ E.dfr ++ E.bdry).count x
          + (exploT κ E y).2.count x) (exploT κ E y).1.1 (fun x => ?_) rfl]
        · exact h2
        · have e := (List.filter_append_perm (fun z => decide (E.used z))
            (exploT κ E y).2).count_eq x
          rw [List.count_append] at e
          have e' : (((exploT κ E y).2.filter fun z => decide (E.used z)).map
              fun z => (z, w)).map Prod.fst
              = (exploT κ E y).2.filter fun z => decide (E.used z) := by
            rw [List.map_map]
            exact List.map_id _
          simp only [exploPend, List.map_append, e', List.count_append, ← e]
          omega
      · intro hq _
        refine same _ rfl rfl fun x => ?_
        have e : (E.dfr.map fun y => (y, ((0, []) : Vtx))).map Prod.fst = E.dfr := by
          rw [List.map_map]
          exact List.map_id _
        simp [exploPend, e, hq]
      · intro _ _ _
        exact ⟨hst, hgh⟩
      · intro hq hf _
        refine same _ rfl rfl fun x => ?_
        have e : (E.bdry.dedup.mapIdx fun i y => (y, ((E.trees + i, []) : Vtx))).map Prod.fst
            = E.bdry.dedup :=
          List.ext_getElem (by simp) fun i _ _ => by simp
        have h1 : E.bdry.dedup.count x ≤ E.bdry.count x := (List.dedup_sublist _).count_le x
        simp only [exploPend, e, hq, I.dfr_late hf, List.map_nil, List.nil_append,
          List.append_nil, List.count_append, List.count_diff]
        omega
  exact ⟨(main k).1, (exploInv_run κ H α k).dfr_late, (main k).2⟩

end ArwHighDim.Seeded.Lower.LowerCut
