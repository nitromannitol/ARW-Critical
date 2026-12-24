/-
The deferred-arrival exploration stops if the walk has a stabilizing list (o.408-420). The total
number of topplings along the run is bounded by that of the list, by least action. A move either
topples or shortens the queue or changes the phase, and the run cannot go on for ever without a
toppling: the first delivery of a new epoch goes to an unused site and is accepted.

"o." is orders.tex (173b5ae64274).
-/
import HighDimSeeded.Lower.Cuts.Explo

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The total number of topplings. -/
private def done_total (E : Exp d n) : ℕ := ∑ x, E.cnt x

/-- A delivery which is executed topples its site. -/
private lemma done_topples (deliver : ExploDeliverStmt) (κ : KEnvV (Torus d n) d)
    (hJ : ExploJumps κ) (H : ℕ) (E : Exp d n) (hst : ∀ x, actives (E.conf x) = 0)
    (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hex : E.forest = false ∨ E.accepts H y w) :
    done_total E < done_total (Exp.step κ H E) := by
  obtain ⟨_, hlt, hoff, _⟩ := deliver d n κ hJ E.conf E.cnt y hst
  have hc : (Exp.step κ H E).cnt
      = (localW tstep κ ∅ y (Function.update E.conf y (arrive (E.conf y)), E.cnt)).1.2 := by
    unfold Exp.step
    rw [hq]
    dsimp only
    split_ifs with hf ha
    · rfl
    · rcases hex with h | h
      · rw [h] at hf
        exact absurd hf Bool.false_ne_true
      · exact absurd h ha
    · rfl
  unfold done_total
  rw [hc]
  refine Finset.sum_lt_sum (fun x _ => ?_) ⟨y, Finset.mem_univ y, hlt⟩
  by_cases h : x = y
  · subst h
    exact hlt.le
  · exact (hoff x h).ge

private lemma done_rejects (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (y : Torus d n)
    (w : Vtx) (rest : List (Torus d n × Vtx)) (hq : E.queue = (y, w) :: rest)
    (hf : E.forest = true) (ha : ¬E.accepts H y w) :
    Exp.step κ H E
      = { E with queue := rest, dfr := E.dfr ++ [y], defer := E.defer + 1 } := by
  unfold Exp.step
  rw [hq]
  dsimp only
  rw [ite_eq_left hf, ite_eq_right ha]

private lemma done_close (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (hq : E.queue = [])
    (hf : E.forest = true) :
    Exp.step κ H E
      = { E with forest := false, queue := E.dfr.map fun y => (y, (0, [])), dfr := [] } := by
  unfold Exp.step
  rw [hq]
  dsimp only
  rw [ite_eq_left hf]

private lemma done_open (κ : KEnvV (Torus d n) d) (H : ℕ) (E : Exp d n) (hq : E.queue = [])
    (hf : E.forest = false) (y : Torus d n) (t : List (Torus d n)) (hb : E.bdry.dedup = y :: t) :
    (Exp.step κ H E).forest = true ∧ (Exp.step κ H E).acc = E.acc ∧
      ∃ w rest, (Exp.step κ H E).queue = (y, w) :: rest := by
  have hne : E.bdry ≠ [] := by
    intro h
    rw [h] at hb
    exact List.cons_ne_nil _ _ hb.symm
  unfold Exp.step
  rw [hq]
  dsimp only
  rw [ite_eq_right (by rw [hf]; exact Bool.false_ne_true), ite_eq_right hne]
  refine ⟨rfl, rfl, ?_⟩
  dsimp only
  rw [hb, List.mapIdx_cons]
  exact ⟨_, _, rfl⟩

theorem ExploDonePiece_holds : ExploDonePiece := by
  intro leastW deliver ghost used d n H κ α hJ ⟨l, hl, hs⟩
  set E : ℕ → Exp d n := fun k => exploRun κ H α k with hE
  have hsucc : ∀ k, E (k + 1) = Exp.step κ H (E k) := fun k => by
    simp only [hE, exploRun, Function.iterate_succ_apply']
  have hst : ∀ k x, actives ((E k).conf x) = 0 := fun k => (ghost d n H κ hJ α k).1
  have hbound : ∀ k, done_total (E k) ≤ ∑ x, l.count x := by
    intro k
    obtain ⟨L, hL, hrun⟩ := (ghost d n H κ hJ α k).2.2
    refine Finset.sum_le_sum fun x _ => ?_
    have h : (E k).cnt x = L.count x := by
      rw [← explo_runListK_count α κ L x, hrun]
    rw [h]
    exact (leastW (Torus d n) d tstep Set.univ ∅ α κ l hl hs).1 L hL x
  -- no move lowers the total
  have hmono : ∀ k, done_total (E k) ≤ done_total (E (k + 1)) := by
    intro k
    rw [hsucc]
    cases hq : (E k).queue with
    | nil =>
      have h : (Exp.step κ H (E k)).cnt = (E k).cnt := by
        unfold Exp.step
        rw [hq]
        dsimp only
        split_ifs <;> rfl
      unfold done_total
      rw [h]
    | cons a rest =>
      obtain ⟨y, w⟩ := a
      by_cases hex : (E k).forest = false ∨ (E k).accepts H y w
      · exact (done_topples deliver κ hJ H _ (hst k) y w rest hq hex).le
      · obtain ⟨hf, ha⟩ := not_or.1 hex
        rw [done_rejects κ H _ y w rest hq (Bool.not_eq_false _ ▸ hf) ha]
        exact le_rfl
  have progress : ∀ k, ∃ j, (E j).done ∨ done_total (E k) < done_total (E j) := by
    intro k
    by_contra hcon
    have hnd : ∀ j, ¬(E j).done := fun j h => hcon ⟨j, Or.inl h⟩
    have hle : ∀ j, done_total (E j) ≤ done_total (E k) := fun j =>
      not_lt.1 fun h => hcon ⟨j, Or.inr h⟩
    -- so no delivery is executed from `k` on
    have noex : ∀ j, k ≤ j → ∀ y w rest, (E j).queue = (y, w) :: rest →
        ¬((E j).forest = false ∨ (E j).accepts H y w) := by
      intro j hj y w rest hq hex
      have h1 := done_topples deliver κ hJ H _ (hst j) y w rest hq hex
      rw [← hsucc] at h1
      exact absurd ((monotone_nat_of_le_succ hmono hj).trans_lt h1) (not_lt.2 (hle _))
    have empties : ∀ (m j : ℕ), k ≤ j → (E j).queue.length = m →
        ∃ i, k ≤ i ∧ (E i).queue = [] := by
      intro m
      induction m with
      | zero => exact fun j hj h => ⟨j, hj, List.length_eq_zero_iff.1 h⟩
      | succ m ih =>
        intro j hj h
        cases hq : (E j).queue with
        | nil => exact ⟨j, hj, hq⟩
        | cons a rest =>
          obtain ⟨y, w⟩ := a
          obtain ⟨hf, ha⟩ := not_or.1 (noex j hj y w rest hq)
          refine ih (j + 1) (Nat.le_succ_of_le hj) ?_
          rw [hsucc, done_rejects κ H _ y w rest hq (Bool.not_eq_false _ ▸ hf) ha]
          rw [hq] at h
          exact Nat.succ.inj h
    obtain ⟨i, hi, hqi⟩ := empties _ k le_rfl rfl
    -- and we may take the phase of the deferred deliveries
    have closed : ∃ j, k ≤ j ∧ (E j).queue = [] ∧ (E j).forest = false := by
      cases hf : (E i).forest with
      | false => exact ⟨i, hi, hqi, hf⟩
      | true =>
        have h1 : E (i + 1) = _ := (hsucc i).trans (done_close κ H _ hqi hf)
        refine ⟨i + 1, Nat.le_succ_of_le hi, ?_, by rw [h1]⟩
        cases hd : (E i).dfr with
        | nil => rw [h1]; simp [hd]
        | cons y t =>
          refine absurd (Or.inl (by rw [h1])) (noex (i + 1) (Nat.le_succ_of_le hi) y (0, [])
            (t.map fun y => (y, (0, []))) ?_)
          rw [h1]
          simp [hd]
    obtain ⟨j, hj, hqj, hfj⟩ := closed
    have hb : (E j).bdry ≠ [] := fun h => hnd j ⟨hqj, hfj, h⟩
    cases hdd : (E j).bdry.dedup with
    | nil => exact hb (List.dedup_eq_nil _ |>.1 hdd)
    | cons y t =>
      obtain ⟨_, hacc, w, rest, hqq⟩ := done_open κ H _ hqj hfj y t hdd
      have hy : y ∈ (E j).bdry :=
        List.mem_dedup.1 (by rw [hdd]; exact List.mem_cons_self)
      have hun : ¬(E j).used y := (used d n H κ α j).1 y hy
      refine noex (j + 1) (Nat.le_succ_of_le hj) y w rest (by rw [hsucc]; exact hqq)
        (Or.inr fun w' hw' => ?_)
      rw [hsucc, hacc] at hw'
      exact absurd ⟨w', hw'⟩ hun
  have run : ∀ m k, ∑ x, l.count x - done_total (E k) ≤ m → ∃ N, (E N).done := by
    intro m
    induction m with
    | zero =>
      intro k hk
      obtain ⟨j, h | h⟩ := progress k
      · exact ⟨j, h⟩
      · have := hbound j
        omega
    | succ m ih =>
      intro k hk
      obtain ⟨j, h | h⟩ := progress k
      · exact ⟨j, h⟩
      · have := hbound j
        exact ih j (by omega)
  exact run _ 0 le_rfl

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.ExploDonePiece_holds
