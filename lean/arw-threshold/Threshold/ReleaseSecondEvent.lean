/-
The events of a second run: their measurability, what they read and that they are disjoint.
-/
import Threshold.ReleaseSecondReturn
import Threshold.WeakRunMeas

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ} {ω : Env d}

/-! ## The events -/

/-- A second run: a weak run `L` of `v`, the return after `k` topplings of the neighbour, and a
continuation `m` which ends stable for the weak thresholds. -/
def releaseWit (K : Finset (Site d)) (v : Site d) (p : Fin d × Bool) (L : List (Site d)) (k : ℕ)
    (m : List (Site d)) (ω : Env d) : Prop :=
  LegalFor (thr K {v}) ω L ∧ StableFor (thr K {v}) ω L ∧ (runList ω L).1 v = some 1 ∧
    ω.2 v (L.count v) = some p ∧
    releaseSteps (p.1, !p.2) ((runList ω L).1 (nbr v p))
      (fun j => ω.2 (nbr v p) (L.count (nbr v p) + j)) k ∧
    LegalFor (thr K ∅) ω (releasePre v p L k ++ m) ∧
    (∀ (i : ℕ) (h : i < m.length),
      thr K {v} m[i] ≤ (actives ((runList ω (releasePre v p L k ++ m.take i)).1 m[i]) : ℕ∞)) ∧
    StableFor (thr K {v}) ω (releasePre v p L k ++ m)

/-- The heights of a second run are `g` on `K`. -/
def releaseEvent (K : Finset (Site d)) (v : Site d) (p : Fin d × Bool) (g : K → ℕ) :
    Set (Env d) :=
  {ω | ∃ L k m, releaseWit K v p L k m ω ∧ ∀ x : K, (releasePre v p L k ++ m).count ↑x = g x}

lemma release_heights {K : Finset (Site d)} {g : K → ℕ} {M : List (Site d)}
    (hM : LegalFor (thr K ∅) ω M) (hg : ∀ x : K, M.count ↑x = g x) (x : Site d) :
    relHeights K g x = M.count x := by
  unfold relHeights
  split_ifs with h
  · exact (hg ⟨x, h⟩).symm
  · refine (List.count_eq_zero.2 fun hx => h ?_).symm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact Weak.mem_of_legal_thr (hM i hi)

private lemma release_letter_meas (x : Site d) (j : ℕ) (i : Instr d) :
    MeasurableSet {ω : Env d | ω.2 x j = i} :=
  (measurableSet_singleton i).preimage
    ((measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd))

private lemma release_steps_meas (hM : MeasurePiece) (hd : 1 ≤ d) (q : Fin d × Bool)
    (L : List (Site d)) (w : Site d) (c k : ℕ) :
    MeasurableSet {ω : Env d |
      releaseSteps q ((runList ω L).1 w) (fun j => ω.2 w (c + j)) k} := by
  simp only [releaseSteps, Set.ofPred_or, Set.ofPred_and, Set.ofPred_exists, Set.ofPred_forall]
  refine MeasurableSet.union ?_ ?_
  · exact (Weak.meas_run hM hd L w fun o => o = some 0).inter
      ((release_letter_meas _ _ _).inter (MeasurableSet.const _))
  refine (Weak.meas_run hM hd L w fun o => o = none).inter (MeasurableSet.iUnion fun n => ?_)
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    release_letter_meas _ _ _).inter (MeasurableSet.union ?_ ?_)
  · exact (release_letter_meas _ _ _).inter (MeasurableSet.const _)
  · exact MeasurableSet.iUnion fun r =>
      (MeasurableSet.iInter fun _ => MeasurableSet.const _).inter
      ((release_letter_meas _ _ _).inter
        ((release_letter_meas _ _ _).inter (MeasurableSet.const _)))

lemma release_event_meas (hM : MeasurePiece) (hd : 1 ≤ d) (K : Finset (Site d))
    (v : Site d) (p : Fin d × Bool) (g : K → ℕ) : MeasurableSet (releaseEvent K v p g) := by
  unfold releaseEvent
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun m => ?_
  simp only [releaseWit, Set.ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  refine (Weak.meas_legal hM hd _ _).inter ((Weak.meas_stable hM hd _ _).inter
    ((Weak.meas_run hM hd L v fun o => o = some 1).inter ((release_letter_meas _ _ _).inter
    ((release_steps_meas hM hd _ _ _ _ _).inter ((Weak.meas_legal hM hd _ _).inter
    (MeasurableSet.inter ?_ (Weak.meas_stable hM hd _ _)))))))
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun h =>
    Weak.meas_run hM hd (releasePre v p L k ++ m.take i) m[i]
      fun o => thr K {v} m[i] ≤ (actives o : ℕ∞)

/-- The event reads only the instructions below its heights. -/
lemma release_event_read {K : Finset (Site d)} {v : Site d} {p : Fin d × Bool}
    {g : K → ℕ} {ω ω' : Env d} (h1 : ω.1 = ω'.1)
    (h2 : ∀ x j, j < relHeights K g x → ω.2 x j = ω'.2 x j)
    (h : ω ∈ releaseEvent K v p g) : ω' ∈ releaseEvent K v p g := by
  obtain ⟨L, k, m, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, hg⟩ := h
  refine ⟨L, k, m, ?_, hg⟩
  set M := releasePre v p L k ++ m with hMdef
  have hh := release_heights a6 hg
  have rd : ∀ l : List (Site d), (∀ x, l.count x ≤ M.count x) →
      runList ω' l = runList ω l ∧ ∀ th : Site d → ℕ∞, LegalFor th ω l → LegalFor th ω' l :=
    fun l hl => WeakRunPiece_holds.2.2.2.2.2.2.2.1 d ω ω' l h1
      fun x j hj => h2 x j (by rw [hh]; exact hj.trans_le (hl x))
  have hM : M = L ++ ([v] ++ List.replicate k (nbr v p) ++ m) := by
    simp [hMdef, releasePre, List.append_assoc]
  have hL := rd L fun x => by rw [hM, List.count_append]; omega
  have hcv : L.count v < M.count v := by
    rw [hM, List.count_append, List.count_append, List.count_append, List.count_singleton_self]
    omega
  have hcw : L.count (nbr v p) + k ≤ M.count (nbr v p) := by
    rw [hM, List.count_append, List.count_append, List.count_append, List.count_replicate_self]
    omega
  have hMM := rd M fun _ => le_rfl
  refine ⟨hL.2 _ a1, ?_, ?_, ?_, ?_, hMM.2 _ a6, fun i hi => ?_, ?_⟩
  · intro x
    rw [hL.1]
    exact a2 x
  · rw [hL.1]; exact a3
  · rw [← h2 v _ (by rw [hh]; exact hcv)]; exact a4
  · rw [hL.1]
    exact releaseSteps_congr a5 fun j hj => h2 _ _ (by rw [hh]; omega)
  · have hpre := rd (releasePre v p L k ++ m.take i) fun x => by
      rw [hMdef, List.count_append, List.count_append]
      exact Nat.add_le_add_left ((List.take_sublist i m).count_le x) _
    rw [hpre.1]
    exact a7 i hi
  · intro x
    rw [hMM.1]
    exact a8 x

/-- Two second runs have the same heights. -/
lemma release_event_unique (hLA : LeastActionPiece) {K : Finset (Site d)} {v : Site d}
    {p : Fin d × Bool} {g g' : K → ℕ} (h : ω ∈ releaseEvent K v p g)
    (h' : ω ∈ releaseEvent K v p g') : g = g' := by
  obtain ⟨L, k, m, ⟨a1, a2, -, -, a5, a6, a7, a8⟩, hg⟩ := h
  obtain ⟨L', k', m', ⟨b1, b2, -, -, b5, b6, b7, b8⟩, hg'⟩ := h'
  have hL : runList ω L = runList ω L' :=
    (hLA d _ ω (Weak.one_le_thr K {v}) L L' a1 b1 b2).2 a2
  have hc : ∀ x, L'.count x = L.count x := fun x => by
    rw [← runList_snd ω L', ← hL, runList_snd]
  rw [hc, ← hL] at b5
  have hk : k' = k := releaseSteps_unique b5 a5
  subst hk
  have hP : ∀ l, runList ω (releasePre v p L' k' ++ l) = runList ω (releasePre v p L k' ++ l) := by
    intro l
    simp only [releasePre, List.append_assoc, runList_append ω L, runList_append ω L', hL]
  have hcount : ∀ l x, (releasePre v p L' k' ++ l).count x = (releasePre v p L k' ++ l).count x :=
    fun l x => by rw [← runList_snd ω, hP, runList_snd]
  have le1 := release_suffix_le (m := m) (m' := m') (Weak.one_le_thr K ∅)
    (Weak.thr_empty_le K {v}) a6 a8 fun i hi => by rw [← hP]; exact b7 i hi
  have le2 := release_suffix_le (m := m') (m' := m) (P := releasePre v p L k')
    (Weak.one_le_thr K ∅) (Weak.thr_empty_le K {v})
    (legalFor_append.2 ⟨a6.of_append, fun i hi => by
      rw [← hP]
      exact (Weak.thr_empty_le K {v} _).trans (b7 i hi)⟩)
    (fun x => by rw [← hP]; exact b8 x) a7
  funext x
  rw [← hg x, ← hg' x, hcount]
  exact le_antisymm (le2 x) (le1 x)

end ArwThreshold
