import LongRange.Seed.BoxReadDefs
import LongRange.Seed.OpenFlags

/-!
The state of the reading of one box trial: the queue is that of an exploration of a binary tree,
and one step changes the data held at a site in a known way.
-/

open MeasureTheory ArwMonotonicity

namespace ArwLongrange.StageB.BoxRead

variable {d : ℕ}

/-! ## The state of the reading -/

/-- The state after `s` steps of reading the values `v`. -/
def schedState (x₀ : Site d) (v : ℕ → ReadVal d) (s : ℕ) : SchedState d :=
  (List.range s).foldl (fun σ s => schedStep x₀ (fun t => v (4 * s + t.val)) σ)
    (([], [([], x₀)]), [])

lemma schedState_succ (x₀ : Site d) (v : ℕ → ReadVal d) (s : ℕ) :
    schedState x₀ v (s + 1) = schedStep x₀ (fun t => v (4 * s + t.val)) (schedState x₀ v s) := by
  simp [schedState, List.range_succ]

/-- The number of visits at `x`. -/
def visits (x : Site d) (σ : SchedState d) : ℕ :=
  (σ.1.1.filter fun v => decide (v.pos = x)).length

/-- The number of children of the visit about to be made at `x`. -/
def kids (x₀ x : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) : ℕ :=
  1 + (oldBit x₀ x σ r).toNat - ((r 1).2.1).toNat

/-- The first jump at `x` which has not been used. -/
def nextFree (x₀ x : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) : ℕ :=
  if visits x σ = 0 then 0
  else visits x σ + (startBit x₀ x σ r).toNat - (oldBit x₀ x σ r).toNat

/-- The children of the head visit and their marks. -/
def outList (x₀ x : Site d) (w : List (Fin 2)) (σ : SchedState d) (r : Fin 4 → ReadVal d) :
    List (List (Fin 2) × TrialMark d) :=
  (List.range (kids x₀ x σ r)).map fun t =>
    (w ++ [Fin.ofNat 2 t], (r (Fin.ofNat 4 (2 + t))).2.2)

lemma schedStep_nil (x₀ : Site d) (r : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = []) :
    schedStep x₀ r σ = σ := by
  simp only [schedStep, h]

lemma schedStep_cons (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) :
    schedStep x₀ r σ =
      ((⟨w, x, (r 1).2.1⟩ :: σ.1.1,
          rest ++ ((outList x₀ x w σ r).filter fun p => decide (p.2.1.1 = 0)).map
            fun p => (p.1, x + p.2.1.2)),
        if σ.2.any (fun p => decide (p.1 = x)) then σ.2 else (x, startBit x₀ x σ r) :: σ.2) := by
  simp only [schedStep, h, outList, kids]

lemma kids_le (x₀ x : Site d) (σ : SchedState d) (r : Fin 4 → ReadVal d) : kids x₀ x σ r ≤ 2 := by
  have := Bool.toNat_le (oldBit x₀ x σ r)
  unfold kids
  omega

/-- What holds of every state reached. -/
structure Good (x₀ : Site d) (σ : SchedState d) : Prop where
  nodup : (σ.1.1.map Visit.addr ++ σ.1.2.map Prod.fst).Nodup
  parent : ∀ a ∈ σ.1.1.map Visit.addr ++ σ.1.2.map Prod.fst,
    a = [] ∨ ∃ w c, a = w ++ [c] ∧ w ∈ σ.1.1.map Visit.addr
  keys : ∀ y, (∃ p ∈ σ.2, p.1 = y) ↔ ∃ v ∈ σ.1.1, v.pos = y
  root : (σ.1.1 = [] ∧ σ.1.2 = [([], x₀)]) ∨
    ((∃ v ∈ σ.1.1, v.pos = x₀) ∧ ∀ q ∈ σ.1.2, q.1 ≠ [])

lemma good_step (x₀ : Site d) (r : Fin 4 → ReadVal d) (σ : SchedState d) (h : Good x₀ σ) :
    Good x₀ (schedStep x₀ r σ) := by
  rcases hq : σ.1.2 with _ | ⟨⟨w, x⟩, rest⟩
  · rwa [schedStep_nil x₀ r σ hq]
  rw [schedStep_cons x₀ x w rest r σ hq]
  have hnd := h.nodup
  have hpar := h.parent
  rw [hq, List.map_cons] at hnd hpar
  set new := ((outList x₀ x w σ r).filter fun p => decide (p.2.1.1 = 0)).map
    fun p => (p.1, x + p.2.1.2) with hnew
  have hsub : (new.map Prod.fst).Sublist
      ((List.range (kids x₀ x σ r)).map fun t => w ++ [Fin.ofNat 2 t]) := by
    have h1 : new.map Prod.fst
        = ((outList x₀ x w σ r).filter fun p => decide (p.2.1.1 = 0)).map Prod.fst := by
      rw [hnew, List.map_map]
      rfl
    have h2 : (outList x₀ x w σ r).map Prod.fst
        = (List.range (kids x₀ x σ r)).map fun t => w ++ [Fin.ofNat 2 t] := by
      rw [outList, List.map_map]
      rfl
    rw [h1, ← h2]
    exact List.filter_sublist.map _
  have hkid : ∀ a ∈ new.map Prod.fst, ∃ c, a = w ++ [c] := by
    intro a ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 (hsub.subset ha)
    exact ⟨_, rfl⟩
  have hw : w ∉ σ.1.1.map Visit.addr := fun hw =>
    (List.nodup_append.1 hnd).2.2 w hw w List.mem_cons_self rfl
  have hperm : ((w :: σ.1.1.map Visit.addr) ++ (rest.map Prod.fst ++ new.map Prod.fst)).Perm
      ((σ.1.1.map Visit.addr ++ w :: rest.map Prod.fst) ++ new.map Prod.fst) := by
    rw [List.append_assoc]
    exact (List.perm_middle (l₁ := σ.1.1.map Visit.addr)
      (l₂ := rest.map Prod.fst ++ new.map Prod.fst)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [List.map_cons, List.map_append]
    refine hperm.nodup_iff.2 (List.nodup_append.2
      ⟨hnd, hsub.nodup (Open.children_nodup (w := w) (kids_le _ _ _ _)), ?_⟩)
    rintro a ha b hb rfl
    obtain ⟨c, rfl⟩ := hkid a hb
    rcases hpar _ ha with h0 | ⟨w', c', he, hw'⟩
    · simp at h0
    · rw [(List.append_inj' he rfl).1] at hw
      exact hw hw'
  · dsimp only
    rw [List.map_cons, List.map_append]
    intro a ha
    rcases List.mem_append.1 (hperm.mem_iff.1 ha) with ha | ha
    · rcases hpar a ha with h0 | ⟨w', c, he, hw'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨w', c, he, List.mem_cons_of_mem _ hw'⟩
    · obtain ⟨c, rfl⟩ := hkid a ha
      exact Or.inr ⟨w, c, rfl, List.mem_cons_self⟩
  · intro y
    have hk : (∃ p ∈ (if σ.2.any (fun p => decide (p.1 = x)) then σ.2
        else (x, startBit x₀ x σ r) :: σ.2), p.1 = y) ↔ x = y ∨ ∃ p ∈ σ.2, p.1 = y := by
      split_ifs with hx
      · obtain ⟨p, hp, hpx⟩ := List.any_eq_true.1 hx
        refine ⟨Or.inr, ?_⟩
        rintro (rfl | h')
        · exact ⟨p, hp, of_decide_eq_true hpx⟩
        · exact h'
      · simp
    rw [hk, h.keys y]
    simp
  · refine Or.inr ⟨?_, ?_⟩
    · rcases h.root with ⟨-, h0⟩ | ⟨⟨v, hv, hvx⟩, -⟩
      · rw [hq] at h0
        have hx : x = x₀ := (Prod.mk.inj (List.cons.inj h0).1).2
        exact ⟨_, List.mem_cons_self, hx⟩
      · exact ⟨v, List.mem_cons_of_mem _ hv, hvx⟩
    · intro q hqm
      rcases List.mem_append.1 hqm with hqr | hqn
      · rcases h.root with ⟨-, h0⟩ | ⟨-, h1⟩
        · rw [hq] at h0
          rw [(List.cons.inj h0).2] at hqr
          simp at hqr
        · exact h1 q (by rw [hq]; exact List.mem_cons_of_mem _ hqr)
      · obtain ⟨c, hc⟩ := hkid q.1 (List.mem_map_of_mem hqn)
        simp [hc]

lemma good_state (x₀ : Site d) (v : ℕ → ReadVal d) (s : ℕ) : Good x₀ (schedState x₀ v s) := by
  induction s with
  | zero => exact ⟨by simp [schedState], by simp [schedState], by simp [schedState],
      Or.inl ⟨rfl, rfl⟩⟩
  | succ s ih =>
    rw [schedState_succ]
    exact good_step _ _ _ ih

/-! ## What one step does at a site -/

lemma startBit_congr (x₀ x : Site d) (σ : SchedState d) (r r' : Fin 4 → ReadVal d)
    (h : r 0 = r' 0) : startBit x₀ x σ r = startBit x₀ x σ r' := by
  unfold startBit
  rw [h]

lemma startBit_indep (x₀ x : Site d) (σ : SchedState d) (r r' : Fin 4 → ReadVal d)
    (h : ∃ p ∈ σ.2, p.1 = x) : startBit x₀ x σ r = startBit x₀ x σ r' := by
  unfold startBit
  obtain ⟨p, hp, hpx⟩ := h
  rcases hf : σ.2.find? fun p => decide (p.1 = x) with _ | q
  · exact absurd (decide_eq_true hpx) (List.find?_eq_none.1 hf p hp)
  · simp only [hf]

lemma startBit_head (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r r' : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) :
    startBit x₀ x (schedStep x₀ r σ) r' = startBit x₀ x σ r := by
  rw [schedStep_cons x₀ x w rest r σ h]
  unfold startBit
  dsimp only
  split_ifs with hx hk
  · rfl
  · obtain ⟨p, hp, hpx⟩ := List.any_eq_true.1 hk
    rcases hf : σ.2.find? fun p => decide (p.1 = x) with _ | q
    · exact absurd hpx (List.find?_eq_none.1 hf p hp)
    · simp only [hf]
  · rw [List.find?_cons_of_pos (by simp)]

lemma startBit_other (x₀ x y : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r r' : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) (hxy : x ≠ y) :
    startBit x₀ y (schedStep x₀ r σ) r' = startBit x₀ y σ r' := by
  have hf : (schedStep x₀ r σ).2.find? (fun p => decide (p.1 = y))
      = σ.2.find? (fun p => decide (p.1 = y)) := by
    rw [schedStep_cons x₀ x w rest r σ h]
    dsimp only
    split_ifs <;> first
      | rfl
      | rw [List.find?_cons_of_neg (by simpa using hxy)]
  unfold startBit
  rw [hf]

lemma visits_step (x₀ x y : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) :
    visits y (schedStep x₀ r σ) = visits y σ + if x = y then 1 else 0 := by
  rw [schedStep_cons x₀ x w rest r σ h]
  unfold visits
  by_cases hxy : x = y <;> simp [hxy]

lemma oldBit_head (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r r' : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) :
    oldBit x₀ x (schedStep x₀ r σ) r' = (r 1).2.1 := by
  rw [schedStep_cons x₀ x w rest r σ h]
  unfold oldBit
  dsimp only
  rw [List.find?_cons_of_pos (by simp)]

lemma oldBit_other (x₀ x y : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r r' : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) (hxy : x ≠ y)
    (hv : ∃ v ∈ σ.1.1, v.pos = y) :
    oldBit x₀ y (schedStep x₀ r σ) r' = oldBit x₀ y σ r' := by
  obtain ⟨v, hvm, hvy⟩ := hv
  unfold oldBit
  have h1 : (schedStep x₀ r σ).1.1.find? (fun v => decide (v.pos = y))
      = σ.1.1.find? (fun v => decide (v.pos = y)) := by
    rw [schedStep_cons x₀ x w rest r σ h]
    dsimp only
    rw [List.find?_cons_of_neg (by simpa using hxy)]
  rw [h1]
  rcases hf : σ.1.1.find? (fun v => decide (v.pos = y)) with _ | u
  · exact absurd (decide_eq_true hvy) (List.find?_eq_none.1 hf v hvm)
  · simp only [hf]

lemma visits_pos (x : Site d) (σ : SchedState d) : 0 < visits x σ ↔ ∃ v ∈ σ.1.1, v.pos = x := by
  unfold visits
  rw [List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, decide_eq_true_eq]

lemma nextFree_head (x₀ x : Site d) (w : List (Fin 2)) (rest : List (List (Fin 2) × Site d))
    (r r' : Fin 4 → ReadVal d) (σ : SchedState d) (h : σ.1.2 = (w, x) :: rest) :
    nextFree x₀ x (schedStep x₀ r σ) r' = nextFree x₀ x σ r + kids x₀ x σ r := by
  have h0 : visits x σ = 0 → oldBit x₀ x σ r = startBit x₀ x σ r := by
    intro h0
    unfold oldBit
    rcases hf : σ.1.1.find? (fun v => decide (v.pos = x)) with _ | u
    · simp only [hf]
    · have := (visits_pos x σ).2 ⟨u, List.mem_of_find?_eq_some hf,
        of_decide_eq_true (List.find?_some (p := fun v : Visit d => decide (v.pos = x)) hf)⟩
      omega
  unfold nextFree kids
  rw [visits_step x₀ x x w rest r σ h, startBit_head x₀ x w rest r r' σ h,
    oldBit_head x₀ x w rest r r' σ h, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero _)]
  have h1 := Bool.toNat_le (oldBit x₀ x σ r)
  have h2 := Bool.toNat_le ((r 1).2.1)
  split_ifs with hv
  · rw [hv, h0 hv]
    omega
  · omega

end ArwLongrange.StageB.BoxRead
