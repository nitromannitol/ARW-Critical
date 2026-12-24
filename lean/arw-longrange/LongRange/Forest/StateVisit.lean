/-
The first visit of a pending target, and the vertex of a new site.
-/
import LongRange.Forest.StateKeep
import LongRange.Forest.VisitPotPiece

namespace ArwLongrange
namespace Forest

open StageB TreeVisits ArwMonotonicity ArwDensity

section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] {H : ℕ} {s : MStacks G}

/-- One step of the current tree, seen by an unused target of vertex `p`. -/
private lemma visit_step (hH : 1 ≤ H) {σ : PState G} {e em : Epoch G} {p : ℕ} {w : G}
    (hI : Inv H σ) (hc : σ.cur = some em) (hp : p < e.next) (hk : Keeps e em)
    (hw : w ∈ em.todo p) (hwu : w ∉ σ.used) :
    ∃ e', (step H s σ).cur = some e' ∧ (step H s σ).done = σ.done ∧
      ((w ∈ e'.todo p ∧ w ∉ (step H s σ).used) ∨
        ∃ j ∈ newV e'.next e'.tree, e.next ≤ j ∧ j ≤ 2 * p + 1 ∧ w ∈ e.todo (j / 2) ∧
          e'.root + posOf e'.tree j = w) := by
  have hpm : p < em.next := lt_of_lt_of_le hp hk.2.2.1
  have hcur := hI.2 em hc
  have hmem : em ∈ allTrees σ := by simp [allTrees, hc]
  obtain ⟨h2, hle, hg⟩ := hI.1.2.2.1 em hmem
  have hpp : Present em.tree p := by
    by_contra h
    rw [(hcur.2 p hpm).2 h] at hw
    cases hw
  have h1p : 1 ≤ p := hpp.1
  have hlast : em.next ≤ 2 * p + 1 := by
    by_contra h
    have hsub : (Finset.range ((em.tree p).kids : ℕ)).image (fun c => 2 * p + c)
        ⊆ ({2 * p, 2 * p + 1} : Finset ℕ).filter fun c => c < em.next ∧ Present em.tree c := by
      intro d hd
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.1 hd
      rw [Finset.mem_range] at hc'
      have hc2 : c < 2 := lt_of_lt_of_le hc' (by omega)
      refine Finset.mem_filter.2 ⟨?_, by omega, (present_child _ h1p hc2).2 ⟨hpp, hc'⟩⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range] at h3
    have h4 := (hcur.2 p hpm).1 hpp
    have h5 := List.length_pos_of_mem hw
    omega
  have hstep : step H s σ = treeStep H s σ em := by
    unfold step
    rw [hc]
  rw [hstep]
  unfold treeStep
  split_ifs with hnb hpr
  · have := (closed_ok GoodFactsPiece_holds hH (zero_notMem_seen hI.1 hmem) hg
      (le_antisymm hle hnb) hcur p).1
    rw [this] at hw
    cases hw
  swap
  · exact ⟨_, rfl, rfl, Or.inl ⟨hw, hwu⟩⟩
  split
  · exact ⟨_, rfl, rfl, Or.inl ⟨hw, hwu⟩⟩
  rename_i z rest htd
  have hkeep : w ≠ z → w ∈ Function.update em.todo (em.next / 2) rest p := fun hne => by
    rcases eq_or_ne p (em.next / 2) with h | h
    · rw [h, Function.update_self]
      rw [h, htd] at hw
      exact (List.mem_cons.1 hw).resolve_left hne
    · rwa [Function.update_of_ne h]
  dsimp only
  split_ifs with hb
  · have hz := blocked_used hI hc hnb hpr htd hb
    exact ⟨_, rfl, rfl, Or.inl ⟨hkeep fun h => hwu (h ▸ hz), hwu⟩⟩
  refine ⟨_, rfl, rfl, ?_⟩
  by_cases hzw : w = z
  swap
  · refine Or.inl ⟨?_, fun h => (Finset.mem_insert.1 h).elim hzw hwu⟩
    dsimp only
    rw [Function.update_of_ne hpm.ne]
    exact hkeep hzw
  subst hzw
  have hm0 : em.next < 2 * em.next := by omega
  refine Or.inr ⟨em.next, ?_, hk.2.2.1, hlast, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), ?_, ?_⟩
    · exact (present_update _ _ hm0).2 hpr
    · dsimp only
      rw [Function.update_self]
      exact decide_eq_true hwu
  · have h3 : em.next / 2 < e.next := by omega
    refine (hk.2.2.2 _ h3).2.2.2.2.subset ?_
    rw [htd]
    exact List.mem_cons_self
  · dsimp only
    rw [VisitPot.posOf_new _ h2]
    dsimp only
    abel

end

theorem VisitOfTodoBound_holds : VisitOfTodoBound := by
  intro G _ _ _ H s a β n₀ hH hD n e p w hc hp hw hwu
  have hlt : n ≤ n₀ := by
    by_contra h
    rw [stateSeq_done hD (le_of_not_ge h), Option.isNone_iff_eq_none.1 hD.1] at hc
    cases hc
  have key : ∀ m, n ≤ m →
      (∃ em, (stateSeq H s a β m).cur = some em ∧
        (stateSeq H s a β m).done = (stateSeq H s a β n).done ∧ Keeps e em ∧ w ∈ em.todo p ∧
        w ∉ (stateSeq H s a β m).used) ∨
      ∃ e', (allTrees (stateSeq H s a β m))[(stateSeq H s a β n).done.length]? = some e' ∧
        ∃ j ∈ newV e'.next e'.tree, e.next ≤ j ∧ j ≤ 2 * p + 1 ∧ w ∈ e.todo (j / 2) ∧
          e'.root + posOf e'.tree j = w := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact Or.inl ⟨e, hc, rfl, keeps_refl e, hw, hwu⟩
    | succ m _ ih =>
      have hL := KeepBound_holds G H s a β m (m + 1) (Nat.le_succ m)
      rcases ih with ⟨em, hcm, hdm, hk, hwm, hwum⟩ | ⟨e', he', j, hj, h1, h2, h3, h4⟩
      · obtain ⟨e', hc', hd', h⟩ :=
          visit_step (s := s) hH (inv_seq a β m) hcm hp hk hwm hwum
        rw [← stateSeq_succ] at hc' hd' h
        have hget : (allTrees (stateSeq H s a β (m + 1)))[(stateSeq H s a β n).done.length]?
            = some e' := by
          simp [allTrees, hc', hd', hdm]
        rcases h with ⟨h5, h6⟩ | h
        · have hold : (allTrees (stateSeq H s a β m))[(stateSeq H s a β n).done.length]?
              = some em := by
            simp [allTrees, hcm, hdm]
          obtain ⟨f, hf, hkf⟩ := hL.2.2 _ _ hold
          obtain rfl : f = e' := Option.some.inj (hf.symm.trans hget)
          exact Or.inl ⟨f, hc', hd'.trans hdm, keeps_trans hk hkf, h5, h6⟩
        · exact Or.inr ⟨e', hget, h⟩
      · obtain ⟨f, hf, hkf⟩ := hL.2.2 _ _ he'
        have hjn : j < e'.next := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
        obtain ⟨hpos, hnew⟩ := KeepPosBound_holds G e' f hkf
        refine Or.inr ⟨f, hf, j, ?_, h1, h2, h3, by rw [hkf.1, hpos j hjn, h4]⟩
        rw [← hnew] at hj
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hj
        exact Finset.mem_filter.2
          ⟨Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 h5) hkf.2.2.1), h6⟩
  rcases key n₀ hlt with ⟨em, hcm, -⟩ | h
  · rw [Option.isNone_iff_eq_none.1 hD.1] at hcm
    cases hcm
  · exact h

theorem NewSiteBound_holds : NewSiteBound := by
  intro G _ _ _ H s a β n y hn
  have hI : Inv H (stateSeq H s a β n) := inv_seq a β n
  have hU := UnusedBound_holds G H s a β n y
  rw [stateSeq_succ]
  generalize stateSeq H s a β n = σ at hI hU hn ⊢
  cases hc : σ.cur with
  | some e =>
    simp only [newSite, hc] at hn
    split_ifs at hn with h
    obtain ⟨hnb, hp⟩ : ¬ numBound H (Fintype.card G) ≤ e.next ∧ Present e.tree e.next := by
      simpa [not_or] using h
    cases htd : e.todo (e.next / 2) with
    | nil => simp [htd] at hn
    | cons z rest =>
      simp only [htd] at hn
      split_ifs at hn with h'
      obtain rfl : z = y := Option.some.inj hn
      obtain ⟨hb, hz⟩ := not_or.1 h'
      have h2 := (hI.1.2.2.1 e (by simp [allTrees, hc])).1
      have hstep : step H s σ = treeStep H s σ e := by
        unfold step
        rw [hc]
      rw [hstep]
      unfold treeStep
      rw [ite_eq_right hnb, ite_eq_right (not_not.2 hp)]
      simp only [htd]
      rw [ite_eq_right hb]
      refine ⟨hz, _, rfl, rfl, fun f hf => ?_, fun h0 => (by cases h0), ?_, ?_, ?_⟩
      · obtain rfl := Option.some.inj hf
        rfl
      · simp only [Nat.add_sub_cancel]
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), ?_, ?_⟩
        · exact (present_update _ _ (by omega)).2 hp
        · rw [Function.update_self]
          exact decide_eq_true hz
      · simp only [Nat.add_sub_cancel]
        rw [VisitPot.posOf_new _ h2]
        dsimp only
        abel
      · simp only [Nat.add_sub_cancel, Function.update_self]
        show (visitAt s z (σ.log.count z) (σ.bit z)).2.2.filterMap id = _
        rw [(hU hz).1, (hU hz).2]
  | none =>
    simp only [newSite, hc] at hn
    cases hq : σ.queue with
    | cons y' q => simp [hq] at hn
    | nil =>
      cases hw : σ.waiting with
      | nil => simp [hq, hw] at hn
      | cons x w =>
        simp only [hq, hw] at hn
        split_ifs at hn with hx
        obtain rfl : x = y := Option.some.inj hn
        have hstep : step H s σ = rootStep s σ x w := by
          unfold step
          simp only [hc, hq, hw, ite_eq_right hx]
        rw [hstep]
        refine ⟨hx, _, rfl, rfl, fun f hf => (by cases hf), fun _ => rfl, ?_, ?_, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 one_lt_two, present_one _, ?_⟩
          dsimp only
          rw [show (2 : ℕ) - 1 = 1 from rfl, Function.update_self]
        · dsimp only
          rw [show (2 : ℕ) - 1 = 1 from rfl, posOf_one, add_zero]
        · dsimp only
          rw [show (2 : ℕ) - 1 = 1 from rfl, Function.update_self]
          show (visitAt s x (σ.log.count x) (σ.bit x)).2.2.filterMap id = _
          rw [(hU hx).1, (hU hx).2]

end Forest
end ArwLongrange
