/-
One particle, for any stacks: the addresses at the first time the process is done. The positions of
the finished tree are those of the step before it closes, and the closing step reads nothing.
-/
import LongRange.Forest.DomPosPiece
import LongRange.Forest.DomShapePiece
import LongRange.Forest.GoodFactsPiece

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- A state which is done for the first time, with nothing deferred, is reached by closing the only
tree, which leaves the addresses as they are. -/
private lemma closing (dom : DomReadsBound) (link : LinkGoodPiece) {H : ℕ} (hH : 1 ≤ H)
    (s : MStacks G) (a : G → Bool) (n : ℕ) (hN : NoBlock (labRun H s a (n + 1)).1)
    (hD : Done (labRun H s a (n + 1)).1) (hnD : ¬ Done (labRun H s a n).1) :
    ∃ e, (labRun H s a n).1.cur = some e ∧ (labRun H s a (n + 1)).1.done = [e] ∧
      (labRun H s a (n + 1)).1.cur = none ∧
      (labRun H s a (n + 1)).2 = (labRun H s a n).2 := by
  rw [labRun_succ] at hN hD ⊢
  have hb := noBlock_of_step hN
  have h := domShape_before dom (LinkTodoPiece_holds GoodFactsPiece_holds link) link G H s a n hH hb
  cases hc : (labRun H s a n).1.cur with
  | none =>
    refine absurd hD.1 ?_
    rcases h.waiting with hw | ⟨-, -, hU⟩
    · exact absurd ⟨by simp [hc], h.queue, hw⟩ hnD
    · cases hw : (labRun H s a n).1.waiting with
      | nil => exact absurd ⟨by simp [hc], h.queue, hw⟩ hnD
      | cons x rest =>
        have hx : x ∉ (labRun H s a n).1.used := by simp [hU]
        have h1 : step H s (labRun H s a n).1 = rootStep s (labRun H s a n).1 x rest := by
          simp only [step, hc, h.queue, hw, ite_eq_right hx]
        rw [h1]
        simp [rootStep]
  | some e =>
    have h1 : step H s (labRun H s a n).1 = treeStep H s (labRun H s a n).1 e := by
      simp only [step, hc]
    by_cases hlt : numBound H (Fintype.card G) ≤ e.next
    swap
    · refine absurd hD.1 ?_
      rw [h1]
      unfold treeStep visitSite
      rw [ite_eq_right hlt]
      repeat' split
      all_goals simp
    have h2 : treeStep H s (labRun H s a n).1 e =
        { (labRun H s a n).1 with cur := none, done := (labRun H s a n).1.done ++ [e] } := by
      unfold treeStep
      rw [ite_eq_left hlt]
    have h3 : labStep H s (labRun H s a n).1 (labRun H s a n).2 = (labRun H s a n).2 := by
      simp only [labStep, hc]
      rw [ite_eq_left (Or.inl hlt)]
    have hd : (labRun H s a n).1.done = [] := by
      have := h.one
      simp only [allTrees, hc, Option.toList_some, List.length_append, List.length_singleton] at this
      exact List.length_eq_zero_iff.1 (by omega)
    refine ⟨e, rfl, ?_, ?_, h3⟩
    · simp only [h1, h2, hd, List.nil_append]
    · simp only [h1, h2]

/-- The far pairs of one finished tree are far pairs of arrivals. -/
private lemma far_le (nv : NewVertexPiece) {H : ℕ} {σ : PState G} {e : Epoch G}
    (hG : GoodState H σ) (hd : σ.done = [e]) (hc : σ.cur = none) (m : PropMarks G)
    (A : Finset (List (Fin 2))) (vert : ℕ → List (Fin 2))
    (hpos : ∀ i < e.next, Present e.tree i → vert i ∈ A ∧ ppos m (vert i) = e.root + posOf e.tree i)
    (hiso : ∀ i < e.next, ∀ j < e.next, Present e.tree i → Present e.tree j →
      wdist (vert i) (vert j) = vdist i j)
    (L : ℕ) (K : G → ℝ) (hK : ∀ y, 0 ≤ K y) :
    farPairs H L K σ
      ≤ ∑ v ∈ A, ∑ w ∈ A, if L < wdist v w then K (ppos m v - ppos m w) else 0 := by
  classical
  have hall : allTrees σ = [e] := by simp [allTrees, hd, hc]
  have hnext : e.next = numBound H (Fintype.card G) := hG.2.2.2.1 e (by simp [hd])
  have hsum : ∀ f : G → ℝ, ∑ x ∈ σ.used, f x
      = ∑ i ∈ newV e.next e.tree, f (e.root + posOf e.tree i) := by
    intro f
    rw [(nv G H σ hG).2.1 f, hall]
    simp
  have hmem : ∀ i ∈ newV e.next e.tree, i < e.next ∧ Present e.tree i := by
    intro i hi
    simp only [newV, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.1, hi.2.1⟩
  -- one new vertex for each site, so one address for each new vertex
  have hvert : Set.InjOn vert (newV e.next e.tree : Set ℕ) := by
    intro i hi j hj hij
    have hsite : e.root + posOf e.tree j = e.root + posOf e.tree i := by
      rw [← (hpos i (hmem i hi).1 (hmem i hi).2).2, ← (hpos j (hmem j hj).1 (hmem j hj).2).2, hij]
    have h1 := hsum fun z => if z = e.root + posOf e.tree i then 1 else 0
    rw [Finset.sum_ite_eq', Finset.sum_boole] at h1
    have h2 : ((newV e.next e.tree).filter
        fun k => e.root + posOf e.tree k = e.root + posOf e.tree i).card ≤ 1 := by
      exact_mod_cast h1.symm.trans_le (by split <;> norm_num : _ ≤ (1 : ℝ))
    exact Finset.card_le_one.1 h2 i (Finset.mem_filter.2 ⟨hi, rfl⟩) j
      (Finset.mem_filter.2 ⟨hj, hsite⟩)
  have hsub : (newV e.next e.tree).image vert ⊆ A := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
    exact (hpos i (hmem i hi).1 (hmem i hi).2).1
  have h0 : ∀ v w : List (Fin 2), 0 ≤ if L < wdist v w then K (ppos m v - ppos m w) else 0 := by
    intro v w
    split
    exacts [hK _, le_rfl]
  refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ =>
    Finset.sum_nonneg fun w _ => h0 v w).trans
      (Finset.sum_le_sum fun v _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => h0 v w))
  rw [Finset.sum_image hvert]
  simp only [Finset.sum_image hvert]
  unfold farPairs
  rw [hsum fun x => ∑ y ∈ σ.used, if x ≠ y ∧ ¬ Near H L σ x y then K (x - y) else 0]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [hsum]
  refine Finset.sum_le_sum fun j hj => ?_
  split
  case isFalse => exact h0 _ _
  case isTrue hfar =>
    have hL : L < wdist (vert i) (vert j) := by
      rw [hiso i (hmem i hi).1 j (hmem j hj).1 (hmem i hi).2 (hmem j hj).2]
      by_contra hle
      exact hfar.2 ⟨e, by simp [hd], i, hnext ▸ hi, j, hnext ▸ hj, rfl, rfl, not_lt.1 hle⟩
    rw [ite_eq_left hL, (hpos i (hmem i hi).1 (hmem i hi).2).2,
      (hpos j (hmem j hj).1 (hmem j hj).2).2]

theorem DomPathPiece_holds : DomPathPiece := by
  intro dom pos shape link nv G _ _ _ H s a hH σ
  classical
  by_cases hdone : ∃ n, Done ((step H s)^[n] (start a (Pi.single 0 1)))
  swap
  · have hσ : σ = start a (Pi.single 0 1) := dite_eq_right hdone
    refine ⟨∅, [], fun q hq => absurd hq List.not_mem_nil, fun m _ => ?_⟩
    rw [hσ]
    simp [start, deferredCount, farPairs]
  set n := Nat.find hdone with hn
  have hσ : σ = (labRun H s a n).1 := by
    rw [labRun_fst]
    exact dite_eq_left hdone
  have hD : Done (labRun H s a n).1 := by
    rw [labRun_fst]
    exact Nat.find_spec hdone
  refine ⟨(labRun H s a n).2.arrivals, (labRun H s a n).2.reads, fun q hq => ⟨n, hq⟩,
    fun m hm => ?_⟩
  have hp := pos G H s a n hH m hm
  have hsh := shape G H s a n hH
  dsimp only at hsh
  rw [← hσ] at hp hsh hD
  have hc : σ.cur = none := Option.isNone_iff_eq_none.1 hD.1
  have hall : allTrees σ = σ.done := by simp [allTrees, hc]
  have hdef : deferredCount σ
      = (((allTrees σ).map fun e => e.blocked.length).sum : ℕ) := by
    rw [hall, deferredCount, Nat.cast_list_sum, List.map_map]
    rfl
  have hzero : deferredCount σ = 0 ↔ ∀ e ∈ allTrees σ, e.blocked = [] := by
    rw [hdef, Nat.cast_eq_zero, List.sum_eq_zero_iff]
    simp
  refine ⟨hp.1, ?_, ?_, fun hne => ?_, fun h0 L K hK => ?_⟩
  · refine le_trans (Finset.card_le_card fun x hx => ?_)
      (Finset.card_image_le (f := ppos m))
    obtain ⟨w, hw, rfl⟩ := hp.2.2.2.2 x hx
    exact Finset.mem_image_of_mem _ hw
  · rw [hdef]
    exact_mod_cast le_trans (Nat.le_add_right _ _) hsh.1
  · exact hsh.2.2 (fun h => hne (hzero.2 h)) m hm
  · have hb := hzero.1 h0
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      have hw : (start a (Pi.single (0 : G) 1)).waiting = [] := by
        have h1 := hD
        rw [hσ, h] at h1
        exact h1.2.2
      have := (domInv_start s a).1.waiting
      rw [hw] at this
      exact absurd this (by simp [labStart])
    have hnD : ¬ Done (labRun H s a k).1 := by
      rw [labRun_fst]
      exact Nat.find_min hdone (by omega : k < n)
    rw [hσ, hk] at hb hD
    obtain ⟨e, hce, hde, hcn, hl⟩ := closing dom link hH s a k hb hD hnD
    have hG : GoodState H σ := by
      rw [hσ, labRun_fst]
      exact link G H s a (Pi.single 0 1) n
    have he : e ∈ allTrees σ := by
      rw [hall, hσ, hk, hde]
      exact List.mem_singleton_self e
    rw [← hk] at hl hde
    have hm' : ReadsMarks s (labRun H s a k).2 m := by rw [← hl]; exact hm
    have hpos := ((pos G H s a k hH m hm').2.2.2.1 e hce).2
    rw [← hl] at hpos
    have hb' : ∀ e ∈ allTrees σ, e.blocked = [] := hzero.1 h0
    exact far_le nv hG (by rw [hσ]; exact hde) hc m _ (labRun H s a n).2.vert
      (fun i hi pi => hpos i hi pi) ((hsh.2.1 hb').2 e he) L K hK

end Forest
end ArwLongrange
