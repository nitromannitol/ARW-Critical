/- The first deferred jump gives two arrivals at one site at distance more than `H`; with the two
clauses before it this is `DomShapeBound`. -/
import LongRange.Forest.DomShapeSecond

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Two arrivals at one site, at distance more than `H`. -/
def FarPair (H : ℕ) (s : MStacks G) (l : Lab G) : Prop :=
  ∃ v ∈ l.arrivals, ∃ w ∈ l.arrivals, H < wdist v w ∧
    ∀ m : PropMarks G, ReadsMarks s l m → ppos m v = ppos m w

lemma FarPair.step {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} (h : FarPair H s l) :
    FarPair H s (labStep H s σ l) := by
  have mono : l.arrivals ⊆ (labStep H s σ l).arrivals ∧ l.reads ⊆ (labStep H s σ l).reads := by
    unfold labStep
    dsimp only
    repeat' split
    all_goals refine ⟨?_, ?_⟩ <;> first
      | exact Finset.Subset.refl _ | exact Finset.subset_union_left
      | exact List.Subset.refl _ | exact List.subset_append_left _ _
  obtain ⟨v, hv, w, hw, hd, hp⟩ := h
  exact ⟨v, mono.1 hv, w, mono.1 hw, hd, fun m hm => hp m fun q hq => hm q (mono.2 hq)⟩

/-- **The first deferred jump** gives two far arrivals at one site. -/
lemma farPair_of_deferred {H : ℕ} {s : MStacks G} {σ : PState G} {l : Lab G} {e : Epoch G}
    (h2 : 2 ≤ e.next) (hE : TreeShape e l) (hnd : ((List.range e.next).flatMap l.todo).Nodup)
    (hw : ∀ u ∈ (List.range e.next).flatMap l.todo, u ∈ l.arrivals)
    (hpos : ∀ m, ReadsMarks s l m → (∀ i, (l.todo i).map (ppos m) = e.todo i) ∧
      ∀ i < e.next, Present e.tree i → ppos m (l.vert i) = e.root + posOf e.tree i)
    (hD : Deferred H s σ l e) : FarPair H s (labStep H s σ l) := by
  obtain ⟨hp, z, rest, w, t, hz, hwt, hbl, harr, hreads⟩ := hD
  unfold Blocked at hbl
  rw [hE.seen] at hbl
  obtain ⟨j, hj, pj, hjz, hU⟩ := hbl.resolve_left (Finset.notMem_empty _)
  have hpar : e.next / 2 < e.next := Nat.div_lt_self (by omega) one_lt_two
  have hwA : w ∈ l.arrivals :=
    hw w (List.mem_flatMap.2 ⟨_, List.mem_range.2 hpar, hwt ▸ List.mem_cons_self⟩)
  -- the vertex which would get the address `w`, added with no arrivals of its own
  have sh := (hE.grow h2 hwt hwA hnd (K := []) (by simp) (by simp) (e.tree e.next) e.todo
    l.reads).shaped
  dsimp only at sh
  rw [Function.update_eq_self] at sh
  unfold FarPair ReadsMarks
  rw [harr, hreads]
  refine ⟨w, hwA, l.vert j, hE.arr j hj pj, ?_, fun m hm => ?_⟩
  · have hd := sh.dist (Nat.lt_succ_self _) (Nat.lt_succ_of_lt hj) hp pj
    rw [Function.update_self, Function.update_of_ne (Nat.ne_of_lt hj)] at hd
    rw [hd]
    exact lt_vdist_of_not_under (by omega) pj.1 hU
  · obtain ⟨p1, p2⟩ := hpos m hm
    have h1 := p1 (e.next / 2)
    rw [hwt, hz, List.map_cons] at h1
    rw [(List.cons.inj h1).1, p2 j hj pj, hjz, add_sub_cancel]

/-- **The deferred jumps**: the three clauses. -/
theorem DomShapePiece_holds : DomShapePiece := by
  intro dom pos link todo G _ _ _ H s a n hH σ l
  have inv : ∀ n, ¬ NoBlock (labRun H s a n).1 → FarPair H s (labRun H s a n).2 := by
    intro n
    induction n with
    | zero => exact fun hN => absurd (fun e he => by simp [labRun, allTrees, start] at he) hN
    | succ n ih =>
      intro hN
      have hd := dom G H s a n hH
      have hd' := dom G H s a (n + 1) hH
      have hp := pos G H s a n hH
      dsimp only at hd hd' hp
      obtain ⟨hσ, -, hwl, hlen, hnw, hsub, -, -, -, harr⟩ := hd
      have hnd := hd'.2.2.2.2.2.2.1
      rw [labRun_succ] at hnd hN ⊢
      by_cases hb : NoBlock (labRun H s a n).1
      swap
      · exact (ih hb).step
      have h := domShape_before dom todo link G H s a n hH hb
      cases hc : (labRun H s a n).1.cur with
      | none => exact absurd (shape_free hc hwl hsub hb h).1 hN
      | some e =>
        have hG := link G H s a (Pi.single 0 1) n
        have hT := todo G H s a (Pi.single 0 1) n hH
        unfold stateSeq at hσ
        rw [← hσ] at hG hT
        have he : e ∈ allTrees (labRun H s a n).1 := by simp [allTrees, hc]
        have h2 := (hG.2.2.1 e he).1
        rcases shape_tree hc h2 hT (hlen e hc) hnw hsub harr hnd hb h with h1 | h1
        · exact absurd h1.1 hN
        have hsubl : ((List.range e.next).flatMap (labRun H s a n).2.todo).Sublist
            (words (labRun H s a n).1 (labRun H s a n).2) := by
          simp only [words, curWords, hc, Option.elim_some]
          exact List.sublist_append_right _ _
        refine farPair_of_deferred h2 (h.tree e he) (hnw.sublist hsubl)
          (fun u hu => hsub u (hsubl.subset hu)) (fun m hm => ?_) h1.2
        have := (hp m hm).2.2.2.1 e hc
        exact ⟨this.1, fun i hi pi => (this.2 i hi pi).2⟩
  refine ⟨domShape_count dom todo link G H s a n hH, domShape_dist dom todo link G H s a n hH,
    fun hN m hm => ?_⟩
  obtain ⟨v, hv, w, hw, hd, hp⟩ := inv n hN
  exact ⟨v, hv, w, hw, hd, hp m hm⟩

end Forest
end ArwLongrange
