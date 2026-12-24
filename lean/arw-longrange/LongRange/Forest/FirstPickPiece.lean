/-
The first bound of `eq:far`, lines 251 and 256: in the second case the ball has a site which is
not found.
-/
import LongRange.Forest.NewUnique
import LongRange.Forest.VDist
import LongRange.StageBFarCut
import LongRange.Tree.Heap

namespace ArwLongrange
namespace Forest

open ArwMonotonicity ArwDensity StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
/-- A target which `j` still holds goes to a child of `j` which has no vertex yet: different
targets to different children. -/
lemma pending_child {σ : PState G} (ht : TodoOK σ) {e : Epoch G} (hc : σ.cur = some e) {j : ℕ}
    (hj : j < e.next) {w : G} (hw : w ∈ e.todo j) :
    ∃ b < 2, 1 ≤ j ∧ e.next ≤ 2 * j + b ∧
      (e.todo j)[b - (((e.tree j).kids : ℕ) - (e.todo j).length)]? = some w := by
  have _ := ‹AddCommGroup G›
  have hpres : Present e.tree j := by
    by_contra h
    rw [((ht.1 e hc).2 j hj).2 h] at hw
    exact List.not_mem_nil hw
  have hcount := ((ht.1 e hc).2 j hj).1 hpres
  have hidx := List.idxOf_lt_length_of_mem hw
  have hk := (e.tree j).kids.isLt
  set t := (e.todo j).idxOf w with ht'
  set m := ((e.tree j).kids : ℕ) - (e.todo j).length with hm
  have hb : m + t < ((e.tree j).kids : ℕ) := by omega
  refine ⟨m + t, by omega, hpres.1, ?_, ?_⟩
  · by_contra hlt
    have hsub : (Finset.range (m + t + 1)).image (fun c => 2 * j + c)
        ⊆ ({2 * j, 2 * j + 1} : Finset ℕ).filter fun c => c < e.next ∧ Present e.tree c := by
      intro c hc'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc'
      rw [Finset.mem_range] at hd
      refine Finset.mem_filter.2 ⟨?_, by omega,
        (TreeVisits.present_child e.tree hpres.1 (by omega)).2 ⟨hpres, by omega⟩⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (add_right_injective _), Finset.card_range] at this
    omega
  · rw [Nat.add_sub_cancel_left]
    exact List.getElem?_idxOf hw

theorem FirstPickPiece_holds : FirstPickPiece := by
  intro good new todo G _ _ _ H L s a β n hH R h0 hR x y _ hx h2
  classical
  set σ := stateSeq H s a β n with hσ
  have hg : GoodState H σ := good G H s a β n
  have ht : TodoOK σ := todo G H s a β n hH
  suffices h : ∃ z ∈ R, ¬ Found σ y (x + z) by
    obtain ⟨z, hz, hnf⟩ := h
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x + z, ?_, decide_eq_true hnf⟩)
    exact List.mem_map.2 ⟨z, Finset.mem_toList.2 hz, rfl⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨k, e, i, hk, hi, hix⟩ := exists_newVertex new hg hx
  obtain ⟨hi1, hi2, -⟩ : i < e.next ∧ Present e.tree i ∧ (e.tree i).new = true := by
    simpa [newV] using hi
  -- every tree with a new vertex at `x` is `e`, and the vertex is `i`
  have uniq : ∀ e' ∈ allTrees σ, ∀ i' ∈ newV e'.next e'.tree,
      e'.root + posOf e'.tree i' = x → e' = e ∧ i' = i := by
    intro e' he' i' hi' hi'x
    obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 he'
    obtain ⟨-, h1, h2⟩ := newVertex_unique new hg hl hk hi' hi (hi'x.trans hix.symm)
    exact ⟨h1, h2⟩
  have child : ∀ z ∈ R, ∃ c, (1 ≤ c ∧ vdist c i ≤ L ∧ c ≠ i) ∧
      ((c < e.next ∧ e.root + posOf e.tree c = x + z) ∨
        (e.next ≤ c ∧ (e.todo (c / 2))[c % 2
          - (((e.tree (c / 2)).kids : ℕ) - (e.todo (c / 2)).length)]? = some (x + z))) := by
    intro z hz
    have hz0 : x + z ≠ x := fun h => h0 (add_eq_left.1 h ▸ hz)
    rcases (h2 z hz (hcon z hz)).2 with ⟨e', he', i', hi', j, hj, hi'x, hjz, hd⟩ |
        ⟨-, e', hc, i', hi', hi'x, j, hj, hw, hd⟩
    · obtain ⟨rfl, rfl⟩ := uniq e' he' i' hi' hi'x
      obtain ⟨hj1, hj2, -⟩ : j < e'.next ∧ Present e'.tree j ∧ (e'.tree j).new = true := by
        simpa [newV] using hj
      refine ⟨j, ⟨hj2.1, vdist_comm i' j ▸ hd, ?_⟩, Or.inl ⟨hj1, hjz⟩⟩
      rintro rfl
      exact hz0 (hjz.symm.trans hi'x)
    · have he' : e' ∈ allTrees σ := by simp [allTrees, hc]
      obtain ⟨rfl, rfl⟩ := uniq e' he' i' hi' hi'x
      obtain ⟨b, hb, hj1, hnext, hget⟩ := pending_child ht hc hj hw
      have hdiv : (2 * j + b) / 2 = j := by omega
      have hmod : (2 * j + b) % 2 = b := by omega
      refine ⟨2 * j + b, ⟨by omega, ?_, by omega⟩, Or.inr ⟨hnext, by rwa [hdiv, hmod]⟩⟩
      have h1 := vdist_triangle (2 * j + b) j i'
      have h3 := vdist_child hj1 hb
      rw [vdist_comm] at h3
      rw [vdist_comm j i'] at h1
      omega
  choose f hf using child
  -- the children are different, and with `i` they are in the ball around `i`
  set S := R.attach.image fun z => f z.1 z.2 with hS
  have hcard : S.card = R.card := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_attach]
    rintro ⟨z, hz⟩ - ⟨z', hz'⟩ - h
    refine Subtype.ext (add_left_cancel (a := x) ?_)
    have h1 := (hf z hz).2
    have h3 := (hf z' hz').2
    change f z hz = f z' hz' at h
    rw [h] at h1
    rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h3 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact a2.symm.trans b2
    · omega
    · omega
    · exact Option.some.inj (a2.symm.trans b2)
  have hiS : i ∉ S := fun h => by
    obtain ⟨⟨z, hz⟩, -, hfz⟩ := Finset.mem_image.1 h
    exact (hf z hz).1.2.2 hfz
  have hball := card_ball_le (insert i S) hi2.1 L
  have hself : (insert i S).filter (fun j => 1 ≤ j ∧ vdist j i ≤ L) = insert i S := by
    refine Finset.filter_true_of_mem fun j hj => ?_
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨hi2.1, by rw [vdist_self]; exact Nat.zero_le _⟩
    · obtain ⟨⟨z, hz⟩, -, rfl⟩ := Finset.mem_image.1 hj
      exact ⟨(hf z hz).1.1, (hf z hz).1.2.1⟩
  rw [hself, Finset.card_insert_of_notMem hiS, hcard] at hball
  omega

end Forest
end ArwLongrange
