/-
Each used site has one new vertex in one tree: the two forms used by the parts of
`FarFirstPiece`.
-/
import LongRange.StageBLink

namespace ArwLongrange
namespace Forest

open ArwMonotonicity ArwDensity StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- A used site has a new vertex in one of the trees. -/
lemma exists_newVertex (new : NewVertexPiece) {H : ℕ} {σ : PState G} (hg : GoodState H σ)
    {x : G} (hx : x ∈ σ.used) :
    ∃ (k : ℕ) (e : Epoch G) (i : ℕ), (allTrees σ)[k]? = some e ∧ i ∈ newV e.next e.tree ∧
      e.root + posOf e.tree i = x := by
  have h := (new G H σ hg).2.1 fun y => if y = x then 1 else 0
  rw [Finset.sum_ite_eq' σ.used x, ite_eq_left hx] at h
  by_contra hc
  push Not at hc
  refine one_ne_zero (h.trans (List.sum_eq_zero fun a ha => ?_))
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
  exact Finset.sum_eq_zero fun i hi => ite_eq_right (hc k e i hk hi)

/-- There is only one new vertex at a site. -/
lemma newVertex_unique (new : NewVertexPiece) {H : ℕ} {σ : PState G} (hg : GoodState H σ)
    {k l i j : ℕ} {e e' : Epoch G} (hk : (allTrees σ)[k]? = some e)
    (hl : (allTrees σ)[l]? = some e') (hi : i ∈ newV e.next e.tree)
    (hj : j ∈ newV e'.next e'.tree)
    (h : e.root + posOf e.tree i = e'.root + posOf e'.tree j) : k = l ∧ e = e' ∧ i = j := by
  obtain ⟨hi1, hi2, hi3⟩ : i < e.next ∧ Present e.tree i ∧ (e.tree i).new = true := by
    simpa [newV] using hi
  obtain ⟨hj1, hj2, hj3⟩ : j < e'.next ∧ Present e'.tree j ∧ (e'.tree j).new = true := by
    simpa [newV] using hj
  have hkl : k = l := (new G H σ hg).2.2 k l e e' i j hk hl hi1 hi2 hj1 hj2 h
  have he : e = e' := by
    rw [hkl, hl] at hk
    exact (Option.some.inj hk).symm
  subst he
  have hgood : Good H e.seen e.next e.tree :=
    (hg.2.2.1 e (List.mem_iff_getElem?.2 ⟨k, hk⟩)).2.2
  have hpos : posOf e.tree i = posOf e.tree j := add_left_cancel h
  refine ⟨hkl, rfl, ?_⟩
  rcases lt_trichotomy i j with hlt | heq | hlt
  · exact absurd hpos ((hgood.2.2.1 j hj1 hj2).1 hj3 i hlt hi2)
  · exact heq
  · exact absurd hpos.symm ((hgood.2.2.1 i hi1 hi2).1 hi3 j hlt hj2)

end Forest
end ArwLongrange
