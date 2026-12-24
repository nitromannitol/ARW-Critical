/-
A finite simple graph in which every vertex has degree at most two has a matching which
contains at least a third of its edges. A matching of largest size is taken; every edge meets
an end of one of its pairs, and the two ends of a pair together lie on at most three edges.
Lines of the text: l.225 of driven.tex.
-/
import HighDim.Strict.Pieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-- A set of ordered pairs is a matching of `G` if each pair is an edge and two distinct pairs
have no end in common. -/
private def IsMat {V : Type} (G : SimpleGraph V) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, G.Adj p.1 p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

/-- A graph of degree at most two has a matching of a third of its edges. -/
theorem Matching_holds : Matching := by
  intro V _ _ G hdeg
  -- A matching of largest size.
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun M : Finset (V × V) => IsMat G M)) Finset.card
    ⟨∅, by simp [IsMat]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hmax
  refine ⟨M, hM.1, hM.2, ?_⟩
  -- Every edge meets an end of a pair of the matching, since otherwise it could be added.
  have hcov : G.edgeFinset ⊆
      M.biUnion (fun p => G.incidenceFinset p.1 ∪ G.incidenceFinset p.2) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    by_contra hno
    have hfree : ∀ x ∈ M, x.1 ≠ a ∧ x.1 ≠ b ∧ x.2 ≠ a ∧ x.2 ≠ b := by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hno <;>
        refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩ <;>
        simp [SimpleGraph.mk'_mem_incidenceSet_iff, he, h]
    have hnot : (a, b) ∉ M := fun h => (hfree _ h).1 rfl
    have hins : IsMat G (insert (a, b) M) := by
      refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · exact he
        · exact hM.1 p hp
      · rcases Finset.mem_insert.1 hp with rfl | hp <;>
          rcases Finset.mem_insert.1 hq with rfl | hq
        · exact absurd rfl hpq
        · obtain ⟨h1, h2, h3, h4⟩ := hfree q hq
          exact ⟨Ne.symm h1, Ne.symm h3, Ne.symm h2, Ne.symm h4⟩
        · exact hfree p hp
        · exact hM.2 p hp q hq hpq
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  -- The two ends of a pair lie on at most three edges, the pair itself being shared.
  have h3 : ∀ p ∈ M, (G.incidenceFinset p.1 ∪ G.incidenceFinset p.2).card ≤ 3 := by
    intro p hp
    have hadj := hM.1 p hp
    have hi : s(p.1, p.2) ∈ G.incidenceFinset p.1 ∩ G.incidenceFinset p.2 :=
      Finset.mem_inter.2 ⟨SimpleGraph.mem_incidenceFinset.2
          ((G.mk'_mem_incidenceSet_iff).2 ⟨hadj, Or.inl rfl⟩),
        SimpleGraph.mem_incidenceFinset.2 ((G.mk'_mem_incidenceSet_iff).2 ⟨hadj, Or.inr rfl⟩)⟩
    have h1 := Finset.card_pos.2 ⟨_, hi⟩
    have hu := Finset.card_union_add_card_inter (G.incidenceFinset p.1) (G.incidenceFinset p.2)
    have d1 : (G.incidenceFinset p.1).card ≤ 2 := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]; convert hdeg p.1
    have d2 : (G.incidenceFinset p.2).card ≤ 2 := by
      rw [SimpleGraph.card_incidenceFinset_eq_degree]; convert hdeg p.2
    omega
  calc G.edgeFinset.card ≤ _ := Finset.card_le_card hcov
    _ ≤ M.card * 3 := Finset.card_biUnion_le_card_mul _ _ _ h3
    _ = 3 * M.card := Nat.mul_comm _ _

end ArwHighDim.Strict
