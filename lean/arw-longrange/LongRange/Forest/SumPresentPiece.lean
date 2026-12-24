/-
`SumPresentPiece` (lines 238-291 of the text): a sum over the vertices of a finite tree is the
value at the root plus the sum over the children of all vertices.
-/
import LongRange.StageBForest
import LongRange.Tree.Heap

namespace ArwLongrange.Forest

open ArwLongrange.TreeVisits

theorem SumPresentPiece_holds : SumPresentPiece := by
  intro G _ _ _ n T W hn
  set S := (Finset.range n).filter (Present T) with hS
  have mem : ∀ i, i ∈ S ↔ Present T i := fun i => by
    rw [hS, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨hn i h, h⟩⟩
  have h1 : 1 ∈ S := (mem 1).2 (present_one T)
  set Q := (S ×ˢ (Finset.univ : Finset (Fin 2))).filter
    fun q => (q.2 : ℕ) < ((T q.1).kids : ℕ) with hQ
  have memQ : ∀ q : ℕ × Fin 2, q ∈ Q ↔ Present T q.1 ∧ (q.2 : ℕ) < ((T q.1).kids : ℕ) :=
    fun q => by
      rw [hQ, Finset.mem_filter, Finset.mem_product, mem]
      simp only [Finset.mem_univ, and_true]
  have img : Q.image (fun q => 2 * q.1 + (q.2 : ℕ)) = S.erase 1 := by
    ext k
    rw [Finset.mem_image, Finset.mem_erase, mem]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [memQ] at hq
      have hq1 : 1 ≤ q.1 := hq.1.1
      exact ⟨by omega, (present_child T hq1 q.2.isLt).2 hq⟩
    · rintro ⟨hk, hp⟩
      have hk1 : 1 ≤ k := hp.1
      have e : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
      have hc : k % 2 < 2 := Nat.mod_lt _ (by omega)
      rw [← e, present_child T (by omega) hc] at hp
      exact ⟨(k / 2, ⟨k % 2, hc⟩), (memQ _).2 hp, e⟩
  have inj : Set.InjOn (fun q : ℕ × Fin 2 => 2 * q.1 + (q.2 : ℕ)) Q := by
    rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ e
    simp only at e
    have := j.isLt
    have := j'.isLt
    exact Prod.ext (show i = i' by omega) (Fin.ext (show (j : ℕ) = j' by omega))
  have children : (∑ i ∈ S, ∑ j : Fin 2,
      if (j : ℕ) < ((T i).kids : ℕ) then W (2 * i + j) else 0) = ∑ k ∈ S.erase 1, W k := by
    rw [← img, Finset.sum_image inj, hQ,
      Finset.sum_filter (s := S ×ˢ (Finset.univ : Finset (Fin 2))), Finset.sum_product]
  rw [children, Finset.add_sum_erase S W h1]

end ArwLongrange.Forest
