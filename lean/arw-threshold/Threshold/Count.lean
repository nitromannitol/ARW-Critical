import Threshold.Pieces
import Threshold.RunFacts

/-!
The number of connected sets of a given size which contain the origin. Each is the set of points
of a short walk, obtained by adding one neighbour at a time with a step there and back.
-/

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace CountAux

variable {d : ℕ}

/-- The points of the walk from `x` with the steps `l`. -/
def pts (x : Site d) : List (Fin d × Bool) → List (Site d)
  | [] => [x]
  | p :: l => x :: pts (nbr x p) l

/-- The end of that walk. -/
def endp (x : Site d) (l : List (Fin d × Bool)) : Site d := l.foldl nbr x

lemma start_mem (x : Site d) (l : List (Fin d × Bool)) : x ∈ pts x l := by
  cases l <;> simp [pts]

lemma pts_append (x : Site d) (l m : List (Fin d × Bool)) :
    (pts x (l ++ m)).toFinset = (pts x l).toFinset ∪ (pts (endp x l) m).toFinset := by
  induction l generalizing x with
  | nil =>
    have h : x ∈ (pts x m).toFinset := List.mem_toFinset.2 (start_mem x m)
    simp [pts, endp, h]
  | cons p l ih =>
    simp only [List.cons_append, pts, List.toFinset_cons, ih, Finset.insert_union]
    rfl

lemma exists_split {x y : Site d} {l : List (Fin d × Bool)} (h : y ∈ pts x l) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ endp x l₁ = y := by
  induction l generalizing x with
  | nil => exact ⟨[], [], rfl, (List.mem_singleton.1 h).symm⟩
  | cons p l ih =>
    rcases List.mem_cons.1 h with h | h
    · exact ⟨[], p :: l, rfl, h.symm⟩
    · obtain ⟨l₁, l₂, e, he⟩ := ih h
      exact ⟨p :: l₁, l₂, by rw [e, List.cons_append], he⟩

/-- A step there and back adds one neighbour to the points. -/
lemma pts_insert (x : Site d) (l m : List (Fin d × Bool)) (p : Fin d × Bool) :
    (pts x (l ++ p :: (p.1, !p.2) :: m)).toFinset
      = insert (nbr (endp x l) p) (pts x (l ++ m)).toFinset := by
  have h : endp x l ∈ (pts (endp x l) m).toFinset := List.mem_toFinset.2 (start_mem _ m)
  rw [pts_append, pts_append]
  simp only [pts, nbr_nbr_not, List.toFinset_cons]
  rw [Finset.insert_comm, Finset.insert_eq_of_mem h, Finset.union_insert]

/-- A part of a connected set which contains the origin and is not all of it has a neighbour in
the rest. -/
lemma exists_next {S A : Finset (Site d)} (h0 : (0 : Site d) ∈ A)
    (hS : ∀ x ∈ S, Relation.ReflTransGen (Joined S) 0 x) {y : Site d} (hy : y ∈ S) (hyA : y ∉ A) :
    ∃ x ∈ A, ∃ p, nbr x p ∈ S ∧ nbr x p ∉ A := by
  have h := hS y hy
  clear hy
  induction h with
  | refl => exact absurd h0 hyA
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ A
    · obtain ⟨-, hc, p, rfl⟩ := hbc
      exact ⟨b, hb, p, hc, hyA⟩
    · exact ih hb

lemma exists_walk {S : Finset (Site d)} (h0 : (0 : Site d) ∈ S)
    (hS : ∀ x ∈ S, Relation.ReflTransGen (Joined S) 0 x) (j : ℕ) (hj : j + 1 ≤ S.card) :
    ∃ l : List (Fin d × Bool), l.length = 2 * j ∧ (pts 0 l).toFinset ⊆ S ∧
      (pts 0 l).toFinset.card = j + 1 := by
  induction j with
  | zero => exact ⟨[], rfl, by simpa [pts] using h0, by simp [pts]⟩
  | succ j ih =>
    obtain ⟨l, hlen, hsub, hcard⟩ := ih (by omega)
    obtain ⟨y, hy, hyA⟩ : ∃ y ∈ S, y ∉ (pts 0 l).toFinset :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨x, hx, p, hpS, hpA⟩ :=
      exists_next (List.mem_toFinset.2 (start_mem 0 l)) hS hy hyA
    obtain ⟨l₁, l₂, rfl, rfl⟩ := exists_split (List.mem_toFinset.1 hx)
    refine ⟨l₁ ++ p :: (p.1, !p.2) :: l₂, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      omega
    · rw [pts_insert]
      exact Finset.insert_subset hpS hsub
    · rw [pts_insert, Finset.card_insert_of_notMem hpA, hcard]

end CountAux

open CountAux in
theorem CountPiece_holds : CountPiece := by
  intro d r _ hr
  classical
  refine ⟨Finset.univ.image fun w : Fin (2 * (r - 1)) → Fin d × Bool =>
    (pts 0 (List.ofFn w)).toFinset, ?_, ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    simp [mul_comm d]
  · intro S h0 hcard hS
    obtain ⟨l, hlen, hsub, hc⟩ := exists_walk h0 hS (r - 1) (by omega)
    have e : (pts 0 l).toFinset = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine Finset.mem_image.2 ⟨fun i => l[i.val]'(by omega), Finset.mem_univ _, ?_⟩
    have hl : (List.ofFn fun i : Fin (2 * (r - 1)) => l[i.val]'(by omega)) = l := by
      refine List.ext_getElem (by simp [hlen]) fun i _ _ => ?_
      simp
    rw [hl, e]

end ArwThreshold
