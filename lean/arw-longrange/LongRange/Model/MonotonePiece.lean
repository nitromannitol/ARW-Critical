/-
`MonotonePiece` (line 93 of the text): the odometer and the visited sites are monotone in the
configuration, in the deliveries and in the threshold; retention marks and killing domains enter
through the deliveries and the threshold.

`ExtendPiece` from the empty list gives, for every legal list of the smaller system, a legal list of
the larger one which uses every site at least as often. A site which is used more often there was
active when it was toppled; a site used equally often is compared by `ComparisonPiece`.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

variable {V : Type} [DecidableEq V]

private lemma legal_nil (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) : TLegal θ s η [] := by
  intro k h
  simp at h

private lemma legal_take {θ : V → ℕ∞} {s : MStacks V} {η : Conf V} {l : List V}
    (hl : TLegal θ s η l) (n : ℕ) : TLegal θ s η (l.take n) := by
  intro k hk
  rw [List.length_take] at hk
  rw [List.getElem_take, List.take_take, min_eq_left (by omega)]
  exact hl k (by omega)

/-- A site which a legal list uses was active at that time. -/
private lemma visited_of_mem {θ : V → ℕ∞} {s : MStacks V} {η : Conf V} {l : List V}
    (hθ : ∀ x, 1 ≤ θ x) (hl : TLegal θ s η l) {x : V} (hx : x ∈ l) :
    x ∈ visitedSites θ s η := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  refine ⟨l.take k, legal_take hl k, ?_⟩
  have := (hθ _).trans (hl k hk)
  exact_mod_cast this

theorem MonotonePiece_holds : MonotonePiece := by
  intro hR hC hE V _
  refine ⟨?_, ?_, ?_⟩
  · intro θ θ' s s' η η' h1 hθ hs hη
    have hθ1 : ∀ x, 1 ≤ θ x := fun x => (h1 x).trans (hθ x)
    have ext : ∀ l, TLegal θ s η l →
        ∃ m, TLegal θ' s' η' m ∧ ∀ x, l.count x ≤ m.count x := by
      intro l hl
      obtain ⟨m, hm, -, hc⟩ :=
        hE hR hC V θ θ' s s' η η' l [] h1 hθ hs hη hl (legal_nil _ _ _)
      exact ⟨m, by simpa using hm, by simpa using hc⟩
    refine ⟨fun x => ?_, ?_⟩
    · refine iSup₂_le fun l hl => ?_
      obtain ⟨m, hm, hc⟩ := ext l hl
      exact le_iSup₂_of_le m hm (by exact_mod_cast hc x)
    · rintro x ⟨l, hl, hx⟩
      obtain ⟨m, hm, hc⟩ := ext l hl
      rcases (hc x).lt_or_eq with h | h
      · exact visited_of_mem h1 hm (List.count_pos_iff.mp (by omega))
      · exact ⟨m, hm, hx.trans_le (hC hR V θ s s' η η' l m hθ1 hs hη hl hc x h.symm)⟩
  · intro keep keep' s hk
    refine ⟨fun x j => ?_, fun x j => ?_⟩
    · cases h : keep x j
      · cases h' : keep' x j <;> cases hm : s x j <;> simp [thin, MoveLe, h, h', hm]
      · simp [thin, MoveLe, h, hk x j h]
    · cases h : keep x j <;> cases hm : s x j <;> simp [thin, MoveLe, h, hm]
  · intro W W' θ hW x
    by_cases h : x ∈ W
    · simp [inside, h, hW h]
    · simp [inside, h]

end ArwLongrange
