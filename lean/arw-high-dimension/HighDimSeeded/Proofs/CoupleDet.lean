/-
`pol:lem:couple`, the deterministic half (l.140-156): if none of the first `N` vertices meets an
earlier vertex which the depth-`h` rule does not consult, depth `h` and full history agree on them.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

namespace ArwHighDim.Seeded

open ArwMonotonicity

variable {d : ℕ}

open scoped Classical in
private lemma rankA_mono (seed : Bool) (h : ℕ∞) (ω : Marks d) {j v : ℕ} (hjv : j ≤ v) :
    rankA seed h ω j ≤ rankA seed h ω v := by
  unfold rankA
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hjv))

/-- The existence part of `data`, unfolded once. -/
private lemma data_fst (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    (data seed h ω k).1 = if k = 0 then true
      else (data seed h ω (parent k)).1 && (ω k).2.2.2 &&
        decide (childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed h ω (parent k)).2.toNat) := by
  conv_lhs => rw [data]
  dsimp only
  split_ifs <;> rfl

/-- The earlier visits which the rule consults at `k`. -/
private noncomputable def priorSet (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) : Finset ℕ :=
  ((Finset.range k).attach.filter fun j =>
    (data seed h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- The fresh bit of the last consulted visit, or `b` if there is none. -/
private def pick (ω : Marks d) (s : Finset ℕ) (b : Bool) : Bool :=
  if hp : s.Nonempty then (ω (s.max' hp)).2.1 else b

/-- The old bit of `data`, unfolded once. -/
private lemma data_snd (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ) :
    (data seed h ω k).2
      = pick ω (priorSet seed h ω k) (if seed && k == 0 then false else (ω k).2.2.1) := by
  conv_lhs => rw [data]
  unfold pick priorSet
  rfl

/-- The two parts of `data` agree: existence always, the old bit at existing vertices. -/
private lemma data_agree (seed : Bool) (h N : ℕ) (ω : Marks d) (hbad : ¬ BadPair seed h N ω) :
    ∀ v, rankA seed h ω v < N →
      (data seed ⊤ ω v).1 = (data seed h ω v).1 ∧
        (Alive seed h ω v → (data seed ⊤ ω v).2 = (data seed h ω v).2) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    have hlt : ∀ j < v, rankA seed h ω j < N := fun j hj =>
      lt_of_le_of_lt (rankA_mono seed h ω hj.le) hv
    have halive : (data seed ⊤ ω v).1 = (data seed h ω v).1 := by
      rw [data_fst seed ⊤, data_fst seed h]
      split_ifs with hv0
      · rfl
      · have hp : parent v < v := by unfold parent; omega
        obtain ⟨h1, h2⟩ := ih _ hp (hlt _ hp)
        by_cases ha : (data seed h ω (parent v)).1 = true
        · rw [h1, h2 ha]
        · rw [Bool.not_eq_true] at ha
          simp [h1, ha]
    refine ⟨halive, fun hav => ?_⟩
    have hprior : priorSet seed ⊤ ω v = priorSet seed h ω v := by
      unfold priorSet
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      have hj : j.1 < v := Finset.mem_range.1 j.2
      rw [(ih _ hj (hlt _ hj)).1]
      constructor
      · rintro ⟨ha, _, hpos⟩
        refine ⟨ha, ?_, hpos⟩
        by_contra hnb
        exact hbad ⟨j.1, v, hj, ha, hav, hv, hpos, hnb⟩
      · rintro ⟨ha, _, hpos⟩
        exact ⟨ha, Index.below_top _ _, hpos⟩
    rw [data_snd seed ⊤, data_snd seed h, hprior]

theorem CoupleDetStmt_holds : CoupleDetStmt := by
  intro d seed h N ω hbad v hav hv
  obtain ⟨h1, h2⟩ := data_agree seed h N ω hbad v hv
  refine ⟨Prod.ext h1 (h2 hav), ?_⟩
  have hlt : ∀ j < v, rankA seed h ω j < N := fun j hj =>
    lt_of_le_of_lt (rankA_mono seed h ω hj.le) hv
  have hal : ∀ j < v, (Alive seed ⊤ ω j ↔ Alive seed h ω j) := by
    intro j hj
    unfold Alive
    rw [(data_agree seed h N ω hbad j (hlt j hj)).1]
  constructor
  · intro hnew j hj ha _
    exact hnew j hj ((hal j hj).2 ha) (Index.below_top _ _)
  · intro hnew j hj ha _ hpos
    have ha' := (hal j hj).1 ha
    refine hnew j hj ha' ?_ hpos
    by_contra hnb
    exact hbad ⟨j, v, hj, ha', hav, hv, hpos, hnb⟩

end ArwHighDim.Seeded
