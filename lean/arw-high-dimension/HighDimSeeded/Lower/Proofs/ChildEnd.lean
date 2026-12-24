/-
`PotEndStmt`, a part of `ChildStmt`: with no delivery left in the queue and every child in one of
the two slots, the potential of a record is `childTerm`.
-/
import HighDimSeeded.Lower.Proofs.ChildPotStmt
import HighDimSeeded.Lower.Proofs.Shared.HeapState
import HighDimSeeded.Proofs.GWFix

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (RForest rexp rcanon)

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildPot

variable {d n : ℕ}

/-- The subtree of the slot `w` of the root is the forest of the record in that slot. -/
private lemma rcanon_sub (H : ℕ) (l : List (Rec d n)) (q c : Rec d n) (w : ℕ) (hw : w < 2)
    (hc : childR l q w = some c) :
    rcanon H (trim H (realF H l q) ∘ subIx w) = stateR H l c := by
  -- the records of the subtree
  have hsub : ∀ j, (heapR l q (subIx w j)).map Prod.fst = (heapR l c j).map Prod.fst ∧
      (j ≠ 0 → heapR l q (subIx w j) = heapR l c j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases eq_or_ne j 0 with rfl | hj
      · refine ⟨?_, fun h => absurd rfl h⟩
        rw [GWTree.subIx_zero, show w + 1 = 2 * 0 + 1 + w by omega, heapR_child l q 0 w hw]
        simp [heapR, hc]
      obtain ⟨p, t, ht, rfl⟩ : ∃ p t, t < 2 ∧ j = 2 * p + 1 + t :=
        ⟨(j - 1) / 2, (j - 1) % 2, Nat.mod_lt _ two_pos, by omega⟩
      have key : ∀ x : Option (Rec d n × Option (Fin d × Bool)),
          (x.bind fun v => (childR l v.1 t).map fun c => (c, (v.1.2.2.2.2[t]?).map Prod.fst))
            = (x.map Prod.fst).bind fun u =>
                (childR l u t).map fun c => (c, (u.2.2.2.2[t]?).map Prod.fst) := by
        intro x
        cases x <;> rfl
      have e : heapR l q (subIx w (2 * p + 1 + t)) = heapR l c (2 * p + 1 + t) := by
        rw [GWTree.subIx_child w p t ht, heapR_child l q _ t ht, heapR_child l c p t ht, key, key,
          (ih p (by omega)).1]
      exact ⟨by rw [e], fun _ => e⟩
  refine rcanon_of_heap H l c _ (fun j hj hv => ?_) (fun j hj v hv => ?_)
  · have h := (hsub j).1
    rw [hv, Option.map_none, Option.map_eq_none_iff] at h
    simp [trim, realF, h]
  obtain ⟨v', hv', e1⟩ := Option.map_eq_some_iff.1 ((hsub j).1.trans (by rw [hv, Option.map_some]))
  have hk : subIx w j < 2 ^ (H + 1) - 1 := (VStep.subIx_lt_iff w j H hw).2 hj
  have hg : gen (subIx w j) = gen j + 1 := VStep.gen_subIx w j hw
  have hgj : gen j < H := (VStep.gen_lt_iff j H).1 hj
  -- a child of a vertex at depth `H - 1` exists exactly when the jump is retained
  have hkid : gen (subIx w j) = H - 1 → ∀ t < 2,
      (realF H l q (2 * subIx w j + 1 + t)).isSome = (childR l v.1 t).isSome := by
    intro hH t ht
    have hlt : 2 * subIx w j + 1 + t < 2 ^ (H + 1) - 1 := by
      rw [VStep.gen_lt_iff, VStep.gen_child _ t ht]
      omega
    rw [realF, ite_eq_left hlt, Option.isSome_map, heapR_child l q _ t ht, hv', Option.bind_some,
      Option.isSome_map, e1]
  refine ⟨v'.2.elim 0 (nbr (0 : Site d)), ?_, fun hj0 => ?_⟩
  swap
  · rw [(hsub j).2 hj0, hv, Option.some.injEq] at hv'
    rw [hv']
  have e2 : trim H (realF H l q) (subIx w j)
      = (realF H l q (subIx w j)).map fun a =>
          if gen (subIx w j) = H - 1 then
            (a.1, a.2.1, a.2.2.1, a.2.2.2.1, (realF H l q (2 * subIx w j + 1)).isSome,
              (realF H l q (2 * subIx w j + 2)).isSome)
          else a := rfl
  have e3 : realF H l q (subIx w j)
      = (heapR l q (subIx w j)).map fun u =>
          (u.2.elim 0 (nbr (0 : Site d)), bitsR H l u.1 (subIx w j)) := by
    rw [realF, ite_eq_left hk]
    rfl
  change trim H (realF H l q) (subIx w j) = _
  rw [e2, e3, hv', Option.map_some, Option.map_some, e1]
  refine congrArg some ?_
  by_cases h2 : gen (subIx w j) = H - 1
  · have k0 : (realF H l q (2 * subIx w j + 1)).isSome = (childR l v.1 0).isSome :=
      hkid h2 0 two_pos
    have k1 : (realF H l q (2 * subIx w j + 2)).isSome = (childR l v.1 1).isSome :=
      hkid h2 1 one_lt_two
    rw [ite_eq_left h2, k0, k1, bitsR, bitsR, ite_eq_left (by omega : gen j + 1 < H),
      ite_eq_left (by omega : gen j + 1 < H)]
  · have h4 : (gen (subIx w j) + 1 < H) = (gen j + 1 < H) := propext (by omega)
    rw [ite_eq_right h2]
    simp only [bitsR, h4]

theorem PotEndStmt_holds : PotEndStmt := by
  intro d n H hH lam r p V P q hN hpend hall
  classical
  unfold pot childTerm
  rw [hpend]
  change kidV H V (realF H P.2 q) - _ = _
  congr 1
  set l := P.2 with hl
  have hnd : l.Nodup := hN.of_map _
  have h3 : 3 ≤ 2 ^ (H + 1) - 1 := by
    have : 2 ^ 2 ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  have hex : ∀ w < 2, (realF H l q (w + 1)).isSome = (childR l q w).isSome := by
    intro w hw
    rw [realF, ite_eq_left (by omega : w + 1 < 2 ^ (H + 1) - 1), Option.isSome_map,
      show w + 1 = 2 * 0 + 1 + w by omega, heapR_child l q 0 w hw]
    simp [heapR]
  have hkid : ∀ w c, childR l q w = some c → c ∈ l ∧ isChild q c = true ∧
      c.2.1 = (q.2.1.1, q.2.1.2 ++ [rankO q.2.2 w]) ∧ keptO q.2.2 w = true := by
    intro w c hc
    unfold childR at hc
    split_ifs at hc with hk
    have e := List.find?_some hc
    rw [decide_eq_true_eq] at e
    refine ⟨List.mem_of_find?_eq_some hc, ?_, e, hk⟩
    simp [isChild, e]
  have hsum : kidV H V (realF H l q)
      = ∑ w : Fin 2, (childR l q w.val).elim 0 fun c => vR V (stateR H l c) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hex w.val w.isLt]
    cases hc : childR l q w.val with
    | none => simp
    | some c => simp [rcanon_sub H l q c w.val w.isLt hc]
  -- the two slots hold different records
  have hne : ∀ c0 c1, childR l q 0 = some c0 → childR l q 1 = some c1 → c0 ≠ c1 := by
    intro c0 c1 h0 h1 h
    obtain ⟨-, -, e0, k0⟩ := hkid 0 c0 h0
    obtain ⟨-, -, e1, -⟩ := hkid 1 c1 h1
    rw [h, e1] at e0
    have hr : rankO q.2.2 1 = rankO q.2.2 0 := by simpa using e0
    unfold keptO at k0
    unfold rankO at hr
    cases hx : q.2.2.2.2 with
    | nil => rw [hx] at k0; simp at k0
    | cons a t =>
      rw [hx] at k0 hr
      simp at k0 hr
      rw [hr] at k0
      exact Bool.false_ne_true k0
  have hmem : ∀ c, c ∈ (l.filter fun c => isChild q c).toFinset ↔
      childR l q 0 = some c ∨ childR l q 1 = some c := by
    intro c
    rw [List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hc, hq⟩
      obtain ⟨s, hs, h⟩ := hall c hc hq
      interval_cases s
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨(hkid 0 c h).1, (hkid 0 c h).2.1⟩
      · exact ⟨(hkid 1 c h).1, (hkid 1 c h).2.1⟩
  rw [hsum, ← List.sum_toFinset _ (hnd.filter _), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  cases h0 : childR l q 0 with
  | none =>
    cases h1 : childR l q 1 with
    | none =>
      have : (l.filter fun c => isChild q c).toFinset = ∅ := by
        ext c; rw [hmem, h0, h1]; simp
      simp [this]
    | some c1 =>
      have : (l.filter fun c => isChild q c).toFinset = {c1} := by
        ext c; rw [hmem, h0, h1]; simp [eq_comm]
      simp [this]
  | some c0 =>
    cases h1 : childR l q 1 with
    | none =>
      have : (l.filter fun c => isChild q c).toFinset = {c0} := by
        ext c; rw [hmem, h0, h1]; simp [eq_comm]
      simp [this]
    | some c1 =>
      have : (l.filter fun c => isChild q c).toFinset = {c0, c1} := by
        ext c; rw [hmem, h0, h1]; simp [eq_comm]
      rw [this, Finset.sum_pair (hne c0 c1 h0 h1)]
      rfl

end ChildPot

end ArwHighDim.Seeded.Lower.LowerCut

