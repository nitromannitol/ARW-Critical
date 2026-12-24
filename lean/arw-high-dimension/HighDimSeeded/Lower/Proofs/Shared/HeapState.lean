/-
The state of a record read on `ℤ^d`. `stateR` numbers the axes in use and then renumbers them by
first appearance; `rcanon` does the latter on the jumps as vectors. They agree for every forest on
`ℤ^d` which agrees with `heapR` below depth `H`, in particular for `realF`.
-/
import HighDimSeeded.Lower.Proofs.ChildPot
import HighDimSeeded.Lower.Proofs.Ideal
import HighDimSeeded.Proofs.OLump

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (RForest rcanon)

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildPot

variable {d n : ℕ}

/-- The record in the slot `t` of the vertex at the heap number `s`. -/
lemma heapR_child (l : List (Rec d n)) (q : Rec d n) (s t : ℕ) (ht : t < 2) :
    heapR l q (2 * s + 1 + t) = (heapR l q s).bind fun v =>
      (childR l v.1 t).map fun c => (c, (v.1.2.2.2.2[t]?).map Prod.fst) := by
  have h : 2 * s + 1 + t = (2 * s + t) + 1 := by omega
  have hp : parent (2 * s + t + 1) = s := by unfold parent; omega
  have hc : childNo (2 * s + t + 1) = t := by unfold childNo; omega
  rw [h, heapR, hp, hc]

/-- A vertex other than the root is reached by a jump. -/
lemma heapR_jump (l : List (Rec d n)) (q : Rec d n) (j : ℕ) (hj : j ≠ 0)
    (v : Rec d n × Option (Fin d × Bool)) (h : heapR l q j = some v) : ∃ x, v.2 = some x := by
  obtain ⟨s, t, ht, rfl⟩ : ∃ s t, t < 2 ∧ j = 2 * s + 1 + t :=
    ⟨(j - 1) / 2, (j - 1) % 2, Nat.mod_lt _ two_pos, by omega⟩
  rw [heapR_child l q s t ht] at h
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold childR at hc
  split_ifs at hc with hk
  unfold keptO at hk
  cases hx : u.1.2.2.2.2[t]? with
  | none => rw [hx] at hk; simp at hk
  | some a => exact ⟨a.1, by simp⟩

/-- The bits of the vertex `j`, which is the record `v`, in the pattern of depth `H`. -/
def bitsR (H : ℕ) (l : List (Rec d n)) (v : Rec d n) (j : ℕ) :
    Bool × Bool × Bool × Bool × Bool :=
  (v.2.2.1, v.2.2.2.1, isFirstR l v,
    if gen j + 1 < H then (childR l v 0).isSome else keptO v.2.2 0,
    if gen j + 1 < H then (childR l v 1).isSome else keptO v.2.2 1)

/-- `rcanon h` reads the forest below depth `h` only. -/
private lemma rcanon_below (h : ℕ) (G G' : RForest d) (e : ∀ i < 2 ^ h - 1, G i = G' i) :
    rcanon h G = rcanon h G' := by
  funext j
  rw [OLumpAux.rcanon_pat, OLumpAux.rcanon_pat, ← e j.val j.isLt]
  cases hG : G j.val with
  | none => rfl
  | some nd =>
    simp only [Option.map_some]
    rw [VLawAux.pat_congr (OLumpAux.ex_of hG) (fun i hi => ?_)]
    have hi' := e i (lt_of_le_of_lt hi j.isLt)
    exact ⟨by unfold OLumpAux.stp; rw [hi'], by unfold OLumpAux.Ex; rw [hi']⟩

/-- A forest on `ℤ^d` with the vertices, bits and jumps of `heapR` below depth `H` has the state
of the record. -/
theorem rcanon_of_heap (H : ℕ) (l : List (Rec d n)) (q : Rec d n) (G : RForest d)
    (h0 : ∀ j < 2 ^ H - 1, heapR l q j = none → G j = none)
    (h1 : ∀ j < 2 ^ H - 1, ∀ v, heapR l q j = some v →
      ∃ s, G j = some (s, bitsR H l v.1 j) ∧ (j ≠ 0 → s = v.2.elim 0 (nbr (0 : Site d)))) :
    rcanon H G = stateR H l q := by
  classical
  set A := axesR l q H with hA
  have hAle : A.card ≤ 2 ^ H - 1 := by
      refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum fun k _ => ?_)
        (le_of_eq (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one])))
      cases ((heapR l q k).bind fun x => x.2) with
      | none => simp
      | some e => simp
  have hAcard : A.card < 2 ^ (H + 1) := by
    have h2 : 2 ^ H ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ H)
    have h3 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
    omega
  set F := forestR H l q with hF
  set rk : Fin d → Fin (2 ^ (H + 1)) := fun c => Fin.ofNat (2 ^ (H + 1)) (A.filter (· < c)).card
    with hrk
  -- `rcanon` reads `G` below depth `H` only
  set G' : RForest d := fun j => if j < 2 ^ H - 1 then G j else none with hG'
  rw [rcanon_below H G G' fun i hi => (ite_eq_left hi).symm]
  change rcanon H G' = canon F id
  -- the two forests have the same vertices, bits and jumps
  have key : ∀ j, (F j = none ∧ G' j = none) ∨ ∃ a b, F j = some a ∧ G' j = some b ∧
      a.2 = b.2 ∧ j < 2 ^ H - 1 ∧ (j ≠ 0 →
        ∃ x : Fin d × Bool, x.1 ∈ A ∧ a.1 = (rk x.1, x.2) ∧ b.1 = nbr (0 : Site d) x) := by
    intro j
    by_cases hj : j < 2 ^ H - 1
    swap
    · exact Or.inl ⟨by simp [hF, forestR, hj], by simp [hG', hj]⟩
    have hFj : F j = (heapR l q j).map fun v => (stepR H A v.2, bitsR H l v.1 j) := by
      simp only [hF, forestR, ite_eq_left hj, ← hA]
      rfl
    cases hv : heapR l q j with
    | none => exact Or.inl ⟨by rw [hFj, hv]; rfl, by simp [hG', h0 j hj hv]⟩
    | some v =>
      obtain ⟨s, hs, hsv⟩ := h1 j hj v hv
      refine Or.inr ⟨_, (s, bitsR H l v.1 j), by rw [hFj, hv]; rfl, by simp [hG', hj, hs], rfl, hj,
        fun hj0 => ?_⟩
      obtain ⟨x, hx⟩ := heapR_jump l q j hj0 v hv
      exact ⟨x, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, by simp [hv, hx]⟩,
        by show stepR H A v.2 = _; rw [hx]; rfl,
        by show s = _; rw [hsv hj0, hx]; rfl⟩
  have hnone : ∀ j, F j = none ↔ G' j = none := fun j => by
    rcases key j with ⟨h, h'⟩ | ⟨a, b, h, h', -⟩ <;> simp [h, h']
  have hsome : ∀ j a b, F j = some a → G' j = some b → a.2 = b.2 ∧ j < 2 ^ H - 1 ∧ (j ≠ 0 →
      ∃ x : Fin d × Bool, x.1 ∈ A ∧ a.1 = (rk x.1, x.2) ∧ b.1 = nbr (0 : Site d) x) := by
    intro j a b ha hb
    rcases key j with ⟨h, -⟩ | ⟨a', b', h, h', r⟩
    · rw [h] at ha; cases ha
    obtain rfl : a' = a := Option.some.inj (h.symm.trans ha)
    obtain rfl : b' = b := Option.some.inj (h'.symm.trans hb)
    exact r
  have hax : ∀ j a, j ≠ 0 → F j = some a → j < 2 ^ H - 1 ∧ ∃ b x, G' j = some b ∧ x.1 ∈ A ∧
      a.1 = (rk x.1, x.2) ∧ b.1 = nbr (0 : Site d) x := by
    intro j a hj0 ha
    cases hb : G' j with
    | none => rw [(hnone j).2 hb] at ha; cases ha
    | some b =>
      obtain ⟨-, hj, hx⟩ := hsome j a b ha hb
      obtain ⟨x, hx⟩ := hx hj0
      exact ⟨hj, b, x, rfl, hx⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · funext ⟨j, hj⟩
    unfold canon rcanon
    simp only [id_eq]
    cases ha : F j with
    | none => rw [(hnone j).1 ha]; rfl
    | some a =>
      obtain rfl : j = 0 := by_contra fun h => (hax j a h ha).2.choose_spec.choose.1.elim0
      cases hb : G' 0 with
      | none => rw [(hnone 0).2 hb] at ha; cases ha
      | some b => simp [(hsome 0 a b ha hb).1]
  have hrk_lt : ∀ c ∈ A, (rk c).val < A.card := by
    intro c hc
    have h : (A.filter (· < c)).card < A.card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨c, hc, lt_irrefl _⟩)
    simpa [hrk, Fin.ofNat, Nat.mod_eq_of_lt (h.trans hAcard)] using h
  have hrk_inj : ∀ x ∈ A, ∀ y ∈ A, (rk x).val = (rk y).val → x = y := fun x hx y hy h =>
    (Ideal.rank_inj H A hAcard x y hx hy).1 (Fin.ext h)
  have hsurj : ∀ i < A.card, ∃ c ∈ A, (rk c).val = i := by
    have h : A.image (fun c => (rk c).val) = Finset.range A.card :=
      Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.2 fun c hc => Finset.mem_range.2 (hrk_lt c hc))
        (by rw [Finset.card_range, Finset.card_image_of_injOn fun x hx y hy => hrk_inj x hx y hy])
    exact fun i hi => Finset.mem_image.1 (h ▸ Finset.mem_range.2 hi)
  -- the axis number `i` stands for the direction of that rank
  set δ : ℕ → Fin d × Bool := fun i =>
    (if h : ∃ c ∈ A, (rk c).val = i then h.choose else ⟨0, hd⟩, true) with hδ
  have hδr : ∀ c ∈ A, δ (rk c).val = (c, true) := by
    intro c hc
    have h : ∃ c' ∈ A, (rk c').val = (rk c).val := ⟨c, hc, rfl⟩
    simp only [hδ, dite_eq_left_of_eq_true (eq_true h)]
    rw [hrk_inj _ h.choose_spec.1 c hc h.choose_spec.2]
  have hlA : axesBefore F (2 ^ H - 1) ≤ A.card := by
    refine Finset.sup_le fun j _ => ?_
    split_ifs with hj0
    · exact Nat.zero_le _
    cases ha : F j with
    | none => exact Nat.zero_le _
    | some a =>
      obtain ⟨-, -, x, -, hxA, e, -⟩ := hax j a hj0 ha
      have : a.step.1 = rk x.1 := congrArg Prod.fst e
      rw [Option.elim_some, this]
      exact hrk_lt _ hxA
  refine (Init.canon_eq (k := 2 ^ H - 1) (l := axesBefore F (2 ^ H - 1)) (δ := δ)
    ⟨rfl, hlA.trans hAle, fun i j hi hj e => ?_, hnone, fun j a b ha hb => (hsome j a b ha hb).1,
      fun j a b hj0 ha hb => ?_, fun j hj => by simp [hF, forestR, not_lt.2 hj]⟩).symm
  · obtain ⟨c, hc, rfl⟩ := hsurj i (hi.trans_le hlA)
    obtain ⟨c', hc', rfl⟩ := hsurj j (hj.trans_le hlA)
    rw [hδr c hc, hδr c' hc'] at e
    rw [show c = c' from e]
  obtain ⟨hjk, b', x, hb', hxA, ea, eb⟩ := hax j a hj0 ha
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_of_eq ?_)
      (Finset.le_sup (Finset.mem_range.2 hjk)))
    simp [hj0, ha, Node.step]
  · have e1 : a.1.1 = rk x.1 := congrArg Prod.fst ea
    have e2 : a.1.2 = x.2 := congrArg Prod.snd ea
    rw [eb, Init.dirOf, e1, e2, hδr _ hxA]
    simp

/-- The forest of a record has its state. -/
theorem rcanon_realF (H : ℕ) (l : List (Rec d n)) (q : Rec d n) :
    rcanon H (realF H l q) = stateR H l q := by
  have h : ∀ j < 2 ^ H - 1, j < 2 ^ (H + 1) - 1 := by
    intro j hj
    have : 2 ^ H ≤ 2 ^ (H + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ H)
    omega
  refine rcanon_of_heap H l q _ (fun j hj hv => ?_) (fun j hj v hv => ?_)
  · rw [realF, ite_eq_left (h j hj), hv, Option.map_none]
  · refine ⟨v.2.elim 0 (nbr (0 : Site d)), ?_, fun _ => rfl⟩
    rw [realF, ite_eq_left (h j hj), hv]
    rfl

end ChildPot

end ArwHighDim.Seeded.Lower.LowerCut
