/-
A finite set of faces that no arrow of the turned field leaves has a counterclockwise circuit of the field
around it.

The sides of the faces of the set, taken with the set on their left, are positive for the field, and at every
vertex as many of them come in as go out. So the lower side of the lowest leftmost face lies on a simple cycle
of such sides. That cycle starts at its lowest leftmost vertex with a step to the east.
-/
import FinalRotors.C

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X6a

/-- The corners of the unit square, counterclockwise. -/
private def corner : Fin 4 → Z2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

private theorem face_eq (v : Z2) (q : Fin 4) : Loop.face v q = v - corner q := rfl

private theorem face_add (v : Z2) (q : Fin 4) : Loop.face v q + corner q = v := by
  rw [face_eq, sub_add_cancel]

/-- The face on the left of an edge, seen from its other end. -/
private theorem face_back (v : Z2) (d : Fin 4) :
    Loop.face (v + step d) (d + 2) = Loop.face v (d - 1) := by
  have h : ∀ d : Fin 4, step d - corner (d + 2) = -corner (d - 1) := by decide
  rw [face_eq, face_eq, add_sub_assoc, h, ← sub_eq_add_neg]

private theorem face_back' (v : Z2) (d : Fin 4) :
    Loop.face (v + step d) (d + 2 - 1) = Loop.face v d := by
  rw [show d + 2 - 1 = d + 1 by revert d; decide]
  exact Loop.face_step v d

/-- The face on the right of an edge is the neighbour of the face on its left. -/
private theorem face_right (v : Z2) (d : Fin 4) :
    Loop.face v (d - 1) = Loop.face v d + step (d - 1) := by
  have h : ∀ d : Fin 4, -corner (d - 1) = -corner d + step (d - 1) := by decide
  rw [face_eq, face_eq, sub_eq_add_neg v, sub_eq_add_neg v, h, add_assoc]

private theorem step_inj : ∀ a b : Fin 4, step a = step b → a = b := by decide

private theorem dual_across (η : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) :
    stepVal (dualRot η) (Loop.face v d) (d - 1) = -stepVal η v d := by
  have fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have c0 : corner 0 = 0 := by decide
  have c1 : corner 1 = unitStep 0 := by decide
  have c2 : corner 2 = unitStep 0 + unitStep 1 := by decide
  have c3 : corner 3 = unitStep 1 := by decide
  have m0 : (0 : Fin 4) - 1 = 3 := by decide
  have m1 : (1 : Fin 4) - 1 = 0 := by decide
  have m2 : (2 : Fin 4) - 1 = 1 := by decide
  have m3 : (3 : Fin 4) - 1 = 2 := by decide
  have n10 : (1 : Fin 4) ≠ 0 := by decide
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  have n32 : (3 : Fin 4) ≠ 2 := by decide
  have t10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin4 d with rfl | rfl | rfl | rfl
  · simp only [m0, face_eq, c0, sub_zero, stepVal, dualRot, if_neg n30, if_neg n31, if_neg n32,
      if_neg t10, if_true, sub_add_cancel]
  · simp only [m1, face_eq, c1, stepVal, dualRot, if_neg n10, if_true, sub_add_cancel]
  · have e : v - (unitStep 0 + unitStep 1) + unitStep 1 = v - unitStep 0 := by abel
    simp only [m2, face_eq, c2, stepVal, dualRot, if_neg n10, if_neg t10, if_neg n20, if_neg n21,
      if_true, neg_neg, e]
  · simp only [m3, face_eq, c3, stepVal, dualRot, if_neg n20, if_neg n21, if_neg n30, if_neg n31,
      if_neg n32, if_true, neg_neg, sub_add_cancel]

private theorem side_value_ne {η : Fin 2 → Z2 → ℝ} (h : Half η) (v : Z2) (d : Fin 4) : stepVal η v d ≠ 0 := by
  have key : ∀ i x, η i x ≠ 0 := by
    intro i x
    rcases h i x with e | e <;> rw [e] <;> norm_num
  unfold stepVal
  split_ifs <;> simp [key]

/-- A side of a face of `U` with `U` on its left and not on its right. -/
private def Side (U : Finset Z2) (v : Z2) (d : Fin 4) : Prop :=
  Loop.face v d ∈ U ∧ Loop.face v (d - 1) ∉ U

private def Edge (U : Finset Z2) (a b : Z2) : Prop := ∃ d, b = a + step d ∧ Side U a d

/-- There is a path of `k` edges from `v` to `t`. -/
private def Path (U : Finset Z2) (t : Z2) : ℕ → Z2 → Prop
  | 0, v => v = t
  | k + 1, v => ∃ w, Edge U v w ∧ Path U t k w

private theorem side_back (U : Finset Z2) (v : Z2) (d : Fin 4) :
    Side U (v + step d) (d + 2) ↔ Loop.face v (d - 1) ∈ U ∧ Loop.face v d ∉ U := by
  unfold Side
  rw [face_back, face_back']

private theorem balance (U : Finset Z2) (v : Z2) [DecidablePred (Side U v)]
    [DecidablePred fun d => Side U (v + step d) (d + 2)] :
    (Finset.univ.filter (Side U v)).card
      = (Finset.univ.filter fun d => Side U (v + step d) (d + 2)).card := by
  classical
  have key : ∀ b : Fin 4 → Bool,
      (Finset.univ.filter fun d => b d = true ∧ ¬ b (d - 1) = true).card
        = (Finset.univ.filter fun d => b (d - 1) = true ∧ ¬ b d = true).card := by decide
  have h := key fun d => decide (Loop.face v d ∈ U)
  simp only [decide_eq_true_eq] at h
  calc (Finset.univ.filter (Side U v)).card
      = (Finset.univ.filter fun d => Loop.face v d ∈ U ∧ Loop.face v (d - 1) ∉ U).card := by
        congr 1; ext d; simp [Side]
    _ = (Finset.univ.filter fun d => Loop.face v (d - 1) ∈ U ∧ Loop.face v d ∉ U).card := h
    _ = _ := by congr 1; ext d; simp [side_back]

end X6a

open X6a in
theorem trapCircuit_holds : trapCircuit := by
  classical
  intro η hη U hU hcl
  have pos : ∀ v d, Side U v d → 0 < stepVal η v d := by
    intro v d hs
    refine lt_of_le_of_ne (not_lt.1 fun hlt => hs.2 ?_) (side_value_ne hη v d).symm
    refine hcl _ hs.1 _ ⟨d - 1, face_right v d, ?_⟩
    rw [dual_across]
    linarith
  obtain ⟨f0, hf0, hmin⟩ := Finset.exists_min_image U (fun f => toLex (f 1, f 0)) hU
  set V : Finset Z2 := (U ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => p.1 + corner p.2 with hV
  have tailV : ∀ v d, Side U v d → v ∈ V := by
    intro v d hs
    rw [hV, Finset.mem_image]
    exact ⟨(Loop.face v d, d), Finset.mem_product.2 ⟨hs.1, Finset.mem_univ _⟩, face_add v d⟩
  have headV : ∀ v d, Side U v d → v + step d ∈ V := by
    intro v d hs
    rw [hV, Finset.mem_image]
    refine ⟨(Loop.face v d, d + 1), Finset.mem_product.2 ⟨hs.1, Finset.mem_univ _⟩, ?_⟩
    show Loop.face v d + corner (d + 1) = v + step d
    rw [← Loop.face_step v d, face_add]
  have lowest : ∀ v ∈ V, f0 1 ≤ v 1 ∧ (v 1 = f0 1 → f0 0 ≤ v 0) := by
    intro v hv
    rw [hV, Finset.mem_image] at hv
    obtain ⟨⟨f, q⟩, hfq, rfl⟩ := hv
    have hf := (Finset.mem_product.1 hfq).1
    have c0 : ∀ q : Fin 4, 0 ≤ corner q 0 := by decide
    have c1 : ∀ q : Fin 4, 0 ≤ corner q 1 := by decide
    have h := Prod.Lex.toLex_le_toLex.1 (hmin f hf)
    have a0 := c0 q
    have a1 := c1 q
    simp only [Pi.add_apply]
    omega
  have start : Side U f0 0 := by
    refine ⟨by rw [Loop.face_zero]; exact hf0, fun hm => ?_⟩
    rw [show (0 : Fin 4) - 1 = 3 by decide, Loop.face_three] at hm
    have h := Prod.Lex.toLex_le_toLex.1 (hmin _ hm)
    have e : step 1 1 = 1 := by decide
    simp only [Pi.sub_apply, e] at h
    omega
  set v1 : Z2 := f0 + step 0 with hv1
  have v1ne : v1 ≠ f0 := by
    intro h
    have : step (0 : Fin 4) = 0 := add_eq_left.1 h
    exact (show step (0 : Fin 4) ≠ 0 by decide) this
  -- the side can be completed to a cycle
  have back : Relation.ReflTransGen (Edge U) v1 f0 := by
    set R : Finset Z2 := V.filter fun v => Relation.ReflTransGen (Edge U) v1 v with hR
    have v1R : v1 ∈ R := by
      rw [hR, Finset.mem_filter]
      exact ⟨headV _ _ start, Relation.ReflTransGen.refl⟩
    set out := R.sigma fun v => Finset.univ.filter (Side U v) with hout
    set inn := R.sigma fun v => Finset.univ.filter fun d => Side U (v + step d) (d + 2) with hinn
    have card : out.card = inn.card := by
      rw [hout, hinn, Finset.card_sigma, Finset.card_sigma]
      exact Finset.sum_congr rfl fun v _ => balance U v
    let turn : (Σ _ : Z2, Fin 4) → (Σ _ : Z2, Fin 4) := fun p => ⟨p.1 + step p.2, p.2 + 2⟩
    have opp : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
    have twice : ∀ d : Fin 4, d + 2 + 2 = d := by decide
    have inv : ∀ p, turn (turn p) = p := by
      rintro ⟨v, d⟩
      show (⟨v + step d + step (d + 2), d + 2 + 2⟩ : Σ _ : Z2, Fin 4) = ⟨v, d⟩
      rw [add_assoc, opp, add_zero, twice]
    have sub : out.image turn ⊆ inn := by
      intro p hp
      obtain ⟨⟨v, d⟩, hq, rfl⟩ := Finset.mem_image.1 hp
      rw [hout] at hq
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hq
      have hs : Side U v d := (Finset.mem_filter.1 h2).2
      have hr := (Finset.mem_filter.1 h1).2
      rw [hinn]
      refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨headV _ _ hs, hr.tail ⟨d, rfl, hs⟩⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      show Side U (v + step d + step (d + 2)) (d + 2 + 2)
      rwa [add_assoc, opp, add_zero, twice]
    have eq : out.image turn = inn := by
      refine Finset.eq_of_subset_of_card_le sub (le_of_eq ?_)
      rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective inv), card]
    have mem : turn ⟨f0, 0⟩ ∈ inn := by
      rw [hinn]
      refine Finset.mem_sigma.2 ⟨v1R, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      show Side U (f0 + step 0 + step (0 + 2)) (0 + 2 + 2)
      rwa [add_assoc, opp, add_zero, twice]
    rw [← eq, Finset.mem_image] at mem
    obtain ⟨p, hp, e⟩ := mem
    have : p = ⟨f0, 0⟩ := by
      have := congrArg turn e
      rwa [inv, inv] at this
    subst this
    rw [hout, Finset.mem_sigma] at hp
    exact (Finset.mem_filter.1 hp.1).2
  -- a shortest way back
  have paths : ∀ a, Relation.ReflTransGen (Edge U) a f0 → ∃ k, Path U f0 k a := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, h, hk⟩
  have ex : ∃ k, Path U f0 k v1 := paths v1 back
  set dist : Z2 → ℕ := fun v => if h : ∃ k, Path U f0 k v then Nat.find h else 0 with hdist
  have dist_le : ∀ v k, Path U f0 k v → dist v ≤ k := by
    intro v k hk
    have h : ∃ k, Path U f0 k v := ⟨k, hk⟩
    simp only [hdist, dif_pos h]
    exact Nat.find_min' h hk
  have dist_spec : ∀ v, (∃ k, Path U f0 k v) → Path U f0 (dist v) v := by
    intro v h
    simp only [hdist, dif_pos h]
    exact Nat.find_spec h
  set K := dist v1 with hK
  set nxt : Z2 → Z2 := fun v =>
    if h : ∃ w, Edge U v w ∧ Path U f0 (dist v - 1) w then h.choose else v with hnxt
  set p : ℕ → Z2 := fun i => nxt^[i] v1 with hp
  have walk : ∀ i ≤ K, Path U f0 (K - i) (p i) ∧ dist (p i) = K - i ∧ (i < K → Edge U (p i) (p (i + 1))) := by
    have step1 : ∀ i < K, Path U f0 (K - i) (p i) → dist (p i) = K - i →
        Edge U (p i) (p (i + 1)) ∧ Path U f0 (K - (i + 1)) (p (i + 1)) ∧ dist (p (i + 1)) = K - (i + 1) := by
      intro i hi hpath hd
      have e : K - i = (K - (i + 1)) + 1 := by omega
      have h : ∃ w, Edge U (p i) w ∧ Path U f0 (dist (p i) - 1) w := by
        rw [hd, show K - i - 1 = K - (i + 1) by omega]
        rw [e] at hpath
        exact hpath
      have s : p (i + 1) = h.choose := by
        have : p (i + 1) = nxt (p i) := by
          simp only [hp, Function.iterate_succ_apply']
        rw [this]
        simp only [hnxt, dif_pos h]
      have spec := h.choose_spec
      rw [← s, hd, show K - i - 1 = K - (i + 1) by omega] at spec
      refine ⟨spec.1, spec.2, le_antisymm (dist_le _ _ spec.2) ?_⟩
      have := dist_le (p i) (dist (p (i + 1)) + 1) ⟨_, spec.1, dist_spec _ ⟨_, spec.2⟩⟩
      omega
    have main : ∀ i ≤ K, Path U f0 (K - i) (p i) ∧ dist (p i) = K - i := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨dist_spec v1 ex, rfl⟩
      | succ i ih =>
        intro hi
        have h := ih (by omega)
        exact (step1 i (by omega) h.1 h.2).2
    intro i hi
    exact ⟨(main i hi).1, (main i hi).2, fun h => (step1 i h (main i hi).1 (main i hi).2).1⟩
  have pK : p K = f0 := by
    have h := (walk K le_rfl).1
    rwa [Nat.sub_self] at h
  -- the cycle
  set n := K + 1 with hn
  set q : ℕ → Z2 := fun i => if i = 0 then f0 else p (i - 1) with hq
  have q0 : q 0 = f0 := by simp [hq]
  have qs : ∀ i, q (i + 1) = p i := by
    intro i
    simp [hq]
  have qn : q n = q 0 := by rw [hn, qs, pK, q0]
  have edge : ∀ i < n, Edge U (q i) (q (i + 1)) := by
    intro i hi
    rw [qs]
    cases i with
    | zero => rw [q0]; exact ⟨0, rfl, start⟩
    | succ j =>
      rw [qs]
      exact (walk j (by omega)).2.2 (by omega)
  have qdist : ∀ i < n, dist (q i) = if i = 0 then 0 else n - i := by
    intro i hi
    cases i with
    | zero =>
      rw [if_pos rfl, q0]
      exact Nat.le_zero.1 (dist_le _ 0 rfl)
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero j), qs, (walk j (by omega)).2.1]
      omega
  have K0 : K ≠ 0 := by
    intro h
    have := pK
    rw [h] at this
    exact v1ne this
  have K1 : K ≠ 1 := by
    intro h
    have h1 := (walk 0 (by omega)).2.2 (by omega)
    have h2 : p (0 + 1) = f0 := by rw [zero_add, ← h]; exact pK
    rw [h2] at h1
    obtain ⟨d, e, hs⟩ := h1
    have e' : f0 = f0 + step 0 + step d := e
    have o : ∀ d : Fin 4, step 0 + step d = 0 → d = 0 + 2 := by decide
    have hd : d = 0 + 2 := o d (by
      rw [add_assoc] at e'
      exact add_eq_left.1 e'.symm)
    have hs' : Side U (f0 + step 0) (0 + 2) := hd ▸ hs
    rw [side_back] at hs'
    exact start.2 hs'.1
  have n3 : 3 ≤ n := by omega
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨by omega⟩
  have ed : ∀ i : ℕ, ∃ d, q (i % n + 1) = q (i % n) + step d ∧ Side U (q (i % n)) d :=
    fun i => edge _ (Nat.mod_lt _ (by omega))
  choose e he using ed
  have qV : ∀ i < n, q i ∈ V := by
    intro i hi
    have h := he i
    rw [Nat.mod_eq_of_lt hi] at h
    exact tailV _ _ h.2
  have qmod : ∀ i ≤ n, q (i % n) = q i := by
    intro i hi
    rcases hi.lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [h, Nat.mod_self, qn]
  let l : Loop n :=
    { three := n3
      x := fun k => q k.val
      d := fun k => e k.val
      inj := fun a b h => by
        refine ZMod.val_injective n ?_
        have ha := ZMod.val_lt a
        have hb := ZMod.val_lt b
        have h' := congrArg dist (h : q a.val = q b.val)
        rw [qdist _ ha, qdist _ hb] at h'
        split_ifs at h' <;> omega
      next := fun k => by
        show q (k + 1).val = q k.val + step (e k.val)
        have hk := ZMod.val_lt k
        have h := (he k.val).1
        rw [Nat.mod_eq_of_lt hk] at h
        rw [ZMod.val_add, ZMod.val_one, qmod _ (by omega), h]
      low := fun k => by
        show q (0 : ZMod n).val 1 ≤ q k.val 1
        rw [ZMod.val_zero, q0]
        exact (lowest _ (qV _ (ZMod.val_lt k))).1
      left := fun k => by
        show q k.val 1 = q (0 : ZMod n).val 1 → q (0 : ZMod n).val 0 ≤ q k.val 0
        rw [ZMod.val_zero, q0]
        exact (lowest _ (qV _ (ZMod.val_lt k))).2
      east := by
        show e (0 : ZMod n).val = 0
        rw [ZMod.val_zero]
        have h := (he 0).1
        rw [Nat.zero_mod, q0, qs] at h
        exact step_inj _ _ (add_left_cancel h).symm }
  refine ⟨n, l, fun k => pos _ _ ?_⟩
  show Side U (q k.val) (e k.val)
  have h := (he k.val).2
  rwa [Nat.mod_eq_of_lt (ZMod.val_lt k)] at h

end FinalRotors

#print axioms FinalRotors.trapCircuit_holds
