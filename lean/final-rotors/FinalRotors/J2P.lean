/-
Symmetry in final rotors, the disk lemma: the lemmas `pair_*` give `pairing`.

`pairing_of` uses `pair_rule`, `pair_traceExists`, `pair_traceUnique`, `pair_switch`, `pair_side`,
`pair_noncross` (the other four are inputs of these) and `disk_crossed` (a path that does not return to the
arc ends through an edge that crosses the boundary).
-/
import FinalRotors.Interfaces

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

/-! ### Edges, faces and directions -/

lemma step_add_two (d : Fin 4) : step (d + 2) = -step d := by
  revert d; decide

lemma step_step_add_two (x : Z2) (d : Fin 4) : x + step d + step (d + 2) = x := by
  rw [step_add_two, add_neg_cancel_right]

lemma fin4_add_two_two (d : Fin 4) : d + 2 + 2 = d := by
  revert d; decide

lemma edgeOf_ends (x : Z2) (d : Fin 4) :
    ((edgeOf x d).1 = x ∧ (edgeOf x d).1 + unitStep (edgeOf x d).2 = x + step d) ∨
      ((edgeOf x d).1 = x + step d ∧ (edgeOf x d).1 + unitStep (edgeOf x d).2 = x) := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hd with rfl | rfl | rfl | rfl
  · left
    have e : edgeOf x 0 = (x, 0) := rfl
    rw [e, h0]; exact ⟨rfl, rfl⟩
  · left
    have e : edgeOf x 1 = (x, 1) := rfl
    rw [e, h1]; exact ⟨rfl, rfl⟩
  · right
    have e : edgeOf x 2 = (x - unitStep 0, 0) := rfl
    rw [e, h2, ← sub_eq_add_neg]; exact ⟨rfl, sub_add_cancel _ _⟩
  · right
    have e : edgeOf x 3 = (x - unitStep 1, 1) := rfl
    rw [e, h3, ← sub_eq_add_neg]; exact ⟨rfl, sub_add_cancel _ _⟩

lemma edgeOf_rev (x : Z2) (d : Fin 4) : edgeOf (x + step d) (d + 2) = edgeOf x d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hd with rfl | rfl | rfl | rfl
  · show (x + step 0 - unitStep 0, (0 : Fin 2)) = (x, 0)
    rw [h0, add_sub_cancel_right]
  · show (x + step 1 - unitStep 1, (1 : Fin 2)) = (x, 1)
    rw [h1, add_sub_cancel_right]
  · show (x + step 2, (0 : Fin 2)) = (x - unitStep 0, 0)
    rw [h2, ← sub_eq_add_neg]
  · show (x + step 3, (1 : Fin 2)) = (x - unitStep 1, 1)
    rw [h3, ← sub_eq_add_neg]

/-- An edge is left from one of its two ends only in one direction. -/
lemma edgeOf_eq {x y : Z2} {d d' : Fin 4} (h : edgeOf x d = edgeOf y d') :
    (x = y ∧ d = d') ∨ (y = x + step d ∧ d' = d + 2) := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have e0 : ∀ z, edgeOf z 0 = (z, 0) := fun _ => rfl
  have e1 : ∀ z, edgeOf z 1 = (z, 1) := fun _ => rfl
  have e2 : ∀ z, edgeOf z 2 = (z - unitStep 0, 0) := fun _ => rfl
  have e3 : ∀ z, edgeOf z 3 = (z - unitStep 1, 1) := fun _ => rfl
  have a02 : (2 : Fin 4) = 0 + 2 := by decide
  have a13 : (3 : Fin 4) = 1 + 2 := by decide
  have a20 : (0 : Fin 4) = 2 + 2 := by decide
  have a31 : (1 : Fin 4) = 3 + 2 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  rcases hd d with rfl | rfl | rfl | rfl <;> rcases hd d' with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, Prod.mk.injEq, n01, n01.symm, and_false, and_true] at h
  · exact Or.inl ⟨h, rfl⟩
  · refine Or.inr ⟨?_, a02⟩
    rw [s0, h, sub_add_cancel]
  · exact Or.inl ⟨h, rfl⟩
  · refine Or.inr ⟨?_, a13⟩
    rw [s1, h, sub_add_cancel]
  · refine Or.inr ⟨?_, a20⟩
    rw [s2, ← sub_eq_add_neg, h]
  · exact Or.inl ⟨sub_left_inj.1 h, rfl⟩
  · refine Or.inr ⟨?_, a31⟩
    rw [s3, ← sub_eq_add_neg, h]
  · exact Or.inl ⟨sub_left_inj.1 h, rfl⟩

lemma face_rev (x : Z2) (d : Fin 4) : Loop.face (x + step d) (d + 2) = Loop.face x (d - 1) := by
  have h : ∀ d : Fin 4, step d - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d + 2)
      = -(![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d - 1) := by decide
  unfold Loop.face
  rw [add_sub_assoc, h, ← sub_eq_add_neg]

/-- A selected edge is not selected in the other direction. -/
lemma Sel_not_rev {H : Z2 → ℤ} {t : ℤ} {x : Z2} {d : Fin 4} (h : Sel H t x d) : ¬ Sel H t (x + step d) (d + 2) := by
  intro h'
  have h1 := h'.1
  rw [face_rev] at h1
  exact h.2 h1

/-- Two selected edges with one underlying edge are the same. -/
lemma Sel_edge_eq {H : Z2 → ℤ} {t : ℤ} {x y : Z2} {d d' : Fin 4} (h : Sel H t x d) (h' : Sel H t y d')
    (he : edgeOf x d = edgeOf y d') : x = y ∧ d = d' := by
  rcases edgeOf_eq he with h1 | ⟨rfl, rfl⟩
  · exact h1
  · exact absurd h' (Sel_not_rev h)

lemma faces_edgeOf (x : Z2) (d : Fin 4) :
    (leftFace (edgeOf x d) = Loop.face x d ∧ rightFace (edgeOf x d) = Loop.face x (d - 1)) ∨
      (leftFace (edgeOf x d) = Loop.face x (d - 1) ∧ rightFace (edgeOf x d) = Loop.face x d) := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  have f0 : Loop.face x 0 = x := by funext i; fin_cases i <;> simp [Loop.face]
  have f1 : Loop.face x 1 = x - unitStep 0 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have f2 : Loop.face x 2 = x - unitStep 0 - unitStep 1 := by
    funext i; fin_cases i <;> simp [Loop.face, unitStep]
  have f3 : Loop.face x 3 = x - unitStep 1 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
  rcases hd with rfl | rfl | rfl | rfl
  · left
    rw [show (0 : Fin 4) - 1 = 3 by decide, f0, f3]
    exact ⟨rfl, rfl⟩
  · left
    rw [show (1 : Fin 4) - 1 = 0 by decide, f1, f0]
    exact ⟨rfl, rfl⟩
  · right
    rw [show (2 : Fin 4) - 1 = 1 by decide, f1, f2]
    exact ⟨rfl, rfl⟩
  · right
    rw [show (3 : Fin 4) - 1 = 2 by decide, f2, f3]
    refine ⟨?_, rfl⟩
    show x - unitStep 1 - unitStep 0 = x - unitStep 0 - unitStep 1
    exact sub_right_comm _ _ _

lemma Sel_faces {H : Z2 → ℤ} {t : ℤ} {x : Z2} {d : Fin 4} (h : Sel H t x d) :
    ¬ (t < H (leftFace (edgeOf x d)) ↔ t < H (rightFace (edgeOf x d))) := by
  intro hi
  rcases faces_edgeOf x d with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hi
  · exact h.2 (hi.1 h.1)
  · exact h.2 (hi.2 h.1)

lemma meets_of_inside (X : DiskData) {x : Z2} (hx : x ∈ X.inside) (d : Fin 4) : X.meets (edgeOf x d) := by
  rcases edgeOf_ends x d with ⟨a, -⟩ | ⟨-, b⟩
  · exact Or.inl (by rw [a]; exact hx)
  · exact Or.inr (by rw [b]; exact hx)

lemma crossed_of (h_cr : disk_crossed) (X : DiskData) {x : Z2} {d : Fin 4} (hx : x ∈ X.inside)
    (hy : x + step d ∉ X.inside) : edgeOf x d ∈ X.crossed := by
  rw [h_cr X]
  rcases edgeOf_ends x d with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b, a]
  · exact fun h => hy (h.1 hx)
  · exact fun h => hy (h.2 hx)

lemma OnArc_congr {X : DiskData} {x y : Z2} {d d' : Fin 4} (h : edgeOf x d = edgeOf y d') :
    OnArc X x d ↔ OnArc X y d' := by
  unfold OnArc
  rw [h]

/-! ### Paths and switches -/

section

variable {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {ν : PairRule X H t}

/-- The path leaves the arc at the switch `i` and returns at the switch `j`. -/
private def Joins (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (γ : Walk) (i j : ℕ) : Prop :=
  γ.w 0 = X.c (sw X H t s i).1 ∧ γ.e 0 = (sw X H t s i).2 ∧
    γ.w γ.len = X.c (sw X H t s j).1 ∧ γ.e (γ.len - 1) = (sw X H t s j).2 + 2

/-- The switches `a` and `b` are the two ends of one path. -/
private def Mates (ν : PairRule X H t) (s : Bool) (a b : ℕ) : Prop :=
  a < (switches X H t s).length ∧ b < (switches X H t s).length ∧
    ∃ γ : Walk, Trace ν γ ∧ (Joins X H t s γ a b ∨ Joins X H t s γ b a)

private lemma Mates.symm {s : Bool} {a b : ℕ} (h : Mates ν s a b) : Mates ν s b a := by
  obtain ⟨ha, hb, γ, hγ, hj⟩ := h
  exact ⟨hb, ha, γ, hγ, hj.symm⟩

private lemma last_step {γ : Walk} (hγ : Trace ν γ) :
    γ.w γ.len = γ.w (γ.len - 1) + step (γ.e (γ.len - 1)) ∧ Sel H t (γ.w (γ.len - 1)) (γ.e (γ.len - 1)) ∧
      ¬ OnArc X (γ.w (γ.len - 1)) (γ.e (γ.len - 1)) := by
  have hp := hγ.pos
  obtain ⟨h1, h2, -, h3⟩ := hγ.step (γ.len - 1) (by omega)
  rw [show γ.len - 1 + 1 = γ.len by omega] at h1
  exact ⟨h1, h2, h3⟩

/-- The vertex before the end of a path, from the direction of the last step. -/
private lemma pred_end {γ : Walk} (hγ : Trace ν γ) {v : Z2} {k : Fin 4} (hv : γ.w γ.len = v)
    (hk : γ.e (γ.len - 1) = k + 2) : γ.w (γ.len - 1) = v + step k := by
  have h := (last_step hγ).1
  rw [hv, hk, step_add_two] at h
  rw [h, neg_add_cancel_right]

private lemma departs_of_start {γ : Walk} (hγ : Trace ν γ) {s : Bool} {i : ℕ} (h0 : γ.w 0 = X.c (sw X H t s i).1)
    (h1 : γ.e 0 = (sw X H t s i).2) : departs X H t s i = true := by
  have h := (hγ.step 0 hγ.pos).2.1
  rw [h0, h1] at h
  unfold departs
  exact decide_eq_true h.1

private lemma departs_of_end {γ : Walk} (hγ : Trace ν γ) {s : Bool} {j : ℕ} (h0 : γ.w γ.len = X.c (sw X H t s j).1)
    (h1 : γ.e (γ.len - 1) = (sw X H t s j).2 + 2) : departs X H t s j = false := by
  have h := (last_step hγ).2.1
  rw [pred_end hγ h0 h1, h1] at h
  have h2 := h.1
  rw [face_rev] at h2
  unfold departs
  apply decide_eq_false
  intro h3
  have h4 := h.2
  rw [show (sw X H t s j).2 + 2 - 1 = (sw X H t s j).2 + 1 by
    generalize (sw X H t s j).2 = k; revert k; decide, Loop.face_step] at h4
  exact h4 h3

private lemma joins_departs {γ : Walk} (hγ : Trace ν γ) {s : Bool} {i j : ℕ} (h : Joins X H t s γ i j) :
    departs X H t s i = true ∧ departs X H t s j = false :=
  ⟨departs_of_start hγ h.1 h.2.1, departs_of_end hγ h.2.2.1 h.2.2.2⟩

/-- A switch, as `pair_switch` describes it. -/
private lemma sw_facts (h_sw : pair_switch) (hX : X.Good) (hH : IsStreamZ X H) {s : Bool} {a : ℕ}
    (ha : a < (switches X H t s).length) :
    0 < (sw X H t s a).1 ∧ (sw X H t s a).1 < X.n ∧ ¬ OnArc X (X.c (sw X H t s a).1) (sw X H t s a).2 ∧
      (departs X H t s a = true → Sel H t (X.c (sw X H t s a).1) (sw X H t s a).2) ∧
      (departs X H t s a = false →
        Sel H t (X.c (sw X H t s a).1 + step (sw X H t s a).2) ((sw X H t s a).2 + 2)) :=
  (h_sw X hX H hH t).1 s a ha

private lemma sw_inj (h_sw : pair_switch) (hX : X.Good) (hH : IsStreamZ X H) {s s' : Bool} {a b : ℕ}
    (ha : a < (switches X H t s).length) (hb : b < (switches X H t s').length)
    (h1 : X.c (sw X H t s a).1 = X.c (sw X H t s' b).1) (h2 : (sw X H t s a).2 = (sw X H t s' b).2) :
    s = s' ∧ a = b := by
  have fa := sw_facts h_sw hX hH ha
  have fb := sw_facts h_sw hX hH hb
  have h1' : (sw X H t s a).1 = (sw X H t s' b).1 :=
    hX.inj (Set.mem_Iic.2 fa.2.1.le) (Set.mem_Iic.2 fb.2.1.le) h1
  have heq : sw X H t s' b = sw X H t s a := Prod.ext h1'.symm h2.symm
  have hsel : Sel H t (X.c (sw X H t s a).1) (sw X H t s a).2 ∨
      Sel H t (X.c (sw X H t s a).1 + step (sw X H t s a).2) ((sw X H t s a).2 + 2) := by
    cases hd : departs X H t s a
    · exact Or.inr (fa.2.2.2.2 hd)
    · exact Or.inl (fa.2.2.2.1 hd)
  have hu := (h_sw X hX H hH t).2 _ _ fa.1 fa.2.1 fa.2.2.1 hsel
  have := hu.unique (y₁ := (s, a)) (y₂ := (s', b)) ⟨ha, rfl⟩ ⟨hb, heq⟩
  exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩

/-- The switch of an off-arc selected edge at an interior site of the arc. -/
private lemma sw_exists (h_sw : pair_switch) (hX : X.Good) (hH : IsStreamZ X H) {j : ℕ} {k : Fin 4} (hj0 : 0 < j)
    (hjn : j < X.n) (harc : ¬ OnArc X (X.c j) k)
    (hsel : Sel H t (X.c j) k ∨ Sel H t (X.c j + step k) (k + 2)) :
    ∃ s a, a < (switches X H t s).length ∧ sw X H t s a = (j, k) := by
  obtain ⟨⟨s, a⟩, h, -⟩ := (h_sw X hX H hH t).2 j k hj0 hjn harc hsel
  exact ⟨s, a, h⟩

/-- A path that stops at an inside vertex stops at an interior site of the arc. -/
private lemma stop_inside (hX : X.Good) {v : Z2} (hs : Stop X v) (hv : v ∈ X.inside) :
    ∃ j, 0 < j ∧ j < X.n ∧ v = X.c j := by
  rcases hs with ⟨j, hj, rfl⟩ | h
  · refine ⟨j, Nat.pos_of_ne_zero ?_, lt_of_le_of_ne hj ?_, rfl⟩
    · rintro rfl; exact hX.ends.1 hv
    · rintro rfl; exact hX.ends.2.1 hv
  · exact absurd hv h

/-- Two paths that share a selected edge are the same path. -/
private lemma same_path (h_uni : pair_traceUnique) (hX : X.Good) (hH : IsStreamZ X H) {γ γ' : Walk} (hγ : Trace ν γ)
    (hγ' : Trace ν γ') {i i' : ℕ} (hi : i < γ.len) (hi' : i' < γ'.len)
    (he : edgeOf (γ.w i) (γ.e i) = edgeOf (γ'.w i') (γ'.e i')) :
    γ.w 0 = γ'.w 0 ∧ γ.e 0 = γ'.e 0 ∧ γ.w γ.len = γ'.w γ'.len ∧ γ.e (γ.len - 1) = γ'.e (γ'.len - 1) := by
  have h := Sel_edge_eq (hγ.step i hi).2.1 (hγ'.step i' hi').2.1 he
  obtain ⟨hl, hw, he'⟩ := h_uni X hX H hH t ν γ γ' hγ hγ' ⟨i, hi, i', hi', h.1, h.2⟩
  have hp := hγ.pos
  refine ⟨hw 0 (Nat.zero_le _), he' 0 hp, ?_, ?_⟩
  · rw [← hl]; exact hw _ le_rfl
  · rw [← hl]; exact he' _ (by omega)

private lemma Mates.unique (h_uni : pair_traceUnique) (h_sw : pair_switch) (hX : X.Good) (hH : IsStreamZ X H)
    {s : Bool} {a b b' : ℕ} (h : Mates ν s a b) (h' : Mates ν s a b') : b = b' := by
  obtain ⟨ha, hb, γ, hγ, hj⟩ := h
  obtain ⟨-, hb', γ', hγ', hj'⟩ := h'
  have key : sw X H t s b = sw X H t s b' → b = b' := fun e =>
    (sw_inj h_sw hX hH hb hb' (by rw [e]) (by rw [e])).2
  have fb := sw_facts h_sw hX hH hb
  have fb' := sw_facts h_sw hX hH hb'
  have fin : X.c (sw X H t s b).1 = X.c (sw X H t s b').1 → (sw X H t s b).2 = (sw X H t s b').2 → b = b' :=
    fun h1 h2 => key (Prod.ext (hX.inj (Set.mem_Iic.2 fb.2.1.le) (Set.mem_Iic.2 fb'.2.1.le) h1) h2)
  cases hd : departs X H t s a
  · have j1 : Joins X H t s γ b a := hj.resolve_left fun c => by
      rw [(joins_departs hγ c).1] at hd; exact Bool.noConfusion hd
    have j2 : Joins X H t s γ' b' a := hj'.resolve_left fun c => by
      rw [(joins_departs hγ' c).1] at hd; exact Bool.noConfusion hd
    have p1 := pred_end hγ j1.2.2.1 j1.2.2.2
    have p2 := pred_end hγ' j2.2.2.1 j2.2.2.2
    have hp := hγ.pos
    have hp' := hγ'.pos
    have := same_path h_uni hX hH hγ hγ' (i := γ.len - 1) (i' := γ'.len - 1) (by omega) (by omega)
      (by rw [p1, p2, j1.2.2.2, j2.2.2.2])
    exact fin (by rw [← j1.1, ← j2.1]; exact this.1) (by rw [← j1.2.1, ← j2.2.1]; exact this.2.1)
  · have j1 : Joins X H t s γ a b := hj.resolve_right fun c => by
      rw [(joins_departs hγ c).2] at hd; exact Bool.noConfusion hd
    have j2 : Joins X H t s γ' a b' := hj'.resolve_right fun c => by
      rw [(joins_departs hγ' c).2] at hd; exact Bool.noConfusion hd
    have := same_path h_uni hX hH hγ hγ' (i := 0) (i' := 0) hγ.pos hγ'.pos
      (by rw [j1.1, j2.1, j1.2.1, j2.2.1])
    refine fin (by rw [← j1.2.2.1, ← j2.2.2.1]; exact this.2.2.1) ?_
    have h4 := this.2.2.2
    rw [j1.2.2.2, j2.2.2.2] at h4
    exact add_right_cancel h4

/-- The switch `a` has a path that does not return to the arc; `e` is the edge by which it leaves the disk. -/
private def Unmatched (ν : PairRule X H t) (s : Bool) (a : ℕ) (e : Z2 × Fin 2) : Prop :=
  a < (switches X H t s).length ∧ ∃ γ : Walk, Trace ν γ ∧
    ((departs X H t s a = true ∧ γ.w 0 = X.c (sw X H t s a).1 ∧ γ.e 0 = (sw X H t s a).2 ∧
        γ.w γ.len ∉ X.inside ∧ e = edgeOf (γ.w (γ.len - 1)) (γ.e (γ.len - 1))) ∨
      (departs X H t s a = false ∧ γ.w γ.len = X.c (sw X H t s a).1 ∧
        γ.e (γ.len - 1) = (sw X H t s a).2 + 2 ∧ γ.w 0 ∉ X.inside ∧ e = edgeOf (γ.w 0) (γ.e 0)))

/-- Every switch is paired or has a path that leaves the disk. -/
private lemma mate_or_unmatched (h_ex : pair_traceExists) (h_sw : pair_switch) (h_side : pair_side) (hX : X.Good)
    (hH : IsStreamZ X H) {s : Bool} {a : ℕ} (ha : a < (switches X H t s).length) :
    (∃ b, Mates ν s a b) ∨ ∃ e, Unmatched ν s a e := by
  have fa := sw_facts h_sw hX hH ha
  set j := (sw X H t s a).1 with hj
  set k := (sw X H t s a).2 with hk
  have hcj : X.c j ∈ X.inside := hX.ends.2.2 j fa.1 fa.2.1
  cases hd : departs X H t s a
  · have hsel := fa.2.2.2.2 hd
    have hmeet : X.meets (edgeOf (X.c j + step k) (k + 2)) := by
      rw [edgeOf_rev]; exact meets_of_inside X hcj k
    have harc : ¬ OnArc X (X.c j + step k) (k + 2) := by
      rw [OnArc_congr (edgeOf_rev _ _)]; exact fa.2.2.1
    obtain ⟨γ, hγ, i, hi, hwi, hei⟩ := h_ex X hX H hH t ν _ _ hsel hmeet harc
    have hnext : γ.w (i + 1) = X.c j := by
      rw [(hγ.step i hi).1, hwi, hei, step_step_add_two]
    have hil : i + 1 = γ.len := by
      by_contra hne
      exact (hγ.through (i + 1) (by omega) (by omega)).2.1 j fa.2.1.le hnext
    have hw : γ.w γ.len = X.c j := by rw [← hil]; exact hnext
    have he : γ.e (γ.len - 1) = k + 2 := by rw [show γ.len - 1 = i by omega]; exact hei
    by_cases h0 : γ.w 0 ∈ X.inside
    · left
      obtain ⟨j', hj0, hjn, hw0⟩ := stop_inside hX hγ.first h0
      obtain ⟨-, hsel0, -, harc0⟩ := hγ.step 0 hγ.pos
      rw [hw0] at hsel0 harc0
      obtain ⟨s', b, hb, hsw⟩ := sw_exists h_sw hX hH hj0 hjn harc0 (Or.inl hsel0)
      have h1 : γ.w 0 = X.c (sw X H t s' b).1 := by rw [hsw]; exact hw0
      have h2 : γ.e 0 = (sw X H t s' b).2 := by rw [hsw]
      obtain rfl := h_side X hX H hH t ν γ hγ s' b a hb s ha h1 h2 hw he
      exact ⟨b, ha, hb, γ, hγ, Or.inr ⟨h1, h2, hw, he⟩⟩
    · right
      exact ⟨_, ha, γ, hγ, Or.inr ⟨hd, hw, he, h0, rfl⟩⟩
  · have hsel := fa.2.2.2.1 hd
    obtain ⟨γ, hγ, i, hi, hwi, hei⟩ := h_ex X hX H hH t ν _ _ hsel (meets_of_inside X hcj k) fa.2.2.1
    have hi0 : i = 0 := by
      by_contra hne
      exact (hγ.through i (by omega) hi).2.1 j fa.2.1.le hwi
    subst hi0
    by_cases hend : γ.w γ.len ∈ X.inside
    · left
      obtain ⟨j', hj0, hjn, hwl⟩ := stop_inside hX hγ.last hend
      obtain ⟨hstep, hsell, harcl⟩ := last_step hγ
      have hrev : edgeOf (X.c j') (γ.e (γ.len - 1) + 2) = edgeOf (γ.w (γ.len - 1)) (γ.e (γ.len - 1)) := by
        rw [← hwl, hstep, edgeOf_rev]
      have harc' : ¬ OnArc X (X.c j') (γ.e (γ.len - 1) + 2) := by
        rw [OnArc_congr hrev]; exact harcl
      have hsel' : Sel H t (X.c j' + step (γ.e (γ.len - 1) + 2)) (γ.e (γ.len - 1) + 2 + 2) := by
        rw [fin4_add_two_two, ← hwl, hstep, step_step_add_two]; exact hsell
      obtain ⟨s', b, hb, hsw⟩ := sw_exists h_sw hX hH hj0 hjn harc' (Or.inr hsel')
      have h1 : γ.w γ.len = X.c (sw X H t s' b).1 := by rw [hsw]; exact hwl
      have h2 : γ.e (γ.len - 1) = (sw X H t s' b).2 + 2 := by rw [hsw]; exact (fin4_add_two_two _).symm
      obtain rfl := h_side X hX H hH t ν γ hγ s a b ha s' hb hwi hei h1 h2
      exact ⟨b, ha, hb, γ, hγ, Or.inl ⟨hwi, hei, h1, h2⟩⟩
    · right
      exact ⟨_, ha, γ, hγ, Or.inl ⟨hd, hwi, hei, hend, rfl⟩⟩

/-- The edge of an unmatched switch is a selected edge that crosses the boundary of the disk. -/
private lemma Unmatched.crossed (h_cr : disk_crossed) (h_sw : pair_switch) (hX : X.Good) (hH : IsStreamZ X H)
    {s : Bool} {a : ℕ} {e : Z2 × Fin 2} (h : Unmatched ν s a e) :
    e ∈ X.crossed ∧ ¬ (t < H (leftFace e) ↔ t < H (rightFace e)) := by
  obtain ⟨ha, γ, hγ, h | h⟩ := h
  all_goals have fa := sw_facts h_sw hX hH ha
  all_goals have hcj : X.c (sw X H t s a).1 ∈ X.inside := hX.ends.2.2 _ fa.1 fa.2.1
  all_goals have hp := hγ.pos
  · obtain ⟨-, h0, -, hend, rfl⟩ := h
    obtain ⟨hstep, hsel, -⟩ := last_step hγ
    have hin : γ.w (γ.len - 1) ∈ X.inside := by
      by_cases hl : γ.len - 1 = 0
      · rw [hl, h0]; exact hcj
      · exact (hγ.through _ (by omega) (by omega)).1
    exact ⟨crossed_of h_cr X hin (by rw [← hstep]; exact hend), Sel_faces hsel⟩
  · obtain ⟨-, hw, -, h0, rfl⟩ := h
    obtain ⟨hstep, hsel, -⟩ := hγ.step 0 hp
    have hin : γ.w 1 ∈ X.inside := by
      by_cases hl : γ.len = 1
      · rw [← hl, hw]; exact hcj
      · exact (hγ.through 1 (by omega) (by omega)).1
    have hmem : edgeOf (γ.w 0 + step (γ.e 0)) (γ.e 0 + 2) ∈ X.crossed := by
      refine crossed_of h_cr X ?_ ?_
      · rw [← hstep]; exact hin
      · rw [step_step_add_two]; exact h0
    rw [edgeOf_rev] at hmem
    exact ⟨hmem, Sel_faces hsel⟩

private lemma Unmatched.inj (h_uni : pair_traceUnique) (h_sw : pair_switch) (hX : X.Good) (hH : IsStreamZ X H)
    {s s' : Bool} {a a' : ℕ} {e : Z2 × Fin 2} (h : Unmatched ν s a e) (h' : Unmatched ν s' a' e) :
    s = s' ∧ a = a' := by
  obtain ⟨ha, γ, hγ, h⟩ := h
  obtain ⟨ha', γ', hγ', h'⟩ := h'
  have fa := sw_facts h_sw hX hH ha
  have fa' := sw_facts h_sw hX hH ha'
  have hp := hγ.pos
  have hp' := hγ'.pos
  have pick : ∀ {δ : Walk} (_ : 0 < δ.len) {f : Z2 × Fin 2}, f = edgeOf (δ.w (δ.len - 1)) (δ.e (δ.len - 1)) ∨
      f = edgeOf (δ.w 0) (δ.e 0) → ∃ i < δ.len, f = edgeOf (δ.w i) (δ.e i) := by
    rintro δ hδ f (rfl | rfl)
    · exact ⟨δ.len - 1, by omega, rfl⟩
    · exact ⟨0, hδ, rfl⟩
  have he : ∃ i < γ.len, e = edgeOf (γ.w i) (γ.e i) :=
    pick hp (h.imp (fun x => x.2.2.2.2) fun x => x.2.2.2.2)
  have he' : ∃ i < γ'.len, e = edgeOf (γ'.w i) (γ'.e i) :=
    pick hp' (h'.imp (fun x => x.2.2.2.2) fun x => x.2.2.2.2)
  obtain ⟨i, hi, he⟩ := he
  obtain ⟨i', hi', he'⟩ := he'
  have hs := same_path h_uni hX hH hγ hγ' hi hi' (he.symm.trans he')
  rcases h with ⟨-, h0, h1, hend, -⟩ | ⟨-, h0, h1, hend, -⟩ <;>
    rcases h' with ⟨-, h0', h1', hend', -⟩ | ⟨-, h0', h1', hend', -⟩
  · exact sw_inj h_sw hX hH ha ha' (by rw [← h0, ← h0']; exact hs.1) (by rw [← h1, ← h1']; exact hs.2.1)
  · exact absurd (hX.ends.2.2 _ fa'.1 fa'.2.1) (by rw [← h0', ← hs.2.2.1]; exact hend)
  · exact absurd (hX.ends.2.2 _ fa.1 fa.2.1) (by rw [← h0, hs.2.2.1]; exact hend')
  · refine sw_inj h_sw hX hH ha ha' (by rw [← h0, ← h0']; exact hs.2.2.1) ?_
    have h4 := hs.2.2.2
    rw [h1, h1'] at h4
    exact add_right_cancel h4

end

/-- The lemmas `pair_*` give the pairing of the switches. -/
theorem pairing_of (h_rule : pair_rule) (h_ex : pair_traceExists) (h_uni : pair_traceUnique)
    (h_sw : pair_switch) (h_side : pair_side) (h_nc : pair_noncross) (h_cr : disk_crossed) : pairing := by
  classical
  intro X hX H hH t
  obtain ⟨ν⟩ := h_rule X H t
  set mate : Bool → ℕ → Option ℕ := fun s a =>
    if h : ∃ b, Mates ν s a b then some h.choose else none with hmate
  have mate_iff : ∀ s a b, mate s a = some b ↔ Mates ν s a b := by
    intro s a b
    simp only [hmate]
    constructor
    · intro h
      split_ifs at h with he
      rw [Option.some.injEq] at h
      exact h ▸ he.choose_spec
    · intro h
      have he : ∃ b, Mates ν s a b := ⟨b, h⟩
      rw [dif_pos he, Option.some.injEq]
      exact Mates.unique h_uni h_sw hX hH he.choose_spec h
  set path : Bool → ℕ → Walk := fun s a =>
    if h : ∃ γ : Walk, Trace ν γ ∧ ∃ b, b < (switches X H t s).length ∧ Joins X H t s γ a b then h.choose
    else ⟨0, fun _ => 0, fun _ => 0⟩ with hpath
  have path_spec : ∀ s a b, mate s a = some b → departs X H t s a = true →
      Trace ν (path s a) ∧ Joins X H t s (path s a) a b := by
    intro s a b hm hd
    have hM := (mate_iff s a b).1 hm
    obtain ⟨ha, hb, γ, hγ, hj⟩ := hM
    have hj' : Joins X H t s γ a b := hj.resolve_right fun c => by
      rw [(joins_departs hγ c).2] at hd; exact Bool.noConfusion hd
    have he : ∃ γ : Walk, Trace ν γ ∧ ∃ b, b < (switches X H t s).length ∧ Joins X H t s γ a b :=
      ⟨γ, hγ, b, hb, hj'⟩
    have hp : path s a = he.choose := by simp only [hpath]; rw [dif_pos he]
    obtain ⟨h1, b0, hb0, h2⟩ := he.choose_spec
    have : b = b0 := Mates.unique h_uni h_sw hX hH ((mate_iff s a b).1 hm) ⟨ha, hb0, _, h1, Or.inl h2⟩
    rw [hp, this]
    exact ⟨h1, h2⟩
  refine ⟨⟨mate, path, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s a b h
    have := (mate_iff s a b).1 h
    exact ⟨this.1, this.2.1⟩
  · intro s a b h
    exact (mate_iff s b a).2 ((mate_iff s a b).1 h).symm
  · intro s a b h
    obtain ⟨-, -, γ, hγ, hj | hj⟩ := (mate_iff s a b).1 h
    · rw [(joins_departs hγ hj).1, (joins_departs hγ hj).2]; decide
    · rw [(joins_departs hγ hj).1, (joins_departs hγ hj).2]; decide
  · intro s a b h hd
    obtain ⟨hγ, hj⟩ := path_spec s a b h hd
    refine ⟨hγ.pos, ⟨hj.1, hj.2.1⟩, ⟨hj.2.2.1, hj.2.2.2⟩, fun i hi => ⟨(hγ.step i hi).1, (hγ.step i hi).2.1⟩,
      hγ.simple, fun i hi0 hi => ⟨(hγ.through i hi0 hi).1, (hγ.through i hi0 hi).2.1⟩⟩
  · intro s a b c e hab hbc hce h1 h2
    obtain ⟨-, -, γ, hγ, hj⟩ := (mate_iff s a c).1 h1
    obtain ⟨-, he, γ', hγ', hj'⟩ := (mate_iff s b e).1 h2
    exact h_nc X hX H hH t ν γ γ' hγ hγ' s a b c e hab hbc hce he hj hj'
  · intro s s' a a' hd hd' hs hs' hne
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hs'
    obtain ⟨hγ, hj⟩ := path_spec s a b hb hd
    obtain ⟨hγ', hj'⟩ := path_spec s' a' b' hb' hd'
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hf
    obtain ⟨i', hi', he'⟩ := Finset.mem_image.1 hf'
    have h := same_path h_uni hX hH hγ hγ' (Finset.mem_range.1 hi) (Finset.mem_range.1 hi')
      (he.trans he'.symm)
    have := sw_inj h_sw hX hH ((mate_iff s a b).1 hb).1 ((mate_iff s' a' b').1 hb').1
      (by rw [← hj.1, ← hj'.1]; exact h.1) (by rw [← hj.2.1, ← hj'.2.1]; exact h.2.1)
    exact hne (Prod.ext this.1 this.2)
  · set U : Bool → Finset ℕ := fun s => (Finset.range (switches X H t s).length).filter fun a => mate s a = none
      with hU
    set g : ℕ ⊕ ℕ → Bool × ℕ := Sum.elim (Prod.mk true) (Prod.mk false) with hg
    set f : ℕ ⊕ ℕ → Z2 × Fin 2 := fun x =>
      if h : ∃ e, Unmatched ν (g x).1 (g x).2 e then h.choose else (0, 0) with hf
    have hfU : ∀ x ∈ (U true).disjSum (U false), Unmatched ν (g x).1 (g x).2 (f x) := by
      intro x hx
      have hx' : (g x).2 ∈ U (g x).1 := by
        rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> exact ha
      obtain ⟨hlt, hnone⟩ := Finset.mem_filter.1 hx'
      have he : ∃ e, Unmatched ν (g x).1 (g x).2 e := by
        rcases mate_or_unmatched (ν := ν) h_ex h_sw h_side hX hH (Finset.mem_range.1 hlt) with ⟨b, hb⟩ | h
        · rw [(mate_iff _ _ _).2 hb] at hnone
          exact absurd hnone (Option.some_ne_none _)
        · exact h
      have : f x = he.choose := by simp only [hf]; rw [dif_pos he]
      rw [this]
      exact he.choose_spec
    rw [← Finset.card_disjSum]
    unfold bt
    refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · have := (hfU x hx).crossed h_cr h_sw hX hH
      exact Finset.mem_filter.2 this
    · have h1 := hfU x hx
      have h2 := hfU y hy
      rw [hxy] at h1
      have := Unmatched.inj h_uni h_sw hX hH h1 h2
      have hgxy : g x = g y := Prod.ext this.1 this.2
      rcases x with a | a <;> rcases y with b | b <;> simp [hg] at hgxy <;> rw [hgxy]

#print axioms pairing_of

end FinalRotors
