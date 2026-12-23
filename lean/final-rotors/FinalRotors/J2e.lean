/-
Non-crossing pairs in a list, the alternation of the switches, and the count of the high intervals
whose two ends are not joined.
-/
import FinalRotors.J2d

namespace FinalRotors.J2e

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W

/-! ### Chains of switches -/

/-- A chain of changes of a Boolean from `x` to `y`, each recorded as the pair before and after. -/
def Alt : Bool → List (Bool × Bool) → Bool → Prop
  | x, [], y => x = y
  | x, p :: l, y => p.1 = x ∧ p.2 = (!x) ∧ Alt p.2 l y

lemma Alt.append {l1 l2 : List (Bool × Bool)} {x y z : Bool} (h1 : Alt x l1 y) (h2 : Alt y l2 z) :
    Alt x (l1 ++ l2) z := by
  induction l1 generalizing x with
  | nil => cases h1; exact h2
  | cons p l ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

lemma Alt_range (g : ℕ → Bool) (n : ℕ) :
    Alt (g 0) (((List.range n).map fun i => (g i, g (i + 1))).filter fun p => p.1 != p.2) (g n) := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append]
    refine ih.append ?_
    cases h1 : g n <;> cases h2 : g (n + 1) <;> simp [Alt, h1, h2]

lemma Alt.flip {l : List (Bool × Bool)} {x y : Bool} (h : Alt x l y) :
    ∀ a (ha : a < l.length), l[a].2 = !l[a].1 := by
  induction l generalizing x with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons p l ih =>
    intro a ha
    cases a with
    | zero => simp [h.2.1, h.1]
    | succ a => exact ih h.2.2 a (by simpa using ha)

lemma Alt.step {l : List (Bool × Bool)} {x y : Bool} (h : Alt x l y) :
    ∀ a (ha : a + 1 < l.length), l[a + 1].1 = (l[a]'(Nat.lt_of_succ_lt ha)).2 := by
  induction l generalizing x with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons p l ih =>
    intro a ha
    cases a with
    | zero =>
      cases l with
      | nil => exact absurd ha (by simp)
      | cons p' l => exact h.2.2.1
    | succ a => exact ih h.2.2 a (by simpa using ha)

/-! ### The switches on one side -/

/-- The indicator of the face before and after the switch `u`, in the order of the list. -/
def bef (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (u : ℕ × Fin 4) : Bool :=
  decide (t < H (Loop.face (X.c u.1) (if s then u.2 else u.2 - 1)))

def aft (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (u : ℕ × Fin 4) : Bool :=
  decide (t < H (Loop.face (X.c u.1) (if s then u.2 - 1 else u.2)))

/-- The indicator of the face of the edge `j` of the arc on the side `s`. -/
def E (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (j : ℕ) : Bool :=
  decide (t < H (Loop.face (X.c j) (if s then X.d j else X.d j - 1)))

lemma ofNat_succ (i : ℕ) : Fin.ofNat 4 (i + 1) = Fin.ofNat 4 i + 1 := by
  apply Fin.ext
  simp [Fin.ofNat, Fin.val_add]

lemma ofNat_val4 (x : Fin 4) : Fin.ofNat 4 x.val = x := by
  apply Fin.ext
  simp [Fin.ofNat, Nat.mod_eq_of_lt x.isLt]

/-- The switches at one site lead from the face of the incoming edge to that of the outgoing edge. -/
lemma sector_alt {X : DiskData} (G : X.Good) (H : Z2 → ℤ) (t : ℤ) (s : Bool) {j : ℕ} (j0 : 0 < j)
    (jn : j < X.n) :
    Alt (E X H t s (j - 1))
      (((sectorDirs s (X.d (j - 1)) (X.d j)).map fun k => (bef X H t s (j, k), aft X H t s (j, k))).filter
        fun p => p.1 != p.2) (E X H t s j) := by
  set d := X.d (j - 1) with hd
  set d' := X.d j with hd'
  have cj : X.c j = X.c (j - 1) + step d := by
    have h := G.next (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at h
  cases s with
  | true =>
    set g : ℕ → Bool := fun i => decide (t < H (Loop.face (X.c j) (d + 1 - Fin.ofNat 4 i))) with hg
    have e : ((sectorDirs true d d').map fun k => (bef X H t true (j, k), aft X H t true (j, k)))
        = (List.range (d + 1 - d').val).map fun i => (g i, g (i + 1)) := by
      unfold sectorDirs
      rw [if_pos rfl, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, bef, aft, hg, if_true]
      rw [ofNat_succ, show d + 1 - (Fin.ofNat 4 i + 1) = d + 1 - Fin.ofNat 4 i - 1 by abel]
    have g0 : E X H t true (j - 1) = g 0 := by
      simp only [E, hg, if_true, ← hd]
      rw [show Fin.ofNat 4 0 = 0 from rfl, sub_zero, cj, Loop.face_step]
    have gn : E X H t true j = g (d + 1 - d').val := by
      simp only [E, hg, if_true, ← hd']
      rw [ofNat_val4, sub_sub_cancel]
    rw [e, g0, gn]
    exact Alt_range g _
  | false =>
    set g : ℕ → Bool := fun i => decide (t < H (Loop.face (X.c j) (d + 2 + Fin.ofNat 4 i))) with hg
    have e : ((sectorDirs false d d').map fun k => (bef X H t false (j, k), aft X H t false (j, k)))
        = (List.range (d' + 1 - d).val).map fun i => (g i, g (i + 1)) := by
      unfold sectorDirs
      rw [if_neg Bool.false_ne_true, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      have c : ∀ a b : Fin 4, a + 3 + b - 1 = a + 2 + b ∧ a + 3 + b = a + 2 + (b + 1) := by decide
      simp only [Function.comp, bef, aft, hg, Bool.false_eq_true, if_false]
      rw [ofNat_succ, (c d (Fin.ofNat 4 i)).1, (c d (Fin.ofNat 4 i)).2]
    have g0 : E X H t false (j - 1) = g 0 := by
      simp only [E, hg, Bool.false_eq_true, if_false, ← hd]
      rw [show Fin.ofNat 4 0 = 0 from rfl, add_zero, cj, FinalRotors.face_rev]
    have gn : E X H t false j = g (d' + 1 - d).val := by
      have c : ∀ a b : Fin 4, b - 1 = a + 2 + (b + 1 - a) := by decide
      simp only [E, hg, Bool.false_eq_true, if_false, ← hd']
      rw [ofNat_val4, ← c d d']
    rw [e, g0, gn]
    exact Alt_range g _

/-- The list of switches, with the indicators before and after each. -/
lemma switches_alt {X : DiskData} (G : X.Good) (H : Z2 → ℤ) (t : ℤ) (s : Bool) :
    Alt (E X H t s 0) ((switches X H t s).map fun u => (bef X H t s u, aft X H t s u))
      (E X H t s (X.n - 1)) := by
  have m : (switches X H t s).map (fun u => (bef X H t s u, aft X H t s u))
      = (List.range' 1 (X.n - 1)).flatMap fun j =>
        ((sectorDirs s (X.d (j - 1)) (X.d j)).map fun k => (bef X H t s (j, k), aft X H t s (j, k))).filter
          fun p => p.1 != p.2 := by
    unfold switches
    rw [List.map_flatMap]
    refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
    rw [List.map_map, List.filter_map]
    refine congrArg _ (List.filter_congr fun k _ => ?_)
    cases s <;> simp [Function.comp, bef, aft, bne_comm]
  rw [m]
  have key : ∀ k, k ≤ X.n - 1 → Alt (E X H t s 0) ((List.range' 1 k).flatMap fun j =>
      ((sectorDirs s (X.d (j - 1)) (X.d j)).map fun k => (bef X H t s (j, k), aft X H t s (j, k))).filter
        fun p => p.1 != p.2) (E X H t s k) := by
    intro k
    induction k with
    | zero => intro _; exact rfl
    | succ k ih =>
      intro hk
      rw [List.range'_1_concat, List.flatMap_append, List.flatMap_singleton]
      refine (ih (by omega)).append ?_
      have h := sector_alt G H t s (j := 1 + k) (by omega) (by omega)
      rwa [show 1 + k - 1 = k by omega, show 1 + k = k + 1 by omega] at h ⊢
  exact key _ le_rfl

lemma sw_getElem {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a : ℕ}
    (ha : a < (switches X H t s).length) : sw X H t s a = (switches X H t s)[a] := by
  unfold sw
  exact (List.getElem_eq_getD (h := ha) _).symm

lemma sw_differ {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a : ℕ}
    (ha : a < (switches X H t s).length) :
    aft X H t s (sw X H t s a) = !bef X H t s (sw X H t s a) := by
  have h : sw X H t s a ∈ switches X H t s := by
    rw [sw_getElem ha]; exact List.getElem_mem ha
  unfold switches at h
  obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
  obtain ⟨k, hk, e⟩ := List.mem_map.1 h
  have := (List.mem_filter.1 hk).2
  rw [← e]
  unfold bef aft
  cases s <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
    cases h1 : decide (t < H (Loop.face (X.c j) k)) <;>
    cases h2 : decide (t < H (Loop.face (X.c j) (k - 1))) <;> simp_all

/-- `isUp` says that the indicator is high after the switch. -/
lemma isUp_eq_aft {X : DiskData} {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a : ℕ}
    (ha : a < (switches X H t s).length) : isUp X H t s a = aft X H t s (sw X H t s a) := by
  have h := sw_differ ha
  unfold isUp departs
  cases s with
  | false => simp [aft]
  | true => rw [h]; simp [bef]

lemma isUp_succ {X : DiskData} (G : X.Good) {H : Z2 → ℤ} {t : ℤ} {s : Bool} {a : ℕ}
    (ha : a + 1 < (switches X H t s).length) : isUp X H t s (a + 1) = !isUp X H t s a := by
  have ha' : a < (switches X H t s).length := by omega
  have h := (switches_alt G H t s).step a (by rwa [List.length_map])
  rw [List.getElem_map, List.getElem_map, ← sw_getElem ha, ← sw_getElem ha'] at h
  rw [isUp_eq_aft ha, isUp_eq_aft ha', sw_differ ha]
  exact congrArg _ h

/-! ### Edges of chords -/

lemma flow_stream {X : DiskData} {H : Z2 → ℤ} (st : IsStreamZ X H) {x : Z2} {d : Fin 4}
    (m : X.meets (edgeOf x d)) : flowZ X.A x d = H (Loop.face x d) - H (Loop.face x (d - 1)) := by
  rw [flowZ_eq, st _ m]
  have four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have hd := four d
  have key : sg d = 1 ∧ leftFace (edgeOf x d) = Loop.face x d ∧ rightFace (edgeOf x d) = Loop.face x (d - 1) ∨
      sg d = -1 ∧ leftFace (edgeOf x d) = Loop.face x (d - 1) ∧ rightFace (edgeOf x d) = Loop.face x d := by
    have f0 : Loop.face x 0 = x := by funext i; fin_cases i <;> simp [Loop.face]
    have f1 : Loop.face x 1 = x - unitStep 0 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
    have f2 : Loop.face x 2 = x - unitStep 0 - unitStep 1 := by
      funext i; fin_cases i <;> simp [Loop.face, unitStep]
    have f3 : Loop.face x 3 = x - unitStep 1 := by funext i; fin_cases i <;> simp [Loop.face, unitStep]
    rcases hd with rfl | rfl | rfl | rfl
    · left
      rw [show (0 : Fin 4) - 1 = 3 by decide, f0, f3]
      exact ⟨rfl, rfl, rfl⟩
    · left
      rw [show (1 : Fin 4) - 1 = 0 by decide, f1, f0]
      exact ⟨rfl, rfl, rfl⟩
    · right
      rw [show (2 : Fin 4) - 1 = 1 by decide, f1, f2]
      exact ⟨rfl, rfl, rfl⟩
    · right
      rw [show (3 : Fin 4) - 1 = 2 by decide, f2, f3]
      refine ⟨rfl, ?_, rfl⟩
      show x - unitStep 1 - unitStep 0 = x - unitStep 0 - unitStep 1
      exact sub_right_comm _ _ _
  rcases key with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> ring

/-- Both ends of a step from a site inside lie in the box. -/
lemma ends_box (hin : disk_inside) {X : DiskData} (G : X.Good) {x : Z2} (hx : x ∈ X.inside) (d : Fin 4) :
    x ∈ Set.Icc X.p X.q ∧ x + step d ∈ Set.Icc X.p X.q := by
  have h := hin X G hx
  have c : ∀ (d : Fin 4) (i : Fin 2), -1 ≤ step d i ∧ step d i ≤ 1 := by decide
  have one : ∀ i : Fin 2, (unitStep 0 : Z2) i + (unitStep 1 : Z2) i = 1 := by decide
  have b : ∀ i, X.p i + 1 ≤ x i ∧ x i + 1 ≤ X.q i := by
    intro i
    have h1 : (X.p + unitStep 0 + unitStep 1) i ≤ x i := h.1 i
    have h2 : x i ≤ (X.q - unitStep 0 - unitStep 1) i := h.2 i
    have o := one i
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    omega
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩
  · have := b i
    show X.p i ≤ x i
    omega
  · have := b i
    show x i ≤ X.q i
    omega
  · have := b i
    have := c d i
    show X.p i ≤ x i + step d i
    omega
  · have := b i
    have := c d i
    show x i + step d i ≤ X.q i
    omega

lemma mem_meeting (hin : disk_inside) {X : DiskData} (G : X.Good) {x : Z2} (hx : x ∈ X.inside) (d : Fin 4) :
    edgeOf x d ∈ X.meeting := by
  classical
  unfold DiskData.meeting
  rw [Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨?_, Finset.mem_univ _⟩, FinalRotors.meets_of_inside X hx d⟩
  have h := ends_box hin G hx d
  rw [Finset.mem_Icc]
  rcases FinalRotors.edgeOf_ends x d with ⟨a, -⟩ | ⟨a, -⟩
  · rw [a]; exact h.1
  · rw [a]; exact h.2

/-- A chord with a step along the first state contributes an edge counted by `g_t`. -/
lemma gt_edge (hin : disk_inside) {X : DiskData} (G : X.Good) {H : Z2 → ℤ} (st : IsStreamZ X H) {t : ℤ}
    {s : Bool} {a b : ℕ} {γ : Walk} (hc : IsChord X H t s a b γ) (ha : a < (switches X H t s).length)
    (pos : ∃ i < γ.len, 0 < stepVal X.η0 (γ.w i) (γ.e i)) :
    ∃ e ∈ walkEdges γ, e ∈ X.meeting ∧ X.C e.2 e.1 = 0 ∧ ¬ (t < H (leftFace e) ↔ t < H (rightFace e)) ∧
      0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1 := by
  obtain ⟨i, hi, p⟩ := pos
  have F := chord_facts G hc ha
  have sel := (hc.step i hi).2
  have m : X.meets (edgeOf (γ.w i) (γ.e i)) := FinalRotors.meets_of_inside X (F.inside i hi) _
  refine ⟨edgeOf (γ.w i) (γ.e i), Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩,
    mem_meeting hin G (F.inside i hi) _, C_off (F.off i hi), FinalRotors.Sel_faces sel, ?_⟩
  have fl : 0 < flowZ X.A (γ.w i) (γ.e i) := by
    rw [flow_stream st m]
    have h1 := sel.1
    have h2 := not_lt.1 sel.2
    omega
  rw [flowZ_eq] at fl
  rw [stepVal_eq] at p
  have q : (0 : ℝ) < (sg (γ.e i) : ℝ) * (X.A (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1 : ℝ) := by
    exact_mod_cast fl
  have := mul_pos q p
  have sq : (sg (γ.e i) : ℝ) * (sg (γ.e i) : ℝ) = 1 := by exact_mod_cast sg_mul_self _
  have e : (X.A (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1 : ℝ)
        * X.η0 (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1
      = ((sg (γ.e i) : ℝ) * (X.A (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1 : ℝ))
        * ((sg (γ.e i) : ℝ) * X.η0 (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1) := by
    linear_combination (-(X.A (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1 : ℝ)
      * X.η0 (edgeOf (γ.w i) (γ.e i)).2 (edgeOf (γ.w i) (γ.e i)).1) * sq
  rw [e]; exact this

end FinalRotors.J2e

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W FinalRotors.J2e

theorem interlace_holds : interlace := by
  intro mate p r s sym nc hp hpr hp1 hs hsp
  by_contra h
  have hr : r ≠ p := by omega
  have r1 : r ≠ p + 1 := h
  exact nc s p (p + 1) r (by omega) (Nat.lt_succ_self p) (by omega) (sym _ _ hp1) hp

theorem unjoined_of (hin : disk_inside) (hcs : chordStep) : unjoined := by
  intro X G H st t P
  classical
  have partner : ∀ (s : Bool) (a c : ℕ), P.mate s a = some c → isUp X H t s c = !isUp X H t s a := by
    intro s a c h
    have o := P.opposite s a c h
    unfold isUp
    cases s <;> cases h1 : departs X H t _ a <;> cases h2 : departs X H t _ c <;> simp_all
  have key : ∀ s : Bool, ∃ Chg : Finset ℕ, ∃ f : ℕ → Z2 × Fin 2,
      (∀ k ∈ Chg, departs X H t s k = true ∧ (P.mate s k).isSome ∧ f k ∈ walkEdges (P.path s k) ∧
        f k ∈ X.meeting.filter fun e => X.C e.2 e.1 = 0 ∧ ¬ (t < H (leftFace e) ↔ t < H (rightFace e)) ∧
          0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1) ∧
      ((Finset.range (switches X H t s).length).filter fun a => isUp X H t s a = true ∧
          P.mate s a ≠ some (a + 1)).card
        ≤ 1 + ((Finset.range (switches X H t s).length).filter fun a => P.mate s a = none).card
          + 2 * Chg.card := by
    intro s
    set n := (switches X H t s).length with hn
    set Chg := (Finset.range n).filter fun k => departs X H t s k = true ∧ ∃ m, P.mate s k = some m ∧
      isUp X H t s (min k m) = false ∧ isUp X H t s (max k m) = true with hChg
    have edge : ∀ k ∈ Chg, ∃ e : Z2 × Fin 2, e ∈ walkEdges (P.path s k) ∧
        e ∈ X.meeting.filter fun e => X.C e.2 e.1 = 0 ∧ ¬ (t < H (leftFace e) ↔ t < H (rightFace e)) ∧
          0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1 := by
      intro k hk
      obtain ⟨hk1, dk, m, hm, u1, u2⟩ := Finset.mem_filter.1 hk
      have ne : departs X H t s m = false := by
        have o := P.opposite s k m hm
        rw [dk] at o
        cases h : departs X H t s m with
        | false => rfl
        | true => exact absurd h.symm o
      have km : k ≠ m := fun h => by rw [h] at dk; rw [dk] at ne; exact Bool.noConfusion ne
      have pos : ∃ i < (P.path s k).len,
          0 < stepVal X.η0 ((P.path s k).w i) ((P.path s k).e i) := by
        rcases lt_or_gt_of_ne km with h | h
        · rw [min_eq_left h.le] at u1
          rw [max_eq_right h.le] at u2
          have := hcs X G H st t P s k m hm h u1 u2
          simpa only [dk, if_true] using this
        · rw [min_eq_right h.le] at u1
          rw [max_eq_left h.le] at u2
          have := hcs X G H st t P s m k (P.symm s k m hm) h u1 u2
          simpa only [ne, Bool.false_eq_true, if_false] using this
      obtain ⟨e, he, a, b, c, d⟩ := gt_edge hin G st (P.chord s k m hm dk) (P.range s k m hm).1 pos
      exact ⟨e, he, Finset.mem_filter.2 ⟨a, b, c, d⟩⟩
    choose! f hf using edge
    refine ⟨Chg, f, fun k hk => ?_, ?_⟩
    · obtain ⟨-, dk, m, hm, -⟩ := Finset.mem_filter.1 hk
      exact ⟨dk, by rw [hm]; rfl, (hf k hk).1, (hf k hk).2⟩
    set U := (Finset.range n).filter fun a => P.mate s a = none with hU
    set Ends := Chg ∪ Chg.image (fun k => (P.mate s k).getD 0) with hE
    have ec : Ends.card ≤ 2 * Chg.card := by
      refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_image_le (s := Chg) (f := fun k => (P.mate s k).getD 0)
      omega
    -- if a chord goes from a decrease to a later increase, its end lies in `Ends`
    have inEnds : ∀ u v, P.mate s u = some v → u < v → isUp X H t s u = false → isUp X H t s v = true →
        u ∈ Ends ∧ v ∈ Ends := by
      intro u v huv lt u1 u2
      have op := P.opposite s u v huv
      have rg := P.range s u v huv
      have vu := P.symm s u v huv
      cases du : departs X H t s u with
      | true =>
        have mu : u ∈ Chg := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 rg.1, du, v, huv, ?_, ?_⟩
          · rwa [min_eq_left lt.le]
          · rwa [max_eq_right lt.le]
        refine ⟨Finset.mem_union_left _ mu, Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, mu, ?_⟩)⟩
        rw [huv]; rfl
      | false =>
        have dv : departs X H t s v = true := by
          rw [du] at op
          cases h : departs X H t s v with
          | true => rfl
          | false => exact absurd h.symm op
        have mv : v ∈ Chg := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 rg.2, dv, u, vu, ?_, ?_⟩
          · rwa [min_eq_right lt.le]
          · rwa [max_eq_left lt.le]
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, mv, ?_⟩), Finset.mem_union_left _ mv⟩
        rw [vu]; rfl
    set Bad := (Finset.range n).filter fun a => isUp X H t s a = true ∧ P.mate s a ≠ some (a + 1) with hB
    set g : ℕ → ℕ := fun a => if P.mate s a = none then a else if P.mate s (a + 1) = none then a + 1
      else if (P.mate s a).getD 0 < a then a else a + 1 with hg
    have gcases : ∀ a, g a = a ∨ g a = a + 1 := by
      intro a
      simp only [hg]
      split_ifs <;> simp
    have maps : ∀ a ∈ Bad.erase (n - 1), g a ∈ U ∪ Ends := by
      intro a ha
      obtain ⟨an, ha⟩ := Finset.mem_erase.1 ha
      obtain ⟨har, up, nj⟩ := Finset.mem_filter.1 ha
      rw [Finset.mem_range] at har
      have a1 : a + 1 < n := by omega
      have down : isUp X H t s (a + 1) = false := by
        rw [isUp_succ G a1, up]; rfl
      simp only [hg]
      split_ifs with c1 c2 c3
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 har, c1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 a1, c2⟩)
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 c1
        rw [hc, Option.getD_some] at c3
        have cup : isUp X H t s c = false := by
          have := partner s a c hc
          rw [up] at this
          exact this
        exact Finset.mem_union_right _ (inEnds c a (P.symm s a c hc) c3 cup up).2
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 c1
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 c2
        rw [hc, Option.getD_some] at c3
        have ca : c ≠ a := fun h => by
          have := P.opposite s a c hc
          rw [h] at this
          exact this rfl
        have c1' : c ≠ a + 1 := fun h => nj (by rw [hc, h])
        have ac : a < c := by omega
        have edown : ¬ e < a + 1 := by
          intro elt
          have ea : e ≠ a := by
            intro ea
            rw [ea] at he
            have := P.symm s _ _ he
            rw [hc, Option.some.injEq] at this
            exact c1' this
          have := interlace_holds (P.mate s) a c e (fun x y h => P.symm s x y h)
            (fun x y z w h1 h2 h3 h4 h5 => P.noncross s x y z w h1 h2 h3 h4 h5) hc ac he elt ea
          exact c1' this
        have ee : e ≠ a + 1 := fun h => by
          have := P.opposite s (a + 1) e he
          rw [h] at this
          exact this rfl
        have eup : isUp X H t s e = true := by
          have := partner s (a + 1) e he
          rw [down] at this
          exact this
        exact Finset.mem_union_right _ (inEnds (a + 1) e he (by omega) down eup).1
    have inj : Set.InjOn g (Bad.erase (n - 1) : Set ℕ) := by
      intro a ha b hb h
      have ua := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_coe.1 ha)).2)
      have ub := (Finset.mem_filter.1 (Finset.mem_erase.1 (Finset.mem_coe.1 hb)).2)
      have an := (Finset.mem_erase.1 (Finset.mem_coe.1 ha)).1
      have bn := (Finset.mem_erase.1 (Finset.mem_coe.1 hb)).1
      have alt : ∀ x y, x ∈ Finset.range n → y ∈ Finset.range n → x ≠ n - 1 → isUp X H t s x = true →
          isUp X H t s y = true → x + 1 ≠ y := by
        intro x y hx hy xn ux uy e
        rw [Finset.mem_range] at hx hy
        have := isUp_succ (X := X) G (H := H) (t := t) (s := s) (a := x) (by omega)
        rw [e, uy, ux] at this
        exact Bool.noConfusion this
      rcases gcases a with p | p <;> rcases gcases b with q | q <;> rw [p, q] at h
      · exact h
      · exact absurd h.symm (alt b a ub.1 ua.1 bn ub.2.1 ua.2.1)
      · exact absurd h (alt a b ua.1 ub.1 an ua.2.1 ub.2.1)
      · omega
    have := Finset.card_le_card_of_injOn g maps inj
    have e1 := Finset.card_le_card (Finset.erase_subset (n - 1) Bad)
    have e2 : Bad.card ≤ (Bad.erase (n - 1)).card + 1 := by
      have := Finset.pred_card_le_card_erase (s := Bad) (a := n - 1)
      omega
    have u := Finset.card_union_le U Ends
    omega
  obtain ⟨C1, f1, h1, b1⟩ := key true
  obtain ⟨C0, f0, h0, b0⟩ := key false
  have inj : ∀ (s : Bool) (C : Finset ℕ) (f : ℕ → Z2 × Fin 2),
      (∀ k ∈ C, departs X H t s k = true ∧ (P.mate s k).isSome ∧ f k ∈ walkEdges (P.path s k) ∧
        f k ∈ X.meeting.filter fun e => X.C e.2 e.1 = 0 ∧ ¬ (t < H (leftFace e) ↔ t < H (rightFace e)) ∧
          0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1) → (C.image f).card = C.card := by
    intro s C f h
    refine Finset.card_image_of_injOn fun a ha b hb e => ?_
    by_contra ne
    have d := P.disjoint s s a b (h a ha).1 (h b hb).1 (h a ha).2.1 (h b hb).2.1
      (fun c => ne (Prod.mk.inj c).2)
    exact Finset.disjoint_left.1 d (h a ha).2.2.1 (e ▸ (h b hb).2.2.1)
  have dis : Disjoint (C1.image f1) (C0.image f0) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.1 he
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.1 he'
    have d := P.disjoint true false a b (h1 a ha).1 (h0 b hb).1 (h1 a ha).2.1 (h0 b hb).2.1
      (fun c => Bool.noConfusion (Prod.mk.inj c).1)
    exact Finset.disjoint_left.1 d (ea ▸ (h1 a ha).2.2.1) (eb ▸ (h0 b hb).2.2.1)
  have le : C1.card + C0.card ≤ gt X H t := by
    rw [← inj true C1 f1 h1, ← inj false C0 f0 h0, ← Finset.card_union_of_disjoint dis]
    unfold gt
    refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      exact (h1 a ha).2.2.2
    · intro e he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      exact (h0 a ha).2.2.2
  have um := P.unmatched
  omega

end FinalRotors

#print axioms FinalRotors.interlace_holds
#print axioms FinalRotors.unjoined_of
