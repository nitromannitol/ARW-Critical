/-
Symmetry in final rotors, the disk lemma: basic facts of a disk.

A simple counterclockwise circuit winds once or not at all, because a face either sees no edge of
the circuit on the ray to its right, and then its winding number is 0, or it lies beside the first
such edge.
-/
import FinalRotors.J2P

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

/-- A simple counterclockwise circuit winds once or not at all. -/
theorem disk_wind_holds : disk_wind := by
  intro m _ l f
  have key : ∀ n : ℕ, ∀ f : Z2, (∀ k, l.x k 0 - f 0 ≤ n) → l.wind f = 0 ∨ l.wind f = 1 := by
    intro n
    induction n with
    | zero =>
      intro f hf
      refine Or.inl (Finset.sum_eq_zero fun k _ => ?_)
      have h : ¬ f 0 < l.x k 0 := by
        have := hf k
        omega
      simp [Loop.wt, h]
    | succ n ih =>
      intro f hf
      have hn : ∀ k, l.x k 0 - (f + step 0) 0 ≤ n := by
        intro k
        have h := hf k
        have e : (f + step 0) 0 = f 0 + 1 := by simp [step]
        rw [e]
        omega
      by_cases h1 : ∃ k, l.d k = 1 ∧ l.x k = f + step 0
      · obtain ⟨k, hd, hx⟩ := h1
        have e : Loop.face (l.x k) (l.d k) = f := by
          rw [hd, hx, Loop.face_one, add_sub_cancel_right]
        right
        rw [← e, l.wind_left, l.wind_right, zero_add]
      by_cases h3 : ∃ k, l.d k = 3 ∧ l.x k = f + step 0 + step 1
      · obtain ⟨k, hd, hx⟩ := h3
        have e : Loop.face (l.x k) (l.d k - 1) = f := by
          rw [hd, hx, show (3 : Fin 4) - 1 = 2 by decide, Loop.face_two]
          abel
        left
        rw [← e, l.wind_right]
      have h := l.wind_horizontal f
      rw [Finset.sum_eq_zero fun k _ => by
        rw [if_neg fun h => h1 ⟨k, h⟩, if_neg fun h => h3 ⟨k, h⟩, sub_zero], sub_eq_zero] at h
      rw [h]
      exact ih _ hn
  refine key (∑ k, (l.x k 0 - f 0).natAbs) f fun k => ?_
  have h := Finset.single_le_sum (f := fun k => (l.x k 0 - f 0).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
  omega

/-- A dual edge is crossed by one step, or by that step and its reverse. -/
private lemma crossedBy_eq {f f' : Z2} {d d' : Fin 4} (h : crossedBy f d = crossedBy f' d') :
    (f = f' ∧ d = d') ∨ (f' = f + step d ∧ d' = d + 2) := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  have e0 : ∀ z, crossedBy z 0 = (z + unitStep 0, 1) := fun _ => rfl
  have e1 : ∀ z, crossedBy z 1 = (z + unitStep 1, 0) := fun _ => rfl
  have e2 : ∀ z, crossedBy z 2 = (z, 1) := fun _ => rfl
  have e3 : ∀ z, crossedBy z 3 = (z, 0) := fun _ => rfl
  have a02 : (2 : Fin 4) = 0 + 2 := by decide
  have a13 : (3 : Fin 4) = 1 + 2 := by decide
  have a20 : (0 : Fin 4) = 2 + 2 := by decide
  have a31 : (1 : Fin 4) = 3 + 2 := by decide
  have n01 : (0 : Fin 2) ≠ 1 := by decide
  rcases hd d with rfl | rfl | rfl | rfl <;> rcases hd d' with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, Prod.mk.injEq, n01, n01.symm, and_false, and_true] at h
  · exact Or.inl ⟨add_right_cancel h, rfl⟩
  · refine Or.inr ⟨?_, a02⟩
    rw [s0, h]
  · exact Or.inl ⟨add_right_cancel h, rfl⟩
  · refine Or.inr ⟨?_, a13⟩
    rw [s1, h]
  · refine Or.inr ⟨?_, a20⟩
    rw [s2, ← sub_eq_add_neg, h, add_sub_cancel_right]
  · exact Or.inl ⟨h, rfl⟩
  · refine Or.inr ⟨?_, a31⟩
    rw [s3, ← sub_eq_add_neg, h, add_sub_cancel_right]
  · exact Or.inl ⟨h, rfl⟩

/-- A simple circuit crosses no edge twice. -/
private lemma crossedBy_loop_inj {m : ℕ} (l : Loop m) {j k : ZMod m}
    (h : crossedBy (l.x j) (l.d j) = crossedBy (l.x k) (l.d k)) : j = k := by
  rcases crossedBy_eq h with ⟨hx, -⟩ | ⟨hx, hd⟩
  · exact l.inj hx
  · rw [← l.next] at hx
    obtain rfl : k = j + 1 := l.inj hx
    have := l.no_reversal (j + 1)
    rw [add_sub_cancel_right] at this
    exact absurd hd this

private lemma sum_signed_ne_zero {ι : Type*} [Fintype ι] (P Q : ι → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ k, P k → ¬ Q k) (huniq : ∀ j k, P j ∨ Q j → P k ∨ Q k → j = k) :
    (∑ k, ((if P k then 1 else 0) - (if Q k then (1 : ℤ) else 0))) ≠ 0 ↔ ∃ k, P k ∨ Q k := by
  constructor
  · intro h
    by_contra hn
    refine h (Finset.sum_eq_zero fun k _ => ?_)
    rw [if_neg fun hk => hn ⟨k, Or.inl hk⟩, if_neg fun hk => hn ⟨k, Or.inr hk⟩, sub_zero]
  · rintro ⟨k, hk⟩
    rw [Finset.sum_eq_single k]
    · rcases hk with hk | hk
      · rw [if_pos hk, if_neg (hPQ k hk)]
        decide
      · rw [if_neg fun h => hPQ k h hk, if_pos hk]
        decide
    · intro j _ hj
      rw [if_neg fun h => hj (huniq j k (Or.inl h) hk),
        if_neg fun h => hj (huniq j k (Or.inr h) hk), sub_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

private lemma crossedBy_horizontal (f v : Z2) (d : Fin 4) :
    crossedBy f d = (v, 0) ↔ (d = 1 ∧ f = v - step 1) ∨ (d = 3 ∧ f = v) := by
  have s1 : step 1 = unitStep 1 := by decide
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases hd d with rfl | rfl | rfl | rfl <;>
    simp (decide := true) [crossedBy, Prod.ext_iff, s1, eq_sub_iff_add_eq]

private lemma crossedBy_vertical (f v : Z2) (d : Fin 4) :
    crossedBy f d = (v, 1) ↔ (d = 0 ∧ f = v - step 0) ∨ (d = 2 ∧ f = v) := by
  have s0 : step 0 = unitStep 0 := by decide
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases hd d with rfl | rfl | rfl | rfl <;>
    simp (decide := true) [crossedBy, Prod.ext_iff, s0, eq_sub_iff_add_eq]

/-- The edges crossed by the boundary are those with exactly one end inside. -/
theorem disk_crossed_holds : disk_crossed := by
  intro X e
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have mem : e ∈ X.crossed ↔ ∃ k, crossedBy (X.Γ.x k) (X.Γ.d k) = e := by
    simp [DiskData.crossed]
  have inside : ∀ v, v ∈ X.inside ↔ X.Γ.wind (v - unitStep 0 - unitStep 1) = 1 := fun _ => Iff.rfl
  have jump : ∀ a b : Z2, (e ∈ X.crossed ↔ X.Γ.wind a - X.Γ.wind b ≠ 0) →
      (e ∈ X.crossed ↔ ¬ (X.Γ.wind a = 1 ↔ X.Γ.wind b = 1)) := by
    intro a b h
    rw [h]
    rcases disk_wind_holds X.m X.Γ a with ha | ha <;>
      rcases disk_wind_holds X.m X.Γ b with hb | hb <;> simp [ha, hb]
  obtain ⟨v, i⟩ := e
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rw [inside, inside]
  refine jump _ _ ?_
  rcases hi i with rfl | rfl
  · have h := X.Γ.wind_horizontal (v - unitStep 0 - unitStep 1)
    have a : v - unitStep 0 - unitStep 1 + step 0 = v - step 1 := by rw [s0, s1]; abel
    have b : v - unitStep 0 - unitStep 1 + step 0 + step 1 = v := by rw [s0, s1]; abel
    have c : v + unitStep 0 - unitStep 0 - unitStep 1 = v - step 1 := by rw [s1]; abel
    rw [b, a] at h
    rw [c, h, mem, sum_signed_ne_zero (fun k => X.Γ.d k = 1 ∧ X.Γ.x k = v - step 1)
      (fun k => X.Γ.d k = 3 ∧ X.Γ.x k = v)]
    · exact exists_congr fun k => crossedBy_horizontal _ _ _
    · intro k h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    · intro j k hj hk
      exact crossedBy_loop_inj X.Γ (((crossedBy_horizontal _ _ _).2 hj).trans
        ((crossedBy_horizontal _ _ _).2 hk).symm)
  · have h := X.Γ.wind_vertical (v - step 0)
    have a : v - step 0 - step 1 = v - unitStep 0 - unitStep 1 := by rw [s0, s1]
    have b : v - step 0 + step 0 = v := sub_add_cancel _ _
    have c : v + unitStep 1 - unitStep 0 - unitStep 1 = v - step 0 := by rw [s0]; abel
    rw [a, b] at h
    have h' : X.Γ.wind (v - unitStep 0 - unitStep 1) - X.Γ.wind (v - step 0) ≠ 0 ↔
        X.Γ.wind (v - step 0) - X.Γ.wind (v - unitStep 0 - unitStep 1) ≠ 0 := by omega
    rw [c, h', h, mem, sum_signed_ne_zero (fun k => X.Γ.d k = 0 ∧ X.Γ.x k = v - step 0)
      (fun k => X.Γ.d k = 2 ∧ X.Γ.x k = v)]
    · exact exists_congr fun k => crossedBy_vertical _ _ _
    · intro k h1 h2
      exact absurd (h1.1.symm.trans h2.1) (by decide)
    · intro j k hj hk
      exact crossedBy_loop_inj X.Γ (((crossedBy_vertical _ _ _).2 hj).trans
        ((crossedBy_vertical _ _ _).2 hk).symm)

/-- The inside of the disk lies strictly within the box. -/
theorem disk_inside_holds : disk_inside := by
  intro X hX v hv
  have hw : X.Γ.wind (v - unitStep 0 - unitStep 1) ≠ 0 := by
    rw [show X.Γ.wind (v - unitStep 0 - unitStep 1) = 1 from hv]
    decide
  set f : Z2 := v - unitStep 0 - unitStep 1 with hf
  have low := X.Γ.wind_box hX.box hw
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have a := (hX.box k).2
  have b := (hX.box (k + 1)).2
  rw [X.Γ.next] at b
  have key : f 0 < X.Γ.x k 0 ∧ (f 1 < X.Γ.x k 1 ∨ f 1 < (X.Γ.x k + step (X.Γ.d k)) 1) := by
    unfold Loop.wt at hk
    split_ifs at hk with c1 c2 c2
    · exact absurd (c1.1.symm.trans c2.1) (by decide)
    · obtain ⟨e, h1, h2⟩ := c1
      refine ⟨h2, Or.inr ?_⟩
      rw [e]
      simp [step]
      omega
    · obtain ⟨e, h1, h2⟩ := c2
      exact ⟨h2, Or.inl (by omega)⟩
    · exact absurd (sub_zero _) hk
  have a0 := a 0
  have a1 := a 1
  have b1 := b 1
  have e0 : f 0 = v 0 - 1 := by simp [hf, unitStep]
  have e1 : f 1 = v 1 - 1 := by simp [hf, unitStep]
  have l0 : X.p 0 ≤ f 0 := low.1 0
  have l1 : X.p 1 ≤ f 1 := low.1 1
  have all : ∀ i : Fin 2, (X.p + unitStep 0 + unitStep 1) i ≤ v i ∧
      v i ≤ (X.q - unitStep 0 - unitStep 1) i := by
    rw [Fin.forall_fin_two]
    simp only [unitStep, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne] at a0 a1 b1 key ⊢
    omega
  exact ⟨fun i => (all i).1, fun i => (all i).2⟩

/-- A step of the boundary goes between the two faces of the edge that it crosses, and both are in
the
closed disk. -/
theorem disk_boundary_holds : disk_boundary := by
  intro X k
  refine ⟨?_, ?_⟩
  · have hw : X.Γ.wind (Loop.face (X.Γ.x k) (X.Γ.d k)) = 1 := by
      rw [X.Γ.wind_left, X.Γ.wind_right, zero_add]
    refine ⟨Loop.face (X.Γ.x k) (X.Γ.d k) + unitStep 0 + unitStep 1, ?_, X.Γ.d k + 2, ?_⟩
    · show X.Γ.wind (_ + unitStep 0 + unitStep 1 - unitStep 0 - unitStep 1) = 1
      rw [show ∀ w : Z2, w + unitStep 0 + unitStep 1 - unitStep 0 - unitStep 1 = w by
        intro w; abel]
      exact hw
    · have h : ∀ d : Fin 4, (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) d
          + (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) (d + 2)
          = unitStep 0 + unitStep 1 := by decide
      unfold Loop.face
      rw [add_assoc, ← h (X.Γ.d k)]
      abel
  · have faces : ∀ (f : Z2) (d : Fin 4),
        (leftFace (crossedBy f d) = f ∧ rightFace (crossedBy f d) = f + step d) ∨
          (rightFace (crossedBy f d) = f ∧ leftFace (crossedBy f d) = f + step d) := by
      intro f d
      have s0 : step 0 = unitStep 0 := by decide
      have s1 : step 1 = unitStep 1 := by decide
      have s2 : step 2 = -unitStep 0 := by decide
      have s3 : step 3 = -unitStep 1 := by decide
      have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
      rcases hd d with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [crossedBy, leftFace, rightFace, s0, s1, s2, s3, sub_eq_add_neg]
    rw [X.Γ.next]
    exact faces _ _

/-- The flow of a sum of edge fields. -/
private lemma flowZ_sum (s : Finset ℕ) (G : ℕ → Fin 2 → Z2 → ℤ) (v : Z2) (k : Fin 4) :
    flowZ (fun i x => ∑ j ∈ s, G j i x) v k = ∑ j ∈ s, flowZ (G j) v k := by
  unfold flowZ
  split_ifs <;> simp [Finset.sum_neg_distrib]

/-- The flow of the unit field of one edge. -/
private lemma flowZ_single (u v : Z2) (δ k : Fin 4) :
    flowZ (fun i x => if edgeOf u δ = (x, i) then (if δ = 0 ∨ δ = 1 then 1 else -1) else 0) v k
      = (if v = u ∧ k = δ then 1 else 0) - (if v = u + step δ ∧ k = δ + 2 then 1 else 0) := by
  have s0 : step 0 = unitStep 0 := by decide
  have s1 : step 1 = unitStep 1 := by decide
  have s2 : step 2 = -unitStep 0 := by decide
  have s3 : step 3 = -unitStep 1 := by decide
  have A : ∀ i, (u = v - unitStep i) = (v = u + unitStep i) := fun i =>
    propext ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩
  have B : ∀ i, (u - unitStep i = v) = (v = u - unitStep i) := fun i => propext eq_comm
  have C : (u = v) = (v = u) := propext eq_comm
  have D : ∀ i, (u - unitStep i = v - unitStep i) = (v = u) := fun i =>
    propext (sub_left_inj.trans eq_comm)
  have hd : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
  rcases hd δ with rfl | rfl | rfl | rfl <;> rcases hd k with rfl | rfl | rfl | rfl <;>
    simp (decide := true) [flowZ, edgeOf, Prod.ext_iff, s0, s1, s2, s3, ← sub_eq_add_neg,
      A, B, C, D] <;> split_ifs <;> simp

/-- `C` is the unit flow of the arc; only its two end edges cross the boundary. -/
theorem disk_arc_holds : disk_arc := by
  intro X hX
  have inj : ∀ j ≤ X.n, ∀ j' ≤ X.n, X.c j = X.c j' → j = j' := fun j hj j' hj' h =>
    hX.inj (Set.mem_Iic.2 hj) (Set.mem_Iic.2 hj') h
  have noback : ∀ j < X.n, ∀ j' < X.n, X.c j' = X.c j + step (X.d j) → X.d j' ≠ X.d j + 2 := by
    intro j hj j' hj' h hd
    have h1 : j' = j + 1 := inj j' hj'.le (j + 1) hj (h.trans (hX.next j hj).symm)
    have h2 : X.c (j' + 1) = X.c j := by
      rw [hX.next j' hj', h, hd, step_step_add_two]
    have := inj (j' + 1) hj' j hj.le h2
    omega
  have uniq : ∀ j < X.n, ∀ j' < X.n,
      edgeOf (X.c j) (X.d j) = edgeOf (X.c j') (X.d j') → j = j' := by
    intro j hj j' hj' h
    rcases edgeOf_eq h with ⟨hx, -⟩ | ⟨hx, hd⟩
    · exact inj j hj.le j' hj'.le hx
    · exact absurd hd (noback j hj j' hj' hx)
  have flow : ∀ v k, flowZ X.C v k = ∑ j ∈ Finset.range X.n,
      ((if v = X.c j ∧ k = X.d j then 1 else 0)
        - (if v = X.c j + step (X.d j) ∧ k = X.d j + 2 then 1 else 0)) := by
    intro v k
    have e : X.C = fun i x => ∑ j ∈ Finset.range X.n,
        if edgeOf (X.c j) (X.d j) = (x, i) then (if X.d j = 0 ∨ X.d j = 1 then 1 else -1)
        else 0 := rfl
    rw [e, flowZ_sum]
    exact Finset.sum_congr rfl fun j _ => flowZ_single _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [flow, Finset.sum_eq_single j]
    · have h2 : ∀ d : Fin 4, d ≠ d + 2 := by decide
      rw [if_pos ⟨rfl, rfl⟩, if_neg fun h => h2 _ h.2, sub_zero]
    · intro j' hj' hne
      have hj'n := Finset.mem_range.1 hj'
      rw [if_neg fun h => hne (inj j' hj'n.le j hj.le h.1.symm),
        if_neg fun h => noback j' hj'n j hj h.1 h.2, sub_zero]
    · exact fun h => absurd (Finset.mem_range.2 hj) h
  · intro i x
    unfold DiskData.C
    constructor
    · intro h
      obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      refine ⟨j, Finset.mem_range.1 hj, ?_⟩
      by_contra hc
      exact hne (if_neg hc)
    · rintro ⟨j, hj, h⟩
      rw [Finset.sum_eq_single j]
      · rw [if_pos h]
        split_ifs <;> decide
      · intro j' hj' hne
        exact if_neg fun h' => hne (uniq j' (Finset.mem_range.1 hj') j hj (h'.trans h.symm))
      · exact fun h' => absurd (Finset.mem_range.2 hj) h'
  · intro v
    have one : ∀ (u : Z2) (δ : Fin 4),
        (∑ k : Fin 4, if v = u ∧ k = δ then (1 : ℤ) else 0) = if v = u then 1 else 0 := by
      intro u δ
      by_cases h : v = u <;> simp [h]
    have h1 : ∀ j ∈ Finset.range X.n,
        (∑ k : Fin 4, ((if v = X.c j ∧ k = X.d j then (1 : ℤ) else 0)
          - (if v = X.c j + step (X.d j) ∧ k = X.d j + 2 then 1 else 0)))
          = (if v = X.c j then 1 else 0) - (if v = X.c (j + 1) then 1 else 0) := by
      intro j hj
      rw [Finset.sum_sub_distrib, one, one, hX.next j (Finset.mem_range.1 hj)]
    rw [Finset.sum_congr rfl fun k _ => flow v k, Finset.sum_comm, Finset.sum_congr rfl h1,
      Finset.sum_range_sub' fun j => if v = X.c j then (1 : ℤ) else 0]
  · intro j hj
    constructor
    · intro h
      by_contra hc
      have h0 : 0 < j := by omega
      have h1 : j + 1 < X.n := by omega
      have a := hX.ends.2.2 j h0 hj
      have b := hX.ends.2.2 (j + 1) (by omega) h1
      rw [hX.next j hj] at b
      rw [disk_crossed_holds X] at h
      rcases edgeOf_ends (X.c j) (X.d j) with ⟨p, q⟩ | ⟨p, q⟩ <;> rw [q, p] at h
      · exact h (iff_of_true a b)
      · exact h (iff_of_true b a)
    · rintro (rfl | rfl)
      · exact hX.cut.1
      · exact hX.cut.2

end FinalRotors

#print axioms FinalRotors.disk_wind_holds
#print axioms FinalRotors.disk_crossed_holds
#print axioms FinalRotors.disk_inside_holds
#print axioms FinalRotors.disk_boundary_holds
#print axioms FinalRotors.disk_arc_holds
