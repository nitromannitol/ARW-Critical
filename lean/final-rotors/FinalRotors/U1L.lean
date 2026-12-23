/-
The levels on a lift of a unit-change cycle (`uni_levelE`, `uni_levelAl`). The index minus its linear part jumps
by the dual flow of the cycle, so around the vertices of one lift the faces take only two neighbouring values.
-/
import FinalRotors.U1
import FinalRotors.X24e

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace U1L

private theorem jump (F : Fin 2 → Z2 → ℝ) (K : Z2 → ℝ)
    (hK : ∀ i f, K (f + unitStep i) - K f = dualRot F i f) (y : Z2) (e : Fin 4) :
    K (Loop.face y e) - K (Loop.face y (e - 1)) = stepVal F y e := by
  have u0 : (unitStep 0 : Z2) = step 0 := by decide
  have u1 : (unitStep 1 : Z2) = step 1 := by decide
  have R0 : ∀ f, K (f + step 0) - K f = -F 1 (f + step 0) := fun f => by
    have t := hK 0 f
    rwa [dualRot, if_pos rfl, u0] at t
  have R1 : ∀ f, K (f + step 1) - K f = F 0 (f + step 1) := fun f => by
    have t := hK 1 f
    rwa [dualRot, if_neg (by decide), u1] at t
  fin_cases e
  · show K (Loop.face y 0) - K (Loop.face y 3) = F 0 y
    rw [Loop.face_zero, Loop.face_three]
    have t := R1 (y - step 1)
    rwa [sub_add_cancel] at t
  · show K (Loop.face y 1) - K (Loop.face y 0) = F 1 y
    rw [Loop.face_one, Loop.face_zero]
    have t := R0 (y - step 0)
    rw [sub_add_cancel] at t
    linarith
  · show K (Loop.face y 2) - K (Loop.face y 1) = -F 0 (y - unitStep 0)
    rw [Loop.face_two, Loop.face_one, u0]
    have t := R1 (y - step 0 - step 1)
    rw [sub_add_cancel] at t
    linarith
  · show K (Loop.face y 3) - K (Loop.face y 2) = -F 1 (y - unitStep 1)
    rw [Loop.face_three, Loop.face_two, u1]
    have t := R0 (y - step 0 - step 1)
    rw [show y - step 0 - step 1 + step 0 = y - step 1 by abel] at t
    linarith

private theorem ring4 (g : Fin 4 → ℝ) (a b : Fin 4)
    (h : ∀ e, g e - g (e - 1) = (if a = e then 1 else 0) - (if b = e then 1 else 0)) :
    g (b - 1) = g a ∧ ∀ e, g e = g a ∨ g e = g a - 1 := by
  have h0 : g 0 - g 3 = (if a = 0 then 1 else 0) - (if b = 0 then 1 else 0) := h 0
  have h1 : g 1 - g 0 = (if a = 1 then 1 else 0) - (if b = 1 then 1 else 0) := h 1
  have h2 : g 2 - g 1 = (if a = 2 then 1 else 0) - (if b = 2 then 1 else 0) := h 2
  have h3 : g 3 - g 2 = (if a = 3 then 1 else 0) - (if b = 3 then 1 else 0) := h 3
  clear h
  have n1 : (-1 : Fin 4) = 3 := by decide
  fin_cases a <;> fin_cases b <;> simp (decide := true) at h0 h1 h2 h3 <;>
    refine ⟨?_, fun e => ?_⟩ <;> (try fin_cases e) <;> (try simp (decide := true) [n1]) <;>
    first
      | linarith
      | (left; linarith)
      | (right; linarith)

private theorem face_next (x : Z2) (d : Fin 4) : Loop.face (x + step d) (d + 1) = Loop.face x d := by
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d
  · show Loop.face (x + step 0) 1 = Loop.face x 0
    rw [Loop.face_one, Loop.face_zero]; abel
  · show Loop.face (x + step 1) 2 = Loop.face x 1
    rw [Loop.face_two, Loop.face_one]; abel
  · show Loop.face (x + step 2) 3 = Loop.face x 2
    rw [Loop.face_three, Loop.face_two, s2]; abel
  · show Loop.face (x + step 3) 0 = Loop.face x 3
    rw [Loop.face_zero, Loop.face_three, s3]; abel

private theorem level {q h : Z2} (c : TorusCycle q h) (K : Z2 → ℝ)
    (hK : ∀ i f, K (f + unitStep i) - K f = dualRot c.flow i f) :
    ∃ L : ℝ, ∀ n e, K (Loop.face (c.x n) e) = L ∨ K (Loop.face (c.x n) e) = L - 1 := by
  have around : ∀ (n : ℕ) (y : Z2), X24e.Cong q (c.x (n + 1)) y →
      K (Loop.face y (c.d n + 1)) = K (Loop.face y (c.d (n + 1))) ∧
      ∀ e, K (Loop.face y e) = K (Loop.face y (c.d (n + 1))) ∨
        K (Loop.face y e) = K (Loop.face y (c.d (n + 1))) - 1 := by
    intro n y hy
    have r := ring4 (fun e => K (Loop.face y e)) (c.d (n + 1)) (c.d n + 2) (fun e => by
      rw [jump c.flow K hK y e]
      have t := X24e.sum_flow c n y hy (fun d => if d = e then 1 else 0)
      simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] using t)
    have s : ∀ t : Fin 4, t + 2 - 1 = t + 1 := by decide
    rw [s] at r
    exact r
  set L := K (Loop.face (c.x 0) (c.d 0)) with hL
  have inv : ∀ n, K (Loop.face (c.x n) (c.d n)) = L := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have t := (around n (c.x (n + 1)) ⟨0, by rw [X24a.mulG_zero, add_zero]⟩).1
      rw [← t, c.next n, face_next]
      exact ih
  refine ⟨L, fun n e => ?_⟩
  cases n with
  | zero =>
    have e1 : c.len - 1 + 1 = 0 + c.len := by have := c.pos; omega
    have t := (around (c.len - 1) (c.x 0) ⟨h, by rw [e1, c.winding]⟩).2 e
    rwa [e1, c.dper, ← hL] at t
  | succ n =>
    have t := (around n (c.x (n + 1)) ⟨0, by rw [X24a.mulG_zero, add_zero]⟩).2 e
    rwa [inv (n + 1)] at t

private theorem toC_add' (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

private theorem toC_u0 : toC (unitStep 0) = 1 := by
  apply Complex.ext <;> simp [toC, unitStep]

private theorem toC_u1 : toC (unitStep 1) = I := by
  apply Complex.ext <;> simp [toC, unitStep]

end U1L

open U1L in
theorem uni_levelE_holds : uni_levelE := by
  intro q m _ T k j c hflow H H' hH hH'
  set a : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with ha
  have lin : ∀ x, linS q j x = (I * a * (starRingEnd ℂ) (toC x)).re := fun x => by
    rw [linS, ha, mul_div_assoc]
  have l0 : ∀ f, linS q j (f + unitStep 0) - linS q j f = -a.im := fun f => by
    rw [lin, lin, toC_add', toC_u0, map_add, map_one]
    simp [mul_add, Complex.mul_re]
  have l1 : ∀ f, linS q j (f + unitStep 1) - linS q j f = a.re := fun f => by
    rw [lin, lin, toC_add', toC_u1, map_add, Complex.conj_I]
    simp [mul_add, Complex.mul_re, Complex.mul_im]
  have hw : -(toC (unitStep j)) / (starRingEnd ℂ) (toC q) = -a := by rw [ha, neg_div]
  set G : Z2 → ℝ := fun f => H' f - H f - linS q j f with hG
  have key : ∀ i f, G (f + unitStep i) - G f = dualRot c.flow i f := by
    intro i f
    have h1 := hH.2.1 i f
    have h2 := hH'.2.1 i f
    have F : ∀ i x, c.flow i x = T.E0 (k + unitStep j) i x + constField (-a) i x - T.E0 k i x :=
      fun i x => by rw [← hw]; exact (hflow i x).symm
    fin_cases i
    · change H (f + unitStep 0) - H f = dualRot (T.E0 k) 0 f at h1
      change H' (f + unitStep 0) - H' f = dualRot (T.E0 (k + unitStep j)) 0 f at h2
      show G (f + unitStep 0) - G f = dualRot c.flow 0 f
      simp only [dualRot, if_pos] at h1 h2 ⊢
      have c1 : constField (-a) 1 (f + unitStep 0) = -a.im := by simp [constField]
      rw [F, c1]
      simp only [hG]
      linarith [l0 f]
    · change H (f + unitStep 1) - H f = dualRot (T.E0 k) 1 f at h1
      change H' (f + unitStep 1) - H' f = dualRot (T.E0 (k + unitStep j)) 1 f at h2
      show G (f + unitStep 1) - G f = dualRot c.flow 1 f
      have n10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [dualRot, if_neg n10] at h1 h2 ⊢
      have c0 : constField (-a) 0 (f + unitStep 1) = -a.re := by simp [constField]
      rw [F, c0]
      simp only [hG]
      linarith [l1 f]
  obtain ⟨L, hL⟩ := level c G key
  refine ⟨L, fun n => ?_⟩
  have t := hL n 0
  rw [Loop.face_zero] at t
  show |G (c.x n) - L| ≤ 1
  rcases t with t | t <;> rw [t] <;> simp

open U1L in
theorem uni_levelAl_holds : uni_levelAl := by
  intro q m _ T l j c hflow P P' hP hP'
  set a : ℂ := toC (unitStep j) / (starRingEnd ℂ) (toC q) with ha
  have lin : ∀ x, linP q j x = (a * (starRingEnd ℂ) (toC x)).re := fun x => by rw [linP, ha]
  have l0 : ∀ f, linP q j (f + unitStep 0) - linP q j f = a.re := fun f => by
    rw [lin, lin, toC_add', toC_u0, map_add, map_one]
    simp [mul_add, Complex.mul_re]
  have l1 : ∀ f, linP q j (f + unitStep 1) - linP q j f = a.im := fun f => by
    rw [lin, lin, toC_add', toC_u1, map_add, Complex.conj_I]
    simp [mul_add, Complex.mul_re, Complex.mul_im]
  set D : Fin 2 → Z2 → ℝ := fun i x =>
    T.al0 (l + unitStep j) i x + constField a i x - T.al0 l i x with hD
  have F : c.flow = dualRot D := funext fun i => funext fun x => (hflow i x).symm
  set G : Z2 → ℝ := fun y => P' y - P y - linP q j y with hG
  set K : Z2 → ℝ := fun v => G (v + unitStep 0 + unitStep 1) with hK
  have key : ∀ i v, K (v + unitStep i) - K v = dualRot c.flow i v := by
    intro i v
    rw [F]
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases i
    · show K (v + unitStep 0) - K v = dualRot (dualRot D) 0 v
      have e : v + unitStep 0 + unitStep 0 + unitStep 1 = v + unitStep 0 + unitStep 1 + unitStep 0 := by abel
      have h1 := hP.2.1 0 (v + unitStep 0 + unitStep 1)
      have h2 := hP'.2.1 0 (v + unitStep 0 + unitStep 1)
      have cc : constField a 0 (v + unitStep 0 + unitStep 1) = a.re := by simp [constField]
      simp only [dualRot, if_pos, if_neg n10]
      simp only [hK, hG, hD, e, cc]
      linarith [l0 (v + unitStep 0 + unitStep 1)]
    · show K (v + unitStep 1) - K v = dualRot (dualRot D) 1 v
      have e : v + unitStep 1 + unitStep 0 + unitStep 1 = v + unitStep 0 + unitStep 1 + unitStep 1 := by abel
      have e' : v + unitStep 1 + unitStep 0 = v + unitStep 0 + unitStep 1 := by abel
      have h1 := hP.2.1 1 (v + unitStep 0 + unitStep 1)
      have h2 := hP'.2.1 1 (v + unitStep 0 + unitStep 1)
      have cc : constField a 1 (v + unitStep 0 + unitStep 1) = a.im := by simp [constField]
      simp only [dualRot, if_pos, if_neg n10]
      simp only [hK, hG, hD, e, e', cc]
      linarith [l1 (v + unitStep 0 + unitStep 1)]
  obtain ⟨L, hL⟩ := level c K key
  refine ⟨L, fun n => ?_⟩
  have t := hL n 2
  have u0 : (unitStep 0 : Z2) = step 0 := by decide
  have u1 : (unitStep 1 : Z2) = step 1 := by decide
  have e : K (Loop.face (c.x n) 2) = G (c.x n) := by
    simp only [hK, Loop.face_two, u0, u1]
    congr 1
    abel
  rw [e] at t
  show |G (c.x n) - L| ≤ 1
  rcases t with t | t <;> rw [t] <;> simp

end FinalRotors

#print axioms FinalRotors.uni_levelE_holds
#print axioms FinalRotors.uni_levelAl_holds
