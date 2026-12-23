import FinalRotors.X24d
import FinalRotors.X24e
import FinalRotors.W1

/-!
The grid surrounds the square (`x23_grid`): a finite set of sites about the square of radius `|q|`
that is left only across edges on which one of the two unit changes is not zero.
-/

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace X23Grid

open X24e (Cong)

lemma cong_refl (q a : Z2) : Cong q a a := ⟨0, by rw [X24a.mulG_zero, add_zero]⟩

lemma cong_symm {q a b : Z2} (h : Cong q a b) : Cong q b a := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [X24a.mulG_neg, hz, add_neg_cancel_right]⟩

/-- The cycle goes along the edge that leaves `y` in direction `d`, in one sense or the other. -/
def Trav {q h : Z2} (c : TorusCycle q h) (y : Z2) (d : Fin 4) : Prop :=
  ∃ k, (Cong q (c.x k) y ∧ c.d k = d) ∨ (Cong q (c.x (k + 1)) y ∧ c.d k = d + 2)

lemma trav_cong {q h : Z2} {c : TorusCycle q h} {a b : Z2} {d : Fin 4} (e : Cong q a b) (t : Trav c a d) :
    Trav c b d := by
  obtain ⟨k, ⟨c1, d1⟩ | ⟨c1, d1⟩⟩ := t
  · exact ⟨k, Or.inl ⟨cong_symm ((X24e.cong_trans_iff e).1 (cong_symm c1)), d1⟩⟩
  · exact ⟨k, Or.inr ⟨cong_symm ((X24e.cong_trans_iff e).1 (cong_symm c1)), d1⟩⟩

lemma step_two (d : Fin 4) : step (d + 2) = -step d := by
  revert d; decide

lemma two_two (d : Fin 4) : d + 2 + 2 = d := by
  revert d; decide

lemma trav_back {q h : Z2} {c : TorusCycle q h} {y : Z2} {d : Fin 4} (t : Trav c y d) :
    Trav c (y + step d) (d + 2) := by
  obtain ⟨k, ⟨c1, d1⟩ | ⟨c1, d1⟩⟩ := t
  · refine ⟨k, Or.inr ⟨?_, by rw [two_two, d1]⟩⟩
    rw [c.next, d1]
    exact (X24e.cong_add _ _ _).2 c1
  · refine ⟨k, Or.inl ⟨?_, d1⟩⟩
    have e : c.x (k + 1) = c.x k + -step d := by rw [c.next, d1, step_two]
    rw [e] at c1
    have := (X24e.cong_add (q := q) _ _ (step d)).2 c1
    rwa [neg_add_cancel_right] at this

lemma stepVal_back (F : Fin 2 → Z2 → ℝ) (y : Z2) (d : Fin 4) :
    stepVal F (y + step d) (d + 2) = -stepVal F y d := by
  have h0 : step 0 = unitStep 0 := by decide
  have h1 : step 1 = unitStep 1 := by decide
  have h2 : step 2 = -unitStep 0 := by decide
  have h3 : step 3 = -unitStep 1 := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  rcases hd with rfl | rfl | rfl | rfl
  · show -F 0 (y + step 0 - unitStep 0) = -F 0 y
    rw [h0, add_sub_cancel_right]
  · show -F 1 (y + step 1 - unitStep 1) = -F 1 y
    rw [h1, add_sub_cancel_right]
  · show F 0 (y + step 2) = - -F 0 (y - unitStep 0)
    rw [h2, neg_neg, ← sub_eq_add_neg]
  · show F 1 (y + step 3) = - -F 1 (y - unitStep 1)
    rw [h3, neg_neg, ← sub_eq_add_neg]

open Classical in
/-- The flow does not vanish on an edge that a cycle of length at least three goes along. -/
lemma flow_fwd {q h : Z2} (c : TorusCycle q h) (long : 3 ≤ c.len) (y : Z2) (d : Fin 4) (k : ℕ)
    (hk : Cong q (c.x k) y) (hd : c.d k = d) : stepVal c.flow y d = 1 := by
  rw [X24e.stepVal_flow, Finset.sum_sub_distrib]
  have mlt : k % c.len < c.len := Nat.mod_lt _ c.pos
  have first : ∑ n ∈ Finset.range c.len, (if Cong q (c.x n) y ∧ c.d n = d then (1 : ℝ) else 0) = 1 := by
    have e : ∀ n ∈ Finset.range c.len, (if Cong q (c.x n) y ∧ c.d n = d then (1 : ℝ) else 0)
        = if n = k % c.len then 1 else 0 := by
      intro n hn
      refine if_congr ?_ rfl rfl
      rw [X24e.visit c k n y hk (Finset.mem_range.1 hn)]
      refine ⟨fun a => a.1, fun a => ⟨a, ?_⟩⟩
      rw [a, ← X24a.d_mod c k, hd]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' (Finset.range c.len), if_pos (Finset.mem_range.2 mlt)]
  have second : ∑ n ∈ Finset.range c.len,
      (if Cong q (c.x (n + 1)) y ∧ c.d n = d + 2 then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn => if_neg ?_
    rintro ⟨a, b⟩
    have hn' := Finset.mem_range.1 hn
    have next : Cong q (c.x (k + 1)) (y + step d) := by
      rw [c.next, hd]
      exact (X24e.cong_add _ _ _).2 hk
    have here : Cong q (c.x n) (y + step d) := by
      have e : c.x (n + 1) = c.x n + -step d := by rw [c.next, b, step_two]
      rw [e] at a
      have := (X24e.cong_add (q := q) _ _ (step d)).2 a
      rwa [neg_add_cancel_right] at this
    have e1 : n = (k + 1) % c.len := (X24e.visit c (k + 1) n _ next hn').1 here
    have e2 : Cong q (c.x (n + 1)) y := a
    have e3 : (n + 1) % c.len = k % c.len := by
      have h5 : Cong q (c.x ((n + 1) % c.len)) y := (X24e.cong_trans_iff (X24e.cong_mod c (n + 1))).1 e2
      exact (X24e.visit c k _ y hk (Nat.mod_lt _ c.pos)).1 h5
    have e4 : (k + 2) % c.len = k % c.len := by
      rw [← e3, e1, Nat.mod_add_mod]
    have e5 : c.len ∣ 2 := by
      have m : k + 2 ≡ k + 0 [MOD c.len] := e4
      exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' k m)
    have := Nat.le_of_dvd (by norm_num) e5
    omega
  rw [first, second, sub_zero]

lemma flow_ne {q h : Z2} {c : TorusCycle q h} (long : 3 ≤ c.len) {y : Z2} {d : Fin 4} (t : Trav c y d) :
    stepVal c.flow y d ≠ 0 := by
  obtain ⟨k, ⟨c1, d1⟩ | ⟨c1, d1⟩⟩ := t
  · rw [flow_fwd c long y d k c1 d1]
    exact one_ne_zero
  · have e : Cong q (c.x k) (y + step d) := by
      have a : c.x (k + 1) = c.x k + -step d := by rw [c.next, d1, step_two]
      rw [a] at c1
      have := (X24e.cong_add (q := q) _ _ (step d)).2 c1
      rwa [neg_add_cancel_right] at this
    have v := flow_fwd c long (y + step d) (d + 2) k e d1
    rw [stepVal_back] at v
    intro z
    rw [z] at v
    norm_num at v

lemma norm_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  have h0 : step 0 = ![1, 0] := by decide
  have h1 : step 1 = ![0, 1] := by decide
  have h2 : step 2 = ![-1, 0] := by decide
  have h3 : step 3 = ![0, -1] := by decide
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by revert d; decide
  have sq : Complex.normSq (toC (step d)) = 1 := by
    rcases hd with rfl | rfl | rfl | rfl
    · rw [h0]; simp [toC, Complex.normSq_apply]
    · rw [h1]; simp [toC, Complex.normSq_apply]
    · rw [h2]; simp [toC, Complex.normSq_apply]
    · rw [h3]; simp [toC, Complex.normSq_apply]
  rw [Complex.norm_def, sq, Real.sqrt_one]

/-- A cycle whose period is as long as `|q|` has at least three steps. -/
lemma long {q h : Z2} (c : TorusCycle q h) (hq : 5 ≤ ‖toC q‖) (hh : ‖toC h‖ = 1) : 3 ≤ c.len := by
  have big : 5 ≤ ‖toC (mulG q h)‖ := by rw [X24a.toC_mulG, norm_mul, hh, mul_one]; exact hq
  have w := c.winding 0
  rw [Nat.zero_add] at w
  by_contra short
  have pos := c.pos
  have add : ∀ a b : Z2, toC (a + b) = toC a + toC b := fun a b => by
    apply Complex.ext <;> simp [toC]
  have le : ‖toC (mulG q h)‖ ≤ 2 := by
    rcases (show c.len = 1 ∨ c.len = 2 by omega) with e | e
    · have s : mulG q h = step (c.d 0) := by
        rw [e, c.next] at w
        exact (add_left_cancel w).symm
      rw [s, norm_step]
      norm_num
    · have s : mulG q h = step (c.d 0) + step (c.d 1) := by
        rw [e, c.next, c.next, add_assoc] at w
        exact (add_left_cancel w).symm
      rw [s, add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_step, norm_step]
      norm_num
  linarith

/-- A cycle run backwards: its steps are the steps of the cycle, and it is as short. -/
lemma reversed {q h : Z2} (c : TorusCycle q h) (C : ℝ) (sh : ShortCycle C c) :
    ∃ D : TorusCycle q (-h), ShortCycle C D ∧ ∀ n, Trav c (D.x n) (D.d n) := by
  set m := c.len - 1 with hm
  have len : c.len = m + 1 := by have := c.pos; omega
  have all : ∀ n, c.x (n * m + c.len) = c.x (n * m) + mulG q h := fun n => c.winding _
  set X : ℕ → Z2 := fun n => c.x (n * m) - (n : ℤ) • mulG q h with hX
  set E : ℕ → Fin 4 := fun n => c.d ((n + 1) * m) + 2 with hE
  have next : ∀ n, X (n + 1) = X n + step (E n) := by
    intro n
    have a := all n
    rw [show n * m + c.len = (n + 1) * m + 1 by rw [len]; ring, c.next] at a
    simp only [hX, hE, step_two]
    rw [eq_sub_of_add_eq a]
    push_cast
    rw [add_smul, one_smul]
    abel
  have dper : ∀ n, E (n + c.len) = E n := by
    intro n
    simp only [hE]
    rw [show (n + c.len + 1) * m = (n + 1) * m + m * c.len by ring, X24a.d_add]
  have winding : ∀ n, X (n + c.len) = X n + mulG q (-h) := by
    intro n
    simp only [hX]
    rw [show (n + c.len) * m = n * m + m * c.len by ring, X24a.x_add, X24a.mulG_neg]
    rw [show ((n + c.len : ℕ) : ℤ) = (n : ℤ) + (m : ℤ) + 1 by rw [len]; push_cast; ring]
    rw [add_smul, add_smul, one_smul]
    abel
  have simple : ∀ n k, n < c.len → k < c.len → (∃ z, X n = X k + mulG q z) → n = k := by
    rintro n k hn hk ⟨z, hz⟩
    have cg : Cong q (c.x (n * m)) (c.x (k * m)) := by
      refine ⟨(n : ℤ) • h - (k : ℤ) • h + z, ?_⟩
      have a : c.x (n * m) = X n + (n : ℤ) • mulG q h := by simp [hX]
      have b : c.x (k * m) = X k + (k : ℤ) • mulG q h := by simp [hX]
      rw [a, b, hz, sub_eq_add_neg, X24a.mulG_add, X24a.mulG_add, X24a.mulG_neg, X24a.mulG_zsmul,
        X24a.mulG_zsmul]
      abel
    have v : n * m % c.len = k * m % c.len := by
      have at1 : Cong q (c.x (n * m % c.len)) (c.x (k * m)) :=
        (X24e.cong_trans_iff (X24e.cong_mod c (n * m))).1 cg
      exact (X24e.visit c (k * m) _ _ (cong_refl _ _) (Nat.mod_lt _ c.pos)).1 at1
    have s : n * m + (n + k) ≡ k * m + (n + k) [MOD c.len] := Nat.ModEq.add_right _ v
    rw [show n * m + (n + k) = k + c.len * n by rw [len]; ring,
      show k * m + (n + k) = n + c.len * k by rw [len]; ring] at s
    unfold Nat.ModEq at s
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn] at s
    exact s.symm
  refine ⟨⟨c.len, c.pos, X, E, next, dper, winding, simple⟩, ?_, fun n => ?_⟩
  · intro n l hl
    have hl' : l ≤ c.len := hl
    have a : c.x (n * m + l * m + l) = c.x (n * m) + (l : ℤ) • mulG q h := by
      rw [show n * m + l * m + l = n * m + l * c.len by rw [len]; ring, X24a.x_add]
    have e : X (n + l) - X n = c.x (n * m + l * m) - c.x (n * m + l * m + l) := by
      rw [a]
      simp only [hX]
      rw [show (n + l) * m = n * m + l * m by ring, Nat.cast_add, add_smul]
      abel
    have sub : ∀ a b : Z2, toC (a - b) = toC a - toC b := fun a b => by
      apply Complex.ext <;> simp [toC]
    show ‖toC (X (n + l)) - toC (X n)‖ ≤ C * ‖toC q‖
    rw [← sub, e, sub, norm_sub_rev]
    exact sh _ l hl'
  · show Trav c (X n) (E n)
    refine ⟨(n + 1) * m, Or.inr ⟨?_, (two_two _).symm⟩⟩
    refine ⟨((n + 1 : ℕ) : ℤ) • h, ?_⟩
    rw [show (n + 1) * m + 1 = n * m + c.len by rw [len]; ring, all, X24a.mulG_zsmul]
    simp only [hX]
    push_cast
    rw [add_smul, one_smul]
    abel

end X23Grid

open X23Grid in
open X24e (Cong) in
theorem x23_grid_holds : x23_grid := by
  intro C
  obtain ⟨K, K', hK, -, H⟩ := fourLines_holds C
  refine ⟨K, hK, fun q x hq c hc Δ hΔ => ?_⟩
  have i0 : mulG ![0, 1] (unitStep 1) = -unitStep 0 := by decide
  have i1 : -mulG ![0, 1] (unitStep 0) = -unitStep 1 := by decide
  -- the two cycles with the windings that the four lines take
  have A : ∃ D : TorusCycle q (-unitStep 0), ShortCycle C D ∧ ∀ n, ∃ j, Trav (c j) (D.x n) (D.d n) := by
    let D : TorusCycle q (-unitStep 0) :=
      { len := (c 1).len, pos := (c 1).pos, x := (c 1).x, d := (c 1).d, next := (c 1).next, dper := (c 1).dper
        winding := fun n => ((c 1).winding n).trans (congrArg (fun z => (c 1).x n + mulG q z) i0)
        simple := (c 1).simple }
    exact ⟨D, hc 1, fun n => ⟨1, n, Or.inl ⟨cong_refl _ _, rfl⟩⟩⟩
  have B : ∃ D : TorusCycle q (-unitStep 1), ShortCycle C D ∧ ∀ n, ∃ j, Trav (c j) (D.x n) (D.d n) := by
    obtain ⟨R, sh, tr⟩ := reversed (c 0) C (hc 0)
    let D : TorusCycle q (-unitStep 1) :=
      { len := R.len, pos := R.pos, x := R.x, d := R.d, next := R.next, dper := R.dper
        winding := fun n => (R.winding n).trans (congrArg (fun z => R.x n + mulG q z) i1)
        simple := R.simple }
    exact ⟨D, sh, fun n => ⟨0, tr n⟩⟩
  have both : ∀ j : Fin 2, ∃ D : TorusCycle q (-unitStep j),
      ShortCycle C D ∧ ∀ n, ∃ j, Trav (c j) (D.x n) (D.d n) := Fin.forall_fin_two.2 ⟨A, B⟩
  choose e esh etr using both
  set o : Z2 := ![1, 1] with ho
  obtain ⟨L, hL, -, hin, -, -⟩ := H q (x - o) hq e esh
  set T : Set Z2 := {y | y - o ∈ FinalRotors.inside L q (x - o)} with hT
  have coord : ∀ y ∈ T, ∀ i, |(y i : ℝ) - x i| ≤ K * ‖toC q‖ - 1 := by
    intro y hy i
    have a := hin _ hy i
    have c1 : (((y - o) i : ℤ) : ℝ) - (((x - o) i : ℤ) : ℝ) = (y i : ℝ) - x i := by
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    rwa [c1] at a
  have Twin : ∀ y ∈ T, y ∈ win K q x := fun y hy i => by
    have := coord y hy i
    linarith
  have Tfin : T.Finite := by
    refine (Set.finite_Icc (fun i => x i - ⌈K * ‖toC q‖⌉) (fun i => x i + ⌈K * ‖toC q‖⌉)).subset fun y hy => ?_
    have a : ∀ i, |y i - x i| ≤ ⌈K * ‖toC q‖⌉ := fun i => by
      have h1 : |((y i - x i : ℤ) : ℝ)| ≤ (⌈K * ‖toC q‖⌉ : ℝ) := by
        push_cast
        exact (Twin y hy i).trans (Int.le_ceil _)
      exact_mod_cast h1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.1 (a i)).1
      show x i - _ ≤ y i
      omega
    · have := (abs_le.1 (a i)).2
      show y i ≤ x i + _
      omega
  refine ⟨Tfin.toFinset, fun y hy => ?_, fun y hy => Twin y (Tfin.mem_toFinset.1 hy), fun y hy d out => ?_⟩
  · rw [Tfin.mem_toFinset]
    have sq : y - o ∈ sqFaces q (x - o) := by
      refine ⟨y - o, fun i => ?_, 0, (Loop.face_zero _).symm⟩
      have c1 : (((y - o) i : ℤ) : ℝ) - (((x - o) i : ℤ) : ℝ) = (y i : ℝ) - x i := by
        simp only [Pi.sub_apply, Int.cast_sub]
        ring
      rw [c1]
      exact hy i
    exact ⟨_, sq, .refl⟩
  · rw [Tfin.mem_toFinset] at hy out
    by_contra nz
    push Not at nz
    apply out
    set g := y - o with hg
    have yg : y = g + o := by rw [hg, sub_add_cancel]
    have goal : y + step d - o = g + step d := by rw [hg]; abel
    show y + step d - o ∈ FinalRotors.inside L q (x - o)
    rw [goal]
    obtain ⟨f, hf, path⟩ := hy
    refine ⟨f, hf, path.tail ?_⟩
    -- an edge of a line is one along which one of the two flows does not vanish
    have off : ∀ (x0 : Z2) (d0 : Fin 4), (∀ j, stepVal (c j).flow x0 d0 = 0) → ∀ j b, ¬ (L j b).OnEdge x0 d0 := by
      rintro x0 d0 zero j b ⟨m, on⟩
      obtain ⟨n, z, h1, h2, -⟩ := hL j b m
      have start : (L j b).X m = (e j).x n + mulG q z := by
        have a := (L j b).next m
        rw [h1, h2, (e j).next] at a
        rw [add_right_comm] at a
        exact (add_right_cancel a).symm
      obtain ⟨j', t⟩ := etr j n
      have t1 : Trav (c j') ((L j b).X m) ((L j b).D m) := by
        rw [h2]
        exact trav_cong (cong_symm ⟨z, start⟩) t
      have t2 : Trav (c j') x0 d0 := by
        rcases on with ⟨a, b'⟩ | ⟨a, b'⟩
        · rw [a, b']
          exact t1
        · rw [a, b', (L j b).next]
          exact trav_back t1
      exact flow_ne (long (c j') hq (by
        rw [show toC (mulG ![0, 1] (unitStep j')) = toC ![0, 1] * toC (unitStep j') from X24a.toC_mulG _ _,
          norm_mul]
        have n1 : ∀ k : Fin 2, ‖toC (unitStep k)‖ = 1 := by
          intro k
          have s : unitStep k = step (![(0 : Fin 4), 1] k) := by revert k; decide
          rw [s, norm_step]
        have n2 : (![0, 1] : Z2) = unitStep 1 := by decide
        rw [n2, n1, n1, mul_one])) t2 (zero j')
    have s0 : step 0 = unitStep 0 := by decide
    have s1 : step 1 = unitStep 1 := by decide
    have s2 : step 2 = -unitStep 0 := by decide
    have s3 : step 3 = -unitStep 1 := by decide
    have oo : o = unitStep 0 + unitStep 1 := by rw [ho]; decide
    have flowD : ∀ j, dualRot (Δ j) = (c j).flow := fun j => funext fun i => funext fun f => hΔ j i f
    have zero : ∀ (x0 : Z2) (d0 : Fin 4),
        (∀ j, stepVal (dualRot (Δ j)) x0 d0 = stepVal (Δ j) y d ∨
          stepVal (dualRot (Δ j)) x0 d0 = -stepVal (Δ j) y d) → ∀ j b, ¬ (L j b).OnEdge x0 d0 := by
      intro x0 d0 same
      refine off x0 d0 fun j => ?_
      rw [← flowD]
      rcases same j with a | a <;> simp [a, nz j]
    have four : ∀ e : Fin 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide
    rcases four d with rfl | rfl | rfl | rfl
    · refine ⟨g + unitStep 0, 1, zero _ _ fun j => Or.inl ?_, Or.inl ⟨?_, ?_⟩⟩
      · show Δ j 0 (g + unitStep 0 + unitStep 1) = Δ j 0 y
        rw [yg, oo, add_assoc]
      · rw [Loop.face_one, s0, add_sub_cancel_right]
      · rw [s0, show (1 : Fin 4) - 1 = 0 from rfl, Loop.face_zero]
    · refine ⟨g + unitStep 1, 0, zero _ _ fun j => Or.inr ?_, Or.inr ⟨?_, ?_⟩⟩
      · show -Δ j 1 (g + unitStep 1 + unitStep 0) = -Δ j 1 y
        rw [yg, oo, add_assoc, add_comm (unitStep 1) (unitStep 0)]
      · rw [s1, Loop.face_zero]
      · rw [show (0 : Fin 4) - 1 = 3 from rfl, Loop.face_three, s1, add_sub_cancel_right]
    · refine ⟨g, 1, zero _ _ fun j => Or.inr ?_, Or.inr ⟨?_, ?_⟩⟩
      · show Δ j 0 (g + unitStep 1) = - -Δ j 0 (y - unitStep 0)
        rw [neg_neg, yg, oo, show g + (unitStep 0 + unitStep 1) - unitStep 0 = g + unitStep 1 by abel]
      · rw [Loop.face_one, s0, s2, ← sub_eq_add_neg]
      · rw [show (1 : Fin 4) - 1 = 0 from rfl, Loop.face_zero]
    · refine ⟨g, 0, zero _ _ fun j => Or.inl ?_, Or.inl ⟨?_, ?_⟩⟩
      · show -Δ j 1 (g + unitStep 0) = -Δ j 1 (y - unitStep 1)
        rw [yg, oo, show g + (unitStep 0 + unitStep 1) - unitStep 1 = g + unitStep 0 by abel]
      · rw [Loop.face_zero]
      · rw [show (0 : Fin 4) - 1 = 3 from rfl, Loop.face_three, s1, s3, ← sub_eq_add_neg]

end FinalRotors

#print axioms FinalRotors.x23_grid_holds
