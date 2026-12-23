/-
Symmetry in final rotors: the rotor field of the midpoint construction has no directed
cycle.

A two-cycle traps its midpoint. Along a simple circuit of length at least three the gradient identity and
`|η| = 1/2` show that the turns do not add up to a negative number, so the circuit goes counterclockwise. Then
the midpoints of the edges next to a face of nonzero winding number are not left on a tight arc. Both traps are
bounded, which contradicts the tight paths to infinity.
-/
import FinalRotors.F

namespace FinalRotors

namespace X16

open AlignedRotor AlignedRotor.Circuit Complex

theorem val_le (F : Fin 2 → Z2 → ℝ) (hF : ∀ i x, F i x = 1 / 2 ∨ F i x = -(1 / 2)) (x : Z2) (d : Fin 4) :
    stepVal F x d ≤ 1 / 2 := by
  have h : ∀ i y, -(1 / 2) ≤ F i y ∧ F i y ≤ 1 / 2 := by
    intro i y
    rcases hF i y with e | e <;> rw [e] <;> constructor <;> norm_num
  unfold stepVal
  split_ifs <;> linarith [(h 0 x).2, (h 1 x).2, (h 0 (x - unitStep 0)).1, (h 1 (x - unitStep 1)).1]

theorem val_rev (F : Fin 2 → Z2 → ℝ) (v : Z2) (d : Fin 4) : stepVal F (v + step d) (d + 2) = -stepVal F v d := by
  have u0 : unitStep 0 = step 0 := by decide
  have u1 : unitStep 1 = step 1 := by decide
  have s2 : step 2 = -step 0 := by decide
  have s3 : step 3 = -step 1 := by decide
  fin_cases d <;> simp [stepVal, u0, u1, s2, s3, sub_eq_add_neg]

theorem val_grad (P : Z2 → ℝ) (F : Fin 2 → Z2 → ℝ) (h : ∀ i x, F i x = P (x + unitStep i) - P x) (x : Z2)
    (d : Fin 4) : stepVal F x d = P (x + step d) - P x := by
  have u0 : step 0 = unitStep 0 := by decide
  have u1 : step 1 = unitStep 1 := by decide
  have u2 : step 2 = -unitStep 0 := by decide
  have u3 : step 3 = -unitStep 1 := by decide
  fin_cases d
  · show F 0 x = P (x + step 0) - P x
    rw [u0, h]
  · show F 1 x = P (x + step 1) - P x
    rw [u1, h]
  · show -F 0 (x - unitStep 0) = P (x + step 2) - P x
    rw [u2, h, sub_add_cancel, ← sub_eq_add_neg, neg_sub]
  · show -F 1 (x - unitStep 1) = P (x + step 3) - P x
    rw [u3, h, sub_add_cancel, ← sub_eq_add_neg, neg_sub]

theorem val_const (c : ℂ) (x : Z2) (d : Fin 4) :
    stepVal (constField c) x d = (c * (starRingEnd ℂ) (toC (step d))).re := by
  fin_cases d <;> simp [stepVal, constField, step, toC, Complex.mul_re]

theorem toC_step_add_two (d : Fin 4) : toC (step (d + 2)) = -toC (step d) := by
  have h : ∀ d : Fin 4, step (d + 2) = -step d := by decide
  rw [h]
  apply Complex.ext <;> simp [toC]

/-- The two descriptions of a midpoint. -/
theorem mid_cases (x x' : Z2) (d d' : Fin 4) (H : mpos x' d' = mpos x d) :
    x' = x ∧ d' = d ∨ x' = x + step d ∧ d' = d + 2 := by
  have H' := congrArg Subtype.val H
  have h0 := congrFun H' 0
  have h1 := congrFun H' 1
  simp only [mpos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h0 h1
  fin_cases d <;> fin_cases d' <;>
    simp [step, funext_iff, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail] at h0 h1 ⊢ <;> omega

/-- No tight paths go to infinity from a set of midpoints with finitely many vertices which no tight arc
leaves. -/
theorem no_trap (t : Z2 → Fin 4)
    (hfar : ∀ x d (N : ℝ), ∃ y e, Relation.ReflTransGen (TightArc t) (mpos x d) (mpos y e) ∧ N ≤ ‖toC y‖)
    (S : Set MidPos) (x : Z2) (d : Fin 4) (h0 : mpos x d ∈ S) (closed : ∀ a b, a ∈ S → TightArc t a b → b ∈ S)
    (W : Set Z2) (hW : W.Finite) (hS : ∀ y e, mpos y e ∈ S → y ∈ W) : False := by
  obtain ⟨N, hN⟩ := (hW.image fun y => ‖toC y‖).bddAbove
  obtain ⟨y, e, hr, hfar'⟩ := hfar x d (N + 1)
  have key : ∀ b, Relation.ReflTransGen (TightArc t) (mpos x d) b → b ∈ S := by
    intro b h
    induction h with
    | refl => exact h0
    | tail _ hbc ih => exact closed _ _ ih hbc
  have : ‖toC y‖ ≤ N := hN ⟨y, hS y e (key _ hr), rfl⟩
  linarith

theorem two_cycle (t : Z2 → Fin 4)
    (hfar : ∀ x d (N : ℝ), ∃ y e, Relation.ReflTransGen (TightArc t) (mpos x d) (mpos y e) ∧ N ≤ ‖toC y‖)
    (x : Z2) (h : t (x + step (t x)) = t x + 2) : False := by
  refine no_trap t hfar {a | a = mpos x (t x)} x (t x) rfl ?_ {x, x + step (t x)} (Set.toFinite _) ?_
  · rintro a b ha ⟨x', d', hne, h1, -⟩
    rcases mid_cases x x' (t x) d' (h1.symm.trans ha) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · exact absurd h hne
  · intro y e hy
    rcases mid_cases x y (t x) e hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A counterclockwise circuit of the rotors traps the midpoints on and inside it. -/
theorem ccw {n : ℕ} [NeZero n] (l : Loop n) (t : Z2 → Fin 4)
    (hfar : ∀ x d (N : ℝ), ∃ y e, Relation.ReflTransGen (TightArc t) (mpos x d) (mpos y e) ∧ N ≤ ‖toC y‖)
    (hd : ∀ k, l.d k = t (l.x k)) : False := by
  set In : Z2 → Fin 4 → Prop := fun x d => l.wind (Loop.face x d) ≠ 0 ∨ l.wind (Loop.face x (d - 1)) ≠ 0 with hIn
  -- the two faces next to an edge do not depend on the description of its midpoint
  have same : ∀ x x' d d', mpos x' d' = mpos x d → In x' d' → In x d := by
    intro x x' d d' H h
    rcases mid_cases x x' d d' H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    have e1 : ∀ d : Fin 4, d + 2 - 1 = d + 1 := by decide
    have e2 : ∀ d : Fin 4, d + 2 + 2 = d := by decide
    have e3 : ∀ d : Fin 4, d + 2 + 1 = d - 1 := by decide
    have back : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
    have f1 : Loop.face (x + step d) (d + 1) = Loop.face x d := Loop.face_step x d
    have f2 : Loop.face (x + step d) (d + 2) = Loop.face x (d - 1) := by
      have := Loop.face_step (x + step d) (d + 2)
      rw [add_assoc, back, add_zero, e3] at this
      exact this.symm
    simp only [hIn] at h ⊢
    rw [e1, f1, f2] at h
    exact h.symm
  have hmem : ∃ p r : Z2, ∀ k, l.x k ∈ Set.Icc p r := by
    obtain ⟨r, hr⟩ := (Set.finite_range l.x).bddAbove
    obtain ⟨p, hp⟩ := (Set.finite_range l.x).bddBelow
    exact ⟨p, r, fun k => ⟨hp ⟨k, rfl⟩, hr ⟨k, rfl⟩⟩⟩
  obtain ⟨p, r, hmem⟩ := hmem
  have box : ∀ y e, l.wind (Loop.face y e) ≠ 0 → y ∈ Set.Icc p (r + 1) := by
    intro y e h
    have hf := l.wind_box hmem h
    have hc : ∀ (e : Fin 4) (i : Fin 2), 0 ≤ (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) e i
        ∧ (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) e i ≤ 1 := by decide
    have h1 : ∀ i, p i ≤ y i ∧ y i ≤ r i + 1 := by
      intro i
      have a := hf.1 i
      have b := hf.2 i
      have c := hc e i
      simp only [Loop.face, Pi.sub_apply] at a b
      omega
    exact ⟨fun i => (h1 i).1, fun i => (h1 i).2⟩
  refine no_trap t hfar {a | ∃ x d, a = mpos x d ∧ In x d} (l.x 0) (l.d 0) ⟨_, _, rfl, Or.inl ?_⟩ ?_
    (Set.Icc p (r + 1)) (Set.finite_Icc _ _) ?_
  · rw [l.wind_left, l.wind_right]
    norm_num
  · rintro a b ⟨x1, d1, h1, hin⟩ ⟨x, d, hne, ha, hb⟩
    have h : In x d := same x x1 d d1 (h1.symm.trans ha) hin
    refine ⟨x, d - 1, hb, ?_⟩
    by_cases h0 : l.wind (Loop.face x (d - 1)) = 0
    swap
    · exact Or.inl h0
    exfalso
    have h' : l.wind (Loop.face x d) ≠ 0 := Or.resolve_right h fun H => H h0
    by_cases hvis : ∃ j, l.x j = x
    · obtain ⟨j, rfl⟩ := hvis
      have on := l.wind_on j d
      have val := l.wind_face j d
      rw [l.wind_right j, zero_add] at val
      rw [h0, sub_zero] at on
      have hout : d ≠ l.d j := fun H => hne (by rw [H, hd])
      rw [if_neg hout] at on
      rw [val] at on h'
      split_ifs at on h' <;> omega
    · have off : ∀ j, l.x j ≠ x := fun j H => hvis ⟨j, H⟩
      rw [l.wind_off x off] at h' h0
      exact h' h0
  · rintro y e ⟨x1, d1, h1, hin⟩
    rcases same y x1 e d1 h1.symm hin with h | h
    · exact box y e h
    · exact box y (e - 1) h

theorem holds : rotorAcyclic := by
  intro q m T k ℓ hc t V grad hfar x hx
  classical
  set f : Z2 → Z2 := fun a => a + step (t a) with hf
  have nz : ∀ e : Fin 4, step e ≠ 0 := by decide
  have moves : ∀ a, f a ≠ a := by
    intro a h
    change a + step (t a) = a at h
    exact nz (t a) (add_left_cancel (h.trans (add_zero a).symm))
  -- a periodic point and its period
  obtain ⟨n0, hn0, hper⟩ : ∃ n, 0 < n ∧ f^[n] x = x := by
    have : ∀ a b, Relation.TransGen (fun a b => b = a + step (t a)) a b → ∃ n, 0 < n ∧ f^[n] a = b := by
      intro a b h
      induction h with
      | single h => exact ⟨1, one_pos, h.symm⟩
      | tail _ h ih =>
        obtain ⟨n, -, e⟩ := ih
        exact ⟨n + 1, Nat.succ_pos n, by rw [Function.iterate_succ_apply', e]; exact h.symm⟩
    exact this x x hx
  have xper : x ∈ Function.periodicPts f := ⟨n0, hn0, hper⟩
  set p := Function.minimalPeriod f x with hp
  have p0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts xper
  -- start at the lowest site, leftmost in its row
  obtain ⟨j, -, hmin⟩ := Finset.exists_min_image (Finset.range p) (fun i => toLex (f^[i] x 1, f^[i] x 0))
    ⟨0, Finset.mem_range.2 p0⟩
  set z := f^[j] x with hz
  have zp : Function.minimalPeriod f z = p := Function.minimalPeriod_apply_iterate xper j
  have low : ∀ i, toLex (z 1, z 0) ≤ toLex (f^[i] z 1, f^[i] z 0) := by
    intro i
    have e : f^[i] z = f^[(i + j) % p] x := by
      rw [hz, ← Function.iterate_add_apply, hp, Function.iterate_mod_minimalPeriod_eq]
    rw [e]
    exact hmin _ (Finset.mem_range.2 (Nat.mod_lt _ p0))
  have p2 : 1 < p := by
    refine lt_of_le_of_ne p0 fun h => moves z ?_
    have := Function.iterate_minimalPeriod (f := f) (x := z)
    rwa [zp, ← h] at this
  by_cases two : p = 2
  · have h2 : f (f z) = z := by
      have := Function.iterate_minimalPeriod (f := f) (x := z)
      rwa [zp, two] at this
    have back : ∀ a b : Fin 4, step a + step b = 0 → b = a + 2 := by decide
    refine two_cycle t hfar z (back _ _ ?_)
    have h3 : z + step (t z) + step (t (z + step (t z))) = z := h2
    rw [add_assoc] at h3
    exact add_left_cancel (h3.trans (add_zero z).symm)
  have p3 : 3 ≤ p := by omega
  have : NeZero p := ⟨p0.ne'⟩
  have : Fact (1 < p) := ⟨p2⟩
  set X : ZMod p → Z2 := fun i => f^[i.val] z with hX
  set D : ZMod p → Fin 4 := fun i => t (X i) with hD
  have modp : ∀ n, f^[n % p] z = f^[n] z := fun n => by
    rw [← zp]
    exact Function.iterate_mod_minimalPeriod_eq
  have next : ∀ i, X (i + 1) = X i + step (D i) := by
    intro i
    have e : f^[(i + 1).val] z = f (f^[i.val] z) := by
      rw [ZMod.val_add, ZMod.val_one, modp, Function.iterate_succ_apply']
    exact e
  have inj : Function.Injective X := by
    intro a b h
    refine ZMod.val_injective p (Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := z) ?_ ?_ h)
    · rw [Set.mem_Iio, zp]
      exact ZMod.val_lt a
    · rw [Set.mem_Iio, zp]
      exact ZMod.val_lt b
  have X0 : X 0 = z := by simp [hX]
  have low' : ∀ i, X 0 1 < X i 1 ∨ X 0 1 = X i 1 ∧ X 0 0 ≤ X i 0 := by
    intro i
    have h := Prod.Lex.toLex_le_toLex.1 (low i.val)
    rw [X0]
    exact h
  have two0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd two_pos this
    omega
  have norev : ∀ i, D (i + 1) ≠ D i + 2 := by
    intro i h
    have back : ∀ d : Fin 4, step d + step (d + 2) = 0 := by decide
    have h1 : X (i + 1 + 1) = X i := by rw [next, next, h, add_assoc, back, add_zero]
    apply two0
    linear_combination inj h1
  -- the turns do not add up to a negative number
  have turns : 0 ≤ ∑ i, turn (D i) (D (i + 1)) := by
    set c : ℂ := (toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hcdef
    set η : Fin 2 → Z2 → ℝ := fun i x => T.E0 k i x + T.al0 ℓ i x + constField c i x with hη
    obtain ⟨P, -, hP⟩ := T.al0_grad ℓ
    have each : ∀ i, (2 - (turn (D i) (D (i + 1)) : ℝ)) / 4
        = (V (X (i + 1)) - V (X i)) + stepVal η (X i) (D i) - (P (X (i + 1)) - P (X i)) := by
      intro i
      have g := grad (X i) (D i)
      rw [← next i] at g
      have e1 : t (X i) = D i := rfl
      have e2 : t (X (i + 1)) = D (i + 1) := rfl
      rw [e1, e2] at g
      unfold halfStep at g
      rw [next i, val_rev, toC_step_add_two, ← next i] at g
      have v : stepVal η (X i) (D i) = stepVal (T.E0 k) (X i) (D i) + (P (X (i + 1)) - P (X i))
          + (c * (starRingEnd ℂ) (toC (step (D i)))).re := by
        rw [hη, stepVal_add (fun a y => T.E0 k a y + T.al0 ℓ a y) (constField c), stepVal_add,
          val_grad P (T.al0 ℓ) hP, val_const, ← next i]
      have a : pdir (D i) (D i) = 0 := by simp [pdir]
      have b : pdir (D i + 2) (D (i + 1)) = -(2 - (turn (D i) (D (i + 1)) : ℝ)) / 4 := by
        have h := congrArg (fun a : ℤ => (a : ℝ)) (val_turn _ _ (norev i))
        push_cast at h
        rw [pdir, h]
      rw [a, b, ← hcdef, map_neg, mul_neg, Complex.neg_re] at g
      rw [v]
      linarith
    have tel : ∀ g : Z2 → ℝ, ∑ i, (g (X (i + 1)) - g (X i)) = 0 := by
      intro g
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun i => g (X i)
    have le : ∑ i, stepVal η (X i) (D i) ≤ ∑ _i : ZMod p, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => val_le η (T.half k ℓ hc) _ _
    have sum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => each i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, tel V, tel P, sub_zero, zero_add, ← Finset.sum_div,
      Finset.sum_sub_distrib] at sum
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at sum le
    have : (0 : ℝ) ≤ ∑ i, (turn (D i) (D (i + 1)) : ℝ) := by linarith
    exact_mod_cast this
  have four : ∀ e : Fin 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide
  have lowy : ∀ i, X 0 1 ≤ X i 1 := fun i => by rcases low' i with h | h <;> omega
  have left : ∀ i, X i 1 = X 0 1 → X 0 0 ≤ X i 0 := fun i h => by rcases low' i with h' | h' <;> omega
  -- the first step goes east or north
  rcases four (D 0) with e | e | e | e
  · exact ccw ⟨p3, X, D, inj, next, lowy, left, e⟩ t hfar fun _ => rfl
  swap
  · have h := next 0
    rw [zero_add, e] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [step] at h0 h1
    have := left 1 h1
    omega
  swap
  · have h := next 0
    rw [zero_add, e] at h
    have h1 := congrFun h 1
    simp [step] at h1
    have := lowy 1
    omega
  -- it goes north: the reversed circuit goes counterclockwise, so the turns add up to `-4`
  exfalso
  have rev : ∀ i, X (-i) = X (-i - 1) + step (D (-i - 1)) := by
    intro i
    rw [← next, sub_add_cancel]
  have last : D (-1) = 2 := by
    have h := rev 0
    rw [neg_zero, zero_sub] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases four (D (-1)) with e' | e' | e' | e'
    · rw [e'] at h0 h1
      simp [step] at h0 h1
      have := left (-1) (by omega)
      omega
    · rw [e'] at h1
      simp [step] at h1
      have := lowy (-1)
      omega
    · exact e'
    · have h2 : X (-1) = X (0 + 1) := by
        rw [next, e]
        rw [e'] at h
        have s : step 1 = -step 3 := by decide
        rw [s, h, add_neg_cancel_right]
      have h3 := inj h2
      exact absurd (show (2 : ZMod p) = 0 by linear_combination (-1 : ZMod p) * h3) two0
  have s2 : ∀ a : Fin 4, step (a + 2) = -step a := by decide
  have inj' : Function.Injective fun i => X (-i) := fun a b h => neg_injective (inj h)
  have next' : ∀ i, X (-(i + 1)) = X (-i) + step (D (-i - 1) + 2) := by
    intro i
    rw [s2, rev i, add_neg_cancel_right, neg_add']
  have east : D (-0 - 1) + 2 = 0 := by
    rw [neg_zero, zero_sub, last]
    decide
  set l : Loop p := ⟨p3, fun i => X (-i), fun i => D (-i - 1) + 2, inj', next',
    fun i => by simpa only [neg_zero] using lowy (-i), fun i h => by
      simpa only [neg_zero] using left (-i) (by simpa only [neg_zero] using h), east⟩ with hl
  have sum := l.sum_turn
  have anti : ∀ a b : Fin 4, a ≠ b + 2 → turn (a + 2) (b + 2) = -turn b a := by decide
  have each : ∀ i : ZMod p, turn (l.d (i - 1)) (l.d i)
      = -turn (D (-i - 1)) (D (-i - 1 + 1)) := by
    intro i
    have e1 : -(i - 1) - 1 = -i := by ring
    have e2 : -i - 1 + 1 = -i := by ring
    show turn (D (-(i - 1) - 1) + 2) (D (-i - 1) + 2) = _
    have h := norev (-i - 1)
    rw [e2] at h
    rw [e1, e2]
    exact anti _ _ h
  rw [Finset.sum_congr rfl fun i _ => each i, Finset.sum_neg_distrib] at sum
  have re : ∑ i : ZMod p, turn (D (-i - 1)) (D (-i - 1 + 1)) = ∑ i, turn (D i) (D (i + 1)) :=
    Fintype.sum_equiv ((Equiv.neg (ZMod p)).trans (Equiv.addRight (-1))) _ _ fun i => by
      simp [sub_eq_add_neg]
  rw [re] at sum
  omega

end X16

theorem rotorAcyclic_holds : rotorAcyclic := X16.holds

end FinalRotors

#print axioms FinalRotors.rotorAcyclic_holds
