/-
`rowT1`: the winding function of a simple closed nearest-neighbour path, on faces.
The path is rotated, and reversed if necessary, to a `Loop` of the aligned rotor library, whose
winding number has the properties asked for.
-/
import FinalRotorPaths.RowsCardinal
import AlignedRotor.Outer

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

private theorem winding_two_ne_zero {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod m) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd two_pos this
  omega

private theorem winding_step_inj : ∀ d e : Fin 4, step d = step e → d = e := by decide

/-- The path, started at its leftmost lowest vertex going east. -/
private theorem winding_loop {m : ℕ} [NeZero m] (p : ZMod m → Z2) (hm : 3 ≤ m)
    (hinj : Function.Injective p) (hadj : ∀ k, (zd 2).Adj (p k) (p (k + 1))) :
    ∃ l : Loop m, (∀ k, ∃ j, l.x j = p k) ∧ (∀ k, ∃ j, l.x k = p j) ∧
      ∀ a b, PathEdge l.x a b ↔ PathEdge p a b := by
  have hstep : ∀ k, ∃ d : Fin 4, p (k + 1) = p k + step d := fun k => Outer.exists_step_of_adj (hadj k)
  obtain ⟨k₀, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun k : ZMod m => toLex (p k 1, p k 0)) Finset.univ_nonempty
  have hlow : ∀ k, p k₀ 1 < p k 1 ∨ p k₀ 1 = p k 1 ∧ p k₀ 0 ≤ p k 0 := fun k =>
    Prod.Lex.toLex_le_toLex.1 (hmin k (Finset.mem_univ k))
  -- a neighbour of the leftmost lowest vertex lies to its east or north
  have hnb : ∀ (k : ZMod m) (d : Fin 4), p k = p k₀ + step d → d = 0 ∨ d = 1 := by
    intro k d h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have hk := hlow k
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp [step] at h0 h1
      omega
    · simp [step] at h0 h1
      omega
  -- a renumbering of the path which starts at that vertex and goes east
  have key : ∃ σ : ZMod m ≃ ZMod m, σ 0 = k₀ ∧ p (σ 1) = p k₀ + step 0 ∧
      (∀ k, ∃ d : Fin 4, p (σ (k + 1)) = p (σ k) + step d) ∧
      ∀ a b, PathEdge (fun k => p (σ k)) a b ↔ PathEdge p a b := by
    obtain ⟨d₁, h₁⟩ := hstep k₀
    obtain ⟨d₂, h₂⟩ := hstep (k₀ - 1)
    rw [sub_add_cancel] at h₂
    have h₂' : p (k₀ - 1) = p k₀ + step (d₂ + 2) := by
      rw [step_add_two', h₂, add_neg_cancel_right]
    have hd₁ := hnb _ _ h₁
    have hd₂ := hnb _ _ h₂'
    have hne : d₁ ≠ d₂ + 2 := by
      intro h
      have h3 := hinj (show p (k₀ + 1) = p (k₀ - 1) by rw [h₁, h₂', h])
      exact winding_two_ne_zero hm (by linear_combination h3)
    have hone : d₁ = 0 ∨ d₂ + 2 = 0 := by
      rcases hd₁ with h | h
      · exact Or.inl h
      · rcases hd₂ with h' | h'
        · exact Or.inr h'
        · exact absurd (h.trans h'.symm) hne
    rcases hone with h | h
    · refine ⟨Equiv.addLeft k₀, by simp, by simpa [h] using h₁, fun k => ?_, fun a b => ?_⟩
      · have := hstep (k₀ + k)
        rwa [add_assoc] at this
      · constructor
        · rintro ⟨k, hk⟩
          refine ⟨k₀ + k, ?_⟩
          simpa only [Equiv.coe_addLeft, add_assoc] using hk
        · rintro ⟨k, hk⟩
          refine ⟨k - k₀, ?_⟩
          simpa only [Equiv.coe_addLeft, show k₀ + (k - k₀) = k by abel,
            show k₀ + (k - k₀ + 1) = k + 1 by abel] using hk
    · refine ⟨Equiv.subLeft k₀, by simp, ?_, fun k => ?_, fun a b => ?_⟩
      · simpa [h] using h₂'
      · obtain ⟨d, hd⟩ := hstep (k₀ - (k + 1))
        rw [show k₀ - (k + 1) + 1 = k₀ - k by abel] at hd
        refine ⟨d + 2, ?_⟩
        simp only [Equiv.subLeft_apply]
        rw [step_add_two', hd, add_neg_cancel_right]
      · constructor
        · rintro ⟨k, hk⟩
          refine ⟨k₀ - (k + 1), ?_⟩
          rw [show k₀ - (k + 1) + 1 = k₀ - k by abel]
          simp only [Equiv.subLeft_apply] at hk
          tauto
        · rintro ⟨k, hk⟩
          refine ⟨k₀ - (k + 1), ?_⟩
          simp only [Equiv.subLeft_apply]
          rw [show k₀ - (k₀ - (k + 1)) = k + 1 by abel,
            show k₀ - (k₀ - (k + 1) + 1) = k by abel]
          tauto
  obtain ⟨σ, hσ0, hσ1, hσ, hE⟩ := key
  choose d hd using hσ
  have heast : d 0 = 0 := by
    refine winding_step_inj _ _ (add_left_cancel (a := p (σ 0)) ?_)
    rw [← hd 0, zero_add, hσ1, hσ0]
  let l : Loop m :=
    { three := hm
      x := fun k => p (σ k)
      d := d
      inj := hinj.comp σ.injective
      next := hd
      low := fun k => by
        show p (σ 0) 1 ≤ p (σ k) 1
        rw [hσ0]
        have := hlow (σ k)
        omega
      left := fun k => by
        show p (σ k) 1 = p (σ 0) 1 → p (σ 0) 0 ≤ p (σ k) 0
        rw [hσ0]
        have := hlow (σ k)
        omega
      east := heast }
  refine ⟨l, fun k => ⟨σ.symm k, ?_⟩, fun k => ⟨σ k, rfl⟩, hE⟩
  show p (σ (σ.symm k)) = p k
  rw [σ.apply_symm_apply]

/-- The signed number of steps of the loop along an edge is not zero exactly when the loop uses the
edge. -/
private theorem winding_edge {m : ℕ} [NeZero m] (l : Loop m) (a : Z2) (e : Fin 4) :
    (∑ k, ((if l.d k = e ∧ l.x k = a then 1 else 0)
        - (if l.d k = e + 2 ∧ l.x k = a + step e then (1 : ℤ) else 0))) ≠ 0
      ↔ PathEdge l.x a (a + step e) := by
  have h2 := winding_two_ne_zero l.three
  have hback : a + step e + step (e + 2) = a := by
    rw [step_add_two', add_neg_cancel_right]
  have hne : a ≠ a + step e := by
    intro h
    have h' : step e = 0 := by simpa using h.symm
    exact (by decide : ∀ e : Fin 4, step e ≠ 0) e h'
  -- a step along the edge from `a`, or back to `a`
  have fwd : ∀ k, l.d k = e ∧ l.x k = a → l.x (k + 1) = a + step e := fun k h => by
    rw [l.next, h.1, h.2]
  have bwd : ∀ k, l.d k = e + 2 ∧ l.x k = a + step e → l.x (k + 1) = a := fun k h => by
    rw [l.next, h.1, h.2, hback]
  have cross : ∀ j k, l.d j = e ∧ l.x j = a → ¬ (l.d k = e + 2 ∧ l.x k = a + step e) := by
    intro j k hj hk
    have hkj : j + 1 = k := l.inj ((fwd j hj).trans hk.2.symm)
    have hjk : k + 1 = j := l.inj ((bwd k hk).trans hj.2.symm)
    exact h2 (by linear_combination hkj + hjk)
  have edge : PathEdge l.x a (a + step e) ↔
      ∃ k, (l.d k = e ∧ l.x k = a) ∨ (l.d k = e + 2 ∧ l.x k = a + step e) := by
    constructor
    · rintro ⟨k, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · refine ⟨k, Or.inl ⟨winding_step_inj _ _ (add_left_cancel (a := a) ?_), h⟩⟩
        rw [← h', l.next, h]
      · refine ⟨k, Or.inr ⟨winding_step_inj _ _ (add_left_cancel (a := a + step e) ?_), h⟩⟩
        rw [hback, ← h, ← l.next]
        exact h'
    · rintro ⟨k, h | h⟩
      · exact ⟨k, Or.inl ⟨h.2, fwd k h⟩⟩
      · exact ⟨k, Or.inr ⟨h.2, bwd k h⟩⟩
  rw [edge]
  constructor
  · intro h
    by_contra hc
    refine h (Finset.sum_eq_zero fun k _ => ?_)
    rw [if_neg fun h' => hc ⟨k, Or.inl h'⟩, if_neg fun h' => hc ⟨k, Or.inr h'⟩, sub_zero]
  · rintro ⟨k, hk | hk⟩
    · rw [Finset.sum_eq_single k]
      · rw [if_pos hk, if_neg (cross k k hk)]
        decide
      · intro j _ hj
        rw [if_neg fun h' => hj (l.inj (h'.2.trans hk.2.symm)),
          if_neg (cross k j hk), sub_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single k]
      · rw [if_neg (fun h' => cross k k h' hk), if_pos hk]
        decide
      · intro j _ hj
        rw [if_neg (fun h' => cross j k h' hk),
          if_neg fun h' => hj (l.inj (h'.2.trans hk.2.symm)), sub_zero]
      · exact fun h => absurd (Finset.mem_univ _) h

/-- **T1.** -/
theorem rowT1_holds : rowT1 := by
  intro m _ p hm hinj hadj
  obtain ⟨l, hpx, hxp, hE⟩ := winding_loop p hm hinj hadj
  have all : ∀ P : Z2 → Prop, (∀ k, P (p k)) → ∀ k, P (l.x k) := by
    intro P h k
    obtain ⟨j, hj⟩ := hxp k
    rw [hj]
    exact h j
  have y1 : ∀ k, l.x (k + 1) 1 = l.x k 1 + step (l.d k) 1 := fun k => by
    rw [l.next, Pi.add_apply]
  refine ⟨l.wind, fun v hv q => ?_, fun f => ?_, fun f => ?_, fun f h => ?_, fun f h => ?_,
    fun f h => ?_, fun f h => ?_⟩
  · refine l.wind_off v (fun k hk => ?_) q
    obtain ⟨j, hj⟩ := hxp k
    exact hv ⟨j, hj.symm.trans hk⟩
  · rw [← hE, ← winding_edge, show (1 : Fin 4) + 2 = 3 by decide, ← l.wind_horizontal, sub_ne_zero,
      ne_comm]
  · rw [← hE, ← winding_edge, show (0 : Fin 4) + 2 = 2 by decide]
    have h := l.wind_vertical (f + step 1)
    rw [add_sub_cancel_right] at h
    rw [← h, sub_ne_zero]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hk := all (fun v => v 0 ≤ f 0) h k
    unfold Loop.wt
    rw [if_neg (by omega), if_neg (by omega), sub_zero]
  · have hw : ∀ k, Loop.wt f (l.x k) (l.d k)
        = (if f 1 < (l.x k + step (l.d k)) 1 then 1 else 0) - (if f 1 < l.x k 1 then 1 else 0) :=
      fun k => Loop.wt_height _ _ _ (all (fun v => f 0 < v 0) h k)
    unfold Loop.wind
    rw [Finset.sum_congr rfl fun k _ => hw k]
    exact l.sum_shift_sub fun y => if f 1 < y 1 then 1 else 0
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hk := all (fun v => v 1 ≤ f 1) h k
    have hk' := all (fun v => v 1 ≤ f 1) h (k + 1)
    have hy := y1 k
    unfold Loop.wt
    rw [if_neg, if_neg (by omega), sub_zero]
    rintro ⟨h1, h2, -⟩
    rw [h1, show step 1 1 = 1 by decide] at hy
    omega
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hk := all (fun v => f 1 < v 1) h k
    have hk' := all (fun v => f 1 < v 1) h (k + 1)
    have hy := y1 k
    unfold Loop.wt
    rw [if_neg (by omega), if_neg, sub_zero]
    rintro ⟨h1, h2, -⟩
    rw [h1, show step 3 1 = -1 by decide] at hy
    omega

#print axioms rowT1_holds

end FinalRotors
