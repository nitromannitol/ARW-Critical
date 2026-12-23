/-
A divergence-free integer field with the sign of `A` on its support gives a cycle along which `A` keeps its sign.
-/
import FinalRotors.J2Walk
import AlignedRotor.Circuit

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit FinalRotors.J2W

theorem positiveCirculation_holds : positiveCirculation := by
  intro p q F A supp hdiv hne hpos
  classical
  set p' : Z2 := p - (unitStep 0 + unitStep 1) with hp'
  set q' : Z2 := q + (unitStep 0 + unitStep 1) with hq'
  have one : ∀ i : Fin 2, (unitStep 0 + unitStep 1 : Z2) i = 1 := by decide
  have inbox : ∀ x, x ∈ Set.Icc p q → x ∈ inner p' q' := by
    intro x hx i
    have a : p i ≤ x i := hx.1 i
    have b : x i ≤ q i := hx.2 i
    have o := one i
    simp only [Pi.add_apply] at o
    rw [hp', hq']
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  have ce : ∀ v d, Circuit.edgeOf v d = ((edgeOf v d).2, (edgeOf v d).1) := by
    intro v d
    rw [edgeOf_form]
    have : ∀ d : Fin 4, (![0, 1, 0, 1] : Fin 4 → Fin 2) d = if d = 0 ∨ d = 2 then 0 else 1 := by decide
    unfold Circuit.edgeOf
    rw [this]
  have cs : ∀ d, sgn d = sg d := by unfold sgn sg; decide
  have val : ∀ v d, sgn d * F (Circuit.edgeOf v d).1 (Circuit.edgeOf v d).2 = flowZ F v d := by
    intro v d
    rw [flowZ_eq, ce, cs]
  have ends : ∀ v d, flowZ F v d ≠ 0 → v ∈ Set.Icc p q ∧ v + step d ∈ Set.Icc p q := by
    intro v d h
    rw [flowZ_eq] at h
    have h' := supp _ _ (right_ne_zero_of_mul h)
    have e : ∀ d : Fin 4, (d = 0 → step d = unitStep 0) ∧ (d = 1 → step d = unitStep 1) ∧
        (d = 2 → step d = -unitStep 0) ∧ (d = 3 → step d = -unitStep 1) := by decide
    have four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases four d with c | c | c | c
    · rw [(e d).1 c]; subst c; exact h'
    · rw [(e d).2.1 c]; subst c; exact h'
    · subst c
      rw [(e 2).2.2.1 rfl, ← sub_eq_add_neg]
      have a : edgeOf v 2 = (v - unitStep 0, 0) := rfl
      rw [a] at h'
      exact ⟨by simpa using h'.2, h'.1⟩
    · subst c
      rw [(e 3).2.2.2 rfl, ← sub_eq_add_neg]
      have a : edgeOf v 3 = (v - unitStep 1, 1) := rfl
      rw [a] at h'
      exact ⟨by simpa using h'.2, h'.1⟩
  have posA : ∀ v d, 0 < flowZ F v d → 0 < flowZ A v d := by
    intro v d h
    rw [flowZ_eq] at h ⊢
    have m := hpos _ _ (right_ne_zero_of_mul h.ne')
    rcases sg_abs d with c | c <;> rw [c] at h ⊢
    · rw [one_mul] at h ⊢
      exact pos_of_mul_pos_right m h.le
    · rw [neg_one_mul] at h ⊢
      rw [neg_pos] at h ⊢
      exact neg_of_mul_pos_right m h.le
  have out0 : ∀ w ∈ inner p' q', Circuit.out p' q' F w = 0 := by
    intro w hw
    have h := Circuit.out_inner F hw
    have d4 := hdiv w
    rw [Fin.sum_univ_four] at d4
    have e : (divg (fun i y => (F i y : ℝ)) w)
        = ((flowZ F w 0 + flowZ F w 1 + flowZ F w 2 + flowZ F w 3 : ℤ) : ℝ) := by
      unfold divg
      rw [Fin.sum_univ_two]
      simp only [flowZ, Fin.isValue, if_true, one_ne_zero, if_false, show (2 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
        show (3 : Fin 4) ≠ 2 by decide]
      push_cast; ring
    rw [e, d4, Int.cast_zero] at h
    exact_mod_cast h
  have nonempty : ∃ v d, Circuit.Pos p' q' F v d := by
    obtain ⟨i, x, h⟩ := hne
    have hx := supp i x h
    have big : ∀ y ∈ Set.Icc p q, y ∈ Set.Icc p' q' := fun y hy =>
      ⟨fun j => (inbox y hy j).1.le, fun j => (inbox y hy j).2.le⟩
    have key : ∀ v d, 0 < flowZ F v d → Circuit.Pos p' q' F v d := by
      intro v d hv
      have := ends v d hv.ne'
      exact ⟨big _ this.1, big _ this.2, by rw [val]; exact hv⟩
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases lt_or_gt_of_ne h with c | c
    · rcases two i with rfl | rfl
      · refine ⟨x + unitStep 0, 2, key _ _ ?_⟩
        have : flowZ F (x + unitStep 0) 2 = -F 0 (x + unitStep 0 - unitStep 0) := rfl
        rw [this, add_sub_cancel_right]; omega
      · refine ⟨x + unitStep 1, 3, key _ _ ?_⟩
        have : flowZ F (x + unitStep 1) 3 = -F 1 (x + unitStep 1 - unitStep 1) := rfl
        rw [this, add_sub_cancel_right]; omega
    · rcases two i with rfl | rfl
      · exact ⟨x, 0, key _ _ c⟩
      · exact ⟨x, 1, key _ _ c⟩
  obtain ⟨m, x, d, m1, walk, shape⟩ := Circuit.exists_walk out0 nonempty
  have fpos : ∀ k < m, 0 < flowZ F (x k) (d k) := fun k hk => by
    have := (walk k hk).1.2.2
    rwa [val] at this
  rcases shape with ⟨closed, three, inj⟩ | ⟨-, ⟨-, rim⟩, -⟩
  swap
  · exact absurd (inbox _ (ends _ _ (fpos 0 (by omega)).ne').1) rim
  have : NeZero m := ⟨by omega⟩
  set X : ZMod m → Z2 := fun k => x k.val with hX
  set D : ZMod m → Fin 4 := fun k => d k.val with hD
  have Xinj : Function.Injective X := fun a b h =>
    ZMod.val_injective m (inj (Set.mem_Iio.2 (ZMod.val_lt a)) (Set.mem_Iio.2 (ZMod.val_lt b)) h)
  have Xnext : ∀ k, X (k + 1) = X k + step (D k) := by
    intro k
    have hk := ZMod.val_lt k
    have : Fact (1 < m) := ⟨by omega⟩
    have s := (walk k.val hk).2
    have v1 : (k + 1).val = if k.val + 1 < m then k.val + 1 else 0 := by
      rw [ZMod.val_add, ZMod.val_one]
      split_ifs with c
      · exact Nat.mod_eq_of_lt c
      · rw [show k.val + 1 = m by omega, Nat.mod_self]
    simp only [hX, hD, v1]
    split_ifs with c
    · exact s
    · rw [← s, show k.val + 1 = m by omega, closed]
  have Xpos : ∀ k, 0 < flowZ F (X k) (D k) := fun k => fpos _ (ZMod.val_lt k)
  have Xbox : ∀ k, X k ∈ Set.Icc p q := fun k => (ends _ _ (Xpos k).ne').1
  obtain ⟨k0, ⟨l, lx, ld⟩ | ⟨l, lx, ld⟩⟩ := loop_of_closed three X D Xinj Xnext
  · refine ⟨m, l, fun i => by rw [lx]; exact Xbox _, Or.inl fun i => ?_⟩
    rw [lx, ld]
    exact posA _ _ (Xpos _)
  · refine ⟨m, l, fun i => by rw [lx]; exact Xbox _, Or.inr fun i => ?_⟩
    rw [lx, ld]
    have nx := Xnext (k0 - i - 1)
    rw [sub_add_cancel] at nx
    have rev : ∀ y e, flowZ A (y + step e) (e + 2) = -flowZ A y e := by
      intro y e
      rw [flowZ_eq, flowZ_eq, edgeOf_rev, sg_add_two, neg_mul]
    rw [nx, rev, neg_neg_iff_pos]
    exact posA _ _ (Xpos _)

end FinalRotors

#print axioms FinalRotors.positiveCirculation_holds
