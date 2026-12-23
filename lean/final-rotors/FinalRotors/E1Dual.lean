/-
Symmetry in final rotors: there is no directed circuit on the dual lattice in a
difference of rotated gradients.
-/
import FinalRotors.E1b
import FinalRotors.J1Aux

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace E1Dual

/-- A dual step from a face of the box reads one primal edge of the box, up to a sign. -/
lemma dual_edge {B : Set Z2} {f : Z2} (hf : f ∈ facesIn B) (d : Fin 4) :
    ∃ (i : Fin 2) (x : Z2) (s : ℤ), x ∈ B ∧ x + unitStep i ∈ B ∧ (s = 1 ∨ s = -1) ∧
      ∀ F : Fin 2 → Z2 → ℝ, stepVal (dualRot F) f d = (s : ℝ) * F i x := by
  obtain ⟨h00, h10, h01, h11⟩ := hf
  fin_cases d
  · refine ⟨1, f + unitStep 0, -1, h10, h11, Or.inr rfl, fun F => ?_⟩
    simp [stepVal, dualRot]
  · refine ⟨0, f + unitStep 1, 1, h01, ?_, Or.inl rfl, fun F => ?_⟩
    · rwa [add_right_comm]
    · simp [stepVal, dualRot]
  · refine ⟨1, f, 1, h00, h01, Or.inl rfl, fun F => ?_⟩
    simp [stepVal, dualRot]
  · refine ⟨0, f, -1, h00, h10, Or.inr rfl, fun F => ?_⟩
    simp [stepVal, dualRot]

/-- The point of the plane with coordinates `a`, `b`. -/
private def pt (a b : ℤ) : Z2 := ![a, b]

private lemma pt_add0 (a b : ℤ) : pt a b + unitStep 0 = pt (a + 1) b := by
  funext i; fin_cases i <;> simp [pt, unitStep]

private lemma pt_add1 (a b : ℤ) : pt a b + unitStep 1 = pt a (b + 1) := by
  funext i; fin_cases i <;> simp [pt, unitStep]

private lemma pt_eta (x : Z2) : pt (x 0) (x 1) = x := by
  funext i; fin_cases i <;> simp [pt]

private lemma pt_mem {p p' : Z2} {a b : ℤ} :
    pt a b ∈ Set.Icc p p' ↔ (p 0 ≤ a ∧ a ≤ p' 0) ∧ (p 1 ≤ b ∧ b ≤ p' 1) := by
  simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, pt, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  tauto

private lemma face_pt {p p' : Z2} {a b : ℤ} :
    pt a b ∈ facesIn (Set.Icc p p') ↔ (p 0 ≤ a ∧ a + 1 ≤ p' 0) ∧ (p 1 ≤ b ∧ b + 1 ≤ p' 1) := by
  simp only [facesIn, Set.mem_setOf_eq, pt_add0, pt_add1, pt_mem]
  omega

private lemma sum_Ico_step (g : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ t ∈ Finset.Ico a (b + 1), g t = (∑ t ∈ Finset.Ico a b, g t) + g b := by
  have e : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  rw [e, Finset.sum_insert (by simp), add_comm]

private lemma sum_Ico_tele (g : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (g (t + 1) - g t) = g b - g a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ n hn ih => rw [sum_Ico_step _ hn, ih]; ring

/-- A solenoidal field has a rotated field which is a gradient on the faces of the box. -/
lemma dual_grad (p p' : Z2) (D : Fin 2 → Z2 → ℝ) (hD : ∀ v ∈ Set.Icc p p', divg D v = 0) :
    ∃ H : Z2 → ℝ, ∀ f d, f ∈ facesIn (Set.Icc p p') → f + step d ∈ facesIn (Set.Icc p p') →
      stepVal (dualRot D) f d = H (f + step d) - H f := by
  set P : ℤ → ℤ → ℝ := fun a b => dualRot D 0 (pt a b) with hP
  set Q : ℤ → ℤ → ℝ := fun a b => dualRot D 1 (pt a b) with hQ
  set h : ℤ → ℤ → ℝ := fun a b =>
    (∑ t ∈ Finset.Ico (p 0) a, P t (p 1)) + ∑ s ∈ Finset.Ico (p 1) b, Q a s with hh
  have curl : ∀ a b : ℤ, p 0 ≤ a → a + 2 ≤ p' 0 → p 1 ≤ b → b + 2 ≤ p' 1 →
      Q (a + 1) b - Q a b = P a (b + 1) - P a b := by
    intro a b ha ha' hb hb'
    have hv := hD (pt (a + 1) (b + 1)) (pt_mem.2 (by omega))
    have s0 : pt (a + 1) (b + 1) - unitStep 0 = pt a (b + 1) := by
      rw [← pt_add0, add_sub_cancel_right]
    have s1 : pt (a + 1) (b + 1) - unitStep 1 = pt (a + 1) b := by
      rw [← pt_add1, add_sub_cancel_right]
    simp only [divg, Fin.sum_univ_two, s0, s1] at hv
    simp only [hP, hQ, dualRot, pt_add0, pt_add1, if_true, one_ne_zero, if_false]
    linarith
  have hup : ∀ a b : ℤ, p 1 ≤ b → h a (b + 1) - h a b = Q a b := by
    intro a b hb
    simp only [hh]
    rw [sum_Ico_step _ hb]; ring
  have hright : ∀ a b : ℤ, p 0 ≤ a → a + 2 ≤ p' 0 → p 1 ≤ b → b + 1 ≤ p' 1 →
      h (a + 1) b - h a b = P a b := by
    intro a b ha ha' hb hb'
    have e : ∑ s ∈ Finset.Ico (p 1) b, (Q (a + 1) s - Q a s) = P a b - P a (p 1) := by
      rw [← sum_Ico_tele (P a) hb]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      exact curl a s ha ha' hs.1 (by omega)
    rw [Finset.sum_sub_distrib] at e
    simp only [hh]
    rw [sum_Ico_step _ ha]; linarith
  refine ⟨fun x => h (x 0) (x 1), fun f d hf hg => ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ a b, f = pt a b := ⟨f 0, f 1, (pt_eta f).symm⟩
  rw [face_pt] at hf
  have v : ∀ a b : ℤ, (fun x : Z2 => h (x 0) (x 1)) (pt a b) = h a b := fun a b => rfl
  fin_cases d
  · have e : pt a b + step 0 = pt (a + 1) b := by rw [step0_eq, pt_add0]
    change pt a b + step 0 ∈ _ at hg
    change dualRot D 0 (pt a b) = _
    change _ = (fun x : Z2 => h (x 0) (x 1)) (pt a b + step 0) - _
    rw [e, face_pt] at hg
    rw [e, v, v, hright a b hf.1.1 (by omega) hf.2.1 hf.2.2]
  · have e : pt a b + step 1 = pt a (b + 1) := by rw [step1_eq, pt_add1]
    change dualRot D 1 (pt a b) = _
    change _ = (fun x : Z2 => h (x 0) (x 1)) (pt a b + step 1) - _
    rw [e, v, v, hup a b hf.2.1]
  · have e : pt a b + step 2 = pt (a - 1) b := by
      rw [step2_eq, ← sub_eq_add_neg, sub_eq_iff_eq_add, pt_add0, sub_add_cancel]
    have e' : pt a b - unitStep 0 = pt (a - 1) b := by
      rw [sub_eq_iff_eq_add, pt_add0, sub_add_cancel]
    change pt a b + step 2 ∈ _ at hg
    change -dualRot D 0 (pt a b - unitStep 0) = _
    change _ = (fun x : Z2 => h (x 0) (x 1)) (pt a b + step 2) - _
    rw [e, face_pt] at hg
    have k := hright (a - 1) b hg.1.1 (by omega) hf.2.1 hf.2.2
    rw [sub_add_cancel] at k
    rw [e, e', v, v]
    change -P (a - 1) b = _
    linarith
  · have e : pt a b + step 3 = pt a (b - 1) := by
      rw [step3_eq, ← sub_eq_add_neg, sub_eq_iff_eq_add, pt_add1, sub_add_cancel]
    have e' : pt a b - unitStep 1 = pt a (b - 1) := by
      rw [sub_eq_iff_eq_add, pt_add1, sub_add_cancel]
    change pt a b + step 3 ∈ _ at hg
    change -dualRot D 1 (pt a b - unitStep 1) = _
    change _ = (fun x : Z2 => h (x 0) (x 1)) (pt a b + step 3) - _
    rw [e, face_pt] at hg
    have k := hup a (b - 1) hg.2.1
    rw [sub_add_cancel] at k
    rw [e, e', v, v]
    change -Q a (b - 1) = _
    linarith

end E1Dual

open E1Dual

theorem e1_dual_holds : e1_dual := by
  intro p p' E1 E2 η1 η2 hdiv hedge h1 h2 ⟨n, l, hl, hsign⟩
  have h3 := l.three
  have : NeZero n := ⟨by omega⟩
  set D : Fin 2 → Z2 → ℝ := fun i x => E1 i x - E2 i x with hD
  obtain ⟨H, hH⟩ := dual_grad p p' D hdiv
  set a : ZMod n → ℝ := fun k => stepVal (dualRot η1) (l.x k) (l.d k) with ha
  set b : ZMod n → ℝ := fun k => stepVal (dualRot η2) (l.x k) (l.d k) with hb
  set G : Fin 2 → Z2 → ℝ := fun i x => (η1 i x - E1 i x) - (η2 i x - E2 i x) with hG
  set F : ZMod n → ℝ := fun k => stepVal (dualRot G) (l.x k) (l.d k) with hF
  have key : ∀ k, (a k = 1 / 2 ∨ a k = -(1 / 2)) ∧ (b k = 1 / 2 ∨ b k = -(1 / 2)) ∧
      (∃ m : ℤ, F k = m) ∧ F k = a k - b k - stepVal (dualRot D) (l.x k) (l.d k) := by
    intro k
    obtain ⟨i, x, s, hx, hx', hs, hval⟩ := dual_edge (hl k) (l.d k)
    obtain ⟨⟨m, hm⟩, e1, e2⟩ := hedge i x hx hx'
    have va : a k = (s : ℝ) * η1 i x := hval η1
    have vb : b k = (s : ℝ) * η2 i x := hval η2
    have vF : F k = (s : ℝ) * ((η1 i x - E1 i x) - (η2 i x - E2 i x)) := hval _
    have vD : stepVal (dualRot D) (l.x k) (l.d k) = (s : ℝ) * (E1 i x - E2 i x) := hval D
    have pm : ∀ y : ℝ, y = 1 / 2 ∨ y = -(1 / 2) →
        (s : ℝ) * y = 1 / 2 ∨ (s : ℝ) * y = -(1 / 2) := by
      intro y hy
      rcases hs with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    have int : ∃ q : ℤ, η1 i x - η2 i x = q := by
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2]
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    obtain ⟨q, hq⟩ := int
    refine ⟨va ▸ pm _ e1, vb ▸ pm _ e2, ⟨s * (q - m), ?_⟩, ?_⟩
    · rw [vF]; push_cast; rw [← hq, ← hm]; ring
    · rw [va, vb, vF, vD]; ring
  have closed : ∑ k, stepVal (dualRot D) (l.x k) (l.d k) = 0 := by
    have e : ∀ k, stepVal (dualRot D) (l.x k) (l.d k) = H (l.x (k + 1)) - H (l.x k) := by
      intro k
      rw [l.next k]
      exact hH _ _ (hl k) (l.next k ▸ hl (k + 1))
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun k => H (l.x k))
  have total : ∑ k, F k = ∑ k, (a k - b k) := by
    rw [Finset.sum_congr rfl fun k _ => (key k).2.2.2, Finset.sum_sub_distrib, closed, sub_zero]
  rcases hsign with hpos | hneg
  · have one : ∀ k, 1 ≤ F k := by
      intro k
      obtain ⟨m, hm⟩ := (key k).2.2.1
      have : (0 : ℝ) < m := hm ▸ hpos k
      have : 0 < m := by exact_mod_cast this
      rw [hm]; exact_mod_cast this
    have le : ∀ k, a k - b k ≤ 1 := by
      intro k
      rcases (key k).1 with x | x <;> rcases (key k).2.1 with y | y <;> rw [x, y] <;> norm_num
    have ge : ∑ _k : ZMod n, (1 : ℝ) ≤ ∑ k, (a k - b k) :=
      total ▸ Finset.sum_le_sum fun k _ => one k
    have eq := (Finset.sum_eq_sum_iff_of_le fun k _ => le k).1
      (le_antisymm (Finset.sum_le_sum fun k _ => le k) ge)
    refine h2 ⟨n, l, hl, fun k => ?_⟩
    have e := eq k (Finset.mem_univ _)
    change b k < 0
    rcases (key k).1 with x | x <;> rcases (key k).2.1 with y | y <;> rw [x, y] at e <;>
      rw [y] <;> norm_num at e <;> norm_num
  · have one : ∀ k, F k ≤ -1 := by
      intro k
      obtain ⟨m, hm⟩ := (key k).2.2.1
      have : (m : ℝ) < 0 := hm ▸ hneg k
      have : m < 0 := by exact_mod_cast this
      have : m ≤ -1 := by omega
      rw [hm]; exact_mod_cast this
    have ge : ∀ k, -1 ≤ a k - b k := by
      intro k
      rcases (key k).1 with x | x <;> rcases (key k).2.1 with y | y <;> rw [x, y] <;> norm_num
    have le : ∑ k, (a k - b k) ≤ ∑ _k : ZMod n, (-1 : ℝ) :=
      total ▸ Finset.sum_le_sum fun k _ => one k
    have eq := (Finset.sum_eq_sum_iff_of_le fun k _ => ge k).1
      (le_antisymm (Finset.sum_le_sum fun k _ => ge k) le)
    refine h1 ⟨n, l, hl, fun k => ?_⟩
    have e := eq k (Finset.mem_univ _)
    change a k < 0
    rcases (key k).1 with x | x <;> rcases (key k).2.1 with y | y <;> rw [x, y] at e <;>
      rw [x] <;> norm_num at e <;> norm_num

end FinalRotors

#print axioms FinalRotors.e1_dual_holds
