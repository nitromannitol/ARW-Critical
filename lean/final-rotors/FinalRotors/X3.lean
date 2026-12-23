/-
Arrows without cycle in a disk, continued outside it by arrows that point away from the centre, have no cycle
in the plane.
-/
import FinalRotors.X1

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X3

theorem norm_sq_toC_sub (x : Z2) (z : ℂ) : ‖toC x - z‖ ^ 2 = ((x 0 : ℝ) - z.re) ^ 2 + ((x 1 : ℝ) - z.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [toC, pow_two]

/-- A step away from `z` goes farther from `z`. -/
theorem farther (z : ℂ) (x : Z2) : ‖toC x - z‖ < ‖toC (x + step (awayDir z x)) - z‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [norm_sq_toC_sub, norm_sq_toC_sub]
  unfold awayDir
  split_ifs with h h1 h2
  · have e0 : (x + step 0) 0 = x 0 + 1 := by simp [step]
    have e1 : (x + step 0) 1 = x 1 := by simp [step]
    rw [e0, e1]
    push_cast
    nlinarith
  · have e0 : (x + step 2) 0 = x 0 - 1 := by simp [step, sub_eq_add_neg]
    have e1 : (x + step 2) 1 = x 1 := by simp [step]
    rw [e0, e1]
    push_cast
    nlinarith
  · have e0 : (x + step 1) 0 = x 0 := by simp [step]
    have e1 : (x + step 1) 1 = x 1 + 1 := by simp [step]
    rw [e0, e1]
    push_cast
    nlinarith
  · have e0 : (x + step 3) 0 = x 0 := by simp [step]
    have e1 : (x + step 3) 1 = x 1 - 1 := by simp [step, sub_eq_add_neg]
    rw [e0, e1]
    push_cast
    nlinarith

theorem top_out (z : ℂ) (R : ℝ) (u : Z2 → ℤ) (x : Z2) (h : ¬‖toC x - z‖ ≤ R) :
    topSite (extendAway z R u) x = x + step (awayDir z x) := by
  have hd : ∀ d : Fin 4, topDir ((![1, 0, 3, 2] : Fin 4 → ℤ) d) = d := by decide
  have e : extendAway z R u x = (![1, 0, 3, 2] : Fin 4 → ℤ) (awayDir z x) := if_neg h
  rw [topSite, e, hd]

theorem top_in (z : ℂ) (R : ℝ) (u : Z2 → ℤ) (x : Z2) (h : ‖toC x - z‖ ≤ R) :
    topSite (extendAway z R u) x = topSite u x := by
  have e : extendAway z R u x = u x := if_pos h
  rw [topSite, topSite, e]

end X3

open X3 in
/-- The extended arrows have no cycle in the plane. -/
theorem extendAway_acyclic_holds : extendAway_acyclic := by
  intro u z R hac x hx
  -- outside the disk a path goes farther from `z`, and a path that ends in the disk has stayed in it
  have key : ∀ a b, Relation.TransGen
      (fun a b => a ∈ Set.univ ∧ b ∈ Set.univ ∧ b = topSite (extendAway z R u) a) a b →
      (¬‖toC a - z‖ ≤ R → ¬‖toC b - z‖ ≤ R ∧ ‖toC a - z‖ < ‖toC b - z‖) ∧
      (‖toC b - z‖ ≤ R → Relation.TransGen
        (fun a b => a ∈ {x | ‖toC x - z‖ ≤ R} ∧ b ∈ {x | ‖toC x - z‖ ≤ R} ∧ b = topSite u a) a b) := by
    have one : ∀ a b, b = topSite (extendAway z R u) a → ¬‖toC a - z‖ ≤ R →
        ¬‖toC b - z‖ ≤ R ∧ ‖toC a - z‖ < ‖toC b - z‖ := by
      intro a b h ha
      rw [top_out z R u a ha] at h
      have f := farther z a
      rw [← h] at f
      exact ⟨fun hb => ha (f.le.trans hb), f⟩
    intro a b hab
    induction hab with
    | single h =>
      refine ⟨one _ _ h.2.2, fun hb => Relation.TransGen.single ?_⟩
      have ha : ‖toC a - z‖ ≤ R := by
        by_contra ha
        exact (one _ _ h.2.2 ha).1 hb
      exact ⟨ha, hb, h.2.2.trans (top_in z R u a ha)⟩
    | @tail b c _ h ih =>
      refine ⟨fun ha => ?_, fun hc => ?_⟩
      · obtain ⟨hb, hlt⟩ := ih.1 ha
        obtain ⟨hc, hlt'⟩ := one _ _ h.2.2 hb
        exact ⟨hc, hlt.trans hlt'⟩
      · have hb : ‖toC b - z‖ ≤ R := by
          by_contra hb
          exact (one _ _ h.2.2 hb).1 hc
        exact (ih.2 hb).tail ⟨hb, hc, h.2.2.trans (top_in z R u b hb)⟩
  by_cases h : ‖toC x - z‖ ≤ R
  · exact hac x ((key x x hx).2 h)
  · exact lt_irrefl _ ((key x x hx).1 h).2

end FinalRotors

#print axioms FinalRotors.extendAway_acyclic_holds
