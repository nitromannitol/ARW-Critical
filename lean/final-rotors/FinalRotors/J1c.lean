/- `A` against the true current: integer, vertex formula, solenoidal, no directed circuit. -/
import FinalRotors.J1Aux

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ComplexConjugate

/-- The phase at `x`, divided by `q̄`. -/
private lemma zeta_div {q m : Z2} (T : TorusFields q m) (lam θ : ℂ) (x : Z2)
    (hq : (starRingEnd ℂ) (toC q) ≠ 0) :
    L0 q m x + (zetaAt T lam θ x - T.c) / (starRingEnd ℂ) (toC q)
      = θ + lam * (starRingEnd ℂ) (toC x) := by
  have hq' : toC q ≠ 0 := fun h => hq (by rw [h, map_zero])
  unfold L0 zetaAt Mmap mu
  rw [map_div₀]
  field_simp
  ring

theorem j1_true_holds : j1_true := by
  intro q m T hq0 lam θ B X hX p p' hbox k
  have hq : (starRingEnd ℂ) (toC q) ≠ 0 := by
    have : toC q ≠ 0 := norm_pos_iff.1 hq0
    simpa using this
  -- the difference on an edge whose tail is in `B`
  have hint : ∀ i x, x ∈ B → (ATrue T X lam θ k i x : ℝ) = X.E i x - T.E (zetaAt T lam θ x) k i x := by
    intro i x hx
    have hc := E_class T (zetaAt T lam θ x) k x
    rw [zeta_div T lam θ x hq] at hc
    obtain ⟨⟨a0, h0⟩, ⟨a1, h1⟩⟩ := hc
    obtain ⟨⟨b0, g0⟩, ⟨b1, g1⟩⟩ := hX.frac x hx
    have key : ∃ n : ℤ, X.E i x - T.E (zetaAt T lam θ x) k i x = n := by
      fin_cases i
      · refine ⟨b0 - a0, ?_⟩
        simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        push_cast; linarith
      · refine ⟨b1 - a1, ?_⟩
        simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        push_cast; linarith
    obtain ⟨n, hn⟩ := key
    unfold ATrue
    rw [hn, round_intCast]
  set w : ℂ := lam - toC m / (starRingEnd ℂ) (toC q) with hw
  -- the phase at the tail of a step backwards
  have hphase : ∀ (i : Fin 2) (v : Z2),
      (zetaAt T lam θ v - toC k) / (starRingEnd ℂ) (toC q)
        - (zetaAt T lam θ (v - unitStep i) - toC k) / (starRingEnd ℂ) (toC q)
        = w * (starRingEnd ℂ) (toC (unitStep i)) := by
    intro i v
    have a := zeta_div T lam θ v hq
    have b := zeta_div T lam θ (v - unitStep i) hq
    have s : toC (v - unitStep i) = toC v - toC (unitStep i) := by
      have := toC_add' (v - unitStep i) (unitStep i)
      rw [sub_add_cancel] at this
      rw [this]; ring
    have l : L0 q m (v - unitStep i) = L0 q m v - toC m * (starRingEnd ℂ) (toC (unitStep i))
        / (starRingEnd ℂ) (toC q) := by
      unfold L0; rw [s, map_sub]; ring
    rw [s, map_sub, l] at b
    rw [hw]
    linear_combination a - b
  have hback : ∀ (i : Fin 2) (v : Z2),
      T.E (zetaAt T lam θ (v - unitStep i)) k i (v - unitStep i)
        = T.E (zetaAt T lam θ v) k i (v - unitStep i)
          - constField (w * (starRingEnd ℂ) (toC (unitStep i))) i (v - unitStep i) := by
    intro i v
    rw [← hphase i v, constField_sub]
    unfold TorusFields.E constField
    ring
  have hc2 : corr lam q m 2 = w.re := by
    have : toC (step 2) = -1 := by
      apply Complex.ext <;> simp [toC, step]
    simp [corr, this, ← hw]
  have hc3 : corr lam q m 3 = -w.re := by
    have : toC (step 3) = -I := by
      apply Complex.ext <;> simp [toC, step]
    simp [corr, this, ← hw, mul_assoc]
  have hc0 : corr lam q m 0 = 0 := by simp [corr]
  have hc1 : corr lam q m 1 = 0 := by simp [corr]
  have hvert : ∀ v ∈ Set.Icc p p', ∀ d, (flowZ (ATrue T X lam θ k) v d : ℝ)
      = stepVal X.E v d - Eref T lam (zetaAt T lam θ v) v k d := by
    intro v hv d
    obtain ⟨hvB, hnb⟩ := hbox v hv
    fin_cases d
    · simp only [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, Eref, hc0, add_zero]
      exact hint 0 v hvB
    · simp only [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, Eref, hc1, add_zero]
      exact hint 1 v hvB
    · simp only [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, Eref, hc2]
      have hm : v - unitStep 0 ∈ B := by
        have := hnb 2; rwa [step2_eq, ← sub_eq_add_neg] at this
      change ((-ATrue T X lam θ k 0 (v - unitStep 0) : ℤ) : ℝ)
        = -X.E 0 (v - unitStep 0) - (-T.E (zetaAt T lam θ v) k 0 (v - unitStep 0) + w.re)
      rw [Int.cast_neg, hint 0 _ hm, hback 0 v, toC_unit0]
      simp [constField]; ring
    · simp only [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, Eref, hc3]
      have hm : v - unitStep 1 ∈ B := by
        have := hnb 3; rwa [step3_eq, ← sub_eq_add_neg] at this
      change ((-ATrue T X lam θ k 1 (v - unitStep 1) : ℤ) : ℝ)
        = -X.E 1 (v - unitStep 1) - (-T.E (zetaAt T lam θ v) k 1 (v - unitStep 1) + -w.re)
      rw [Int.cast_neg, hint 1 _ hm, hback 1 v, toC_unit1]
      simp [constField]; ring
  refine ⟨fun i x hx _ => hint i x hx, hvert, fun v hv => ?_, ?_⟩
  · obtain ⟨hvB, hnb⟩ := hbox v hv
    have : (∑ d : Fin 4, (flowZ (ATrue T X lam θ k) v d : ℝ)) = 0 := by
      simp only [hvert v hv, Eref]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_stepVal, sum_stepVal,
        hX.solenoidal v hvB hnb, divg_E, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
      ring
    exact_mod_cast this
  · obtain ⟨g, hg⟩ := hX.al_grad
    obtain ⟨P, _, hP⟩ := T.al0_grad k
    set a : ℂ := (toC k + hhalf - T.c) / (starRingEnd ℂ) (toC q) - θ with ha
    -- the potential of the part of `α` that moves with the tail of the edge
    set Q : Z2 → ℝ := fun x => w.re * ((x 0 : ℝ) ^ 2 - x 0) / 2 + w.im * (x 0 : ℝ) * (x 1 : ℝ)
      - w.re * ((x 1 : ℝ) ^ 2 - x 1) / 2 with hQ
    set L : Z2 → ℝ := fun x => a.re * (x 0 : ℝ) + a.im * (x 1 : ℝ) with hL
    have hQL : ∀ i x, constField (a - w * (starRingEnd ℂ) (toC x)) i x
        = (L (x + unitStep i) - L x) - (Q (x + unitStep i) - Q x) := by
      intro i x
      fin_cases i
      · simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        simp [constField, hQ, hL, unitStep, toC, Complex.mul_re]
        ring
      · simp only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        simp [constField, hQ, hL, unitStep, toC, Complex.mul_im]
        ring
    have hal : ∀ i x, T.al (zetaAt T lam θ x) k i x
        = (P (x + unitStep i) - P x) + ((L (x + unitStep i) - L x) - (Q (x + unitStep i) - Q x)) := by
      intro i x
      have e : (toC k + hhalf - zetaAt T lam θ x) / (starRingEnd ℂ) (toC q)
          = a - w * (starRingEnd ℂ) (toC x) := by
        have z := zeta_div T lam θ x hq
        have l : L0 q m x = toC m / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC x) := by
          unfold L0; ring
        rw [l] at z
        rw [ha, hw]
        linear_combination -z
      rw [← hQL, ← hP, ← e]
      rfl
    have hnot : ¬ HasDirIn (Set.Icc p p') (ATrue T X lam θ k) := by
      refine no_dirCircuit (η := X.η) (η' := etaRef T k k)
        (G := fun x => g x - P x - L x + Q x) ?_ ?_ ?_ ?_ ?_
      · intro i x hx _
        have hxB := (hbox x hx).1
        have hxB' : x + unitStep i ∈ B := by
          have := (hbox x hx).2
          fin_cases i
          · simpa only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, step0_eq] using this 0
          · simpa only [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, step1_eq] using this 1
        have hsum : T.E (zetaAt T lam θ x) k i x + T.al (zetaAt T lam θ x) k i x = etaRef T k k i x := by
          have e : (toC k + hhalf - toC k) / (starRingEnd ℂ) (toC q)
              = (toC k + hhalf - zetaAt T lam θ x) / (starRingEnd ℂ) (toC q)
                + (zetaAt T lam θ x - toC k) / (starRingEnd ℂ) (toC q) := by ring
          unfold etaRef TorusFields.E TorusFields.al
          rw [e, constField_add]
          ring
        rw [hint i x hxB, ← hsum, hal]
        have := hg i x hxB hxB'
        linarith
      · exact fun i x hx hx' => hX.half i x (hbox x hx).1 (hbox _ hx').1
      · exact fun i x _ _ => T.half k k (fun _ => Or.inl (sub_self _)) i x
      · rintro ⟨n, l, hl, hpos⟩
        exact hX.ccw ⟨n, l, fun j => (hbox _ (hl j)).1, hpos⟩
      · rintro ⟨n, l, _, hpos⟩
        exact (T.excl k k fun _ => Or.inl (sub_self _)).1 ⟨n, l, hpos⟩
    exact hnot

#print axioms j1_true_holds

end FinalRotors
