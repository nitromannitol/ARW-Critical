/-
Symmetry in final rotors: the losses are nonnegative integers, and the payment inequality.
Two statements on integrality and the composition; `lemVertex` gives the stack test.
The cost per period identity is `j4_periodCost` of J4.lean and is not restated.
-/
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-- Against a reference at the phase `ζ_x` (with the corrections of the phase correction) the two
differences on an edge are integers whose sum is that of the half-unit signs. -/
def edgeInt : Prop :=
  ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (B : Set Z2) (lam θ : ℂ) (X : Sys), IsSystem B lam θ X →
    ∀ (x : Z2) (d : Fin 4), x ∈ B → x + step d ∈ B → ∀ k ℓ : Z2, Compatible k ℓ →
      ∃ a b : ℤ, stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d = a ∧
        (stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al (zetaAt T lam θ x) ℓ) x d - corr lam q m d) = b ∧
        |a + b| ≤ 1

/-- The same for two references at one site; no corrections. -/
def refInt : Prop :=
  ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (ζ : ℂ) (x : Z2) (d : Fin 4) (k ℓ k' ℓ' : Z2),
    Compatible k ℓ → Compatible k' ℓ' →
      ∃ a b : ℤ, stepVal (T.E ζ k) x d - stepVal (T.E ζ k') x d = a ∧
        stepVal (T.al ζ ℓ) x d - stepVal (T.al ζ ℓ') x d = b ∧ |a + b| ≤ 1

/-- The single edge losses of a system against references: nonnegative integers, the payment inequality and its
mirror, and the bound for one edge. -/
def edgeFacts : Prop :=
  ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (B : Set Z2) (lam θ : ℂ) (X : Sys), IsSystem B lam θ X →
    ∀ (x : Z2) (d : Fin 4), x ∈ B → x + step d ∈ B → ∀ k ℓ : Z2, Compatible k ℓ →
      let ζ := zetaAt T lam θ x
      (∃ n : ℕ, edgeLoss T X lam ζ x k ℓ d = n) ∧
      (∀ ℓ' : Z2, Compatible k ℓ' → stepVal (T.al ζ ℓ) x d ≠ stepVal (T.al ζ ℓ') x d →
        |stepVal X.E x d - Eref T lam ζ x k d|
          ≤ edgeLoss T X lam ζ x k ℓ d + edgeLoss T X lam ζ x k ℓ' d) ∧
      (∀ k' : Z2, Compatible k' ℓ → stepVal (T.E ζ k) x d ≠ stepVal (T.E ζ k') x d →
        |(stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al ζ ℓ) x d - corr lam q m d)|
          ≤ edgeLoss T X lam ζ x k ℓ d + edgeLoss T X lam ζ x k' ℓ d) ∧
      |stepVal X.E x d - Eref T lam ζ x k d|
          + |(stepVal X.η x d - stepVal X.E x d) - (stepVal (T.al ζ ℓ) x d - corr lam q m d)|
        ≤ 2 * edgeLoss T X lam ζ x k ℓ d + 3

/-- The stack test at a vertex all of whose neighbours are in `B`. -/
def stackFacts : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (R : RotorFields T) (B : Set Z2)
    (lam θ : ℂ) (X : Sys), IsSystem B lam θ X → ∀ x : Z2, x ∈ B → (∀ d, x + step d ∈ B) →
      ∀ k ℓ : Z2, Compatible k ℓ →
        let ζ := zetaAt T lam θ x
        (∃ n : ℕ, lossS T R X lam ζ x k ℓ = n) ∧
          ∀ d, |stepVal X.E x d - Eref T lam ζ x k d| ≤ C * (1 + Real.sqrt (lossS T R X lam ζ x k ℓ))

/-- The costs between two references are nonnegative integers, the ordinary one up to the factor
`1/2`. -/
def refFacts : Prop :=
  ∀ (q m : Z2), q ≠ 0 → ∀ (T : TorusFields q m) (R : RotorFields T) (ζ : ℂ) (x : Z2) (k ℓ k' ℓ' : Z2),
    Compatible k ℓ → Compatible k' ℓ' →
      (∃ n : ℕ, 2 * pairF T ζ x k ℓ k' ℓ' = n) ∧ ∃ n : ℕ, pairS T R ζ x k ℓ k' ℓ' = n

namespace M2

theorem int_loss {a b : ℤ} (h : |a + b| ≤ 1) :
    0 ≤ -(a * b) ∧ |a| + |b| ≤ 2 * -(a * b) + 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hsq : |a| ≤ a * a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have := le_mul_of_one_le_left (abs_nonneg a) (Int.one_le_abs ha)
      rwa [abs_mul_abs_self] at this
  have hs : a * (a + b) ≤ |a| := by
    calc a * (a + b) ≤ |a * (a + b)| := le_abs_self _
      _ = |a| * |a + b| := abs_mul _ _
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = |a| := mul_one _
  have h0 : 0 ≤ -(a * b) := by nlinarith
  have h3 : |a| ≤ -(a * b) + 1 := by
    have : 0 ≤ (|a| - 1) * (|a| - 1) := mul_self_nonneg _
    nlinarith [abs_mul_abs_self a]
  have h4 : |b| ≤ |a| + 1 := by
    have := abs_sub (a + b) a
    rw [add_sub_cancel_left] at this
    omega
  exact ⟨h0, by omega⟩

theorem int_pay {a b b' : ℤ} (h : |a + b| ≤ 1) (h' : |a + b'| ≤ 1) (hne : b ≠ b') :
    |a| ≤ -(a * b) + -(a * b') := by
  have hsum : |(a + b) + (a + b')| ≤ 1 := by
    rw [abs_le] at h h' ⊢
    omega
  have hsq : |a| ≤ a * a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have := le_mul_of_one_le_left (abs_nonneg a) (Int.one_le_abs ha)
      rwa [abs_mul_abs_self] at this
  have hs : a * ((a + b) + (a + b')) ≤ |a| := by
    calc a * ((a + b) + (a + b')) ≤ |a * ((a + b) + (a + b'))| := le_abs_self _
      _ = |a| * |(a + b) + (a + b')| := abs_mul _ _
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |a| := mul_one _
  nlinarith

theorem m2_sumStep (F : Fin 2 → Z2 → ℝ) (x : Z2) : ∑ d, stepVal F x d = divg F x := by
  simp [Fin.sum_univ_four, divg, Fin.sum_univ_two, stepVal]
  ring

theorem m2_divgE {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k x : Z2) : divg (T.E ζ k) x = 0 := by
  have h := T.E0_div k x
  simp only [divg, TorusFields.E, constField] at h ⊢
  simpa [add_sub_add_right_eq_sub] using h

theorem m2_sumCorr (lam : ℂ) (q m : Z2) : ∑ d, corr lam q m d = 0 := by
  have h2 : toC (step 2) = -1 := by simp [toC, step, Complex.ext_iff]
  have h3 : toC (step 3) = -I := by simp [toC, step, Complex.ext_iff]
  have e0 : corr lam q m 0 = 0 := if_neg (by decide)
  have e1 : corr lam q m 1 = 0 := if_neg (by decide)
  have e2 : corr lam q m 2 = (lam - toC m / (starRingEnd ℂ) (toC q)).re := by
    rw [corr, if_pos (by decide), h2]
    simp
  have e3 : corr lam q m 3 = -(lam - toC m / (starRingEnd ℂ) (toC q)).re := by
    rw [corr, if_pos (by decide), h3, map_neg, conj_I, neg_neg, mul_assoc, I_mul_I, mul_neg, mul_one,
      neg_re]
  rw [Fin.sum_univ_four, e0, e1, e2, e3]
  ring

end M2

open M2

theorem edgeFacts_of (h1 : edgeInt) : edgeFacts := by
  intro q m hq T B lam θ X hX x d hx hd k ℓ hkl ζ
  obtain ⟨a, b, ha, hb, hab⟩ := h1 q m hq T B lam θ X hX x d hx hd k ℓ hkl
  have hL : edgeLoss T X lam ζ x k ℓ d = ((-(a * b) : ℤ) : ℝ) := by
    unfold edgeLoss
    rw [ha, hb]
    push_cast
    rfl
  obtain ⟨h0, h3⟩ := int_loss hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨n, by rw [hL, hn, Int.cast_natCast]⟩
  · intro ℓ' hkl' hne
    obtain ⟨a', b', ha', hb', hab'⟩ := h1 q m hq T B lam θ X hX x d hx hd k ℓ' hkl'
    have haa : a' = a := by exact_mod_cast ha'.symm.trans ha
    rw [haa] at hab' ha'
    have hbb : b ≠ b' := by
      intro h
      rw [h] at hb
      have := hb.trans hb'.symm
      exact hne (by linarith)
    have hL' : edgeLoss T X lam ζ x k ℓ' d = ((-(a * b') : ℤ) : ℝ) := by
      unfold edgeLoss
      rw [ha', hb']
      push_cast
      rfl
    rw [ha, hL, hL']
    exact_mod_cast int_pay hab hab' hbb
  · intro k' hkl' hne
    obtain ⟨a', b', ha', hb', hab'⟩ := h1 q m hq T B lam θ X hX x d hx hd k' ℓ hkl'
    have hbb : b' = b := by exact_mod_cast hb'.symm.trans hb
    rw [hbb] at hab' hb'
    have haa : a ≠ a' := by
      intro h
      rw [h] at ha
      have := ha.trans ha'.symm
      unfold Eref at this
      exact hne (by linarith)
    have hL' : edgeLoss T X lam ζ x k' ℓ d = ((-(a' * b) : ℤ) : ℝ) := by
      unfold edgeLoss
      rw [ha', hb']
      push_cast
      rfl
    rw [hb, hL, hL', mul_comm a b, mul_comm a' b]
    rw [add_comm] at hab hab'
    exact_mod_cast int_pay hab hab' haa
  · rw [ha, hb, hL]
    exact_mod_cast h3

theorem stackFacts_of (h1 : edgeInt) (h3 : lemVertex) : stackFacts := by
  obtain ⟨C, hC, hv⟩ := h3
  refine ⟨C, hC, ?_⟩
  intro q m hq T R B lam θ X hX x hx hnb k ℓ hkl ζ
  have h : ∀ d, ∃ a : ℤ, stepVal X.E x d - Eref T lam ζ x k d = a := fun d => by
    obtain ⟨a, _, ha, _⟩ := h1 q m hq T B lam θ X hX x d hx (hnb d) k ℓ hkl
    exact ⟨a, ha⟩
  choose A hA using h
  have hsum : ∑ d, A d = 0 := by
    have : ∑ d, (A d : ℝ) = 0 := by
      simp_rw [← hA, Eref, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [m2_sumStep, m2_sumStep, hX.solenoidal x hx hnb, m2_divgE, m2_sumCorr]
      ring
    exact_mod_cast this
  obtain ⟨hn, _, hb⟩ := hv (X.arrow x) (R.Ta k ℓ x) (fun d => stepVal X.E x d)
    (fun d => Eref T lam ζ x k d) A hA hsum
  refine ⟨hn, fun d => ?_⟩
  rw [hA d]
  exact hb d

theorem refFacts_of (h2 : refInt) (h3 : lemVertex) : refFacts := by
  obtain ⟨C, _, hv⟩ := h3
  intro q m hq T R ζ x k ℓ k' ℓ' hkl hkl'
  have h := fun d => h2 q m hq T ζ x d k ℓ k' ℓ' hkl hkl'
  choose A B hA hB hAB using h
  constructor
  · have h0 : 0 ≤ ∑ d, -(A d * B d) := Finset.sum_nonneg fun d _ => (int_loss (hAB d)).1
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨n, ?_⟩
    have : 2 * pairF T ζ x k ℓ k' ℓ' = ((∑ d, -(A d * B d) : ℤ) : ℝ) := by
      unfold pairF
      push_cast
      rw [Finset.sum_neg_distrib, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hA d, hB d]
      ring
    rw [this, hn, Int.cast_natCast]
  · have hsum : ∑ d, A d = 0 := by
      have : ∑ d, (A d : ℝ) = 0 := by
        simp_rw [← hA, Finset.sum_sub_distrib]
        rw [m2_sumStep, m2_sumStep, m2_divgE, m2_divgE, sub_zero]
      exact_mod_cast this
    exact (hv (R.Ta k ℓ x) (R.Ta k' ℓ' x) (fun d => stepVal (T.E ζ k) x d)
      (fun d => stepVal (T.E ζ k') x d) A hA hsum).1

end FinalRotors

#print axioms FinalRotors.edgeFacts_of
#print axioms FinalRotors.stackFacts_of
#print axioms FinalRotors.refFacts_of
