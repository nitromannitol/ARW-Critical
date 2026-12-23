/-
A field `±1/2 + ∇g` without positive circuit has circulation at most half the length, and two such fields
with an integer difference have no circuit of constant sign.
-/
import FinalRotors.X1

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

namespace X2

/-- A circuit that stays in `B` has both ends of every step in `B`, and the value of a step is a signed value
of an edge of `B`. -/
theorem step_edge (B : Set Z2) (x : Z2) (d : Fin 4) (hx : x ∈ B) (hy : x + step d ∈ B) :
    ∃ (i : Fin 2) (y : Z2) (s : ℝ), y ∈ B ∧ y + unitStep i ∈ B ∧ |s| = 1 ∧
      (∀ F : Fin 2 → Z2 → ℝ, stepVal F x d = s * F i y) ∧
      ∀ g : Z2 → ℝ, s * (g (y + unitStep i) - g y) = g (x + step d) - g x := by
  have hs : ∀ F : Fin 2 → Z2 → ℝ, stepVal F x d = (sgn d : ℝ) * F (edgeOf x d).1 (edgeOf x d).2 := by
    intro F
    have h : stepVal F x d = along F d x := by
      have u0 : unitStep 0 = step 0 := by decide
      have u1 : unitStep 1 = step 1 := by decide
      have s2 : step 2 = -step 0 := by decide
      have s3 : step 3 = -step 1 := by decide
      fin_cases d <;> simp [stepVal, along, u0, u1, s2, s3, sub_eq_add_neg]
    rw [h, along_edge]
  rcases edge_ends x d with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨_, _, (sgn d : ℝ), by rw [h1]; exact hx, by rw [h2]; exact hy, by rw [h3]; simp, hs, fun g => ?_⟩
    rw [h2, h1, h3]
    simp
  · refine ⟨_, _, (sgn d : ℝ), by rw [h1]; exact hy, by rw [h2]; exact hx, by rw [h3]; simp, hs, fun g => ?_⟩
    rw [h2, h1, h3]
    simp

end X2

open X2 in
/-- The circulation along a circuit of length `n` lies between `-n/2` and `n/2 - 1`. -/
theorem half_circulation_holds : half_circulation := by
  intro B b ⟨η, g, hη, hb, hno⟩ n _ l hl
  have hnext : ∀ k, l.x k + step (l.d k) ∈ B := fun k => l.next k ▸ hl (k + 1)
  have hsplit : ∀ k, stepVal b (l.x k) (l.d k)
      = stepVal η (l.x k) (l.d k) + (g (l.x k + step (l.d k)) - g (l.x k)) := by
    intro k
    obtain ⟨i, y, s, hy, hy', -, hv, hg⟩ := step_edge B _ _ (hl k) (hnext k)
    rw [hv, hv, hb i y hy hy', mul_add, hg]
  have habs : ∀ k, |stepVal η (l.x k) (l.d k)| = 1 / 2 := by
    intro k
    obtain ⟨i, y, s, hy, hy', hs, hv, -⟩ := step_edge B _ _ (hl k) (hnext k)
    rw [hv, abs_mul, hs, one_mul, hη i y hy hy']
  have htel : ∑ k, (g (l.x k + step (l.d k)) - g (l.x k)) = 0 := by
    simp only [← l.next, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun k => g (l.x k)
  have hsum : ∑ k, stepVal b (l.x k) (l.d k) = ∑ k, stepVal η (l.x k) (l.d k) := by
    rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, htel, add_zero]
  obtain ⟨j, hj⟩ : ∃ j, stepVal η (l.x j) (l.d j) ≤ 0 := by
    by_contra h
    push Not at h
    exact hno ⟨n, l, hl, h⟩
  have hjv : stepVal η (l.x j) (l.d j) = -(1 / 2) := by
    have h := habs j
    rw [abs_of_nonpos hj] at h
    linarith
  rw [hsum]
  constructor
  · have h := Finset.sum_le_sum (s := Finset.univ) fun (k : ZMod n) _ => (abs_le.1 (habs k).le).1
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h
    linarith
  · have h1 : ∀ k : ZMod n, stepVal η (l.x k) (l.d k) ≤ 1 / 2 - if k = j then 1 else 0 := by
      intro k
      split_ifs with h
      · subst h
        rw [hjv]
        norm_num
      · rw [sub_zero]
        exact (abs_le.1 (habs k).le).2
    have h := Finset.sum_le_sum (s := Finset.univ) fun k _ => h1 k
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    linarith

open X2 in
/-- Two such fields with an integer difference have no circuit along which the difference has one sign. -/
theorem half_difference_holds : half_difference := by
  intro B b b' hb hb' hint n l hl
  have : NeZero n := ⟨by have := l.three; omega⟩
  have c := half_circulation_holds B b hb n l hl
  have c' := half_circulation_holds B b' hb' n l hl
  have hnext : ∀ k, l.x k + step (l.d k) ∈ B := fun k => l.next k ▸ hl (k + 1)
  have hsub : ∀ k, stepVal (b - b') (l.x k) (l.d k)
      = stepVal b (l.x k) (l.d k) - stepVal b' (l.x k) (l.d k) := by
    intro k
    obtain ⟨i, y, s, -, -, -, hv, -⟩ := step_edge B _ _ (hl k) (hnext k)
    rw [hv, hv, hv, Pi.sub_apply, Pi.sub_apply, mul_sub]
  have hone : ∀ k, stepVal (b - b') (l.x k) (l.d k) ≠ 0 → 1 ≤ |stepVal (b - b') (l.x k) (l.d k)| := by
    intro k h
    obtain ⟨i, y, s, hy, hy', hs, hv, -⟩ := step_edge B _ _ (hl k) (hnext k)
    obtain ⟨z, hz⟩ := hint i y hy hy'
    have e : (b - b') i y = z := by rw [Pi.sub_apply, Pi.sub_apply, hz]
    rw [hv] at h ⊢
    have h' : (z : ℝ) ≠ 0 := e ▸ right_ne_zero_of_mul h
    rw [abs_mul, hs, one_mul, e]
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 h')
  have htot : ∑ k, stepVal (b - b') (l.x k) (l.d k)
      = ∑ k, stepVal b (l.x k) (l.d k) - ∑ k, stepVal b' (l.x k) (l.d k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => hsub k
  constructor
  · intro h
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun (k : ZMod n) _ =>
      (abs_of_pos (h k)) ▸ hone k (h k).ne'
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h1
    linarith [c.1, c.2, c'.1, c'.2]
  · intro h
    have h0 : ∀ k : ZMod n, stepVal (b - b') (l.x k) (l.d k) ≤ -1 := by
      intro k
      have := hone k (h k).ne
      rw [abs_of_neg (h k)] at this
      linarith
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun k _ => h0 k
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_neg, mul_one] at h1
    linarith [c.1, c.2, c'.1, c'.2]

end FinalRotors

#print axioms FinalRotors.half_circulation_holds
#print axioms FinalRotors.half_difference_holds
