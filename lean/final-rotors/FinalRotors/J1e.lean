/- The edge tests are integers, and the two edge bounds of the disk lemma, the charge condition. -/
import FinalRotors.Interfaces

namespace FinalRotors

private lemma test_nonneg (a n : ℤ) (h1 : -1 ≤ n) (h2 : n ≤ 1) : 0 ≤ a * (a - n) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  · simp [h]
  · exact mul_nonneg h.le (by omega)

/-- On an edge of the circuit: `b` is `A` in the direction of `C`. -/
private lemma charge_core (b m : ℤ) (h1 : 0 ≤ m) (h2 : m ≤ 1) :
    max (-b) 0 + max (b - 1) 0 ≤ (2 * b - 1) * (b - m) := by
  rcases le_or_gt b 0 with h | h
  · have : -b ≤ (1 - 2 * b) * (m - b) := by
      calc -b ≤ 1 * (m - b) := by omega
        _ ≤ (1 - 2 * b) * (m - b) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have e : (1 - 2 * b) * (m - b) = (2 * b - 1) * (b - m) := by ring
    omega
  · have : b - 1 ≤ (2 * b - 1) * (b - m) := by
      calc b - 1 ≤ 1 * (b - m) := by omega
        _ ≤ (2 * b - 1) * (b - m) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private lemma diff_int (h h' : ℝ) (e : h = 1 / 2 ∨ h = -(1 / 2)) (e' : h' = 1 / 2 ∨ h' = -(1 / 2)) :
    ∃ n : ℤ, (-1 ≤ n ∧ n ≤ 1) ∧ (n : ℝ) = h - h' := by
  rcases e with e | e <;> rcases e' with e' | e' <;> subst e e'
  · exact ⟨0, by omega, by norm_num⟩
  · exact ⟨1, by omega, by norm_num⟩
  · exact ⟨-1, by omega, by norm_num⟩
  · exact ⟨0, by omega, by norm_num⟩

theorem j1_edge_holds : j1_edge := by
  intro a c h h0 h1 hc eh e0 e1 hd
  obtain ⟨n0, ⟨l0, u0⟩, g0⟩ := diff_int h h0 eh e0
  obtain ⟨n1, ⟨l1, u1⟩, g1⟩ := diff_int h h1 eh e1
  have p0 := test_nonneg a n0 l0 u0
  have p1 := test_nonneg (a - c) n1 l1 u1
  refine ⟨(a * (a - n0)).toNat, ((a - c) * (a - c - n1)).toNat, ?_, ?_, ?_, ?_⟩
  · have : (((a * (a - n0)).toNat : ℤ) : ℝ) = ((a * (a - n0) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg p0]
    push_cast at this ⊢
    rw [this, g0]
  · have : ((((a - c) * (a - c - n1)).toNat : ℤ) : ℝ) = (((a - c) * (a - c - n1) : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg p1]
    push_cast at this ⊢
    rw [this, g1]
  · intro _ hpos
    rw [Int.toNat_of_nonneg p0]
    rcases e0 with e0 | e0
    · have ha : 0 < a := by
        have : (0 : ℝ) < a := by rw [e0] at hpos; linarith
        exact_mod_cast this
      have hn : n0 ≤ 0 := by
        have : (n0 : ℝ) ≤ 0 := by rcases eh with eh | eh <;> rw [g0, eh, e0] <;> norm_num
        exact_mod_cast this
      rw [abs_of_pos ha]
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * (a - n0) := mul_le_mul_of_nonneg_left (by omega) ha.le
    · have ha : a < 0 := by
        have : (a : ℝ) < 0 := by rw [e0] at hpos; linarith
        exact_mod_cast this
      have hn : 0 ≤ n0 := by
        have : (0 : ℝ) ≤ n0 := by rcases eh with eh | eh <;> rw [g0, eh, e0] <;> norm_num
        exact_mod_cast this
      rw [abs_of_neg ha]
      calc -a = (-a) * 1 := (mul_one _).symm
        _ ≤ (-a) * (n0 - a) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        _ = a * (a - n0) := by ring
  · intro hc0
    rw [Int.toNat_of_nonneg p0, Int.toNat_of_nonneg p1]
    have hh : h1 - h0 = (c : ℝ) := by linarith
    rcases hc with hc | hc | hc
    · exact absurd hc hc0
    · -- the circuit goes along the edge
      subst hc
      have a0 : h0 = -(1 / 2) := by
        rcases e0 with e | e <;> rcases e1 with e' | e' <;> rw [e, e'] at hh <;>
          first | exact e | norm_num at hh
      have a1 : h1 = 1 / 2 := by rw [hd, a0]; norm_num
      have hn : n1 = n0 - 1 := by
        have : (n1 : ℝ) = (n0 : ℝ) - 1 := by rw [g0, g1, a0, a1]; ring
        exact_mod_cast this
      have m0 : 0 ≤ n0 := by
        have : (0 : ℝ) ≤ n0 := by rcases eh with eh | eh <;> rw [g0, eh, a0] <;> norm_num
        exact_mod_cast this
      have e : a * (a - n0) + (a - 1) * (a - 1 - n1) = (2 * a - 1) * (a - n0) := by rw [hn]; ring
      rw [mul_one, e]
      exact charge_core a n0 m0 u0
    · subst hc
      have a0 : h0 = 1 / 2 := by
        rcases e0 with e | e <;> rcases e1 with e' | e' <;> rw [e, e'] at hh <;>
          first | exact e | norm_num at hh
      have a1 : h1 = -(1 / 2) := by rw [hd, a0]; norm_num
      have hn : n1 = n0 + 1 := by
        have : (n1 : ℝ) = (n0 : ℝ) + 1 := by rw [g0, g1, a0, a1]; ring
        exact_mod_cast this
      have m0 : n0 ≤ 0 := by
        have : (n0 : ℝ) ≤ 0 := by rcases eh with eh | eh <;> rw [g0, eh, a0] <;> norm_num
        exact_mod_cast this
      have e : a * (a - n0) + (a - -1) * (a - -1 - n1) = (2 * (-a) - 1) * (-a - -n0) := by
        rw [hn]; ring
      rw [mul_neg_one, e]
      exact charge_core (-a) (-n0) (by omega) (by omega)

#print axioms j1_edge_holds

end FinalRotors
