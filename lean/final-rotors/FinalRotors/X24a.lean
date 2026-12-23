/-
Symmetry in final rotors, o(n): a lifted unit-change cycle is a periodic simple path at bounded distance
from a straight line.
-/
import FinalRotors.X24

namespace FinalRotors

namespace X24a

open AlignedRotor Complex

/-! ### Products of Gaussian integers -/

theorem toC_mulG (q z : Z2) : toC (mulG q z) = toC q * toC z := by
  apply Complex.ext <;> simp [toC, mulG]

theorem toC_injective : Function.Injective toC := by
  intro x y h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [toC, Int.cast_inj] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem toC_eq_zero {x : Z2} : toC x = 0 ↔ x = 0 := by
  have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
  rw [← h0, toC_injective.eq_iff]

theorem mulG_add (q a b : Z2) : mulG q (a + b) = mulG q a + mulG q b := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

theorem mulG_zsmul (q h : Z2) (k : ℤ) : mulG q (k • h) = k • mulG q h := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

theorem mulG_zero (q : Z2) : mulG q 0 = 0 := by
  funext i
  fin_cases i <;> simp [mulG]

theorem mulG_neg (q a : Z2) : mulG q (-a) = -mulG q a := by
  funext i
  fin_cases i <;> simp [mulG] <;> ring

theorem mulG_ne_zero {q h : Z2} (hq : q ≠ 0) (hh : h ≠ 0) : mulG q h ≠ 0 := by
  rw [Ne, ← toC_eq_zero, toC_mulG, mul_eq_zero, toC_eq_zero, toC_eq_zero]
  exact not_or.2 ⟨hq, hh⟩

/-! ### Periodicity of a torus cycle -/

variable {q h : Z2} (c : TorusCycle q h)

theorem x_add (r k : ℕ) : c.x (r + k * c.len) = c.x r + (k : ℤ) • mulG q h := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + (k + 1) * c.len = (r + k * c.len) + c.len by ring, c.winding, ih, add_assoc]
    push_cast
    rw [add_smul, one_smul]

theorem d_add (r k : ℕ) : c.d (r + k * c.len) = c.d r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show r + (k + 1) * c.len = (r + k * c.len) + c.len by ring, c.dper, ih]

theorem x_mod (n : ℕ) : c.x n = c.x (n % c.len) + ((n / c.len : ℕ) : ℤ) • mulG q h := by
  conv_lhs => rw [← Nat.mod_add_div n c.len, mul_comm]
  exact x_add c _ _

theorem d_mod (n : ℕ) : c.d n = c.d (n % c.len) := by
  conv_lhs => rw [← Nat.mod_add_div n c.len, mul_comm]
  exact d_add c _ _

/-! ### The lift -/

/-- The position at the integer time `m` of the lift through the translate `z`. -/
def liftX (z : Z2) (m : ℤ) : Z2 :=
  c.x (m % (c.len : ℤ)).toNat + (m / (c.len : ℤ)) • mulG q h + mulG q z

/-- The direction at the integer time `m`. -/
def liftD (m : ℤ) : Fin 4 := c.d (m % (c.len : ℤ)).toNat

theorem lift_at (z : Z2) (k : ℤ) (n : ℕ) :
    liftX c z (k * c.len + n) = c.x n + k • mulG q h + mulG q z ∧ liftD c (k * c.len + n) = c.d n := by
  have hlen : (c.len : ℤ) ≠ 0 := by exact_mod_cast c.pos.ne'
  have h1 : (k * c.len + n : ℤ) % (c.len : ℤ) = ((n % c.len : ℕ) : ℤ) := by
    rw [add_comm, Int.add_mul_emod_self_right, Int.natCast_mod]
  have h2 : (k * c.len + n : ℤ) / (c.len : ℤ) = k + ((n / c.len : ℕ) : ℤ) := by
    rw [add_comm, Int.add_mul_ediv_right _ _ hlen, Int.natCast_div, add_comm]
  unfold liftX liftD
  rw [h1, h2, Int.toNat_natCast, x_mod c n, d_mod c n]
  refine ⟨?_, rfl⟩
  rw [add_smul]
  abel

theorem decomp (m : ℤ) : ∃ (k : ℤ) (n : ℕ), n < c.len ∧ m = k * c.len + n := by
  have hlen : (0 : ℤ) < c.len := by exact_mod_cast c.pos
  refine ⟨m / c.len, (m % c.len).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos m hlen
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hlen.ne'), mul_comm]
    exact (Int.mul_ediv_add_emod m c.len).symm

/-- The lift of a unit-change cycle through the translate `z`. -/
def lift (z : Z2) (hq : q ≠ 0) (hh : h ≠ 0) : LatticeLine where
  X := liftX c z
  D := liftD c
  len := c.len
  p := mulG q h
  pos := c.pos
  p_ne := mulG_ne_zero hq hh
  next m := by
    obtain ⟨k, n, -, rfl⟩ := decomp c m
    rw [show (k * c.len + n + 1 : ℤ) = k * c.len + ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      (lift_at c z k (n + 1)).1, (lift_at c z k n).1, (lift_at c z k n).2, c.next]
    abel
  per m := by
    obtain ⟨k, n, -, rfl⟩ := decomp c m
    rw [show (k * c.len + n + c.len : ℤ) = (k + 1) * c.len + n by ring,
      (lift_at c z (k + 1) n).1, (lift_at c z k n).1, add_smul, one_smul]
    abel
  inj a b hab := by
    obtain ⟨k, n, hn, rfl⟩ := decomp c a
    obtain ⟨k', n', hn', rfl⟩ := decomp c b
    rw [(lift_at c z k n).1, (lift_at c z k' n').1, add_left_inj] at hab
    have h1 : c.x n = c.x n' + mulG q ((k' - k) • h) := by
      rw [mulG_zsmul, sub_smul, ← add_sub_assoc, ← hab, add_sub_cancel_right]
    have h2 := c.simple n n' hn hn' ⟨_, h1⟩
    subst h2
    have h3 : k • mulG q h = k' • mulG q h := add_left_cancel hab
    have h4 : (k - k') • mulG q h = 0 := by rw [sub_smul, h3, sub_self]
    rcases smul_eq_zero.1 h4 with h5 | h5
    · rw [sub_eq_zero.1 h5]
    · exact absurd h5 (mulG_ne_zero hq hh)

end X24a

open AlignedRotor in
theorem cycleLine_holds : cycleLine := by
  intro q h c z C hq hh hC
  refine ⟨X24a.lift c z hq hh, rfl, ?_, ?_, ?_⟩
  · have h0 := (X24a.lift_at c z 0 0).1
    simpa [X24a.lift] using h0
  · intro m
    obtain ⟨k, n, hn, rfl⟩ := X24a.decomp c m
    have h0 : (X24a.lift c z hq hh).X 0 = c.x 0 + mulG q z := by
      simpa [X24a.lift] using (X24a.lift_at c z 0 0).1
    have hX : (X24a.lift c z hq hh).X (k * c.len + n) = c.x n + k • mulG q h + mulG q z :=
      (X24a.lift_at c z k n).1
    have hlen : (0 : ℝ) < c.len := by exact_mod_cast c.pos
    show ‖toC ((X24a.lift c z hq hh).X (k * c.len + n) - (X24a.lift c z hq hh).X 0)
        - (((((k * c.len + n : ℤ)) : ℝ) / c.len : ℝ) : ℂ) * toC (mulG q h)‖ ≤ _
    have e : toC ((X24a.lift c z hq hh).X (k * c.len + n) - (X24a.lift c z hq hh).X 0)
          - (((((k * c.len + n : ℤ)) : ℝ) / c.len : ℝ) : ℂ) * toC (mulG q h)
        = (toC (c.x n) - toC (c.x 0)) - (((n : ℝ) / c.len : ℝ) : ℂ) * toC (mulG q h) := by
      rw [hX, h0]
      have e1 : toC (c.x n + k • mulG q h + mulG q z - (c.x 0 + mulG q z))
          = toC (c.x n) - toC (c.x 0) + (k : ℂ) * toC (mulG q h) := by
        apply Complex.ext <;> simp [toC] <;> ring
      have e2 : ((((k * c.len + n : ℤ)) : ℝ) / c.len : ℝ) = (k : ℝ) + (n : ℝ) / c.len := by
        push_cast
        field_simp
      rw [e1, e2]
      push_cast
      ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have := hC 0 n hn.le
      rwa [zero_add] at this
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [div_le_one hlen]
      exact_mod_cast hn.le
  · intro m
    obtain ⟨k, n, -, rfl⟩ := X24a.decomp c m
    refine ⟨n, k • h + z, ?_, (X24a.lift_at c z k n).2, ?_⟩
    · have e : (k * c.len + n + 1 : ℤ) = k * c.len + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      show X24a.liftX c z (k * c.len + n + 1) = _
      rw [e, (X24a.lift_at c z k (n + 1)).1, X24a.mulG_add, X24a.mulG_zsmul, add_assoc]
    · have e : (k * c.len + n + 1 : ℤ) = k * c.len + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      show X24a.liftD c (k * c.len + n + 1) = _
      rw [e, (X24a.lift_at c z k (n + 1)).2]

end FinalRotors

#print axioms FinalRotors.cycleLine_holds
