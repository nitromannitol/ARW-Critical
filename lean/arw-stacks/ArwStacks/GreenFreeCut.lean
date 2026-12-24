import ArwStacks.Green
import LatticeProb.Walk.GreenAndPotential.SimpleTransfer

/-!
The Green function of the whole lattice `ℤ ^ d` for `d ≥ 3`.

The Green function of the whole lattice is `G(z) = ∑_k p_k(0, z)`, the expected number of visits
of the simple random walk to `z`.  The supremum over centred boxes that defines `freeGreen` is
`G(x - y)`, and the lower bound in a set containing a much larger box follows from the fact that
`G(x - y) - G_V(x, y)` is harmonic in `V` and equal to `G(· - y)` outside `V`, hence at most the
largest value of `G(· - y)` outside `V`.
-/

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- For every finite set `V` and every site `y`, the function `x ↦ G(x - y) - G_V(x, y)` is
harmonic in `V` and equal to `G(x - y)` outside `V`. Here `G` is the Green function of the whole
lattice, and `d ≥ 3`. -/
def FreeMinusKilledHarm : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (V : Finset (Site d)) (y : Site d),
    IsHarmExt V (fun z => LatticeProb.srwGreenInf d (z - y))
      (fun x => LatticeProb.srwGreenInf d (x - y) - greenAt d V x y)

/-- Maximum principle: a function harmonic in a finite set `A` and equal to `g` outside `A`
takes its values between any lower and upper bound of `g` outside `A`. -/
def HarmExtBounds : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (A : Finset (Site d)) (g h : Site d → ℝ) (m M : ℝ), IsHarmExt A g h →
    (∀ z, z ∉ A → m ≤ g z ∧ g z ≤ M) → ∀ x, m ≤ h x ∧ h x ≤ M

/-- Upper bound for the Green function of the whole lattice when `d ≥ 3`:
`G(z) ≤ C (1 + |z|) ^ (2 - d)`. -/
def FreeUpper : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ z : Site d,
    LatticeProb.srwGreenInf d z ≤ C * (1 + (supNorm z : ℝ)) ^ ((2 : ℤ) - d)

/-- Lower bound for the Green function of the whole lattice when `d ≥ 3`:
`c (1 + |z|) ^ (2 - d) ≤ G(z)`. -/
def FreeLower : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ z : Site d,
    c * (1 + (supNorm z : ℝ)) ^ ((2 : ℤ) - d) ≤ LatticeProb.srwGreenInf d z

namespace GreenFreeCut

variable {d : ℕ}

/-- A power with exponent `2 - d` is the inverse of the power with exponent `d - 2`. -/
lemma zpow_two_sub (hd : 2 ≤ d) (a : ℝ) : a ^ ((2 : ℤ) - d) = (a ^ (d - 2))⁻¹ := by
  rw [show (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]

/-- For `d ≥ 3` and `s ≥ 0`, `(1 + s) ^ (2 - d) ≤ 1 / (1 + s)`. -/
lemma zpow_le_inv (hd : 3 ≤ d) {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ ((2 : ℤ) - d) ≤ (1 + s)⁻¹ := by
  rw [zpow_two_sub (by omega)]
  have h1 : (1 : ℝ) ≤ 1 + s := by linarith
  refine inv_anti₀ (by positivity) ?_
  calc 1 + s = (1 + s) ^ 1 := (pow_one _).symm
    _ ≤ (1 + s) ^ (d - 2) := pow_le_pow_right₀ h1 (by omega)

lemma supNorm_le_iff (x : Site d) (n : ℕ) : supNorm x ≤ n ↔ ∀ k, (x k).natAbs ≤ n := by
  simp only [supNorm, Finset.sup_le_iff, Finset.mem_univ, true_implies]

lemma supNorm_add_le (x y : Site d) : supNorm (x + y) ≤ supNorm x + supNorm y := by
  refine (supNorm_le_iff _ _).2 fun k => ?_
  have hx := (supNorm_le_iff x _).1 le_rfl k
  have hy := (supNorm_le_iff y _).1 le_rfl k
  have h := Int.natAbs_add_le (x k) (y k)
  simp only [Pi.add_apply]
  omega

lemma supNorm_sub_le (x y : Site d) : supNorm (x - y) ≤ supNorm x + supNorm y := by
  refine (supNorm_le_iff _ _).2 fun k => ?_
  have hx := (supNorm_le_iff x _).1 le_rfl k
  have hy := (supNorm_le_iff y _).1 le_rfl k
  have h := Int.natAbs_sub_le (x k) (y k)
  simp only [Pi.sub_apply]
  omega

/-- A site of maximum norm at most `n` lies in the box of radius `n`. -/
lemma mem_box_of (x : Site d) (n : ℕ) (h : supNorm x ≤ n) : x ∈ box d n := by
  have hk := (supNorm_le_iff x n).1 h
  unfold box
  rw [Fintype.mem_piFinset]
  intro k
  have h1 : |x k| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hk k
  rw [Finset.mem_Icc]
  exact abs_le.1 h1

lemma lt_of_not_mem_box {z : Site d} {n : ℕ} (h : z ∉ box d n) : n < supNorm z := by
  by_contra h'
  exact h (mem_box_of z n (by omega))

end GreenFreeCut

open GreenFreeCut in
/-- The statement `GreenFree` follows from the harmonicity of the difference of the free and the
killed Green functions, the maximum principle, and the two-sided power bounds for the free Green
function. -/
theorem GreenFree_of_pieces (hharm : FreeMinusKilledHarm) (hmax : HarmExtBounds)
    (hup : FreeUpper) (hlo : FreeLower) : GreenFree := by
  intro d hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨C₀, hC₀, hU⟩ := hup d hd
  obtain ⟨c₀, hc₀, hL⟩ := hlo d hd
  set G := LatticeProb.srwGreenInf d with hGdef
  have hG0 : ∀ z, 0 ≤ G z := fun z => le_trans (by positivity) (hL z)
  have hGinv : ∀ z, G z ≤ C₀ * (1 + (supNorm z : ℝ))⁻¹ := fun z =>
    (hU z).trans (mul_le_mul_of_nonneg_left (zpow_le_inv hd (Nat.cast_nonneg _)) hC₀.le)
  have hGC : ∀ z, G z ≤ C₀ := fun z => by
    refine (hGinv z).trans ?_
    have h0 : (0 : ℝ) ≤ supNorm z := Nat.cast_nonneg _
    exact mul_le_of_le_one_right hC₀.le (inv_le_one_of_one_le₀ (by linarith))
  -- `G(x - y) - G_V(x, y)` lies between `0` and every bound for `G(· - y)` outside `V`.
  have hgap : ∀ (V : Finset (Site d)) (x y : Site d) (H : ℝ),
      (∀ z, z ∉ V → G (z - y) ≤ H) →
        0 ≤ G (x - y) - greenAt d V x y ∧ G (x - y) - greenAt d V x y ≤ H := by
    intro V x y H hH
    exact hmax d (by omega) V _ _ 0 H (hharm d hd V y) (fun z hz => ⟨hG0 _, hH z hz⟩) x
  have hkill : ∀ V x y, greenAt d V x y ≤ G (x - y) := fun V x y =>
    sub_nonneg.1 (hgap V x y C₀ fun z _ => hGC _).1
  -- Outside a box much larger than `|y|`, the free Green function `G(· - y)` is small.
  have hfar : ∀ (y : Site d) (n N : ℕ), supNorm y + N ≤ n → ∀ z, z ∉ box d n →
      G (z - y) ≤ C₀ * (1 + (N : ℝ))⁻¹ := by
    intro y n N hn z hz
    have h1 := lt_of_not_mem_box hz
    have h2 : supNorm z ≤ supNorm (z - y) + supNorm y := by
      simpa using supNorm_add_le (z - y) y
    have h3 : (N : ℝ) ≤ supNorm (z - y) := by exact_mod_cast (by omega : N ≤ supNorm (z - y))
    refine (hGinv _).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    exact inv_anti₀ (by positivity) (by linarith)
  -- The supremum over boxes is the free Green function.
  have hfree : ∀ x y, freeGreen d x y = G (x - y) := by
    intro x y
    unfold freeGreen
    have hbdd : BddAbove (Set.range fun n : ℕ => greenAt d (box d n) x y) :=
      ⟨G (x - y), by rintro _ ⟨n, rfl⟩; exact hkill _ x y⟩
    refine le_antisymm (ciSup_le fun n => hkill _ x y) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (C₀ / ε)
    have hH := hgap (box d (supNorm y + N)) x y _ (hfar y _ N le_rfl)
    have hsmall : C₀ * (1 + (N : ℝ))⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hε).1 hN
      nlinarith
    have := le_ciSup hbdd (supNorm y + N)
    linarith [hH.2]
  -- The constants of the lower bound in large sets.
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C₀ / (c₀ * ((11 : ℝ) ^ (d - 2))⁻¹))
  set K := N + 1 with hKdef
  have hK1 : 1 ≤ K := by omega
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ha0 : (0 : ℝ) < ((11 : ℝ) ^ (d - 2))⁻¹ := by positivity
  have ha1 : ((11 : ℝ) ^ (d - 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hKc : C₀ / K ≤ c₀ * ((11 : ℝ) ^ (d - 2))⁻¹ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hNK : (N : ℝ) ≤ K := by
      rw [hKdef]
      push_cast
      linarith
    have := (div_le_iff₀ (by positivity)).1 (hN.trans hNK)
    nlinarith
  refine ⟨c₀ * ((11 : ℝ) ^ (d - 2))⁻¹ / 2, C₀, by positivity, hC₀, fun x y => ⟨?_, ?_⟩,
    fun V x y => ?_, 5 + K, by omega, ?_⟩
  · rw [hfree]
    refine le_trans ?_ (hL (x - y))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_of_le_one_right hc₀.le ha1
    linarith
  · rw [hfree]
    exact hU _
  · rw [hfree]
    exact hkill V x y
  · intro L hL2 V hV x y hx hy
    simp only [zpow_two_sub hd2]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hs : (supNorm (x - y) : ℝ) ≤ 10 * L := by
      exact_mod_cast (supNorm_sub_le x y).trans (by omega)
    -- `G(x - y)` is at least `c₀ (11 L) ^ (2 - d)`.
    have hlow : c₀ * ((11 : ℝ) ^ (d - 2))⁻¹ * ((L : ℝ) ^ (d - 2))⁻¹ ≤ G (x - y) := by
      refine le_trans ?_ (hL (x - y))
      simp only [zpow_two_sub hd2]
      rw [mul_assoc, ← mul_inv, ← mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ hc₀.le
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
    -- Outside `V`, `G(· - y)` is at most `C₀ (K L) ^ (2 - d) ≤ (C₀ / K) L ^ (2 - d)`.
    have hout : ∀ z, z ∉ V → G (z - y) ≤ C₀ / K * ((L : ℝ) ^ (d - 2))⁻¹ := by
      intro z hz
      have hz' : z ∉ box d ((5 + K) * L) := fun h => hz (hV h)
      have h1 := lt_of_not_mem_box hz'
      have h2 : supNorm z ≤ supNorm (z - y) + supNorm y := by
        simpa using supNorm_add_le (z - y) y
      have h3 : (K : ℝ) * L ≤ supNorm (z - y) := by
        have r1 : (((5 + K) * L : ℕ) : ℝ) < supNorm z := by exact_mod_cast h1
        have r2 : (supNorm z : ℝ) ≤ supNorm (z - y) + supNorm y := by exact_mod_cast h2
        have r3 : (supNorm y : ℝ) ≤ 5 * L := by exact_mod_cast hy
        push_cast at r1
        nlinarith
      refine (hU (z - y)).trans ?_
      simp only [zpow_two_sub hd2]
      calc C₀ * ((1 + (supNorm (z - y) : ℝ)) ^ (d - 2))⁻¹
          ≤ C₀ * (((K : ℝ) * L) ^ (d - 2))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀.le
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
        _ = C₀ * ((K : ℝ) ^ (d - 2))⁻¹ * ((L : ℝ) ^ (d - 2))⁻¹ := by
            rw [mul_pow, mul_inv]
            ring
        _ ≤ C₀ / K * ((L : ℝ) ^ (d - 2))⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ hC₀.le
            refine inv_anti₀ (by positivity) ?_
            calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (K : ℝ) ^ (d - 2) := pow_le_pow_right₀ hK1' (by omega)
    have hg := (hgap V x y _ hout).2
    have hℓ : (0 : ℝ) ≤ ((L : ℝ) ^ (d - 2))⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right hKc hℓ
    nlinarith

end ArwStacks
