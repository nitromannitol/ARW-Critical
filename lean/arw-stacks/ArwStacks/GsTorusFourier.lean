/-
Fourier series on the discrete torus of side `L`: every periodic function on `ℤ^d` is a
combination of the characters `wave L m` with `m` in the cube of side `L`, and these characters
satisfy the Parseval identity.
-/
import ArwStacks.GoodScaleCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open GoodScaleCut

variable {d L : ℕ}

/-- The sum of all powers of one root of unity of order `L`. -/
private lemma sum_root (hL : 1 ≤ L) (t : ℤ) :
    ∑ j ∈ Finset.Ico (0 : ℤ) L, Complex.exp (2 * Real.pi * Complex.I * ((j * t : ℤ) : ℂ) / L)
      = if (L : ℤ) ∣ t then (L : ℂ) else 0 := by
  have hη := Complex.isPrimitiveRoot_exp L (by omega)
  set η : ℂ := Complex.exp (2 * Real.pi * Complex.I / L) with hηdef
  have hI : Finset.Ico (0 : ℤ) L = (Finset.range L).image (fun n : ℕ => (n : ℤ)) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun h => ⟨a.toNat, by omega, by omega⟩, fun ⟨n, hn, h⟩ => by omega⟩
  have hterm : ∀ n : ℕ, Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) * t : ℤ) : ℂ) / L)
      = (η ^ t) ^ n := by
    intro n
    rw [hηdef, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hI, Finset.sum_image fun a _ b _ h => Nat.cast_injective h]
  simp only [hterm]
  split_ifs with h
  · rw [(hη.zpow_eq_one_iff_dvd t).2 h]
    simp
  · have h1 : η ^ t ≠ 1 := fun h1 => h ((hη.zpow_eq_one_iff_dvd t).1 h1)
    have hpow : (η ^ t) ^ L = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hη.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, hpow, sub_self, zero_div]

private lemma wave_eq_prod (m x : Site d) :
    wave L m x = ∏ k, Complex.exp (2 * Real.pi * Complex.I * ((m k * x k : ℤ) : ℂ) / L) := by
  unfold wave
  rw [← Complex.exp_sum, Int.cast_sum, Finset.mul_sum, Finset.sum_div]

private lemma wave_comm (m x : Site d) : wave L m x = wave L x m := by
  unfold wave
  simp only [mul_comm]

private lemma wave_sub (m x y : Site d) : wave L m (x - y) = wave L m x * wave L m (-y) := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.sub_apply, Pi.neg_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  push_cast
  ring

private lemma conj_wave (m x : Site d) : (starRingEnd ℂ) (wave L m x) = wave L m (-x) := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, map_div₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_intCast, map_natCast, map_ofNat, Int.cast_neg]
  ring

/-- Orthogonality of the characters. -/
private lemma sum_wave (hL : 1 ≤ L) (z : Site d) :
    ∑ m ∈ cube d L, wave L m z = if ∀ k, (L : ℤ) ∣ z k then (L : ℂ) ^ d else 0 := by
  simp only [wave_eq_prod]
  unfold ArwDensity.cube
  rw [Finset.sum_prod_piFinset (Finset.Ico (0 : ℤ) L)
    fun k j => Complex.exp (2 * Real.pi * Complex.I * ((j * z k : ℤ) : ℂ) / L)]
  simp only [sum_root hL]
  split_ifs with h
  · simp only [h, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

private lemma mem_cube_iff (x : Site d) : x ∈ cube d L ↔ ∀ k, 0 ≤ x k ∧ x k < (L : ℤ) := by
  simp [ArwDensity.cube, Fintype.mem_piFinset]

/-- A periodic function takes the same value at points with the same residues. -/
private lemma periodic_mod {F : Site d → ℝ} (hF : TorusPeriodic L F) (x y : Site d)
    (h : ∀ k, (L : ℤ) ∣ x k - y k) : F x = F y := by
  let H : AddSubgroup (Site d) :=
    { carrier := {v | ∀ u, F (u + v) = F u}
      zero_mem' := fun u => by rw [add_zero]
      add_mem' := fun {a b} ha hb u => by rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha u => by
        have := ha (u + -a)
        rw [neg_add_cancel_right] at this
        exact this.symm }
  choose c hc using h
  have hsum : x - y = ∑ k, c k • (Pi.single k (L : ℤ) : Site d) := by
    conv_lhs => rw [← Finset.univ_sum_single (x - y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Pi.single_smul, Pi.sub_apply, hc, smul_eq_mul, mul_comm]
  have hm : x - y ∈ H := by
    rw [hsum]
    exact sum_mem fun k _ => zsmul_mem (show (Pi.single k (L : ℤ) : Site d) ∈ H from
      fun u => hF u k) _
  have := hm y
  rwa [add_sub_cancel] at this

/-- The inversion formula. -/
private lemma exists_coeff (hL : 1 ≤ L) {F : Site d → ℝ} (hF : TorusPeriodic L F) :
    ∃ c : Site d → ℂ, ∀ x, (F x : ℂ) = ∑ m ∈ cube d L, c m * wave L m x := by
  refine ⟨fun m => (∑ y ∈ cube d L, (F y : ℂ) * wave L m (-y)) / (L : ℂ) ^ d, fun x => ?_⟩
  have hL0 : (L : ℤ) ≠ 0 := by omega
  have hLd : (L : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  set x0 : Site d := fun k => x k % (L : ℤ) with hx0
  have hx0mem : x0 ∈ cube d L := (mem_cube_iff x0).2 fun k =>
    ⟨Int.emod_nonneg _ hL0, Int.emod_lt_of_pos _ (by omega)⟩
  have hdvd : ∀ k, (L : ℤ) ∣ x k - x0 k := fun k => Int.dvd_self_sub_emod
  have hiff : ∀ y ∈ cube d L, ((∀ k, (L : ℤ) ∣ (x - y) k) ↔ y = x0) := by
    intro y hy
    constructor
    · intro h
      funext k
      have hy' := (mem_cube_iff y).1 hy k
      have h' : x k % (L : ℤ) = y k % (L : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (h k))
      rw [hx0]
      dsimp only
      rw [h', Int.emod_eq_of_lt hy'.1 hy'.2]
    · rintro rfl k
      exact hdvd k
  have hsum : ∑ m ∈ cube d L, (∑ y ∈ cube d L, (F y : ℂ) * wave L m (-y)) * wave L m x
      = (F x0 : ℂ) * (L : ℂ) ^ d := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hin : ∀ y ∈ cube d L, ∑ m ∈ cube d L, (F y : ℂ) * wave L m (-y) * wave L m x
        = if y = x0 then (F y : ℂ) * (L : ℂ) ^ d else 0 := by
      intro y hy
      have h1 : ∀ m : Site d, (F y : ℂ) * wave L m (-y) * wave L m x
          = (F y : ℂ) * wave L m (x - y) := fun m => by rw [wave_sub]; ring
      simp only [h1, ← Finset.mul_sum, sum_wave hL, hiff y hy, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (cube d L) x0, ite_eq_left hx0mem]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, hsum]
  rw [mul_div_cancel_right₀ _ hLd, periodic_mod hF x x0 hdvd]

/-- The Parseval identity. -/
private lemma parseval (hL : 1 ≤ L) (a : Site d → ℂ) :
    ∑ x ∈ cube d L, ‖∑ m ∈ cube d L, a m * wave L m x‖ ^ 2 =
      (L : ℝ) ^ d * ∑ m ∈ cube d L, ‖a m‖ ^ 2 := by
  have horth : ∀ m ∈ cube d L, ∀ n ∈ cube d L,
      ∑ x ∈ cube d L, wave L m x * wave L n (-x) = if n = m then (L : ℂ) ^ d else 0 := by
    intro m hm n hn
    have h1 : ∀ x : Site d, wave L m x * wave L n (-x) = wave L x (m - n) := fun x => by
      rw [wave_sub, wave_comm m, wave_comm n]
      unfold wave
      simp only [Pi.neg_apply, mul_neg, neg_mul]
    have h2 : (∀ k, (L : ℤ) ∣ (m - n) k) ↔ n = m := by
      constructor
      · intro h
        funext k
        have hm' := (mem_cube_iff m).1 hm k
        have hn' := (mem_cube_iff n).1 hn k
        have := Int.eq_zero_of_abs_lt_dvd (h k) (by
          rw [Pi.sub_apply, abs_lt]
          omega)
        rw [Pi.sub_apply] at this
        omega
      · rintro rfl k
        simp
    simp only [h1, sum_wave hL, h2]
  have key : ∑ x ∈ cube d L, (∑ m ∈ cube d L, a m * wave L m x)
        * (starRingEnd ℂ) (∑ n ∈ cube d L, a n * wave L n x)
      = (L : ℂ) ^ d * ∑ m ∈ cube d L, a m * (starRingEnd ℂ) (a m) := by
    simp only [map_sum, map_mul, conj_wave, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_comm]
    have hin : ∀ n ∈ cube d L, ∑ x ∈ cube d L,
          a m * wave L m x * ((starRingEnd ℂ) (a n) * wave L n (-x))
        = if n = m then a m * (starRingEnd ℂ) (a n) * (L : ℂ) ^ d else 0 := by
      intro n hn
      have h3 : ∀ x : Site d, a m * wave L m x * ((starRingEnd ℂ) (a n) * wave L n (-x))
          = a m * (starRingEnd ℂ) (a n) * (wave L m x * wave L n (-x)) := fun x => by ring
      simp only [h3, ← Finset.mul_sum, horth m hm n hn, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (cube d L) m, ite_eq_left hm]
    ring
  simp only [Complex.mul_conj'] at key
  exact_mod_cast key

theorem TorusFourier_of : TorusFourier :=
  fun _ _ hL => ⟨fun _ hF => exists_coeff hL hF, parseval hL⟩

end ArwStacks
