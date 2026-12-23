/-
The product sines on the cube of side `r` are orthogonal, and they satisfy Parseval's identity.
-/
import Incompressibility.Pieces

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

private lemma cos_sum (N j : ℕ) (hj : 0 < j) (hjN : j < 2 * N) :
    ∑ m ∈ Finset.range N, Real.cos (Real.pi * j * m / N) = (1 - (-1) ^ j) / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set θ : ℝ := Real.pi * j / N with hθ
  have hs : 0 < Real.sin (θ / 2) := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have h1 : θ < 2 * Real.pi := by
      rw [hθ, div_lt_iff₀ hN]
      have : (j : ℝ) < 2 * N := by exact_mod_cast hjN
      nlinarith [Real.pi_pos]
    linarith
  have htel : ∀ n : ℕ, 2 * Real.sin (θ / 2) * ∑ m ∈ Finset.range n, Real.cos (m * θ)
      = Real.sin (((n : ℝ) - 1 / 2) * θ) + Real.sin (θ / 2) := by
    intro n
    induction n with
    | zero =>
      have h0 : (((0 : ℕ) : ℝ) - 1 / 2) * θ = -(θ / 2) := by
        push_cast
        ring
      rw [h0, Real.sin_neg]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 : (((n + 1 : ℕ) : ℝ) - 1 / 2) * θ = n * θ + θ / 2 := by
        push_cast
        ring
      have h2 : ((n : ℝ) - 1 / 2) * θ = n * θ - θ / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
  have h := htel N
  have h3 : ((N : ℝ) - 1 / 2) * θ = j * Real.pi - θ / 2 := by
    rw [hθ]
    field_simp
  rw [h3, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi] at h
  have h4 : ∑ m ∈ Finset.range N, Real.cos (Real.pi * j * m / N)
      = ∑ m ∈ Finset.range N, Real.cos (m * θ) := by
    refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
    rw [hθ]
    ring
  rw [h4]
  refine mul_left_cancel₀ (by positivity : 2 * Real.sin (θ / 2) ≠ 0) ?_
  rw [h]
  ring

private lemma sin_orth (r k l : ℕ) (hk : k ∈ Finset.Icc 1 r) (hl : l ∈ Finset.Icc 1 r) :
    ∑ m ∈ Finset.range r, Real.sin (Real.pi * k * (m + 1) / (r + 1))
        * Real.sin (Real.pi * l * (m + 1) / (r + 1))
      = if k = l then ((r : ℝ) + 1) / 2 else 0 := by
  wlog hlk : l ≤ k generalizing k l with H
  · have h := H l k hl hk (by omega)
    simp only [mul_comm (Real.sin (Real.pi * l * _ / _)), eq_comm (a := l)] at h
    exact h
  rw [Finset.mem_Icc] at hk hl
  set N := r + 1 with hN
  have hNr : (r : ℝ) + 1 = (N : ℝ) := by
    rw [hN]
    push_cast
    rfl
  rw [hNr]
  have h0 : ∑ m ∈ Finset.range r, Real.sin (Real.pi * k * (m + 1) / N)
        * Real.sin (Real.pi * l * (m + 1) / N)
      = ∑ m ∈ Finset.range N, Real.sin (Real.pi * k * m / N)
        * Real.sin (Real.pi * l * m / N) := by
    rw [hN, Finset.sum_range_succ']
    push_cast
    simp
  have h1 : ∀ m : ℕ, Real.sin (Real.pi * k * m / N) * Real.sin (Real.pi * l * m / N)
      = (Real.cos (Real.pi * (k - l : ℕ) * m / N)
          - Real.cos (Real.pi * (k + l : ℕ) * m / N)) / 2 := by
    intro m
    have h2 : Real.pi * (k - l : ℕ) * m / N
        = Real.pi * k * m / N - Real.pi * l * m / N := by
      rw [Nat.cast_sub hlk]
      ring
    have h3 : Real.pi * (k + l : ℕ) * m / N
        = Real.pi * k * m / N + Real.pi * l * m / N := by
      push_cast
      ring
    rw [h2, h3, Real.cos_sub, Real.cos_add]
    ring
  rw [h0]
  simp only [h1, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [cos_sum N (k + l) (by omega) (by omega)]
  split_ifs with h
  · subst h
    have he : (-1 : ℝ) ^ (k + k) = 1 := Even.neg_one_pow ⟨k, rfl⟩
    simp [he]
  · rw [cos_sum N (k - l) (by omega) (by omega)]
    have he : (-1 : ℝ) ^ (k + l) = (-1) ^ (k - l) := by
      rw [show k + l = (k - l) + 2 * l by omega, pow_add, pow_mul]
      simp
    rw [he]
    ring

private lemma sum_coord (r : ℕ) (f : ℤ → ℝ) :
    ∑ a ∈ Finset.Ico (0 : ℤ) r, f a = ∑ m ∈ Finset.range r, f m := by
  refine (Finset.sum_nbij (fun m : ℕ => (m : ℤ)) (fun m hm => ?_)
    Nat.cast_injective.injOn (fun a ha => ?_) fun _ _ => rfl).symm
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Ico]
    omega
  · rw [Finset.coe_Ico, Set.mem_Ico] at ha
    refine ⟨a.toNat, ?_, Int.toNat_of_nonneg ha.1⟩
    rw [Finset.coe_range, Set.mem_Iio]
    omega

private lemma sine_orth (d r : ℕ) (k l : Fin d → ℕ) (hk : k ∈ freqs d r) (hl : l ∈ freqs d r) :
    ∑ z : cube d r, sine r k z * sine r l z
      = if k = l then (((r : ℝ) + 1) / 2) ^ d else 0 := by
  set f : Fin d → ℤ → ℝ := fun i a =>
    Real.sin (Real.pi * (k i : ℝ) * ((a : ℝ) + 1) / ((r : ℝ) + 1))
      * Real.sin (Real.pi * (l i : ℝ) * ((a : ℝ) + 1) / ((r : ℝ) + 1)) with hf
  have h1 : ∑ z : cube d r, sine r k z * sine r l z
      = ∏ i, ∑ a ∈ Finset.Ico (0 : ℤ) r, f i a := by
    rw [Finset.prod_univ_sum]
    simp only [sine, ← Finset.prod_mul_distrib]
    exact Finset.sum_coe_sort (cube d r) fun z => ∏ i, f i (z i)
  have h2 : ∀ i, ∑ a ∈ Finset.Ico (0 : ℤ) r, f i a
      = if k i = l i then ((r : ℝ) + 1) / 2 else 0 := by
    intro i
    rw [sum_coord]
    exact sin_orth r (k i) (l i) (Fintype.mem_piFinset.1 hk i) (Fintype.mem_piFinset.1 hl i)
  rw [h1]
  simp only [h2]
  split_ifs with h
  · subst h
    simp [div_pow]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem SineBasis_holds : SineBasis := by
  intro d r
  refine ⟨fun k hk l hl => sine_orth d r k l hk hl, fun v => ?_⟩
  set c : ℝ := (2 / ((r : ℝ) + 1)) ^ d with hc
  let e : cube d r ≃ freqs d r := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe]
    simp [cube, freqs])
  set A : Matrix (cube d r) (cube d r) ℝ := Matrix.of fun i z => sine r (e i).1 z with hA
  set B : Matrix (cube d r) (cube d r) ℝ := Matrix.of fun i z => c * sine r (e i).1 z with hB
  have h1 : A * Bᵀ = 1 := by
    ext i j
    have h2 : (A * Bᵀ) i j = c * ∑ z : cube d r, sine r (e i).1 z * sine r (e j).1 z := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hA, hB, Matrix.transpose_apply, Matrix.of_apply]
      ring
    have h3 : ((e i).1 = (e j).1) ↔ i = j := by
      rw [← Subtype.ext_iff, e.injective.eq_iff]
    rw [h2, sine_orth d r _ _ (e i).2 (e j).2, Matrix.one_apply]
    simp only [h3]
    split_ifs
    · rw [hc, ← mul_pow]
      have h4 : (2 : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) / 2) = 1 := by
        have : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [h4, one_pow]
    · rw [mul_zero]
  have h5 : Bᵀ * A = 1 := mul_eq_one_comm.1 h1
  have h6 : ∑ k ∈ freqs d r, (∑ z, v z * sine r k z) ^ 2
      = ∑ i : cube d r, (∑ z, v z * sine r (e i).1 z) ^ 2 := by
    rw [← Finset.sum_coe_sort (freqs d r)]
    exact (Equiv.sum_comp e fun k => (∑ z, v z * sine r k.1 z) ^ 2).symm
  have h8 : ∀ i, c * (∑ z, v z * sine r (e i).1 z) ^ 2
      = ∑ z, ∑ w, v z * v w * (Bᵀ z i * A i w) := by
    intro i
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hA, hB, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have h7 : c * ∑ i : cube d r, (∑ z, v z * sine r (e i).1 z) ^ 2
      = ∑ z, ∑ w, v z * v w * (Bᵀ * A) z w := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h8 i]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
  rw [h6, h7, h5]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [Matrix.one_apply, sq]

end ArwIncompressibility
