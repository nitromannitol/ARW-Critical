/-
The differences of the killed Green function of a cube in `ℓ^{2d/(2d-1)}`. The difference of the
product kernel along a coordinate is one difference times `d - 1` one-dimensional kernels; the
survival factor comes from another coordinate. Interpolation between `ℓ¹` and `ℓ²` and integration
in time give the bound. On the line the exponent is `2`;
there the text splits the semigroup at half the time, and this file uses the energy identity of
the killed Green function instead.
-/
import ArwPoint.PieceDirBound
import ArwPoint.PotByParts
import ArwStacks.GreenBasic

open MeasureTheory Real
open scoped ENNReal

namespace ArwPoint

/-! ## One coordinate -/

/-- A backward difference of a function vanishing outside `[0, s)` costs no more than the forward
difference. -/
private lemma sum_diff_le (s : ℕ) (p : ℤ → ℝ) (hp : ∀ b, b < 0 ∨ (s : ℤ) ≤ b → p b = 0)
    (F : ℝ → ℝ) (hF : ∀ v, 0 ≤ F v) (hF0 : F 0 = 0) (hFn : ∀ v, F (-v) = F v) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    ∑ b ∈ Finset.Icc (-1 : ℤ) s, F (p (b + σ) - p b)
      ≤ ∑ b ∈ Finset.Icc (-1 : ℤ) s, F (p (b + 1) - p b) := by
  rcases hσ with rfl | rfl
  · exact le_rfl
  have e : ∑ b ∈ Finset.Icc (-1 : ℤ) s, F (p (b + -1) - p b)
      = ∑ b ∈ Finset.Icc (-2 : ℤ) ((s : ℤ) - 1), F (p (b + 1) - p b) := by
    have h := Finset.map_add_right_Icc (-2 : ℤ) ((s : ℤ) - 1) 1
    rw [show (-2 : ℤ) + 1 = -1 by ring, sub_add_cancel] at h
    rw [← h, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [addRightEmbedding_apply, add_neg_cancel_right]
    rw [← hFn, neg_sub]
  have h2 : F (p (-2 + 1) - p (-2)) = 0 := by
    rw [hp (-2 + 1) (Or.inl (by norm_num)), hp (-2) (Or.inl (by norm_num)), sub_zero, hF0]
  rw [e, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : (-2 : ℤ) ≤ (s : ℤ) - 1),
    Finset.sum_insert (by simp), h2, zero_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by norm_num) (by omega))
    fun _ _ _ => hF _

/-- The bounds of one coordinate, on the interval `[z - 1, z + s]`. -/
private lemma coord_bounds {C1 c C2 : ℝ} (s : ℕ) (τ : ℝ) (x : Fin s) (z σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1)
    (h1 : ∀ y, 0 ≤ killedLine s τ x y ∧ killedLine s τ x y ≤ C1 / Real.sqrt (1 + τ))
    (h2 : ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s τ x y ≤ 1)
    (h3 : ∑ y ∈ Finset.Icc (-1 : ℤ) s, |killedLine s τ x (y + 1) - killedLine s τ x y|
      ≤ C1 / Real.sqrt (1 + τ))
    (h4 : ∑ y ∈ Finset.Icc (-1 : ℤ) s, (killedLine s τ x (y + 1) - killedLine s τ x y) ^ 2
      ≤ C1 / (1 + τ) ^ ((3 : ℝ) / 2))
    (h5 : ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s τ x y ≤ C2 * Real.exp (-c * τ / (s : ℝ) ^ 2)) :
    let k : ℤ → ℝ := fun a => killedLine s τ x (a - z)
    let I : Finset ℤ := Finset.Icc (z - 1) (z + s)
    (∀ a, 0 ≤ k a) ∧ ∑ a ∈ I, |k a| ≤ 1 ∧
      ∑ a ∈ I, |k a| ≤ C2 * Real.exp (-c * τ / (s : ℝ) ^ 2) ∧
      ∑ a ∈ I, k a ^ 2 ≤ C1 / Real.sqrt (1 + τ) * ∑ a ∈ I, |k a| ∧
      ∑ a ∈ I, |k (a + σ) - k a| ≤ C1 / Real.sqrt (1 + τ) ∧
      ∑ a ∈ I, (k (a + σ) - k a) ^ 2 ≤ C1 / (1 + τ) ^ ((3 : ℝ) / 2) := by
  intro k I
  set p : ℤ → ℝ := killedLine s τ x with hpdef
  have hp : ∀ b, b < 0 ∨ (s : ℤ) ≤ b → p b = 0 := fun b hb => by
    simp only [hpdef, killedLine]
    exact dite_eq_right (by omega)
  have hI : ∀ G : ℤ → ℝ, ∑ a ∈ I, G (a - z) = ∑ b ∈ Finset.Icc (-1 : ℤ) s, G b := fun G => by
    have h := Finset.map_add_right_Icc (-1 : ℤ) (s : ℤ) z
    rw [show (-1 : ℤ) + z = z - 1 by ring, add_comm (s : ℤ)] at h
    simp only [I, ← h, Finset.sum_map, addRightEmbedding_apply, add_sub_cancel_right]
  have hk : ∀ a, 0 ≤ k a := fun a => (h1 _).1
  have hsum : ∑ a ∈ I, |k a| = ∑ y ∈ Finset.Ico (0 : ℤ) s, p y := by
    rw [Finset.sum_congr rfl fun a _ => abs_of_nonneg (hk a), hI p]
    refine (Finset.sum_subset (fun b hb => ?_) fun b _ hb => hp b ?_).symm
    · rw [Finset.mem_Ico] at hb
      exact Finset.mem_Icc.2 (by omega)
    · rw [Finset.mem_Ico] at hb
      omega
  have hd : ∀ F : ℝ → ℝ, (∀ v, 0 ≤ F v) → F 0 = 0 → (∀ v, F (-v) = F v) →
      ∑ a ∈ I, F (k (a + σ) - k a) ≤ ∑ b ∈ Finset.Icc (-1 : ℤ) s, F (p (b + 1) - p b) := by
    intro F hF hF0 hFn
    have e : ∀ a, k (a + σ) = p (a - z + σ) := fun a => by
      simp only [k]
      rw [add_sub_right_comm]
    rw [Finset.sum_congr rfl fun a _ => by rw [e a], hI fun b => F (p (b + σ) - p b)]
    exact sum_diff_le s p hp F hF hF0 hFn σ hσ
  refine ⟨hk, hsum ▸ h2, hsum ▸ h5, ?_,
    (hd (fun v => |v|) abs_nonneg abs_zero abs_neg).trans h3,
    (hd (fun v => v ^ 2) sq_nonneg (by ring) neg_sq).trans h4⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [sq, abs_of_nonneg (hk a)]
  exact mul_le_mul_of_nonneg_right (h1 _).2 (hk a)

/-! ## One direction over the box -/

/-- The sum of a product over a box, when one coordinate is special, another one gives an extra
factor and the rest are bounded by `q`. -/
private lemma prod_sum_le {d : ℕ} (I : Fin d → Finset ℤ) (h : Fin d → ℤ → ℝ)
    (h0 : ∀ j a, 0 ≤ h j a) (i l : Fin d) (hl : l ≠ i) {A B q : ℝ}
    (hi : ∑ a ∈ I i, h i a ≤ A) (hr : ∀ j, j ≠ i → ∑ a ∈ I j, h j a ≤ q)
    (hlB : ∑ a ∈ I l, h l a ≤ q * B) :
    ∑ y ∈ Fintype.piFinset I, ∏ j, h j (y j) ≤ A * (B * q ^ (d - 1)) := by
  have hn : ∀ j, 0 ≤ ∑ a ∈ I j, h j a := fun j => Finset.sum_nonneg fun a _ => h0 j a
  have hli : l ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩
  rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul hi ?_ (Finset.prod_nonneg fun j _ => hn j) ((hn i).trans hi)
  have hc : d - 1 = ((Finset.univ.erase i).erase l).card + 1 := by
    rw [Finset.card_erase_add_one hli, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_prod_erase _ _ hli, hc, pow_succ,
    show B * (q ^ ((Finset.univ.erase i).erase l).card * q)
      = q * B * q ^ ((Finset.univ.erase i).erase l).card by ring]
  refine mul_le_mul hlB ?_ (Finset.prod_nonneg fun j _ => hn j) ((hn l).trans hlB)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun j _ => hn j) fun j hj =>
    hr j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))

/-! ## Interpolation -/

/-- Interpolation of the `ℓ^a` sum, `1 < a < 2`, between `ℓ¹` and `ℓ²`. -/
private lemma sum_rpow_le {ι : Type*} (S : Finset ι) (v : ι → ℝ) {a : ℝ} (ha : 1 < a)
    (ha2 : a < 2) :
    ∑ i ∈ S, |v i| ^ a ≤ (∑ i ∈ S, |v i|) ^ (2 - a) * (∑ i ∈ S, v i ^ 2) ^ (a - 1) := by
  have h1 : (0 : ℝ) < 2 - a := by linarith
  have h2 : (0 : ℝ) < a - 1 := by linarith
  have hpq : (2 - a)⁻¹.HolderConjugate (a - 1)⁻¹ := by
    refine Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ h1).2 (by linarith), ?_⟩
    rw [inv_inv, inv_inv]
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S (f := fun i => |v i| ^ (2 - a))
    (g := fun i => |v i| ^ (2 * (a - 1))) hpq (fun _ _ => by positivity) fun _ _ => by positivity
  have e1 : ∀ i, |v i| ^ (2 - a) * |v i| ^ (2 * (a - 1)) = |v i| ^ a := fun i => by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) h1.le (by positivity)]
    ring_nf
  have e2 : ∀ i, (|v i| ^ (2 - a)) ^ (2 - a)⁻¹ = |v i| := fun i =>
    Real.rpow_rpow_inv (abs_nonneg _) h1.ne'
  have e3 : ∀ i, (|v i| ^ (2 * (a - 1))) ^ (a - 1)⁻¹ = v i ^ 2 := fun i => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel_right₀ h2.ne', Real.rpow_two, sq_abs]
  simpa only [e1, e2, e3, one_div, inv_inv] using h

/-! ## The bound at a fixed time -/

open ArwMonotonicity ArwDensity in
private lemma mem_shift_cube {d s : ℕ} {z x : Site d} (hx : x ∈ ArwDensity.shift d z (cube d s))
    (i : Fin d) : z i ≤ x i ∧ x i < z i + s := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hx
  have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hw i)
  simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply]
  omega

open ArwMonotonicity ArwDensity in
private lemma mem_box {d s : ℕ} {z y : Site d}
    (hy : y ∈ nbhd (ArwDensity.shift d z (cube d s))) :
    y ∈ Fintype.piFinset fun i => Finset.Icc (z i - 1) (z i + (s : ℤ)) := by
  refine Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_
  rcases Finset.mem_union.1 hy with h | h
  · have := mem_shift_cube h j
    omega
  obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 h
  have := mem_shift_cube hq j
  rcases eq_or_ne j e.1 with h' | h'
  · subst h'
    simp only [nbr, Function.update_self]
    split_ifs <;> omega
  · simp only [nbr, Function.update_of_ne h']
    omega

/-- The algebra of the exponents: `ℓ¹ ≲ X E` and `ℓ² ≲ X^{d+2} E` give `X^{3/2} E^{1/a}`. -/
private lemma interp_bound {d : ℕ} (hd : 2 ≤ d) {a P R X E S1 S2 : ℝ}
    (ha : a = 2 * d / (2 * d - 1)) (hP : 0 ≤ P) (hR : 0 ≤ R) (hX : 0 < X) (hE : 0 < E)
    (h1 : 0 ≤ S1) (h2 : 0 ≤ S2) (hS1 : S1 ≤ P * X * E) (hS2 : S2 ≤ R * X ^ (d + 2) * E) :
    S1 ^ (2 - a) * S2 ^ (a - 1)
      ≤ P ^ (2 - a) * R ^ (a - 1) * X ^ (3 * (d : ℝ) / (2 * d - 1)) * E := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h21 : (0 : ℝ) < 2 * d - 1 := by linarith
  have ha1 : 0 ≤ a - 1 := by
    rw [ha, sub_nonneg, one_le_div h21]
    linarith
  have ha2 : 0 ≤ 2 - a := by
    rw [ha, sub_nonneg, div_le_iff₀ h21]
    linarith
  have hexp : (2 - a) + ((d + 2 : ℕ) : ℝ) * (a - 1) = 3 * (d : ℝ) / (2 * d - 1) := by
    rw [ha]
    push_cast
    field_simp
    ring
  refine (mul_le_mul (Real.rpow_le_rpow h1 hS1 ha2) (Real.rpow_le_rpow h2 hS2 ha1)
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  have hE1 : E ^ (2 - a) * E ^ (a - 1) = E := by
    rw [← Real.rpow_add hE, show 2 - a + (a - 1) = 1 by ring, Real.rpow_one]
  rw [Real.mul_rpow (by positivity) hE.le, Real.mul_rpow hP hX.le,
    Real.mul_rpow (by positivity) hE.le, Real.mul_rpow hR (by positivity),
    ← Real.rpow_natCast X (d + 2), ← Real.rpow_mul hX.le, ← hexp, Real.rpow_add hX]
  linear_combination (P ^ (2 - a) * R ^ (a - 1) * X ^ (2 - a)
    * X ^ (((d + 2 : ℕ) : ℝ) * (a - 1))) * hE1

open ArwMonotonicity ArwDensity in
private lemma fixed_time {d : ℕ} (hd : 2 ≤ d) {C1 c C2 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hc : 0 ≤ c)
    (hK : ∀ (s : ℕ) (t : ℝ), 1 ≤ s → 0 ≤ t → ∀ x : Fin s,
      (∀ y, 0 ≤ killedLine s t x y ∧ killedLine s t x y ≤ C1 / Real.sqrt (1 + t)) ∧
      ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s t x y ≤ 1 ∧
      ∑ y ∈ Finset.Icc (-1 : ℤ) s, |killedLine s t x (y + 1) - killedLine s t x y|
        ≤ C1 / Real.sqrt (1 + t) ∧
      ∑ y ∈ Finset.Icc (-1 : ℤ) s, (killedLine s t x (y + 1) - killedLine s t x y) ^ 2
        ≤ C1 / (1 + t) ^ ((3 : ℝ) / 2))
    (hS : ∀ (s : ℕ) (t : ℝ), 1 ≤ s → 0 ≤ t → ∀ x : Fin s,
      ∑ y ∈ Finset.Ico (0 : ℤ) s, killedLine s t x y ≤ C2 * Real.exp (-c * t / (s : ℝ) ^ 2))
    {a : ℝ} (ha : a = 2 * d / (2 * d - 1)) (s : ℕ) (hs : 1 ≤ s) (z x : Site d)
    (hx : x ∈ ArwDensity.shift d z (cube d s)) (t : ℝ) (ht : 0 < t) :
    (∑ y ∈ nbhd (ArwDensity.shift d z (cube d s)), ∑ e : Fin d × Bool,
        |cubeKernel d s z t x (nbr y e) - cubeKernel d s z t x y| ^ a) ^ a⁻¹
      ≤ (2 * d : ℝ) ^ a⁻¹ * ((C1 * C2) ^ (2 - a) * (C1 ^ d * C2) ^ (a - 1)) ^ a⁻¹
          * (d : ℝ) ^ ((3 : ℝ) / 4)
        * (t ^ (-(3 / 4) : ℝ) * Real.exp (-(c / (2 * d) / (s : ℝ) ^ 2 * t))) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h21 : (0 : ℝ) < 2 * d - 1 := by linarith
  have ha1 : 1 < a := by
    rw [ha, one_lt_div h21]
    linarith
  have ha2 : a < 2 := by
    rw [ha, div_lt_iff₀ h21]
    linarith
  have ha0 : 0 < a := by linarith
  set τ : ℝ := t / d with hτdef
  have hτ : 0 < τ := by positivity
  set X : ℝ := (1 + τ) ^ (-(1 / 2) : ℝ) with hXdef
  set E : ℝ := Real.exp (-c * τ / (s : ℝ) ^ 2) with hEdef
  set I : Fin d → Finset ℤ := fun i => Finset.Icc (z i - 1) (z i + (s : ℤ)) with hIdef
  have hX : 0 < X := by positivity
  have hsqrt : C1 / Real.sqrt (1 + τ) = C1 * X := by
    rw [hXdef, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h32 : C1 / (1 + τ) ^ ((3 : ℝ) / 2) = C1 * X ^ 3 := by
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (-(1 / 2) : ℝ) * ((3 : ℕ) : ℝ) = -(3 / 2) by norm_num,
      Real.rpow_neg (by positivity), div_eq_mul_inv]
  have hxs : ∀ i, (x i - z i).toNat < s := fun i => by
    have := mem_shift_cube hx i
    omega
  set k : Fin d → ℤ → ℝ := fun i a => killedLine s τ ⟨(x i - z i).toNat, hxs i⟩ (a - z i) with hkdef
  have hker : ∀ y, cubeKernel d s z t x y = ∏ i, k i (y i) := fun y =>
    Finset.prod_congr rfl fun i _ => by rw [dite_eq_left (hxs i)]
  have hdir : ∀ e : Fin d × Bool,
      ∑ y ∈ Fintype.piFinset I, |cubeKernel d s z t x (nbr y e) - cubeKernel d s z t x y| ^ a
        ≤ (C1 * C2) ^ (2 - a) * (C1 ^ d * C2) ^ (a - 1) * X ^ (3 * (d : ℝ) / (2 * d - 1)) * E := by
    rintro ⟨i, b⟩
    set σ : ℤ := if b then 1 else -1 with hσdef
    have hσ : σ = 1 ∨ σ = -1 := by
      cases b <;> simp [hσdef]
    have hco := fun j => coord_bounds (C1 := C1) (c := c) (C2 := C2) s τ
      ⟨(x j - z j).toNat, hxs j⟩ (z j) σ hσ (hK s τ hs hτ.le _).1 (hK s τ hs hτ.le _).2.1
      (hK s τ hs hτ.le _).2.2.1 (hK s τ hs hτ.le _).2.2.2 (hS s τ hs hτ.le _)
    set H : Fin d → ℤ → ℝ := Function.update k i (fun a => k i (a + σ) - k i a) with hHdef
    have hHi : H i = fun a => k i (a + σ) - k i a := Function.update_self ..
    have hHj : ∀ j, j ≠ i → H j = k j := fun j hj => Function.update_of_ne hj ..
    have hdiff : ∀ y, cubeKernel d s z t x (nbr y (i, b)) - cubeKernel d s z t x y
        = ∏ j, H j (y j) := by
      intro y
      have e1 : ∏ j ∈ Finset.univ.erase i, k j (nbr y (i, b) j)
          = ∏ j ∈ Finset.univ.erase i, k j (y j) := Finset.prod_congr rfl fun j hj => by
        simp only [nbr, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have e2 : ∏ j ∈ Finset.univ.erase i, H j (y j) = ∏ j ∈ Finset.univ.erase i, k j (y j) :=
        Finset.prod_congr rfl fun j hj => by rw [hHj j (Finset.ne_of_mem_erase hj)]
      have e3 : nbr y (i, b) i = y i + σ := by
        simp only [nbr, Function.update_self, hσdef]
      rw [hker, hker, ← Finset.mul_prod_erase _ (fun j => k j (nbr y (i, b) j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => k j (y j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun j => H j (y j)) (Finset.mem_univ i), e1, e2, e3, hHi]
      ring
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    obtain ⟨l, hl⟩ := exists_ne i
    have hS1 : ∑ y ∈ Fintype.piFinset I, |∏ j, H j (y j)| ≤ C1 * C2 * X * E := by
      simp only [Finset.abs_prod]
      refine (prod_sum_le I (fun j a => |H j a|) (fun _ _ => abs_nonneg _) i l hl
        (A := C1 * X) (B := C2 * E) (q := 1) ?_ ?_ ?_).trans (le_of_eq (by ring))
      · rw [hHi, ← hsqrt]
        exact (hco i).2.2.2.2.1
      · intro j hj
        rw [hHj j hj]
        exact (hco j).2.1
      · rw [hHj l hl, one_mul]
        exact (hco l).2.2.1
    have hsq : ∀ j, ∑ a ∈ I j, k j a ^ 2 ≤ C1 * X * ∑ a ∈ I j, |k j a| := fun j => by
      rw [← hsqrt]
      exact (hco j).2.2.2.1
    have hS2 : ∑ y ∈ Fintype.piFinset I, (∏ j, H j (y j)) ^ 2
        ≤ C1 ^ d * C2 * X ^ (d + 2) * E := by
      simp only [← Finset.prod_pow]
      refine (prod_sum_le I (fun j a => H j a ^ 2) (fun _ _ => sq_nonneg _) i l hl
        (A := C1 * X ^ 3) (B := C2 * E) (q := C1 * X) ?_ ?_ ?_).trans
        (le_of_eq ?_)
      · rw [hHi, ← h32]
        exact (hco i).2.2.2.2.2
      · intro j hj
        rw [hHj j hj]
        exact (hsq j).trans (mul_le_of_le_one_right (by positivity) (hco j).2.1)
      · rw [hHj l hl]
        exact (hsq l).trans (mul_le_mul_of_nonneg_left (hco l).2.2.1 (by positivity))
      · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
    simp only [hdiff]
    exact (sum_rpow_le _ _ ha1 ha2).trans (interp_bound hd ha (by positivity) (by positivity)
      hX (Real.exp_pos _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) hS1 hS2)
  have hall : ∑ y ∈ nbhd (ArwDensity.shift d z (cube d s)), ∑ e : Fin d × Bool,
      |cubeKernel d s z t x (nbr y e) - cubeKernel d s z t x y| ^ a
      ≤ (2 * d : ℝ) * ((C1 * C2) ^ (2 - a) * (C1 ^ d * C2) ^ (a - 1)
        * X ^ (3 * (d : ℝ) / (2 * d - 1)) * E) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => mem_box hy)
      fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun e _ => hdir e).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have hXa : (X ^ (3 * (d : ℝ) / (2 * d - 1))) ^ a⁻¹ ≤ (d : ℝ) ^ ((3 : ℝ) / 4)
      * t ^ (-(3 / 4) : ℝ) := by
    have e : (-(1 / 2) : ℝ) * (3 * (d : ℝ) / (2 * d - 1) * a⁻¹) = -(3 / 4) := by
      rw [ha]
      field_simp
      ring
    rw [← Real.rpow_mul hX.le, hXdef, ← Real.rpow_mul (by positivity), e]
    refine (Real.rpow_le_rpow_of_nonpos hτ (by linarith) (by norm_num)).trans (le_of_eq ?_)
    rw [hτdef, Real.div_rpow ht.le (by positivity), Real.rpow_neg (Nat.cast_nonneg d),
      div_inv_eq_mul, mul_comm]
  have hEa : E ^ a⁻¹ ≤ Real.exp (-(c / (2 * d) / (s : ℝ) ^ 2 * t)) := by
    rw [hEdef, ← Real.exp_mul, Real.exp_le_exp]
    have h2 : (1 : ℝ) / 2 ≤ a⁻¹ := by
      rw [one_div]
      exact inv_anti₀ ha0 ha2.le
    have h0 : 0 ≤ c * τ / (s : ℝ) ^ 2 := by positivity
    have e1 : c / (2 * d) / (s : ℝ) ^ 2 * t = c * τ / (s : ℝ) ^ 2 * (1 / 2) := by
      rw [hτdef]
      ring
    rw [e1, neg_mul, neg_div, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left h2 h0
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    positivity) hall (inv_nonneg.2 ha0.le)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (Real.exp_pos _).le,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ (C1 * C2) ^ (2 - a) * (C1 ^ d * C2) ^ (a - 1))
      (by positivity : (0 : ℝ) ≤ X ^ (3 * (d : ℝ) / (2 * d - 1)))]
  have hK0 : 0 ≤ ((C1 * C2) ^ (2 - a) * (C1 ^ d * C2) ^ (a - 1)) ^ a⁻¹ := by positivity
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hXa hK0) hEa (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left h
    (by positivity : (0 : ℝ) ≤ (2 * d : ℝ) ^ a⁻¹)).trans_eq ?_
  ring

/-! ## Integration in time -/

/-- The integral triangle inequality in `ℓ^a` of a finite set. -/
private lemma lp_integral_le {J : Type*} [Fintype J] {a : ℝ} (ha : 1 ≤ a) (v : J → ℝ → ℝ)
    (hv : ∀ j, IntegrableOn (v j) (Set.Ioi 0)) (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Ioi 0))
    (h : ∀ t ∈ Set.Ioi (0 : ℝ), (∑ j, |v j t| ^ a) ^ a⁻¹ ≤ g t) :
    (∑ j, |∫ t in Set.Ioi 0, v j t| ^ a) ^ a⁻¹ ≤ ∫ t in Set.Ioi 0, g t := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.2 ha⟩
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have e : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha0
  have hn : ∀ f : PiLp (ENNReal.ofReal a) (fun _ : J => ℝ), ‖f‖ = (∑ j, |f j| ^ a) ^ a⁻¹ :=
    fun f => by
      rw [PiLp.norm_eq_sum (by rw [e]; linarith), e, one_div]
      simp only [Real.norm_eq_abs]
  set F : ℝ → PiLp (ENNReal.ofReal a) (fun _ : J => ℝ) := fun t => WithLp.toLp _ fun j => v j t
    with hF
  have hFi : IntegrableOn F (Set.Ioi 0) :=
    (PiLp.continuousLinearEquiv (ENNReal.ofReal a) ℝ
      (fun _ : J => ℝ)).symm.toContinuousLinearMap.integrable_comp
      (Integrable.of_eval (f := fun t j => v j t) hv)
  have e2 : ∀ j, (∫ t in Set.Ioi 0, F t) j = ∫ t in Set.Ioi 0, v j t := fun j =>
    ((PiLp.proj (𝕜 := ℝ) (ENNReal.ofReal a) (fun _ : J => ℝ) j).integral_comp_comm hFi).symm
  have h2 := norm_integral_le_of_norm_le (f := F) hg
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => by
      rw [hn]
      exact h t ht))
  rw [hn] at h2
  simpa only [e2] using h2

/-! ## The line -/

open ArwMonotonicity ArwDensity ArwStacks

open scoped Matrix in
/-- The killed Green matrix is symmetric. -/
private lemma greenMat_symm {d : ℕ} (V : Finset (Site d)) : (greenMat d V)ᵀ = greenMat d V := by
  have hsym : (walk d V)ᵀ = walk d V := by
    ext i j
    have h : Adj (j : Site d) (i : Site d) ↔ Adj (i : Site d) (j : Site d) := by
      unfold Adj
      rw [Finset.sum_congr rfl fun k _ => show ((j : Site d) k - (i : Site d) k).natAbs
        = ((i : Site d) k - (j : Site d) k).natAbs by omega]
    simp only [Matrix.transpose_apply, walk, Matrix.of_apply, h]
  rw [greenMat, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hsym]

/-- The Green function against its own Laplacian. -/
private lemma green_lap {d : ℕ} [NeZero d] (Q : Finset (Site d)) (x : Site d) (hx : x ∈ Q) :
    ∑ w ∈ Q, greenAt d Q x w * lapR (greenAt d Q x) w = greenAt d Q x x := by
  have h := PotByParts_holds d Q (Pi.single ⟨x, hx⟩ 1) (greenAt d Q x)
    fun y hy => dite_eq_right fun h => hy h.2
  have hpot : ∀ w : Q, pot d Q (Pi.single ⟨x, hx⟩ 1) w = greenAt d Q x w := fun w => by
    have e : greenAt d Q x w = greenMat d Q ⟨x, hx⟩ w := dite_eq_left ⟨hx, w.2⟩
    rw [e, pot, Matrix.mulVec_single_one, Matrix.col_apply]
    exact congrFun (congrFun (greenMat_symm Q) ⟨x, hx⟩) w
  simp only [hpot] at h
  rw [← Finset.sum_coe_sort Q fun w => greenAt d Q x w * lapR (greenAt d Q x) w, ← h]
  simp [Pi.single_apply]

/-- The energy identity of the killed Green function. -/
private lemma green_energy {d : ℕ} [NeZero d] (Q : Finset (Site d)) (x : Site d) (hx : x ∈ Q) :
    ∑ y ∈ nbhd Q, ∑ e : Fin d × Bool, (greenAt d Q x (nbr y e) - greenAt d Q x y) ^ 2
      = 4 * d * greenAt d Q x x := by
  set ψ : Site d → ℝ := greenAt d Q x with hψ
  have hψ0 : ∀ w ∉ Q, ψ w = 0 := fun w hw => dite_eq_right fun h => hw h.2
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hflip : ∀ F : Fin d × Bool → ℝ, ∑ e : Fin d × Bool, F (e.1, !e.2) = ∑ e, F e :=
    fun F => Equiv.sum_comp ((Equiv.refl (Fin d)).prodCongr
      ⟨not, not, Bool.not_not, Bool.not_not⟩) F
  have hback : ∀ (w : Site d) (e : Fin d × Bool), nbr (nbr w (e.1, !e.2)) e = w := fun w e => by
    have h := dirBound_nbr_nbr d w e.1 (!e.2)
    rwa [Bool.not_not] at h
  have hdir : ∀ e : Fin d × Bool, ∑ y ∈ nbhd Q, (ψ (nbr y e) - ψ y) ^ 2
      = ∑ w ∈ Q, (2 * ψ w ^ 2 - 2 * (ψ w * ψ (nbr w (e.1, !e.2)))) := by
    intro e
    have h1 := dirBound_sum_shift d Q ψ (fun y => ψ (nbr y e)) hψ0 e
    have h2 := dirBound_sum_shift d Q ψ ψ hψ0 e
    have h3 : ∑ y ∈ nbhd Q, ψ y ^ 2 = ∑ w ∈ Q, ψ w ^ 2 :=
      (Finset.sum_subset Finset.subset_union_left fun y _ hy => by rw [hψ0 y hy]; ring).symm
    simp only [hback] at h1
    calc ∑ y ∈ nbhd Q, (ψ (nbr y e) - ψ y) ^ 2
        = ∑ y ∈ nbhd Q, ψ (nbr y e) * ψ (nbr y e) - 2 * ∑ y ∈ nbhd Q, ψ (nbr y e) * ψ y
          + ∑ y ∈ nbhd Q, ψ y ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
          rw [← h1, ← h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring
  have hlap : ∑ w ∈ Q, ψ w * lapR ψ w = ψ x := green_lap Q x hx
  rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => hdir e, Finset.sum_comm, ← hlap,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf := hflip fun e => ψ (nbr w e)
  beta_reduce at hf
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, hf,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
    lapR, nbrAvg]
  push_cast
  field_simp
  ring

/-- The bound on the line, where the exponent is `2`. -/
private lemma gradGreen_line : ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ z : Site 1,
    ∀ x ∈ ArwDensity.shift 1 z (cube 1 s),
      (∑ y ∈ nbhd (ArwDensity.shift 1 z (cube 1 s)), ∑ e : Fin 1 × Bool,
          |greenAt 1 (ArwDensity.shift 1 z (cube 1 s)) x (nbr y e)
            - greenAt 1 (ArwDensity.shift 1 z (cube 1 s)) x y| ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
        ≤ C * (s : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, h⟩ := GreenBasicAll_holds 1 le_rfl
  refine ⟨(4 * C) ^ ((1 : ℝ) / 2), by positivity, fun s hs z x hx => ?_⟩
  have hG := ((h s hs z _ subset_rfl).2 ⟨x, hx⟩ ⟨x, hx⟩).2.2
  have e : greenAt 1 (ArwDensity.shift 1 z (cube 1 s)) x x
      = greenMat 1 (ArwDensity.shift 1 z (cube 1 s)) ⟨x, hx⟩ ⟨x, hx⟩ := dite_eq_left ⟨hx, hx⟩
  simp only [Real.rpow_two, sq_abs]
  rw [green_energy _ x hx, e, ← Real.mul_rpow (by positivity) (Nat.cast_nonneg s), one_div]
  rw [gBound_one] at hG
  refine Real.rpow_le_rpow ?_ ?_ (by norm_num)
  · have := ((h s hs z _ subset_rfl).2 ⟨x, hx⟩ ⟨x, hx⟩).1
    positivity
  · push_cast
    linarith

/-! ## The lemma -/

theorem PieceGradGreen_holds : PieceGradGreen := by
  intro hKL hLS hPG d hd1
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain rfl : d = 1 := by omega
    have ha : 2 * ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) - 1) = 2 := by norm_num
    simp only [ha]
    exact gradGreen_line
  obtain ⟨C, hK⟩ := hKL
  obtain ⟨c, hc, C', hS⟩ := hLS
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set C1 : ℝ := max C 1 with hC1def
  set C2 : ℝ := max C' 1 with hC2def
  have hC1 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC2 : 0 < C2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set a : ℝ := 2 * d / (2 * d - 1) with ha
  have ha1 : 1 ≤ a := by
    rw [ha, one_le_div (by linarith)]
    linarith
  set M : ℝ := (2 * d : ℝ) ^ a⁻¹ * ((C1 * C2) ^ (2 - a) * (C1 ^ d * C2) ^ (a - 1)) ^ a⁻¹
    * (d : ℝ) ^ ((3 : ℝ) / 4) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M * (2 * d / c) ^ ((1 : ℝ) / 4) * Real.Gamma (1 / 4),
    mul_pos (mul_pos hM0 (by positivity)) (Real.Gamma_pos_of_pos (by norm_num)),
    fun s hs z x hx => ?_⟩
  intro Q α₁
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set r : ℝ := c / (2 * d) / (s : ℝ) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  set v : ↥(nbhd Q) × (Fin d × Bool) → ℝ → ℝ := fun p t =>
    cubeKernel d s z t x (nbr p.1.1 p.2) - cubeKernel d s z t x p.1.1 with hv
  have hsum : ∀ F : Site d → Fin d × Bool → ℝ,
      ∑ p : ↥(nbhd Q) × (Fin d × Bool), F p.1.1 p.2 = ∑ y ∈ nbhd Q, ∑ e, F y e := fun F => by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_coe_sort (nbhd Q) fun y => ∑ e, F y e
  have hint : ∀ p, IntegrableOn (v p) (Set.Ioi 0) := fun p =>
    (hPG d (by omega) s hs z x hx _).1.sub (hPG d (by omega) s hs z x hx _).1
  have hgreen : ∀ p : ↥(nbhd Q) × (Fin d × Bool),
      greenAt d Q x (nbr p.1.1 p.2) - greenAt d Q x p.1.1 = ∫ t in Set.Ioi 0, v p t := fun p => by
    have h1 := hPG d (by omega) s hs z x hx (nbr p.1.1 p.2)
    have h2 := hPG d (by omega) s hs z x hx p.1.1
    rw [h1.2, h2.2]
    exact (integral_sub h1.1 h2.1).symm
  have hgi : IntegrableOn (fun t : ℝ => M * (t ^ (-(3 / 4) : ℝ) * Real.exp (-(r * t))))
      (Set.Ioi 0) := by
    refine Integrable.const_mul ?_ M
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(3 / 4)) (b := r)
      (by norm_num) one_pos hr0
    exact (by simpa only [Real.rpow_one, neg_mul] using h :
      IntegrableOn (fun t : ℝ => t ^ (-(3 / 4) : ℝ) * Real.exp (-(r * t))) (Set.Ioi 0))
  have hmain := lp_integral_le ha1 v hint _ hgi fun t ht => by
    rw [hsum fun y e => |cubeKernel d s z t x (nbr y e) - cubeKernel d s z t x y| ^ a]
    exact fixed_time hd hC1.le hC2.le hc.le
      (fun s t hs ht x => by
        obtain ⟨h1, h2, h3, h4⟩ := hK s t hs ht x
        have h0 : C ≤ C1 := le_max_left _ _
        exact ⟨fun y => ⟨(h1 y).1, (h1 y).2.trans (by gcongr)⟩, h2, h3.trans (by gcongr),
          h4.trans (by gcongr)⟩)
      (fun s t hs ht x => (hS s t hs ht x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
      ha s hs z x hx t ht
  have hval : ∫ t in Set.Ioi 0, M * (t ^ (-(3 / 4) : ℝ) * Real.exp (-(r * t)))
      = M * (2 * d / c) ^ ((1 : ℝ) / 4) * Real.Gamma (1 / 4) * (s : ℝ) ^ ((1 : ℝ) / 2) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 4) (r := r) (by norm_num) hr0
    rw [show (1 : ℝ) / 4 - 1 = -(3 / 4) by norm_num] at h
    have e : 1 / r = 2 * d / c * (s : ℝ) ^ 2 := by
      rw [hr]
      field_simp
    have e2 : ((s : ℝ) ^ 2) ^ ((1 : ℝ) / 4) = (s : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
      norm_num
    rw [integral_const_mul, h, e, Real.mul_rpow (by positivity) (by positivity), e2]
    ring
  rw [hval] at hmain
  simp only [← hgreen] at hmain
  rwa [hsum fun y e => |greenAt d Q x (nbr y e) - greenAt d Q x y| ^ a] at hmain

end ArwPoint
