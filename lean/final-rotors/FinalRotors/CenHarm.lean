/-
The harmonic part of the centre lemma: if `η = E⁰ + ∇g` with `E⁰` solenoidal and the moving average of `η`
is at most `N` on a large square, then the moving average of `E⁰` varies on `10 B` by `O(N log S + M / S)`.

The field `K * (Δ - ∇ Div)(1_Q η̂)` of the text is written with second differences of the kernel `K`.
-/
import FinalRotors.H3
import AlignedRotor.Harmonic

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit AlignedRotor.Harmonic Complex

namespace CenHarm

/-! ### The moving average as a sum of translates -/

/-- The offsets of the averaging square. -/
noncomputable def off (l : ℕ) : Finset Z2 := (Cen.box_finite 0 (l : ℝ)).toFinset

theorem off_bound {l : ℕ} {z : Z2} (hz : z ∈ off l) (k : Fin 2) : |(z k : ℝ)| ≤ (l : ℝ) / 2 := by
  obtain ⟨a, b, d, e⟩ := (Set.Finite.mem_toFinset _).1 hz
  simp only [Complex.zero_re, Complex.zero_im, zero_sub, zero_add] at a b d e
  refine abs_le.2 ?_
  fin_cases k
  · exact ⟨a, b.le⟩
  · exact ⟨d, e.le⟩

theorem box_shift (l : ℕ) (x : Z2) : boxAt (toC x) l = (fun z => x + z) '' boxAt 0 l := by
  ext y
  have h : y ∈ boxAt (toC x) l ↔ y - x ∈ boxAt 0 l := by
    simp only [boxAt, Set.mem_setOf_eq, toC, Complex.zero_re, Complex.zero_im, Pi.sub_apply, Int.cast_sub]
    constructor <;> rintro ⟨a, b, d, e⟩ <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [h]
  refine ⟨fun hy => ⟨y - x, hy, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  rwa [add_sub_cancel_left]

theorem boxAv_eq (l : ℕ) (f : Z2 → ℝ) (x : Z2) : boxAv l f x = (∑ z ∈ off l, f (x + z)) / (off l).card := by
  unfold boxAv avgOn off
  rw [box_shift, finsum_mem_image (add_right_injective x).injOn,
    Set.ncard_image_of_injective _ (add_right_injective x),
    finsum_mem_eq_finite_toFinset_sum _ (Cen.box_finite 0 (l : ℝ)),
    Set.ncard_eq_toFinset_card _ (Cen.box_finite 0 (l : ℝ))]

theorem boxAv_add (l : ℕ) (f g : Z2 → ℝ) (x : Z2) :
    boxAv l (fun p => f p + g p) x = boxAv l f x + boxAv l g x := by
  simp only [boxAv_eq, Finset.sum_add_distrib, add_div]

theorem boxAv_sub (l : ℕ) (f g : Z2 → ℝ) (x : Z2) :
    boxAv l (fun p => f p - g p) x = boxAv l f x - boxAv l g x := by
  simp only [boxAv_eq, Finset.sum_sub_distrib, sub_div]

theorem boxAv_shift (l : ℕ) (f : Z2 → ℝ) (v x : Z2) : boxAv l (fun p => f (p + v)) x = boxAv l f (x + v) := by
  simp only [boxAv_eq, add_right_comm x]

theorem boxAv_congr {l : ℕ} {f g : Z2 → ℝ} {x : Z2} (h : ∀ z ∈ off l, f (x + z) = g (x + z)) :
    boxAv l f x = boxAv l g x := by
  rw [boxAv_eq, boxAv_eq, Finset.sum_congr rfl h]

theorem boxAv_abs_le {l : ℕ} {f : Z2 → ℝ} {x : Z2} {B : ℝ} (hB : 0 ≤ B) (h : ∀ z ∈ off l, |f (x + z)| ≤ B) :
    |boxAv l f x| ≤ B := by
  rw [boxAv_eq, abs_div, Nat.abs_cast]
  rcases (off l).card.eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact hB
  have h0' : (0 : ℝ) < (off l).card := by exact_mod_cast h0
  rw [div_le_iff₀ h0']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B h).trans_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

/-! ### Differences -/

theorem step0 : step 0 = unitStep 0 := by
  funext k; fin_cases k <;> simp [step, unitStep]

theorem step1 : step 1 = unitStep 1 := by
  funext k; fin_cases k <;> simp [step, unitStep]

theorem step2 : step 2 = -unitStep 0 := by
  funext k; fin_cases k <;> simp [step, unitStep]

theorem step3 : step 3 = -unitStep 1 := by
  funext k; fin_cases k <;> simp [step, unitStep]

/-- `Δ - ∇ Div` kills gradients. -/
theorem lap_div_grad (E : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ) (i : Fin 2) (x : Z2) :
    lap (fun p => E i p + (g (p + unitStep i) - g p)) x
        - (divg (fun j p => E j p + (g (p + unitStep j) - g p)) (x + unitStep i)
          - divg (fun j p => E j p + (g (p + unitStep j) - g p)) x)
      = lap (E i) x - (divg E (x + unitStep i) - divg E x) := by
  simp only [lap, divg, Fin.sum_univ_four, Fin.sum_univ_two, step0, step1, step2, step3]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> abel_nf

theorem lap_sub (f g : Z2 → ℝ) (x : Z2) : lap (fun p => f p - g p) x = lap f x - lap g x := by
  simp only [lap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem lap_sum {ι : Type*} (s : Finset ι) (F : ι → Z2 → ℝ) (x : Z2) :
    lap (fun p => ∑ j ∈ s, F j p) x = ∑ j ∈ s, lap (F j) x := by
  simp only [lap, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem lap_mul_const (f : Z2 → ℝ) (a : ℝ) (x : Z2) : lap (fun p => f p * a) x = lap f x * a := by
  simp only [lap, Finset.sum_mul, sub_mul]

theorem lap_kernel_at (v x : Z2) : lap (fun p => potentialKernel 2 (p - v)) x = if x = v then 1 else 0 := by
  rw [← lap_kernel_sub]
  unfold lap
  simp only [add_sub_right_comm]

/-! ### The kernel field -/

/-- The second difference of the kernel. -/
noncomputable def DD (i j : Fin 2) (u : Z2) : ℝ :=
  potentialKernel 2 (u + unitStep j + unitStep i) - potentialKernel 2 (u + unitStep j)
    - potentialKernel 2 (u + unitStep i) + potentialKernel 2 u

theorem DD_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ i j u, |DD i j u| ≤ C * ((1 + zdNorm u) ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := kernelDifferences_holds 2 (by norm_num)
  refine ⟨max C 0, le_max_right _ _, fun i j u => ?_⟩
  have hu : ∀ e ∈ [unitStep i, unitStep j], zdNorm e = 1 := by
    intro e he
    rcases List.mem_pair.1 he with rfl | rfl <;> exact PolynomialGrowth.zdNorm_single _
  have h := hC [unitStep i, unitStep j] rfl hu u
  have e : [unitStep i, unitStep j].foldr latticeDiff (potentialKernel 2) u = DD i j u := by
    simp only [List.foldr, latticeDiff, DD, add_right_comm u (unitStep i) (unitStep j)]
    ring
  rw [e, div_eq_mul_inv] at h
  have : 0 ≤ zdNorm u := Real.sqrt_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- The kernel applied to `(Δ - ∇ Div) q`. -/
noncomputable def W (Q : Finset Z2) (q : Fin 2 → Z2 → ℝ) (i : Fin 2) (x : Z2) : ℝ :=
  q i x - ∑ j, ∑ y ∈ Q, DD i j (x - y - unitStep j) * q j y

theorem lap_DD (i j : Fin 2) (y x : Z2) : lap (fun p => DD i j (p - y - unitStep j)) x =
    (if y = x + unitStep i then 1 else 0) - (if y = x then 1 else 0)
      - (if y = x + unitStep i - unitStep j then 1 else 0) + (if y = x - unitStep j then 1 else 0) := by
  have e : (fun p => DD i j (p - y - unitStep j)) = fun p =>
      potentialKernel 2 (p - (y - unitStep i)) - potentialKernel 2 (p - y)
        - potentialKernel 2 (p - (y + unitStep j - unitStep i)) + potentialKernel 2 (p - (y + unitStep j)) := by
    funext p
    have h1 : p - y - unitStep j + unitStep j + unitStep i = p - (y - unitStep i) := by abel
    have h2 : p - y - unitStep j + unitStep j = p - y := by abel
    have h3 : p - y - unitStep j + unitStep i = p - (y + unitStep j - unitStep i) := by abel
    have h4 : p - y - unitStep j = p - (y + unitStep j) := by abel
    unfold DD
    rw [h1, h2, h3, h4]
  have add : ∀ f g : Z2 → ℝ, lap (fun p => f p + g p) x = lap f x + lap g x := fun f g => by
    simp only [lap, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [e, add, lap_sub, lap_sub, lap_kernel_at, lap_kernel_at, lap_kernel_at, lap_kernel_at]
  have c1 : (x = y - unitStep i) = (y = x + unitStep i) := propext
    ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have c2 : (x = y) = (y = x) := propext eq_comm
  have c3 : (x = y + unitStep j - unitStep i) = (y = x + unitStep i - unitStep j) := propext
    ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  have c4 : (x = y + unitStep j) = (y = x - unitStep j) := propext
    ⟨fun h => by rw [h]; abel, fun h => by rw [h]; abel⟩
  simp only [c1, c2, c3, c4]

theorem lap_W (Q : Finset Z2) (q : Fin 2 → Z2 → ℝ) (hq : ∀ j, ∀ y ∉ Q, q j y = 0) (i : Fin 2) (x : Z2) :
    lap (W Q q i) x = lap (q i) x - (divg q (x + unitStep i) - divg q x) := by
  have pick : ∀ j v, ∑ y ∈ Q, (if y = v then (1 : ℝ) else 0) * q j y = q j v := by
    intro j v
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hq j v h).symm
  unfold W
  rw [lap_sub, lap_sum]
  congr 1
  unfold divg
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lap_sum]
  simp only [lap_mul_const, lap_DD, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, pick]
  ring

theorem sum_inv_sq_log (N : ℕ) : ∑ y ∈ square 0 N, ((1 + zdNorm y) ^ 2)⁻¹ ≤ 1 + 8 * Real.log (N + 1) := by
  induction N with
  | zero =>
    have : square 0 0 = {0} := by
      ext x
      simp [mem_square, funext_iff]
    simp [this, zdNorm]
  | succ N ih =>
    have hsub : square 0 N ⊆ square 0 (N + 1) := fun x hx => mem_square.2 fun i => by
      have := mem_square.1 hx i
      push_cast
      omega
    have hcard : ((square 0 (N + 1) \ square 0 N).card : ℝ) = 8 * N + 8 := by
      rw [Finset.card_sdiff_of_subset hsub, card_square, card_square,
        Nat.cast_sub (Nat.pow_le_pow_left (by omega) 2)]
      push_cast
      ring
    have hterm : ∀ y ∈ square 0 (N + 1) \ square 0 N, ((1 + zdNorm y) ^ 2)⁻¹ ≤ (((N : ℝ) + 2) ^ 2)⁻¹ := by
      intro y hy
      rw [Finset.mem_sdiff, mem_square, mem_square, not_forall] at hy
      obtain ⟨_, i, hi⟩ := hy
      have hi' : (N : ℤ) + 1 ≤ |y i| := by
        simp only [Pi.zero_apply, sub_zero, not_le] at hi
        omega
      have h1 : (N : ℝ) + 1 ≤ zdNorm y := by
        have h2 := coord_le_norm y 0 i
        rw [← toC_sub', sub_zero, ← zdNorm_eq_norm] at h2
        have h3 : (N : ℝ) + 1 ≤ |(y i : ℝ)| := by exact_mod_cast hi'
        simp only [Pi.zero_apply, Int.cast_zero, sub_zero] at h2
        linarith
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hshell : ∑ y ∈ square 0 (N + 1) \ square 0 N, ((1 + zdNorm y) ^ 2)⁻¹ ≤ 8 * ((N : ℝ) + 2)⁻¹ := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hlog : ((N : ℝ) + 2)⁻¹ ≤ Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) := by
      have h := Real.one_sub_inv_le_log_of_pos (x := ((N : ℝ) + 2) / ((N : ℝ) + 1)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity), inv_div] at h
      refine le_trans (le_of_eq ?_) h
      field_simp
      ring
    rw [← Finset.sum_sdiff hsub]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = N + 2 by ring]
    linarith

theorem W_bound {C N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hDD : ∀ i j u, |DD i j u| ≤ C * ((1 + zdNorm u) ^ 2)⁻¹)
    (c0 : Z2) (n : ℕ) (q : Fin 2 → Z2 → ℝ) (hq : ∀ j y, |q j y| ≤ N) (i : Fin 2) {x : Z2}
    (hx : x ∈ square c0 n) :
    |W (square c0 n) q i x| ≤ N + 2 * (C * N * (1 + 8 * Real.log (2 * n + 2))) := by
  have row : ∀ j : Fin 2, ∑ y ∈ square c0 n, ((1 + zdNorm (x - y - unitStep j)) ^ 2)⁻¹
      ≤ 1 + 8 * Real.log (2 * n + 2) := by
    intro j
    have hinj : Set.InjOn (fun y => x - y - unitStep j) (square c0 n) := fun y _ y' _ h =>
      sub_right_injective (sub_left_injective h)
    have hsub : (square c0 n).image (fun y => x - y - unitStep j) ⊆ square 0 (2 * n + 1) := by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
      refine mem_square.2 fun k => ?_
      have h1 := abs_le.1 (mem_square.1 hx k)
      have h2 := abs_le.1 (mem_square.1 hy k)
      have h3 : 0 ≤ unitStep j k ∧ unitStep j k ≤ 1 := by
        unfold unitStep
        rw [Pi.single_apply]
        split <;> simp
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
      rw [abs_le]
      push_cast
      omega
    have := Finset.sum_image (f := fun u : Z2 => ((1 + zdNorm u) ^ 2)⁻¹) hinj
    rw [← this]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => by
      have : 0 ≤ zdNorm u := Real.sqrt_nonneg _
      positivity).trans ((sum_inv_sq_log _).trans (le_of_eq ?_))
    push_cast
    ring_nf
  have part : ∀ j : Fin 2, |∑ y ∈ square c0 n, DD i j (x - y - unitStep j) * q j y|
      ≤ C * N * (1 + 8 * Real.log (2 * n + 2)) := by
    intro j
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun y => C * N * ((1 + zdNorm (x - y - unitStep j)) ^ 2)⁻¹)
      fun y _ => ?_) ?_
    · rw [abs_mul]
      have : 0 ≤ zdNorm (x - y - unitStep j) := Real.sqrt_nonneg _
      refine (mul_le_mul (hDD _ _ _) (hq j y) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row j) (mul_nonneg hC hN)
  unfold W
  refine (abs_sub _ _).trans (add_le_add (hq i x) ?_)
  rw [Fin.sum_univ_two, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (part 0) (part 1))

/-! ### From differences to the oscillation -/

theorem line_bound (h : ℤ → ℝ) (δ : ℝ) (a b : ℤ) (hab : a ≤ b)
    (hd : ∀ t, a ≤ t → t < b → |h (t + 1) - h t| ≤ δ) : |h b - h a| ≤ ((b : ℝ) - a) * δ := by
  rw [← sum_Ico_int_sub h hab]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ δ fun t ht =>
    hd t (Finset.mem_Ico.1 ht).1 (Finset.mem_Ico.1 ht).2).trans_eq ?_
  have e : (((b - a).toNat : ℕ) : ℝ) = (b : ℝ) - a := by
    have : (((b - a).toNat : ℕ) : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [Int.card_Ico, nsmul_eq_mul, e]

theorem line_bound' (h : ℤ → ℝ) (δ : ℝ) (a b : ℤ) (hd : ∀ t, min a b ≤ t → t < max a b → |h (t + 1) - h t| ≤ δ) :
    |h b - h a| ≤ |(b : ℝ) - a| * δ := by
  rcases le_total a b with hab | hab
  · rw [abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 hab : (a : ℝ) ≤ b))]
    exact line_bound h δ a b hab fun t h1 h2 => hd t (by omega) (by omega)
  · rw [abs_sub_comm, abs_sub_comm (b : ℝ), abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 hab : (b : ℝ) ≤ a))]
    exact line_bound h δ b a hab fun t h1 h2 => hd t (by omega) (by omega)

theorem path_bound (f : Z2 → ℝ) (c0 : Z2) (K : ℤ) (δ : ℝ)
    (hd : ∀ p : Z2, (∀ k, |p k - c0 k| ≤ K) → ∀ d, |AlignedRotor.sdiff d f p| ≤ δ) (x y : Z2)
    (hx : ∀ k, |x k - c0 k| ≤ K) (hy : ∀ k, |y k - c0 k| ≤ K) :
    |f x - f y| ≤ (|(x 0 : ℝ) - y 0| + |(x 1 : ℝ) - y 1|) * δ := by
  have vec : ∀ p : Z2, p = ![p 0, p 1] := fun p => by
    funext k; fin_cases k <;> rfl
  have reg : ∀ s t : ℤ, |s - c0 0| ≤ K → |t - c0 1| ≤ K → ∀ k, |(![s, t] : Z2) k - c0 k| ≤ K := by
    intro s t hs ht k
    fin_cases k
    · exact hs
    · exact ht
  have h0 : |f ![x 0, x 1] - f ![y 0, x 1]| ≤ |(x 0 : ℝ) - y 0| * δ := by
    refine line_bound' (fun t => f ![t, x 1]) δ (y 0) (x 0) fun t h1 h2 => ?_
    have ht : |t - c0 0| ≤ K := by
      have a := abs_le.1 (hx 0)
      have b := abs_le.1 (hy 0)
      exact abs_le.2 ⟨by omega, by omega⟩
    have e : (![t, x 1] : Z2) + step 0 = ![t + 1, x 1] := by
      funext k; fin_cases k <;> simp [step]
    have h := hd ![t, x 1] (reg _ _ ht (hx 1)) 0
    unfold AlignedRotor.sdiff at h
    rwa [e] at h
  have h1 : |f ![y 0, x 1] - f ![y 0, y 1]| ≤ |(x 1 : ℝ) - y 1| * δ := by
    refine line_bound' (fun t => f ![y 0, t]) δ (y 1) (x 1) fun t h1 h2 => ?_
    have ht : |t - c0 1| ≤ K := by
      have a := abs_le.1 (hx 1)
      have b := abs_le.1 (hy 1)
      exact abs_le.2 ⟨by omega, by omega⟩
    have e : (![y 0, t] : Z2) + step 1 = ![y 0, t + 1] := by
      funext k; fin_cases k <;> simp [step]
    have h := hd ![y 0, t] (reg _ _ (hy 0) ht) 1
    unfold AlignedRotor.sdiff at h
    rwa [e] at h
  rw [vec x, vec y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_mul]
  exact (abs_sub_le _ (f ![y 0, x 1]) _).trans (add_le_add h0 h1)

theorem mem_box {c : ℂ} {L a : ℝ} {p c0 : Z2} (hc : c0 = ![⌊c.re⌋, ⌊c.im⌋])
    (hp : ∀ k, |(p k : ℝ) - c0 k| ≤ a) (ha : a + 1 < L / 2) : p ∈ boxAt c L := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  subst hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have a0 := Int.floor_le c.re
  have a1 := Int.lt_floor_add_one c.re
  have b0 := Int.floor_le c.im
  have b1 := Int.lt_floor_add_one c.im
  exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩

end CenHarm

open CenHarm in
set_option maxHeartbeats 1000000 in
theorem cen_harm_holds : cen_harm := by
  obtain ⟨C2, hC2, hDD⟩ := DD_bound
  obtain ⟨Ch, hCh, hharm⟩ := harmonic_differences_sum
  set A : ℝ := 1 + 50 * C2 with hA
  refine ⟨(9 * 80 * Ch + 2) * A, 100, ?_⟩
  intro S l hS hl c E0 η g M N hdiv hE hη hηb i x hx y hy
  have S0' : (0 : ℝ) < S := by linarith
  have S1 : (1 : ℝ) ≤ S := by linarith
  have SS : 100 * S ≤ S ^ 2 := by nlinarith
  have M0 : 0 ≤ M := by
    obtain ⟨p, hp⟩ := Cen.box_nonempty c (show (1 : ℝ) ≤ 5 * S ^ 2 by nlinarith)
    exact (abs_nonneg _).trans (hE 0 p hp)
  have N0 : 0 ≤ N := by
    obtain ⟨p, hp⟩ := Cen.box_nonempty c (show (1 : ℝ) ≤ 2 * S ^ 2 by nlinarith)
    exact (abs_nonneg _).trans (hηb 0 p hp)
  set c0 : Z2 := ![⌊c.re⌋, ⌊c.im⌋] with hc0
  set n : ℕ := ⌊S ^ 2 / 2⌋₊ with hn
  have nle : (n : ℝ) ≤ S ^ 2 / 2 := Nat.floor_le (by positivity)
  have nge : S ^ 2 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  set Q : Finset Z2 := square c0 n with hQ
  have coordQ : ∀ p ∈ Q, ∀ k, |(p k : ℝ) - c0 k| ≤ S ^ 2 / 2 := fun p hp k => by
    have h : |(p k : ℝ) - c0 k| ≤ (n : ℝ) := by exact_mod_cast mem_square.1 hp k
    exact h.trans nle
  have near : ∀ p ∈ Q, ∀ z ∈ off l, p + z ∈ boxAt c (5 * S ^ 2) := fun p hp z hz => by
    refine mem_box (a := S ^ 2 / 2 + S / 2) hc0 (fun k => ?_) (by nlinarith)
    have h1 := abs_le.1 (coordQ p hp k)
    have h2 := abs_le.1 (off_bound hz k)
    rw [Pi.add_apply, Int.cast_add, abs_le]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  set Eh : Fin 2 → Z2 → ℝ := fun j p => boxAv l (E0 j) p with hEh
  set ηh : Fin 2 → Z2 → ℝ := fun j p => boxAv l (η j) p with hηh
  set gh : Z2 → ℝ := fun p => boxAv l g p with hgh
  set q : Fin 2 → Z2 → ℝ := fun j p => if p ∈ Q then ηh j p else 0 with hq
  have qoff : ∀ j, ∀ p ∉ Q, q j p = 0 := fun j p hp => if_neg hp
  have qb : ∀ j p, |q j p| ≤ N := fun j p => by
    by_cases hp : p ∈ Q
    · simp only [hq, if_pos hp]
      exact hηb j p (mem_box hc0 (coordQ p hp) (by nlinarith))
    · rw [qoff j p hp, abs_zero]
      exact N0
  set T : Fin 2 → Z2 → ℝ := fun j p => Eh j p + (gh (p + unitStep j) - gh p) with hT
  have qT : ∀ j, ∀ p ∈ Q, q j p = T j p := fun j p hp => by
    simp only [hq, if_pos hp, hηh, hT, hEh, hgh]
    rw [← boxAv_shift, ← boxAv_sub, ← boxAv_add]
    exact boxAv_congr fun z hz => hη j _ (near p hp z hz)
  have Ediv : ∀ p ∈ Q, divg Eh p = 0 := fun p hp => by
    have e : divg Eh p = boxAv l (fun w => divg E0 w) p := by
      simp only [divg, Fin.sum_univ_two, hEh, sub_eq_add_neg p]
      rw [← boxAv_shift, ← boxAv_shift, ← boxAv_sub, ← boxAv_sub, ← boxAv_add]
      simp only [sub_eq_add_neg]
    rw [e]
    have h0 : boxAv l (fun w => divg E0 w) p = boxAv l (fun _ => 0) p :=
      boxAv_congr fun z hz => hdiv _ (near p hp z hz)
    rw [h0, boxAv_eq, Finset.sum_const_zero, zero_div]
  set H : Z2 → ℝ := fun p => Eh i p - W Q q i p with hH
  -- `H` is harmonic away from the rim of `Q`
  have harm : ∀ p : Z2, (∀ k, |p k - c0 k| ≤ (n : ℤ) - 2) → lap H p = 0 := by
    intro p hp
    have inQ : ∀ v : Z2, (∀ k, -2 ≤ v k ∧ v k ≤ 2) → p + v ∈ Q := fun v hv => by
      refine mem_square.2 fun k => ?_
      have h1 := abs_le.1 (hp k)
      have h2 := hv k
      rw [Pi.add_apply, abs_le]
      omega
    have unit : ∀ (j k : Fin 2), 0 ≤ unitStep j k ∧ unitStep j k ≤ 1 := fun j k => by
      unfold unitStep
      rw [Pi.single_apply]
      split <;> simp
    have p0 : p ∈ Q := by simpa using inQ 0 (by simp)
    have ps : ∀ d, p + step d ∈ Q := fun d => inQ _ fun k => by
      fin_cases d <;> fin_cases k <;> simp [step]
    have pe : p + unitStep i ∈ Q := inQ _ fun k => by
      have := unit i k
      omega
    have pm : ∀ j, p - unitStep j ∈ Q := fun j => by
      rw [sub_eq_add_neg]
      refine inQ _ fun k => ?_
      have := unit j k
      rw [Pi.neg_apply]
      omega
    have pem : ∀ j, p + unitStep i - unitStep j ∈ Q := fun j => by
      rw [add_sub_assoc]
      refine inQ _ fun k => ?_
      have := unit i k
      have := unit j k
      rw [Pi.sub_apply]
      omega
    have l1 : lap (q i) p = lap (T i) p := by
      unfold lap
      exact Finset.sum_congr rfl fun d _ => by rw [qT i _ (ps d), qT i _ p0]
    have d1 : divg q (p + unitStep i) = divg T (p + unitStep i) := by
      unfold divg
      exact Finset.sum_congr rfl fun j _ => by rw [qT j _ pe, qT j _ (pem j)]
    have d2 : divg q p = divg T p := by
      unfold divg
      exact Finset.sum_congr rfl fun j _ => by rw [qT j _ p0, qT j _ (pm j)]
    have key := lap_div_grad Eh gh i p
    rw [Ediv _ pe, Ediv _ p0, sub_zero, sub_zero] at key
    rw [hH, lap_sub, lap_W Q q qoff, l1, d1, d2]
    exact sub_eq_zero.2 key.symm
  set L : ℝ := Real.log S with hL
  have L1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le S0']
    linarith [Real.exp_one_lt_d9]
  have Wb : ∀ p ∈ Q, |W Q q i p| ≤ A * N * L := by
    intro p hp
    refine (W_bound hC2 N0 hDD c0 n q qb i hp).trans ?_
    have hlog : Real.log (2 * n + 2) ≤ 3 * L := by
      have h1 : (2 * (n : ℝ) + 2) ≤ S ^ 3 := by nlinarith
      refine (Real.log_le_log (by positivity) h1).trans_eq ?_
      rw [Real.log_pow]
      norm_num [hL]
    have h2 : 1 + 8 * Real.log (2 * n + 2) ≤ 25 * L := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC2 N0)
    have h4 : N ≤ N * L := le_mul_of_one_le_right N0 L1
    have e : A * N * L = N * L + 2 * (C2 * N * (25 * L)) := by rw [hA]; ring
    linarith
  set B : ℝ := M + A * N * L with hB
  have A1 : 1 ≤ A := by rw [hA]; linarith
  have B0 : 0 ≤ B := by
    have : 0 ≤ A * N * L := mul_nonneg (mul_nonneg (by linarith) N0) (by linarith)
    linarith
  have Hb : ∀ p ∈ Q, |H p| ≤ B := fun p hp => by
    refine (abs_sub _ _).trans (add_le_add ?_ (Wb p hp))
    exact boxAv_abs_le M0 fun z hz => hE i _ (near p hp z hz)
  set K : ℤ := ⌊6 * S⌋ with hK
  have Kle : (K : ℝ) ≤ 6 * S := Int.floor_le _
  have hd : ∀ p : Z2, (∀ k, |p k - c0 k| ≤ K) → ∀ d, |AlignedRotor.sdiff d H p| ≤ 9 * Ch * B / (S ^ 2 / 4) := by
    intro p hp d
    set R : ℝ := S ^ 2 / 4 with hR
    have R20 : 20 ≤ R := by rw [hR]; nlinarith
    have R0 : 0 < R := by linarith
    have inner : ∀ u ∈ latBall (toC p) R, ∀ k, |u k - c0 k| ≤ (n : ℤ) - 2 := by
      intro u hu k
      have h1 : |(u k : ℝ) - p k| ≤ R := (coord_le_norm u p k).trans (mem_latBall.1 hu)
      have h2 : |(p k : ℝ) - c0 k| ≤ 6 * S := le_trans (by exact_mod_cast hp k) Kle
      have h3 : |(u k : ℝ) - c0 k| ≤ (n : ℝ) - 2 := by
        refine (abs_sub_le _ (p k : ℝ) _).trans ((add_le_add h1 h2).trans ?_)
        rw [hR]
        nlinarith
      exact_mod_cast h3
    have h := (hharm R p H R20 fun u hu => harm u (inner u hu)).1 d
    have hsum : ∑ u ∈ latBall (toC p) R, |H u| ≤ 9 * R ^ 2 * B := by
      refine (Finset.sum_le_card_nsmul _ _ B fun u hu => Hb u ?_).trans ?_
      · refine mem_square.2 fun k => (inner u hu k).trans (by omega)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ((card_latBall_le p R0.le).trans ?_) B0
      nlinarith
    refine h.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
    field_simp
  -- the points of `10 B`
  have ten : ∀ p ∈ boxAt c (10 * S), (∀ k, |p k - c0 k| ≤ K) ∧ p ∈ Q := by
    intro p hp
    obtain ⟨a, b, d, e⟩ := hp
    have a0 := Int.floor_le c.re
    have a1 := Int.lt_floor_add_one c.re
    have b0 := Int.floor_le c.im
    have b1 := Int.lt_floor_add_one c.im
    have h : ∀ k, |(p k : ℝ) - c0 k| ≤ 6 * S := by
      intro k
      rw [abs_le]
      fin_cases k <;> simp only [hc0, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        constructor <;> linarith
    have hk : ∀ k, |p k - c0 k| ≤ K := fun k => Int.le_floor.2 (by exact_mod_cast h k)
    refine ⟨hk, mem_square.2 fun k => ?_⟩
    have h' : |(p k : ℝ) - c0 k| ≤ (n : ℝ) := (h k).trans (by nlinarith)
    exact_mod_cast h'
  obtain ⟨xK, xQ⟩ := ten x hx
  obtain ⟨yK, yQ⟩ := ten y hy
  have dist : ∀ k, |(x k : ℝ) - y k| ≤ 10 * S := by
    intro k
    obtain ⟨a, b, d, e⟩ := hx
    obtain ⟨a', b', d', e'⟩ := hy
    rw [abs_le]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith
  have osc := path_bound H c0 K _ hd x y xK yK
  have δ0 : 0 ≤ 9 * Ch * B / (S ^ 2 / 4) := by positivity
  have osc' : |H x - H y| ≤ 9 * 80 * Ch * B / S := by
    refine osc.trans ((mul_le_mul_of_nonneg_right (add_le_add (dist 0) (dist 1)) δ0).trans_eq ?_)
    field_simp
    ring
  have split : boxAv l (E0 i) x - boxAv l (E0 i) y = (H x - H y) + W Q q i x - W Q q i y := by
    simp only [hH, hEh]
    ring
  rw [split]
  have h1 := abs_sub (H x - H y + W Q q i x) (W Q q i y)
  have h2 := abs_add_le (H x - H y) (W Q q i x)
  have h3 := Wb x xQ
  have h4 := Wb y yQ
  have hBS : 9 * 80 * Ch * B / S ≤ 9 * 80 * Ch * (M / S) + 9 * 80 * Ch * (A * N * L) := by
    have e : 9 * 80 * Ch * B / S = 9 * 80 * Ch * (M / S) + 9 * 80 * Ch * (A * N * L / S) := by rw [hB]; ring
    have : A * N * L / S ≤ A * N * L :=
      div_le_self (mul_nonneg (mul_nonneg (by linarith) N0) (by linarith)) S1
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 9 * 80 * Ch by positivity)
    linarith
  have hMS : 9 * 80 * Ch * (M / S) ≤ (9 * 80 * Ch + 2) * A * (M / S) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg M0 S0'.le)
    refine le_trans (by linarith) (le_mul_of_one_le_right (by positivity) A1)
  have e : (9 * 80 * Ch + 2) * A * (N * L + M / S)
      = (9 * 80 * Ch + 2) * A * (M / S) + 9 * 80 * Ch * (A * N * L) + 2 * (A * N * L) := by ring
  rw [e]
  linarith

end FinalRotors

#print axioms FinalRotors.cen_harm_holds
