import D4.Objects
import Sandpile.Support.Kernel
import Sandpile.External.LocalCLTProved
import Sandpile.External.HeatKernelBoundsProved

/-! Tools on the simple random walk in dimension four: parity, positivity, the local limit
theorem with its parity factor, alternating sums, bounds for the heat kernel. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The walk: parity and positivity -/

theorem E04_step (n : ℕ) (x y : Z4) :
    pk (n + 1) x y = (∑ i : Fin 4, (pk n (x + Pi.single i 1) y + pk n (x - Pi.single i 1) y))
      / (2 * ((4 : ℕ) : ℝ)) := rfl

theorem E04_zero (x y : Z4) : pk 0 x y = if x = y then 1 else 0 := by
  show LatticeProb.LocalCLT.heatKernel 4 0 x y = _
  simp [LatticeProb.LocalCLT.heatKernel]

theorem E04_pk_nonneg (n : ℕ) (x y : Z4) : 0 ≤ pk n x y := by
  induction n generalizing x with
  | zero => rw [E04_zero]; split <;> norm_num
  | succ n ih =>
    rw [E04_step]
    exact div_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _)) (by positivity)

theorem E04_sum_add (x y : Z4) (i : Fin 4) :
    ∑ k, ((x + Pi.single i 1 : Z4) k - y k) = (∑ k, (x k - y k)) + 1 := by
  have e : ∀ k, ((x + Pi.single i 1 : Z4) k - y k) = (x k - y k) + (Pi.single i 1 : Z4) k :=
    fun k => by simp only [Pi.add_apply]; ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_pi_single']
  simp

theorem E04_sum_sub (x y : Z4) (i : Fin 4) :
    ∑ k, ((x - Pi.single i 1 : Z4) k - y k) = (∑ k, (x k - y k)) - 1 := by
  have e : ∀ k, ((x - Pi.single i 1 : Z4) k - y k) = (x k - y k) - (Pi.single i 1 : Z4) k :=
    fun k => by simp only [Pi.sub_apply]; ring
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_pi_single']
  simp

theorem E04_parity (n : ℕ) (x y : Z4) (h : pk n x y ≠ 0) :
    Even ((n : ℤ) + ∑ k, (x k - y k)) := by
  induction n generalizing x with
  | zero =>
    rw [E04_zero] at h
    have hxy : x = y := by
      by_contra hne
      exact h (ite_eq_right hne)
    simp [hxy]
  | succ n ih =>
    rw [E04_step] at h
    have h' : (∑ i : Fin 4, (pk n (x + Pi.single i 1) y + pk n (x - Pi.single i 1) y)) ≠ 0 :=
      fun h0 => h (by rw [h0, zero_div])
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    by_cases h1 : pk n (x + Pi.single i 1) y = 0
    · rw [h1, zero_add] at hi
      have := ih _ hi
      rw [E04_sum_sub, Int.even_iff] at this
      rw [Int.even_iff]
      omega
    · have := ih _ h1
      rw [E04_sum_add, Int.even_iff] at this
      rw [Int.even_iff]
      omega

theorem E04_dist_update (x x' y : Z4) (i : Fin 4) (h : ∀ k, k ≠ i → x' k = x k) :
    (∑ k, (x' k - y k).natAbs) + (x i - y i).natAbs
      = (∑ k, (x k - y k).natAbs) + (x' i - y i).natAbs := by
  rw [← Finset.add_sum_erase _ (fun k => (x' k - y k).natAbs) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => (x k - y k).natAbs) (Finset.mem_univ i),
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.ne_of_mem_erase hk)]]
  ring

theorem E04_pos (n : ℕ) (x y : Z4) (hd : ∑ k, (x k - y k).natAbs ≤ n)
    (hp : Even ((n : ℤ) + ∑ k, (x k - y k))) : 0 < pk n x y := by
  induction n generalizing x with
  | zero =>
    have hxy : x = y := by
      funext k
      have h1 := Finset.single_le_sum (f := fun k => (x k - y k).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    rw [E04_zero, ite_eq_left hxy]; norm_num
  | succ n ih =>
    have key : ∀ i : Fin 4,
        0 < pk n (x + Pi.single i 1) y ∨ 0 < pk n (x - Pi.single i 1) y →
        0 < pk (n + 1) x y := by
      intro i hi
      rw [E04_step]
      refine div_pos (Finset.sum_pos' (fun j _ => add_nonneg (E04_pk_nonneg _ _ _)
        (E04_pk_nonneg _ _ _)) ⟨i, Finset.mem_univ i, ?_⟩) (by positivity)
      rcases hi with hi | hi
      · exact add_pos_of_pos_of_nonneg hi (E04_pk_nonneg _ _ _)
      · exact add_pos_of_nonneg_of_pos (E04_pk_nonneg _ _ _) hi
    rw [Int.even_iff] at hp
    have hup : ∀ i : Fin 4, ∑ k, ((x + Pi.single i 1 : Z4) k - y k).natAbs ≤ n →
        0 < pk (n + 1) x y := fun i hi => by
      refine key i (Or.inl (ih _ hi ?_))
      rw [E04_sum_add, Int.even_iff]; omega
    have hdown : ∀ i : Fin 4, ∑ k, ((x - Pi.single i 1 : Z4) k - y k).natAbs ≤ n →
        0 < pk (n + 1) x y := fun i hi => by
      refine key i (Or.inr (ih _ hi ?_))
      rw [E04_sum_sub, Int.even_iff]; omega
    have hu : ∀ i : Fin 4, (∑ k, ((x + Pi.single i 1 : Z4) k - y k).natAbs) + (x i - y i).natAbs
        = (∑ k, (x k - y k).natAbs) + (x i + 1 - y i).natAbs := fun i => by
      have h := E04_dist_update x (x + Pi.single i 1) y i fun k hk => by
        simp [Pi.single_eq_of_ne hk]
      simpa only [Pi.add_apply, Pi.single_eq_same] using h
    have hv : ∀ i : Fin 4, (∑ k, ((x - Pi.single i 1 : Z4) k - y k).natAbs) + (x i - y i).natAbs
        = (∑ k, (x k - y k).natAbs) + (x i - 1 - y i).natAbs := fun i => by
      have h := E04_dist_update x (x - Pi.single i 1) y i fun k hk => by
        simp [Pi.single_eq_of_ne hk]
      simpa only [Pi.sub_apply, Pi.single_eq_same] using h
    by_cases hxy : x = y
    · have h0 : ∑ k, (x k - y k) = 0 := by simp [hxy]
      have h00 : ∑ k, (x k - y k).natAbs = 0 := by simp [hxy]
      have hx0 : x 0 = y 0 := by rw [hxy]
      refine hup 0 ?_
      have := hu 0
      omega
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
      rcases lt_or_gt_of_ne hi with h | h
      · refine hup i ?_
        have := hu i
        omega
      · refine hdown i ?_
        have := hv i
        omega

/-! ### Summation by parts -/

theorem E04_alt_aux (f : ℕ → ℝ) (n : ℕ) :
    |(∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * f i)
        - (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i) * f n|
      ≤ ∑ i ∈ Finset.range n, |f (i + 1) - f i| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hE : |∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i| ≤ 1 := by
      rw [neg_one_geom_sum]; split <;> norm_num
    have e : (∑ i ∈ Finset.range (n + 1 + 1), (-1 : ℝ) ^ i * f i)
          - (∑ i ∈ Finset.range (n + 1 + 1), (-1 : ℝ) ^ i) * f (n + 1)
        = ((∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * f i)
            - (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i) * f n)
          - (∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i) * (f (n + 1) - f n) := by
      rw [Finset.sum_range_succ _ (n + 1),
        Finset.sum_range_succ (fun i => (-1 : ℝ) ^ i) (n + 1)]
      ring
    rw [e, Finset.sum_range_succ (fun i => |f (i + 1) - f i|) n]
    refine (abs_sub _ _).trans (add_le_add ih ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hE

theorem E04_alt (a b c : ℕ → ℝ) (A B C : ℝ) (L : ℕ)
    (ha : ∀ i ≤ L, 0 ≤ a i ∧ a i ≤ A) (hb : ∀ i ≤ L, 0 ≤ b i ∧ b i ≤ B)
    (hc : ∀ i ≤ L, 0 ≤ c i ∧ c i ≤ C) (haa : ∀ i < L, a (i + 1) ≤ a i)
    (hbb : ∀ i < L, b i ≤ b (i + 1)) (hcc : ∀ i < L, c i ≤ c (i + 1)) :
    |∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i * (a i * b i * c i)| ≤ 4 * (A * B * C) := by
  have hA : 0 ≤ A := (ha 0 (Nat.zero_le _)).1.trans (ha 0 (Nat.zero_le _)).2
  have hB : 0 ≤ B := (hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2
  have hC : 0 ≤ C := (hc 0 (Nat.zero_le _)).1.trans (hc 0 (Nat.zero_le _)).2
  set f : ℕ → ℝ := fun i => a i * b i * c i with hf
  have h1 := E04_alt_aux f L
  have hE : |∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i| ≤ 1 := by
    rw [neg_one_geom_sum]; split <;> norm_num
  have h2 : |(∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i) * f L| ≤ A * B * C := by
    rw [abs_mul]
    have h3 : 0 ≤ f L :=
      mul_nonneg (mul_nonneg (ha L le_rfl).1 (hb L le_rfl).1) (hc L le_rfl).1
    rw [abs_of_nonneg h3]
    refine (mul_le_of_le_one_left h3 hE).trans ?_
    exact mul_le_mul (mul_le_mul (ha L le_rfl).2 (hb L le_rfl).2 (hb L le_rfl).1 hA)
      (hc L le_rfl).2 (hc L le_rfl).1 (mul_nonneg hA hB)
  have h4 : ∑ i ∈ Finset.range L, |f (i + 1) - f i|
      ≤ ∑ i ∈ Finset.range L, (B * C * (a i - a (i + 1)) + A * C * (b (i + 1) - b i)
          + A * B * (c (i + 1) - c i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i < L := Finset.mem_range.1 hi
    have h0 : i ≤ L := hi'.le
    have h1' : i + 1 ≤ L := hi'
    have e : f (i + 1) - f i = (a (i + 1) - a i) * (b (i + 1) * c (i + 1))
        + (b (i + 1) - b i) * (a i * c (i + 1)) + (c (i + 1) - c i) * (a i * b i) := by
      simp only [hf]; ring
    have t1 : |(a (i + 1) - a i) * (b (i + 1) * c (i + 1))| ≤ B * C * (a i - a (i + 1)) := by
      have hbc : 0 ≤ b (i + 1) * c (i + 1) := mul_nonneg (hb _ h1').1 (hc _ h1').1
      rw [abs_mul, abs_of_nonpos (sub_nonpos.2 (haa i hi')), abs_of_nonneg hbc,
        mul_comm (B * C), neg_sub]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hb _ h1').2 (hc _ h1').2 (hc _ h1').1 hB) (sub_nonneg.2 (haa i hi'))
    have t2 : |(b (i + 1) - b i) * (a i * c (i + 1))| ≤ A * C * (b (i + 1) - b i) := by
      have hac : 0 ≤ a i * c (i + 1) := mul_nonneg (ha _ h0).1 (hc _ h1').1
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hbb i hi')), abs_of_nonneg hac, mul_comm (A * C)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha _ h0).2 (hc _ h1').2 (hc _ h1').1 hA) (sub_nonneg.2 (hbb i hi'))
    have t3 : |(c (i + 1) - c i) * (a i * b i)| ≤ A * B * (c (i + 1) - c i) := by
      have hab : 0 ≤ a i * b i := mul_nonneg (ha _ h0).1 (hb _ h0).1
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hcc i hi')), abs_of_nonneg hab, mul_comm (A * B)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha _ h0).2 (hb _ h0).2 (hb _ h0).1 hA) (sub_nonneg.2 (hcc i hi'))
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
  have h5 : ∑ i ∈ Finset.range L, |f (i + 1) - f i| ≤ 3 * (A * B * C) := by
    refine h4.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_range_sub', Finset.sum_range_sub, Finset.sum_range_sub]
    have t1 : B * C * (a 0 - a L) ≤ B * C * A :=
      mul_le_mul_of_nonneg_left (by linarith [(ha 0 (Nat.zero_le _)).2, (ha L le_rfl).1])
        (mul_nonneg hB hC)
    have t2 : A * C * (b L - b 0) ≤ A * C * B :=
      mul_le_mul_of_nonneg_left (by linarith [(hb L le_rfl).2, (hb 0 (Nat.zero_le _)).1])
        (mul_nonneg hA hC)
    have t3 : A * B * (c L - c 0) ≤ A * B * C :=
      mul_le_mul_of_nonneg_left (by linarith [(hc L le_rfl).2, (hc 0 (Nat.zero_le _)).1])
        (mul_nonneg hA hB)
    linarith
  have h6 := abs_add_le ((∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i * f i)
    - (∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i) * f L)
    ((∑ i ∈ Finset.range (L + 1), (-1 : ℝ) ^ i) * f L)
  rw [sub_add_cancel] at h6
  have := h6.trans (add_le_add (h1.trans h5) h2)
  refine this.trans (le_of_eq ?_)
  ring

/-- The alternating sum over the ages `n0 ≤ i ≤ j`. -/
theorem E04_alt_Ico (a b c : ℕ → ℝ) (A B C : ℝ) (n0 j : ℕ) (hC : 0 ≤ A * B * C)
    (ha : ∀ i, n0 ≤ i → i ≤ j → 0 ≤ a i ∧ a i ≤ A)
    (hb : ∀ i, n0 ≤ i → i ≤ j → 0 ≤ b i ∧ b i ≤ B)
    (hc : ∀ i, n0 ≤ i → i ≤ j → 0 ≤ c i ∧ c i ≤ C)
    (haa : ∀ i, n0 ≤ i → i < j → a (i + 1) ≤ a i)
    (hbb : ∀ i, n0 ≤ i → i < j → b i ≤ b (i + 1))
    (hcc : ∀ i, n0 ≤ i → i < j → c i ≤ c (i + 1)) :
    |∑ i ∈ Finset.Ico n0 (j + 1), (-1 : ℝ) ^ i * (a i * b i * c i)| ≤ 4 * (A * B * C) := by
  rcases Nat.lt_or_ge j n0 with h | h
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, abs_zero]
    positivity
  have e : ∑ i ∈ Finset.Ico n0 (j + 1), (-1 : ℝ) ^ i * (a i * b i * c i)
      = (-1 : ℝ) ^ n0 * ∑ k ∈ Finset.range (j - n0 + 1),
          (-1 : ℝ) ^ k * (a (n0 + k) * b (n0 + k) * c (n0 + k)) := by
    rw [Finset.sum_Ico_eq_sum_range, show j + 1 - n0 = j - n0 + 1 by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  rw [e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact E04_alt (fun k => a (n0 + k)) (fun k => b (n0 + k)) (fun k => c (n0 + k)) A B C (j - n0)
    (fun i hi => ha (n0 + i) (by omega) (by omega)) (fun i hi => hb (n0 + i) (by omega) (by omega))
    (fun i hi => hc (n0 + i) (by omega) (by omega))
    (fun i hi => haa (n0 + i) (by omega) (by omega))
    (fun i hi => hbb (n0 + i) (by omega) (by omega))
    (fun i hi => hcc (n0 + i) (by omega) (by omega))

/-! ### The kernel -/

/-- `p_τ(z, y)` in dimension four. -/
noncomputable def E04_kf (τ : ℝ) (z y : E4) : ℝ :=
  4 / (Real.pi ^ 2 * τ ^ 2) * Real.exp (-(2 * ‖z - y‖ ^ 2) / τ)

theorem E04_kern {τ : ℝ} (hτ : 0 < τ) (z y : E4) :
    heatKernelBM 4 τ z y = E04_kf τ z y := by
  have hπ := Real.pi_pos
  unfold heatKernelBM E04_kf
  congr 1
  · rw [show (4 * Real.pi * τ / (2 * ((4 : ℕ) : ℝ))) = Real.pi * τ / 2 by push_cast; ring,
      show (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    field_simp
    ring
  · congr 1
    push_cast
    field_simp
    ring

theorem E04_kf_nonneg (τ : ℝ) (z y : E4) : 0 ≤ E04_kf τ z y := by
  unfold E04_kf; positivity

theorem E04_coef_le {δ τ : ℝ} (hδ : 0 < δ) (h : δ ≤ τ) :
    4 / (Real.pi ^ 2 * τ ^ 2) ≤ 4 / (Real.pi ^ 2 * δ ^ 2) := by
  have hπ := Real.pi_pos
  have : δ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hδ.le h 2
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left this (by positivity))

theorem E04_kf_le {δ τ : ℝ} (hδ : 0 < δ) (h : δ ≤ τ) (z y : E4) :
    E04_kf τ z y ≤ 4 / (Real.pi ^ 2 * δ ^ 2) := by
  have hτ : 0 < τ := hδ.trans_le h
  have h1 : Real.exp (-(2 * ‖z - y‖ ^ 2) / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hτ.le
  unfold E04_kf
  exact (mul_le_of_le_one_right (by positivity) h1).trans (E04_coef_le hδ h)

theorem E04_sq (z y : E4) {a : ℝ} (hz : ‖z‖ ≤ a) :
    ‖y‖ ^ 2 ≤ 2 * a ^ 2 + 2 * ‖z - y‖ ^ 2 := by
  have h1 : ‖y‖ ≤ a + ‖z - y‖ := by
    have := norm_le_norm_add_norm_sub z y
    linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg y) h1 2
  nlinarith only [h2, sq_nonneg (a - ‖z - y‖)]

theorem E04_kf_gauss {δ τ T a : ℝ} (hδ : 0 < δ) (h : δ ≤ τ) (hT : τ ≤ T) (z y : E4)
    (hz : ‖z‖ ≤ a) : E04_kf τ z y
      ≤ 4 / (Real.pi ^ 2 * δ ^ 2) * Real.exp (2 * a ^ 2 / T) * Real.exp (-(1 / T) * ‖y‖ ^ 2) := by
  have hτ : 0 < τ := hδ.trans_le h
  have hT0 : 0 < T := hτ.trans_le hT
  unfold E04_kf
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul (E04_coef_le hδ h) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have h1 : -(2 * ‖z - y‖ ^ 2) / τ ≤ -(2 * ‖z - y‖ ^ 2) / T := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hτ hT
  refine h1.trans ?_
  have e : 2 * a ^ 2 / T + -(1 / T) * ‖y‖ ^ 2 = (2 * a ^ 2 - ‖y‖ ^ 2) / T := by ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hT0.le
  have := E04_sq z y hz
  linarith

/-! ### Finite range -/

theorem E04_summable (i : ℕ) (x : Z4) (f : Z4 → ℝ) : Summable fun y => pk i x y * f y := by
  refine summable_of_ne_finset_zero (s := Sandpile.boxFinset x i) fun y hy => ?_
  have : pk i x y = 0 := by
    by_contra h
    exact hy (Sandpile.mem_boxFinset (Sandpile.heatKernel_support i x h))
  rw [this, zero_mul]

/-! ### Coordinates and scaling -/

theorem E04_coord (v : E4) (k : Fin 4) : |v k| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v k
  rwa [Real.norm_eq_abs] at this

theorem E04_norm_smul {N : ℝ} (hN : 0 < N) (y : Z4) : ‖N⁻¹ • toE y‖ = ‖toE y‖ / N := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hN, inv_mul_eq_div]

theorem E04_dist {N : ℝ} (hN : 0 < N) (x y : Z4) :
    Sandpile.External.latticeDist x y = N * ‖N⁻¹ • toE x - N⁻¹ • toE y‖ := by
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hN, ← mul_assoc,
    mul_inv_cancel₀ hN.ne', one_mul, EuclideanSpace.norm_eq]
  unfold Sandpile.External.latticeDist
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  simp [toE]

theorem E04_scaled (N : ℝ) (x : Z4) :
    Sandpile.External.Lclt.scaledSite N x = N⁻¹ • toE x := by
  ext i
  simp [Sandpile.External.Lclt.scaledSite, toE, div_eq_inv_mul]

/-! ### The local limit theorem with the parity factor -/

/-- The sign that turns `(-1)^i` into the parity indicator of the walk from `x` to `y`. -/
noncomputable def E04_sigma (x y : Z4) : ℝ := if Even (∑ i, (x i - y i)) then 1 else -1

theorem E04_sigma_abs (x y : Z4) : |E04_sigma x y| = 1 := by
  unfold E04_sigma; split <;> norm_num

theorem E04_parityLCLT (δ T C0 ε : ℝ) (hδ : 0 < δ) (hδT : δ ≤ T) (_hC0 : 0 < C0) (hε : 0 < ε) :
    ∃ R0 : ℝ, ∀ N : ℝ, R0 ≤ N → ∀ (i : ℕ) (x y : Z4), δ * N ^ 2 ≤ i → (i : ℝ) ≤ T * N ^ 2 →
      ‖toE x - toE y‖ ≤ C0 * N →
      |pk i x y - (1 + (-1 : ℝ) ^ i * E04_sigma x y)
          * ((N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y))|
        ≤ ε * (N ^ 4)⁻¹ := by
  obtain ⟨RL, -, hlclt⟩ := Sandpile.External.localCLT 4 (by norm_num) δ (T + 1) C0 hδ
    (by linarith) ε hε
  refine ⟨max RL (max (4 * C0 / δ) 1), fun N hN i x y hiδ hiT hdxy => ?_⟩
  have hRL : RL ≤ N := (le_max_left _ _).trans hN
  have hC : 4 * C0 / δ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos (((le_max_right _ _).trans (le_max_right _ _)).trans
      hN)
  have hiR : (0 : ℝ) < i := lt_of_lt_of_le (by positivity) hiδ
  have hpar : (-1 : ℝ) ^ i * E04_sigma x y
      = if Even ((i : ℤ) + ∑ k, (x k - y k)) then 1 else -1 := by
    unfold E04_sigma
    generalize (∑ k, (x k - y k)) = s
    simp only [Int.even_add, Int.even_coe_nat]
    by_cases h2 : Even s
    · rcases Nat.even_or_odd i with h1 | h1
      · rw [h1.neg_one_pow, one_mul, ite_eq_left h2, ite_eq_left (iff_of_true h1 h2)]
      · rw [h1.neg_one_pow, ite_eq_left h2, ite_eq_right (show ¬(Even i ↔ Even s) from
          fun h => Nat.not_even_iff_odd.2 h1 (h.2 h2)), mul_one]
    · rcases Nat.even_or_odd i with h1 | h1
      · rw [h1.neg_one_pow, one_mul, ite_eq_right h2, 
          ite_eq_right (show ¬(Even i ↔ Even s) from fun h => h2 (h.1 h1))]
      · rw [h1.neg_one_pow, ite_eq_right h2,
          ite_eq_left (iff_of_false (Nat.not_even_iff_odd.2 h1) h2), neg_mul_neg, one_mul]
  rw [hpar]
  split
  swap
  · rename_i hodd
    have h0 : pk i x y = 0 := by
      by_contra h
      exact hodd (E04_parity i x y h)
    rw [h0, add_neg_cancel, zero_mul, sub_zero, abs_zero]
    positivity
  rename_i heven
  have hdist1 : ∑ k, (x k - y k).natAbs ≤ i := by
    have h1 : ∀ k : Fin 4, (((x k - y k).natAbs : ℕ) : ℝ) ≤ C0 * N := by
      intro k
      have h2 := (E04_coord (toE x - toE y) k).trans hdxy
      have e : (toE x - toE y) k = ((x k - y k : ℤ) : ℝ) := by simp [toE]
      rw [e] at h2
      rwa [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((∑ k, (x k - y k).natAbs : ℕ) : ℝ) ≤ 4 * (C0 * N) := by
      rw [Nat.cast_sum]
      refine (Finset.sum_le_sum fun k _ => h1 k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h4 : 4 * (C0 * N) ≤ δ * N ^ 2 := by
      rw [div_le_iff₀ hδ] at hC
      have := mul_le_mul_of_nonneg_right hC hN0.le
      linarith [show δ * N ^ 2 = N * δ * N by ring]
    exact_mod_cast h3.trans (h4.trans hiδ)
  have hpos := E04_pos i x y hdist1 heven
  have hlat : Sandpile.External.Lclt.latticeDist x y ≤ C0 * N := by
    have e : Sandpile.External.Lclt.latticeDist x y = Sandpile.External.latticeDist x y := rfl
    rw [e, E04_dist hN0, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hN0,
      ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
    exact hdxy
  have hiT' : (i : ℝ) ≤ (T + 1) * N ^ 2 :=
    hiT.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h := hlclt N hRL i x y hiδ hiT' hlat hpos
  rw [E04_scaled, E04_scaled, E04_kern (show 0 < (i : ℝ) / N ^ 2 by positivity)] at h
  have e : (1 + 1 : ℝ) * ((N ^ 4)⁻¹
        * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y))
      = 2 / N ^ 4 * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y) := by ring
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < N ^ 4), mul_comm]
  exact h

end D4
