/-
The three lattice sums: they follow from counting the points of the shells of the maximum norm.
-/
import Hyperuniformity.Inner
import ArwStacks.GreenFreeCut

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace Sums

variable {d : ℕ}

/-- The weight `(1 + r)^(-m)`. -/
noncomputable def w (m r : ℕ) : ℝ := ((1 + (r : ℝ)) ^ m)⁻¹

lemma w_nonneg (m r : ℕ) : 0 ≤ w m r := by
  unfold w
  positivity

/-- A weight at distance at least `L` is at most `L^(-m)`. -/
lemma w_le {m r L : ℕ} (hL : 1 ≤ L) (h : L ≤ r) : w m r ≤ ((L : ℝ) ^ m)⁻¹ := by
  have h' : (L : ℝ) ≤ r := by exact_mod_cast h
  have h0 : (0 : ℝ) < L := by exact_mod_cast hL
  exact inv_anti₀ (pow_pos h0 m) (pow_le_pow_left₀ h0.le (by linarith) m)

/-- The points within distance `r` of `c`. -/
def ball (c : Site d) (r : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun k => Finset.Icc (c k - r) (c k + r)

lemma mem_ball (c x : Site d) (r : ℕ) : x ∈ ball c r ↔ supNorm (x - c) ≤ r := by
  rw [GreenFreeCut.supNorm_le_iff, ball, Fintype.mem_piFinset]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc, Pi.sub_apply]
  omega

lemma card_ball (c : Site d) (r : ℕ) : (ball c r).card = (2 * r + 1) ^ d := by
  have h : ∀ k, (Finset.Icc (c k - r) (c k + r)).card = 2 * r + 1 := fun k => by
    rw [Int.card_Icc]
    omega
  simp [ball, h]

/-- The number of points at distance exactly `r`. -/
lemma card_shell (hd : 1 ≤ d) (c : Site d) (r : ℕ) (S : Finset (Site d))
    (hS : ∀ x ∈ S, supNorm (x - c) = r) :
    (S.card : ℝ) ≤ 2 * d * 3 ^ (d - 1) * (1 + (r : ℝ)) ^ (d - 1) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (2 * (r : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (1 + (r : ℝ)) ^ (d - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  rw [mul_assoc]
  rcases r with _ | r
  · have h1 : S.card ≤ 1 := by
      refine (Finset.card_le_card fun x hx => (mem_ball c x 0).2 (hS x hx).le).trans ?_
      simp [card_ball]
    refine (Nat.cast_le.2 h1).trans ?_
    have : (1 : ℝ) ≤ 3 ^ (d - 1) := one_le_pow₀ (by norm_num)
    norm_num
    nlinarith
  have hsub : ball c r ⊆ ball c (r + 1) := fun x hx =>
    (mem_ball _ _ _).2 (((mem_ball _ _ _).1 hx).trans r.le_succ)
  have h1 : S ⊆ ball c (r + 1) \ ball c r := by
    intro x hx
    rw [Finset.mem_sdiff, mem_ball, mem_ball, hS x hx]
    omega
  have h2 := Finset.card_le_card h1
  rw [Finset.card_sdiff_of_subset hsub, card_ball, card_ball] at h2
  have h4 : (S.card : ℝ) ≤ (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ d - (2 * (r : ℝ) + 1) ^ d := by
    have h5 := Nat.cast_le (α := ℝ).2 h2
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) d)] at h5
    exact_mod_cast h5
  have h6 := abs_pow_sub_pow_le (2 * ((r + 1 : ℕ) : ℝ) + 1) (2 * (r : ℝ) + 1) d
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) + 1),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) + 1),
    max_eq_left (by push_cast; linarith)] at h6
  have e : |2 * ((r + 1 : ℕ) : ℝ) + 1 - (2 * (r : ℝ) + 1)| = 2 := by
    rw [abs_of_nonneg] <;> push_cast <;> linarith
  rw [e] at h6
  refine h4.trans ((le_abs_self _).trans (h6.trans ?_))
  have : (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ (d - 1)
      ≤ 3 ^ (d - 1) * (1 + ((r + 1 : ℕ) : ℝ)) ^ (d - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- A sum of weights over points within distance `R` is a sum over the distances. -/
lemma sum_radial (hd : 1 ≤ d) (c : Site d) (m R : ℕ) (S : Finset (Site d))
    (hS : ∀ x ∈ S, supNorm (x - c) ≤ R) :
    ∑ x ∈ S, w m (supNorm (x - c))
      ≤ 2 * d * 3 ^ (d - 1)
        * ∑ r ∈ Finset.range (R + 1), (1 + (r : ℝ)) ^ (d - 1) * w m r := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => supNorm (x - c))
    (t := Finset.range (R + 1)) fun x hx => Finset.mem_range.2 (Nat.lt_succ_of_le (hS x hx)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => w m r) fun x hx => by rw [(Finset.mem_filter.1 hx).2],
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (card_shell hd c r _ fun x hx => (Finset.mem_filter.1 hx).2) (w_nonneg _ _)

lemma one_le_loss (d : ℕ) {L : ℕ} (hL : 2 ≤ L) : 1 ≤ loss d L := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  unfold loss
  split_ifs
  · linarith
  · rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_three
    linarith
  · exact le_rfl

lemma sum_inv_sq (n : ℕ) : ∑ r ∈ Finset.range (n + 1), w 2 r ≤ 2 - 1 / (1 + (n : ℝ)) := by
  induction n with
  | zero => norm_num [w]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : w 2 (n + 1) ≤ 1 / (1 + (n : ℝ)) - 1 / (1 + ((n + 1 : ℕ) : ℝ)) := by
      unfold w
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

/-- The sum over the distances of `(1 + r)^(3 - d)`. -/
lemma sum_line (hd : 3 ≤ d) (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∀ R ≤ A * L,
    ∑ r ∈ Finset.range (R + 1), w (d - 3) r ≤ C * loss d L := by
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hlA : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
  refine ⟨A + 2 + Real.log (A + 1), by positivity, fun L hL R hR => ?_⟩
  have hb := one_le_loss d hL
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hR' : (R : ℝ) + 1 ≤ (A + 1) * L := by
    have : (R : ℝ) ≤ A * L := by exact_mod_cast hR
    linarith
  rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with h | h | h
  · have e : loss d L = L := by simp [loss, h]
    have e' : ∑ r ∈ Finset.range (R + 1), w (d - 3) r = R + 1 := by
      simp [w, h]
    rw [e, e']
    refine hR'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have e : loss d L = Real.log (2 * L) := by simp [loss, h]
    have e' : ∑ r ∈ Finset.range (R + 1), w (d - 3) r = (harmonic (R + 1) : ℝ) := by
      simp [w, h, harmonic, add_comm]
    rw [e] at hb ⊢
    rw [e']
    refine (harmonic_le_one_add_log _).trans ?_
    have h1 : Real.log ((R + 1 : ℕ) : ℝ) ≤ Real.log (A + 1) + Real.log L := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast hR'
    have h2 : Real.log L ≤ Real.log (2 * L) := Real.log_le_log (by positivity) (by linarith)
    nlinarith
  · have h1 : ∑ r ∈ Finset.range (R + 1), w (d - 3) r ≤ ∑ r ∈ Finset.range (R + 1), w 2 r := by
      refine Finset.sum_le_sum fun r _ => ?_
      have : (1 : ℝ) ≤ 1 + r := le_add_of_nonneg_right (Nat.cast_nonneg _)
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (by omega))
    have h2 : (0 : ℝ) ≤ 1 / (1 + (R : ℝ)) := by positivity
    have h3 := sum_inv_sq R
    nlinarith

/-- The square of the gradient of the Green function, summed within distance `A L`. -/
lemma sum_grad (hd : 3 ≤ d) (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∀ (c : Site d)
    (S : Finset (Site d)), (∀ x ∈ S, supNorm (x - c) ≤ A * L) →
      ∑ x ∈ S, w (2 * d - 4) (supNorm (x - c)) ≤ C * loss d L := by
  obtain ⟨C, hC, h⟩ := sum_line hd A
  refine ⟨2 * d * 3 ^ (d - 1) * C, by positivity, fun L hL c S hS => ?_⟩
  refine (sum_radial (by omega) c _ _ S hS).trans ?_
  have e : ∀ r : ℕ, (1 + (r : ℝ)) ^ (d - 1) * w (2 * d - 4) r = w (d - 3) r := by
    intro r
    have h0 : (1 + (r : ℝ)) ≠ 0 := by positivity
    unfold w
    rw [show 2 * d - 4 = (d - 1) + (d - 3) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
  simp only [e]
  rw [mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (h L hL _ le_rfl) (by positivity)

/-- The Green function, summed within distance `R`. -/
lemma sum_green (hd : 3 ≤ d) (c : Site d) (R : ℕ) (S : Finset (Site d))
    (hS : ∀ x ∈ S, supNorm (x - c) ≤ R) :
    ∑ x ∈ S, w (d - 2) (supNorm (x - c)) ≤ 2 * d * 3 ^ (d - 1) * (1 + (R : ℝ)) ^ 2 := by
  refine (sum_radial (by omega) c _ _ S hS).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : ∀ r : ℕ, (1 + (r : ℝ)) ^ (d - 1) * w (d - 2) r = 1 + r := by
    intro r
    have h0 : (1 + (r : ℝ)) ≠ 0 := by positivity
    unfold w
    rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
  simp only [e]
  refine (Finset.sum_le_card_nsmul _ _ (1 + (R : ℝ)) fun r hr => ?_).trans_eq ?_
  · have : r ≤ R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have : (r : ℝ) ≤ R := by exact_mod_cast this
    linarith
  · rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

lemma supNorm_cube {L : ℕ} {i : Site d} (hi : i ∈ cube d L) : supNorm i ≤ L := by
  rw [GreenFreeCut.supNorm_le_iff]
  intro k
  rw [cube, Finset.mem_Icc] at hi
  have h1 : 1 ≤ i k := hi.1 k
  have h2 : i k ≤ L := hi.2 k
  omega

lemma supNorm_of_mem_box {n : ℕ} {j : Site d} (hj : j ∈ box d n) : supNorm j ≤ n := by
  rw [GreenFreeCut.supNorm_le_iff]
  intro k
  unfold box at hj
  rw [Fintype.mem_piFinset] at hj
  have h := Finset.mem_Icc.1 (hj k)
  omega

lemma le_supNorm_far (hd : 1 ≤ d) (L : ℕ) : 4 * L ≤ supNorm (far d L) := by
  have h := (GreenFreeCut.supNorm_le_iff (far d L) _).1 le_rfl ⟨0, hd⟩
  have e : far d L ⟨0, hd⟩ = 4 * (L : ℤ) := by simp [far]
  rw [e] at h
  omega

lemma supNorm_comm (x y : Site d) : supNorm (x - y) = supNorm (y - x) := by
  unfold supNorm
  refine Finset.sup_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  omega

lemma pow_four_le (hd : 3 ≤ d) {L : ℕ} (hL : 2 ≤ L) : (L : ℝ) ^ 4 ≤ loss d L * (L : ℝ) ^ d := by
  have hb := one_le_loss d hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  rcases (by omega : d = 3 ∨ 4 ≤ d) with h | h
  · have e : loss d L = L := by simp [loss, h]
    rw [e, h, ← pow_succ']
  · exact (pow_le_pow_right₀ hL1 h).trans (le_mul_of_one_le_left (by positivity) hb)

lemma sum_second (hd : 3 ≤ d) (K : ℕ) : ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ i ∈ cube d L,
    ∑ j ∈ box d (K * L), w (2 * d - 4) (supNorm (j - i)) ≤ C * loss d L := by
  obtain ⟨C, -, h⟩ := sum_grad hd (K + 1)
  refine ⟨C, fun L hL i hi => h L hL i _ fun j hj => ?_⟩
  refine (GreenFreeCut.supNorm_sub_le _ _).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add (supNorm_of_mem_box hj) (supNorm_cube hi)

lemma sum_third (hd : 3 ≤ d) : ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ y ∈ cube d L, ∀ j : Site d,
    ∑ z ∈ cube d L, w (d - 2) (supNorm (j - (z + y))) ≤ C * (L : ℝ) ^ 2 := by
  refine ⟨8 * d * 3 ^ (d - 1) + 1, fun L hL y _ j => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have e : ∀ z : Site d, supNorm (j - (z + y)) = supNorm (z - (j - y)) := fun z => by
    rw [supNorm_comm z, sub_sub, add_comm]
  simp only [e]
  rw [← Finset.sum_filter_add_sum_filter_not _ fun z => supNorm (z - (j - y)) ≤ L, add_mul,
    one_mul]
  refine add_le_add ?_ ?_
  · refine (sum_green hd _ L _ fun z hz => (Finset.mem_filter.1 hz).2).trans ?_
    have h : (1 + (L : ℝ)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by nlinarith
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    ring
  · refine (Finset.sum_le_card_nsmul _ _ (((L : ℝ) ^ (d - 2))⁻¹) fun z hz =>
      w_le (by omega) (le_of_not_ge (Finset.mem_filter.1 hz).2)).trans ?_
    have hc : (cube d L).card = L ^ d := by
      simp [cube, Pi.card_Icc]
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans_eq hc))
      (by positivity)).trans_eq ?_
    have h0 : (L : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_pow]
    conv_lhs => rw [show d = 2 + (d - 2) by omega]
    rw [show 2 + (d - 2) - 2 = d - 2 by omega, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h0), mul_one]

lemma sum_first (hd : 3 ≤ d) (M : ℕ) : ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ i ∈ cube d L,
    ∑ j ∈ box d (M * L), w (d - 2) (supNorm (far d L - j)) * w (2 * d - 4) (supNorm (j - i))
      ≤ C * ((L : ℝ) ^ (d - 2))⁻¹ * loss d L := by
  obtain ⟨C, hC, h⟩ := sum_grad hd 1
  set K : ℝ := 2 * d * 3 ^ (d - 1) with hK
  refine ⟨C + K * (M + 5) ^ 2, fun L hL i hi => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h0 : (L : ℝ) ≠ 0 := by positivity
  have hb := one_le_loss d hL
  rw [← Finset.sum_filter_add_sum_filter_not _ fun j => supNorm (j - i) ≤ L, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · have hfar : ∀ j : Site d, supNorm (j - i) ≤ L → L ≤ supNorm (far d L - j) := by
      intro j hj
      have h1 := le_supNorm_far (by omega : 1 ≤ d) L
      have h2 := GreenFreeCut.supNorm_add_le (far d L - j) (j - i)
      have h3 := GreenFreeCut.supNorm_add_le (far d L - i) i
      rw [sub_add_sub_cancel] at h2
      rw [sub_add_cancel] at h3
      have h4 := supNorm_cube hi
      omega
    refine (Finset.sum_le_sum (g := fun j => ((L : ℝ) ^ (d - 2))⁻¹
        * w (2 * d - 4) (supNorm (j - i))) fun j hj => mul_le_mul_of_nonneg_right
          (w_le (by omega) (hfar j (Finset.mem_filter.1 hj).2)) (w_nonneg _ _)).trans ?_
    rw [← Finset.mul_sum, mul_comm C, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h L hL i _ fun j hj => ?_) (by positivity)
    rw [one_mul]
    exact (Finset.mem_filter.1 hj).2
  · refine (Finset.sum_le_sum (g := fun j => w (d - 2) (supNorm (j - far d L))
        * ((L : ℝ) ^ (2 * d - 4))⁻¹) fun j hj => ?_).trans ?_
    · rw [supNorm_comm (far d L)]
      exact mul_le_mul_of_nonneg_left
        (w_le (by omega) (le_of_not_ge (Finset.mem_filter.1 hj).2)) (w_nonneg _ _)
    rw [← Finset.sum_mul]
    have hbox : ∀ j ∈ (box d (M * L)).filter fun j => ¬supNorm (j - i) ≤ L,
        supNorm (j - far d L) ≤ (M + 4) * L := by
      intro j hj
      refine (GreenFreeCut.supNorm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add (supNorm_of_mem_box (Finset.mem_filter.1 hj).1) ?_
      rw [GreenFreeCut.supNorm_le_iff]
      intro k
      unfold far
      split_ifs <;> omega
    refine (mul_le_mul_of_nonneg_right (sum_green hd _ _ _ hbox) (by positivity)).trans ?_
    rw [← hK]
    have h1 : (1 + (((M + 4) * L : ℕ) : ℝ)) ^ 2 ≤ (M + 5) ^ 2 * (L : ℝ) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      push_cast
      nlinarith
    have h2 : (L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * d - 4))⁻¹ ≤ ((L : ℝ) ^ (d - 2))⁻¹ * loss d L := by
      rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 := pow_four_le hd hL
      have e1 : (L : ℝ) ^ 2 * (L : ℝ) ^ (d - 2) * (L : ℝ) ^ 4 = (L : ℝ) ^ 4 * (L : ℝ) ^ d := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
      have e2 : loss d L * (L : ℝ) ^ (2 * d - 4) * (L : ℝ) ^ 4
          = loss d L * (L : ℝ) ^ d * (L : ℝ) ^ d := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        congr 2
        omega
      refine le_of_mul_le_mul_right ?_ (pow_pos (by positivity : (0 : ℝ) < L) 4)
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hK0 : 0 ≤ K := by positivity
    calc K * (1 + (((M + 4) * L : ℕ) : ℝ)) ^ 2 * ((L : ℝ) ^ (2 * d - 4))⁻¹
        ≤ K * ((M + 5) ^ 2 * (L : ℝ) ^ 2) * ((L : ℝ) ^ (2 * d - 4))⁻¹ := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK0) (by positivity)
      _ = K * (M + 5) ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * d - 4))⁻¹) := by ring
      _ ≤ K * (M + 5) ^ 2 * (((L : ℝ) ^ (d - 2))⁻¹ * loss d L) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = K * (M + 5) ^ 2 * ((L : ℝ) ^ (d - 2))⁻¹ * loss d L := by ring

lemma zpow_green (hd : 3 ≤ d) (r : ℕ) : (1 + (r : ℝ)) ^ ((2 : ℤ) - d) = w (d - 2) r := by
  rw [w, show (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]

lemma zpow_grad (hd : 3 ≤ d) (r : ℕ) : (1 + (r : ℝ)) ^ (4 - 2 * (d : ℤ)) = w (2 * d - 4) r := by
  rw [w, show 4 - 2 * (d : ℤ) = -((2 * d - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]

end Sums

open Sums in
theorem PieceSums_holds : PieceSums := by
  intro _ d hd
  refine ⟨fun M _ => ?_, fun K => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := sum_first hd M
    refine ⟨C, fun L hL i hi => ?_⟩
    have e : (L : ℝ) ^ ((2 : ℤ) - d) = ((L : ℝ) ^ (d - 2))⁻¹ := by
      rw [show (2 : ℤ) - d = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    simp only [zpow_green hd, zpow_grad hd, e]
    exact hC L hL i hi
  · obtain ⟨C, hC⟩ := sum_second hd K
    refine ⟨C, fun L hL i hi => ?_⟩
    simp only [zpow_grad hd]
    exact hC L hL i hi
  · obtain ⟨C, hC⟩ := sum_third hd
    refine ⟨C, fun L hL y hy j => ?_⟩
    simp only [zpow_green hd]
    exact hC L hL y hy j

end ArwLower
