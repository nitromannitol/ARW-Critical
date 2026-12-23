/-
The multiscale records: values on dyadic grids, rounded to multiples of `ℓ ^ 2` and predicted from
the coarser grid by quadratic interpolation, give a net of the required size.
-/
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open PotentialNetCut

/-- Quadratic interpolation on `3 ^ d` points of a function which is close to a quadratic polynomial
on a cube containing the points. -/
private lemma interp_err {d : ℕ} {G : Site d → ℝ} {CI M : ℝ} (hM : 0 ≤ M) {t s : ℕ}
    (hts : t ≤ 3 * s) {c y : Site d} (hcy : ∀ k, c k ≤ y k ∧ y k ≤ c k + 2 * t)
    {w : (Fin d → Fin 3) → ℝ} (hw : ∑ e, |w e| ≤ CI)
    (hrep : ∀ p : Site d → ℝ, IsQuad p →
      p y = ∑ e, w e * p (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ)))
    (hG : ∃ p : Site d → ℝ, IsQuad p ∧ ∀ x ∈ closedCube c (6 * s), |G x - p x| ≤ M) :
    |G y - ∑ e, w e * G (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ))| ≤ M * (1 + CI) := by
  obtain ⟨p, hp, hap⟩ := hG
  have hy : y ∈ closedCube c (6 * s) := fun k => by
    have h := hcy k
    push_cast
    omega
  have hpt : ∀ e : Fin d → Fin 3,
      (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ)) ∈ closedCube c (6 * s) := by
    intro e k
    have he : ((e k : ℕ) : ℤ) ≤ 2 := by have := (e k).isLt; omega
    have h1 : (t : ℤ) * ((e k : ℕ) : ℤ) ≤ (t : ℤ) * 2 :=
      mul_le_mul_of_nonneg_left he (Int.natCast_nonneg t)
    have h2 : 0 ≤ (t : ℤ) * ((e k : ℕ) : ℤ) := by positivity
    simp only [Pi.add_apply]
    push_cast
    omega
  have key : G y - ∑ e, w e * G (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ))
      = (G y - p y) - ∑ e, w e * (G (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ))
          - p (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ))) := by
    rw [hrep p hp]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have h2 : |∑ e, w e * (G (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ))
      - p (c + fun k => (t : ℤ) * ((e k : ℕ) : ℤ)))| ≤ CI * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun e _ => ?_)
      (le_trans (le_of_eq (Finset.sum_mul _ _ _).symm) (mul_le_mul_of_nonneg_right hw hM))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hap _ (hpt e)) (abs_nonneg _)
  rw [key]
  refine (abs_sub _ _).trans ((add_le_add (hap y hy) h2).trans (le_of_eq ?_))
  ring

private lemma corner_le {d : ℕ} (z : Site d) {t : ℕ} (ht : 1 ≤ t) (y : Site d) (k : Fin d) :
    corner z t y k ≤ y k ∧ y k ≤ corner z t y k + 2 * t := by
  have h0 : (0 : ℤ) < t := by exact_mod_cast ht
  have h1 := Int.mul_ediv_add_emod (y k - z k) t
  have h2 := Int.emod_nonneg (y k - z k) h0.ne'
  have h3 := Int.emod_lt_of_pos (y k - z k) h0
  unfold corner
  omega

theorem NetMultiscale_of : NetInterp → NetGrid → NetSum → NetRecords → NetMultiscale := by
  intro hInterp hGrid hSum hRec d hd K hK
  obtain ⟨CI, hCI, hI⟩ := hInterp d
  choose w hw hrep using hI
  set A : ℝ := 1 + CI / 2 + K * (1 + CI) with hA
  have hKCI : 0 ≤ K * (1 + CI) := mul_nonneg hK (by linarith)
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  obtain ⟨CS, hCS, hS⟩ := hSum d (by omega) (A + 1) (by linarith)
  refine ⟨CS + (2 * (K * (1 + CI)) + CI), by linarith, ?_⟩
  intro R ℓ hℓ hℓR z X _ F hbd hquad
  have hex : ∃ i, R ≤ ℓ * 2 ^ i := ⟨R, (Nat.lt_two_pow_self).le.trans
    (Nat.le_mul_of_pos_left _ hℓ)⟩
  set n := Nat.find hex with hn
  have hnR : R ≤ ℓ * 2 ^ n := Nat.find_spec hex
  have hn2R : ℓ * 2 ^ n ≤ 2 * R := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero, mul_one]
      omega
    · have h1 := Nat.find_min hex (show n - 1 < n by omega)
      have h2 : ℓ * 2 ^ n = 2 * (ℓ * 2 ^ (n - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel h, pow_succ]
        ring
      omega
  set t : ℕ → ℕ := fun i => ℓ * 2 ^ i with ht
  have ht1 : ∀ i, 1 ≤ t i := fun i => Nat.mul_pos hℓ (pow_pos two_pos i)
  have htsucc : ∀ i, t (i + 1) = 2 * t i := fun i => by simp only [ht, pow_succ]; ring
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hL : (0 : ℝ) < (ℓ : ℝ) ^ 2 := pow_pos hℓ0 2
  have htR : ∀ i, ((t i : ℕ) : ℝ) ^ 2 = (ℓ : ℝ) ^ 2 * 4 ^ i := fun i => by
    simp only [ht]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  -- the recorded values and the prediction
  set v : X → Site d → ℤ := fun η y => round (F η y / (ℓ : ℝ) ^ 2) with hv
  have hvF : ∀ η y, |F η y / (ℓ : ℝ) ^ 2 - v η y| ≤ 1 / 2 := fun η y => abs_sub_round _
  set W : ℕ → Site d → (Fin d → Fin 3) → ℝ := fun s y =>
    w (t s) (ht1 s) (corner z (t s) y) y (corner_le z (ht1 s) y) with hW
  set pt : ℕ → Site d → (Fin d → Fin 3) → Site d := fun s y e =>
    corner z (t s) y + fun k => ((t s : ℕ) : ℤ) * ((e k : ℕ) : ℤ) with hpt
  have hWsum : ∀ s y, ∑ e, |W s y e| ≤ CI := fun s y => hw _ _ _ _ _
  have herr : ∀ η (i j : ℕ) (y : Site d), t j ≤ 3 * t i →
      |F η y - ∑ e, W j y e * F η (pt j y e)| ≤ K * ((t i : ℕ) : ℝ) ^ 2 * (1 + CI) :=
    fun η i j y hij => interp_err (mul_nonneg hK (sq_nonneg _)) hij
      (corner_le z (ht1 j) y) (hWsum j y) (hrep _ _ _ _ _) (hquad η (t i) (ht1 i) _)
  set B : ℕ → ℕ := fun i => ⌈A * 4 ^ i⌉₊ with hB
  have hBA : ∀ i, A * 4 ^ i ≤ (B i : ℝ) := fun i => Nat.le_ceil _
  set P : ℕ → Finset (Site d) := fun i => gridPts z R (t i) with hP
  set pred : ℕ → Site d → (Site d → ℤ) → ℤ := fun i y g =>
    round (∑ e, W (i + 1) y e * (g (pt (i + 1) y e) : ℝ)) with hpred
  have hcoarse : ∀ η, ∀ y ∈ P n, |v η y| ≤ (B n : ℤ) := by
    intro η y _
    have h1 : |F η y / (ℓ : ℝ) ^ 2| ≤ K * 4 ^ n := by
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_assoc, mul_comm ((4 : ℝ) ^ n), ← htR]
      refine (hbd η y).trans (mul_le_mul_of_nonneg_left ?_ hK)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnR) 2
    have h2 := abs_sub_abs_le_abs_sub (v η y : ℝ) (F η y / (ℓ : ℝ) ^ 2)
    rw [abs_sub_comm (v η y : ℝ)] at h2
    have h3 := hvF η y
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have h5 : K + 1 ≤ A := by
      have : 0 ≤ K * CI := mul_nonneg hK hCI.le
      rw [hA]
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (show (0 : ℝ) ≤ 4 ^ n by positivity)
    have h7 : |(v η y : ℝ)| ≤ (B n : ℝ) := by
      have := hBA n
      rw [add_mul, one_mul] at h6
      linarith
    exact_mod_cast h7
  have hnear : ∀ i y, y ∈ P i → ∀ e, pt (i + 1) y e ∈ P (i + 1) := by
    intro i y hy e
    refine ((hGrid d z R (t (i + 1)) (ht1 _)).2 y fun k => ?_).2 e
    have h := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hy).1 k
    rw [Finset.mem_Icc] at h
    rw [htsucc]
    push_cast at h ⊢
    omega
  have hstep : ∀ η, ∀ i < n, ∀ y ∈ P i,
      |v η y - pred i y (fun x => if x ∈ P (i + 1) then v η x else 0)| ≤ (B i : ℤ) := by
    intro η i _ y hy
    set S : ℝ := ∑ e, W (i + 1) y e * (v η (pt (i + 1) y e) : ℝ) with hSdef
    have hpr : pred i y (fun x => if x ∈ P (i + 1) then v η x else 0) = round S := by
      simp only [hpred, hSdef]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [ite_eq_left (hnear i y hy e)]
    rw [hpr]
    have h1 := herr η i (i + 1) y (by rw [htsucc]; omega)
    have h2 : |F η y / (ℓ : ℝ) ^ 2 - (∑ e, W (i + 1) y e * F η (pt (i + 1) y e)) / (ℓ : ℝ) ^ 2|
        ≤ K * (1 + CI) * 4 ^ i := by
      rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL]
      refine h1.trans (le_of_eq ?_)
      rw [htR]
      ring
    have h3 : |(∑ e, W (i + 1) y e * F η (pt (i + 1) y e)) / (ℓ : ℝ) ^ 2 - S| ≤ CI / 2 := by
      rw [hSdef, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun e => |W (i + 1) y e| * (1 / 2))
        fun e _ => ?_) ?_
      · rw [mul_div_assoc, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hvF _ _) (abs_nonneg _)
      · rw [← Finset.sum_mul]
        linarith [hWsum (i + 1) y]
    have h4 := hvF η y
    have h5 : |S - round S| ≤ 1 / 2 := abs_sub_round _
    have h6 : |(v η y : ℝ) - (round S : ℝ)| ≤ (B i : ℝ) := by
      have h7 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
      have h8 : A * 4 ^ i = 4 ^ i + CI / 2 * 4 ^ i + K * (1 + CI) * 4 ^ i := by rw [hA]; ring
      have h9 : CI / 2 * 1 ≤ CI / 2 * 4 ^ i := mul_le_mul_of_nonneg_left h7 (by linarith)
      have := hBA i
      rw [abs_le] at h2 h3 h4 h5 ⊢
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
    exact_mod_cast h6
  obtain ⟨Xi, hcard, hcover⟩ := hRec X (Site d) n P (fun η _ y => v η y) pred B hcoarse hstep
  refine ⟨Xi, ?_, fun η => ?_⟩
  · have hlog : Real.log (Xi.card : ℝ)
        ≤ ∑ i ∈ Finset.range (n + 1), ((P i).card : ℝ) * Real.log (2 * (B i : ℝ) + 1) := by
      have h0 : ∀ i, 0 ≤ Real.log (2 * (B i : ℝ) + 1) := fun i =>
        Real.log_nonneg (le_add_of_nonneg_left (by positivity))
      rcases Nat.eq_zero_or_pos Xi.card with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h0 i)
      · have h1 : (Xi.card : ℝ)
            ≤ ∏ i ∈ Finset.range (n + 1), (2 * (B i : ℝ) + 1) ^ (P i).card := by
          exact_mod_cast hcard
        refine (Real.log_le_log (by exact_mod_cast h) h1).trans (le_of_eq ?_)
        rw [Real.log_prod fun i _ => pow_ne_zero _ (by positivity)]
        exact Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    refine hlog.trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
      ((hS R ℓ n hℓ hn2R).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
    have h1 := (hGrid d z R (t i) (ht1 i)).1
    have h2 : ((t i : ℕ) : ℝ) = (ℓ : ℝ) * 2 ^ i := by simp only [ht]; push_cast; rfl
    rw [h2] at h1
    refine mul_le_mul h1 (Real.log_le_log (by positivity) ?_)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) (by positivity)
    have h3 : (B i : ℝ) ≤ A * 4 ^ i + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hA0 (by positivity))).le
    have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    rw [mul_assoc, add_mul, one_mul]
    linarith
  · obtain ⟨ξ, hξ, hrec⟩ := hcover η
    refine ⟨ξ, hξ, fun y hy => ?_⟩
    have hy' : ∀ k, z k ≤ y k ∧ y k < z k + R := by
      intro k
      unfold ArwDensity.shift at hy
      rw [Finset.mem_map_equiv] at hy
      have h := Fintype.mem_piFinset.1 hy k
      simp only [Equiv.addRight_symm, Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply,
        Finset.mem_Ico] at h
      omega
    have h0 : ∀ e, pt 0 y e ∈ P 0 := by
      intro e
      refine ((hGrid d z R (t 0) (ht1 _)).2 y fun k => ?_).2 e
      have := hy' k
      omega
    have h1 := herr η 0 0 y (by omega)
    have h2 := herr ξ 0 0 y (by omega)
    have h3 : |(∑ e, W 0 y e * F η (pt 0 y e)) - ∑ e, W 0 y e * F ξ (pt 0 y e)|
        ≤ CI * (ℓ : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum (g := fun e => |W 0 y e| * (ℓ : ℝ) ^ 2) fun e _ => ?_) ?_
      · rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have e1 := hvF η (pt 0 y e)
        have e2 := hvF ξ (pt 0 y e)
        have e3 : v ξ (pt 0 y e) = v η (pt 0 y e) := hrec 0 (Nat.zero_le _) _ (h0 e)
        rw [e3] at e2
        have e4 : |F η (pt 0 y e) / (ℓ : ℝ) ^ 2 - F ξ (pt 0 y e) / (ℓ : ℝ) ^ 2| ≤ 1 := by
          rw [abs_le] at e1 e2 ⊢
          constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
        rwa [← sub_div, abs_div, abs_of_pos hL, div_le_one hL] at e4
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hWsum 0 y) hL.le
    have h4 : ((t 0 : ℕ) : ℝ) = ℓ := by simp [ht]
    rw [h4] at h1 h2
    have h5 : 0 ≤ CS * (ℓ : ℝ) ^ 2 := mul_nonneg hCS.le hL.le
    have h6 : (CS + (2 * (K * (1 + CI)) + CI)) * (ℓ : ℝ) ^ 2
        = CS * (ℓ : ℝ) ^ 2 + K * (ℓ : ℝ) ^ 2 * (1 + CI) + K * (ℓ : ℝ) ^ 2 * (1 + CI)
          + CI * (ℓ : ℝ) ^ 2 := by ring
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end ArwStacks
