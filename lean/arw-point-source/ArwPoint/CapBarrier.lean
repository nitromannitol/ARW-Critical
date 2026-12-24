/-
The barrier: a bounded nonnegative function with `(1 + c / K) f ≤ P^2 f` on a box of side `L` is
exponentially small in `L / √K` at the centre. The comparison function is a sum of hyperbolic
cosines.
-/
import ArwPoint.PiecesB

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

variable {d : ℕ}

private noncomputable def coshSum (θ : ℝ) (x : Site d) : ℝ := ∑ i, Real.cosh (θ * x i)

private lemma coshSum_update (θ : ℝ) (x : Site d) (i : Fin d) (t : ℤ) :
    coshSum θ (Function.update x i (x i + t))
      = coshSum θ x + (Real.cosh (θ * x i + θ * t) - Real.cosh (θ * x i)) := by
  have h : ∑ j, (Real.cosh (θ * (Function.update x i (x i + t) j : ℤ))
      - Real.cosh (θ * x j)) = Real.cosh (θ * x i + θ * t) - Real.cosh (θ * x i) := by
    rw [Finset.sum_eq_single i]
    · rw [Function.update_self, Int.cast_add, mul_add]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · simp
  rw [Finset.sum_sub_distrib] at h
  unfold coshSum
  linarith

private lemma nbrAvg_coshSum (hd : 1 ≤ d) (θ : ℝ) (x : Site d) :
    nbrAvg (coshSum θ) x = (1 + (Real.cosh θ - 1) / d) * coshSum θ x := by
  have h2 : ∀ i : Fin d, ∑ b : Bool, coshSum θ (nbr x (i, b))
      = 2 * coshSum θ x + 2 * (Real.cosh θ - 1) * Real.cosh (θ * x i) := by
    intro i
    rw [Fintype.sum_bool]
    change coshSum θ (Function.update x i (x i + 1))
      + coshSum θ (Function.update x i (x i + -1)) = _
    rw [coshSum_update, coshSum_update, Int.cast_one, Int.cast_neg, Int.cast_one, mul_neg,
      mul_one, ← sub_eq_add_neg, Real.cosh_add, Real.cosh_sub]
    ring
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold nbrAvg
  rw [Fintype.sum_prod_type]
  simp only [h2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, nsmul_eq_mul]
  change (d * (2 * coshSum θ x) + 2 * (Real.cosh θ - 1) * coshSum θ x) / (2 * d) = _
  field_simp

private lemma nbrAvg_const_mul (a : ℝ) (f : Site d → ℝ) (x : Site d) :
    nbrAvg (fun y => a * f y) x = a * nbrAvg f x := by
  unfold nbrAvg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma nbrAvg_le_add (hd : 1 ≤ d) {f g : Site d → ℝ} {M : ℝ} {x : Site d}
    (h : ∀ p : Fin d × Bool, f (nbr x p) ≤ g (nbr x p) + M) :
    nbrAvg f x ≤ nbrAvg g x + M := by
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold nbrAvg
  rw [div_add' _ _ _ hd0.ne', div_le_div_iff_of_pos_right hd0]
  refine (Finset.sum_le_sum fun p _ => h p).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

private lemma abs_nbr_le (x : Site d) (p : Fin d × Bool) (j : Fin d) {R : ℤ} (h : |x j| ≤ R) :
    |nbr x p j| ≤ R + 1 := by
  unfold nbr
  rw [abs_le] at h ⊢
  by_cases hj : j = p.1
  · subst hj
    rw [Function.update_self]
    split_ifs <;> omega
  · rw [Function.update_of_ne hj]
    omega

private lemma mem_nbox_zero (x : Site d) (L : ℕ) : x ∈ nbox 0 L ↔ ∀ i, |x i| ≤ (L : ℤ) := by
  simp [nbox, Fintype.mem_piFinset, abs_le]

theorem CapBarrier_holds : CapBarrier := by
  intro d _ c hc
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set b : ℝ := min 1 (Real.sqrt (c / 3)) with hb
  have hb0 : 0 < b := lt_min one_pos (Real.sqrt_pos.2 (by positivity))
  have hbc : b ^ 2 ≤ c / 3 := by
    have h1 : b ^ 2 ≤ Real.sqrt (c / 3) ^ 2 := pow_le_pow_left₀ hb0.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  refine ⟨4 * Real.exp 3 * d, b, hb0, fun K hK L hL f hf hsub => ?_⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 1 ≤ Real.sqrt K := Real.one_le_sqrt.2 (by linarith)
  set θ : ℝ := b / Real.sqrt K with hθ
  have hθ0 : 0 < θ := div_pos hb0 (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    exact (min_le_left _ _).trans hsK
  have hθK : θ ^ 2 ≤ c / 3 / K := by
    rw [hθ, div_pow, Real.sq_sqrt (by linarith)]
    exact div_le_div_of_nonneg_right hbc (by linarith)
  set μ : ℝ := 1 + (Real.cosh θ - 1) / d with hμ
  have hμ1 : 1 ≤ μ := le_add_of_nonneg_right
    (div_nonneg (by linarith [Real.one_le_cosh θ]) (Nat.cast_nonneg d))
  have hμc : μ ≤ Real.cosh θ := by
    have : (Real.cosh θ - 1) / d ≤ Real.cosh θ - 1 :=
      div_le_self (by linarith [Real.one_le_cosh θ]) (by exact_mod_cast hd)
    linarith
  have hμ2 : μ ^ 2 ≤ 1 + c / K := by
    have ht : θ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hθ0.le hθ1 2
      simpa using this
    have h1 : μ ^ 2 ≤ Real.exp (θ ^ 2) := by
      refine (pow_le_pow_left₀ (by linarith) (hμc.trans (Real.cosh_le_exp_half_sq θ)) 2).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_le
      (show |θ ^ 2| ≤ 1 by rwa [abs_of_nonneg (sq_nonneg θ)]))
    rw [abs_of_nonneg (sq_nonneg θ)] at h2
    have h3 : 2 * (c / 3 / K) ≤ c / K := by
      have : 0 ≤ c / K := by positivity
      have e : 2 * (c / 3 / K) = 2 / 3 * (c / K) := by ring
      linarith
    linarith
  set a : ℝ := 2 * Real.exp 3 * K / Real.cosh (θ * L) with ha
  have ha0 : 0 ≤ a := div_nonneg (by positivity) (Real.cosh_pos _).le
  set β : Site d → ℝ := fun x => a * coshSum θ x with hβ
  have hP : nbrAvg β = fun x => μ * β x := by
    funext x
    rw [hβ, nbrAvg_const_mul, nbrAvg_coshSum hd]
    ring
  have hPP : ∀ x, nbrAvg (nbrAvg β) x = μ ^ 2 * β x := by
    intro x
    rw [hP, nbrAvg_const_mul, hP]
    ring
  have hβ0 : ∀ x, 0 ≤ β x := fun x =>
    mul_nonneg ha0 (Finset.sum_nonneg fun i _ => (Real.cosh_pos _).le)
  -- the barrier is at least `K` near the boundary of the large box
  have hbdry : ∀ x : Site d, x ∉ nbox 0 (L - 3) → (K : ℝ) ≤ β x := by
    intro x hx
    rw [mem_nbox_zero, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    have hi' : (L : ℝ) - 2 ≤ |(x i : ℝ)| := by
      have : (L : ℤ) - 2 ≤ |x i| := by omega
      exact_mod_cast this
    have h1 : Real.exp (θ * (L - 2)) / 2 ≤ coshSum θ x := by
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => (Real.cosh_pos _).le)
        (Finset.mem_univ i))
      rw [← Real.cosh_abs, abs_mul, abs_of_pos hθ0, Real.cosh_eq]
      have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hi' hθ0.le)
      linarith [Real.exp_pos (-(θ * |(x i : ℝ)|))]
    have h2 : Real.cosh (θ * L) ≤ Real.exp (θ * L) := by
      have h0 : (0 : ℝ) ≤ θ * L := mul_nonneg hθ0.le (Nat.cast_nonneg L)
      have := Real.exp_le_exp.2 (show -(θ * L) ≤ θ * L by linarith)
      rw [Real.cosh_eq]
      linarith
    have h3 : Real.exp (θ * L) ≤ Real.exp 3 * Real.exp (θ * (L - 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h4 : (K : ℝ) * Real.cosh (θ * L) ≤ 2 * Real.exp 3 * K * coshSum θ x := by
      have h5 : Real.cosh (θ * L) ≤ 2 * Real.exp 3 * coshSum θ x := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 3).le
        linarith
      have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) K)
      linarith
    change (K : ℝ) ≤ a * coshSum θ x
    rw [ha, div_mul_eq_mul_div, le_div_iff₀ (Real.cosh_pos _)]
    exact h4
  -- the maximum principle
  have hmax : ∀ x ∈ nbox (0 : Site d) L, f x ≤ β x := by
    have h0 : (0 : Site d) ∈ nbox (0 : Site d) L := by simp [mem_nbox_zero]
    obtain ⟨x0, hx0, hM⟩ := Finset.exists_max_image (nbox (0 : Site d) L) (fun x => f x - β x)
      ⟨0, h0⟩
    set M := f x0 - β x0 with hMdef
    have hM0 : M ≤ 0 := by
      by_contra hpos
      have hin : x0 ∈ nbox (0 : Site d) (L - 3) := by
        by_contra hout
        have := hbdry x0 hout
        linarith [(hf x0).2]
      have h1 : nbrAvg (nbrAvg f) x0 ≤ nbrAvg (nbrAvg β) x0 + M := by
        refine nbrAvg_le_add hd fun p => nbrAvg_le_add hd fun q => ?_
        have hmem : nbr (nbr x0 p) q ∈ nbox (0 : Site d) L := by
          rw [mem_nbox_zero] at hin ⊢
          intro j
          have := abs_nbr_le _ q j (abs_nbr_le _ p j (hin j))
          omega
        have := hM _ hmem
        linarith
      rw [hPP] at h1
      have h2 := (hsub x0 hin).trans h1
      have h3 : μ ^ 2 * β x0 ≤ (1 + c / K) * β x0 := mul_le_mul_of_nonneg_right hμ2 (hβ0 x0)
      have h4 : 0 < c / K * M := mul_pos (by positivity) (not_le.1 hpos)
      have h5 : f x0 = β x0 + M := by rw [hMdef]; ring
      rw [h5] at h2
      linarith
    intro x hx
    have := hM x hx
    linarith
  refine (hmax 0 (by simp [mem_nbox_zero])).trans ?_
  have h1 : β 0 = a * d := by simp [hβ, coshSum]
  have h2 : Real.exp (θ * L) / 2 ≤ Real.cosh (θ * L) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(θ * L))]
  have h3 : a ≤ 4 * Real.exp 3 * K * Real.exp (-(θ * L)) := by
    rw [ha, div_le_iff₀ (Real.cosh_pos _), Real.exp_neg]
    have h4 : (Real.exp (θ * L))⁻¹ * Real.exp (θ * L) = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    have h5 := mul_le_mul_of_nonneg_left h2
      (show 0 ≤ 4 * Real.exp 3 * K * (Real.exp (θ * L))⁻¹ by positivity)
    linear_combination h5 + (-(2 * Real.exp 3 * K)) * h4
  have h6 : -b * L / Real.sqrt K = -(θ * L) := by rw [hθ]; ring
  rw [h1, h6]
  refine (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg d)).trans_eq ?_
  ring

end ArwPoint
