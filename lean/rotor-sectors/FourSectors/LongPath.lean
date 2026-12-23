import FourSectors.Statements

/-!
The exceptional sites of all shifts and one long path of top arrows that avoids them.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace LongPathAux

/-! ### The plane -/

theorem norm_toC_eq (y : Z2) : ‖toC y‖ = zdNorm y := by
  rw [Complex.norm_def, zdNorm]
  congr 1
  simp [toC, Complex.normSq_apply, Fin.sum_univ_two, sq]

theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

theorem toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem inner_eq (a b : ℂ) : Inner.inner ℝ a b = a.re * b.re + a.im * b.im := by
  rw [Complex.inner]
  simp [Complex.mul_re]
  ring

theorem unit_sq {ν : ℂ} (hν : ‖ν‖ = 1) : ν.re ^ 2 + ν.im ^ 2 = 1 := by
  have h := Complex.sq_norm ν
  rw [hν, Complex.normSq_apply] at h
  nlinarith

/-- Parseval in the frame `ν`, `iν`. -/
theorem inner_frame {ν : ℂ} (hν : ‖ν‖ = 1) (a b : ℂ) :
    Inner.inner ℝ a b = Inner.inner ℝ ν a * Inner.inner ℝ ν b
      + Inner.inner ℝ (Complex.I * ν) a * Inner.inner ℝ (Complex.I * ν) b := by
  simp only [inner_eq, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination (-(a.re * b.re + a.im * b.im)) * unit_sq hν

theorem norm_sq_frame {ν : ℂ} (hν : ‖ν‖ = 1) (a : ℂ) :
    ‖a‖ ^ 2 = Inner.inner ℝ ν a ^ 2 + Inner.inner ℝ (Complex.I * ν) a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frame hν a a]
  ring

theorem norm_I_mul {ν : ℂ} (hν : ‖ν‖ = 1) : ‖Complex.I * ν‖ = 1 := by
  rw [norm_mul, Complex.norm_I, hν, one_mul]

theorem norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  rw [Complex.norm_def]
  fin_cases d <;> simp [toC, step, Complex.normSq_apply]

/-- One step changes a coordinate of unit length by at most one. -/
theorem abs_inner_step_sub {e : ℂ} (he : ‖e‖ = 1) (x : Z2) (d : Fin 4) :
    |Inner.inner ℝ e (toC (x + step d)) - Inner.inner ℝ e (toC x)| ≤ 1 := by
  rw [toC_add, inner_add_right, add_sub_cancel_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [he, norm_toC_step, one_mul]

/-! ### Lattice counting -/

theorem finite_ball (R : ℝ) : {y : Z2 | zdNorm y ≤ R}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (-⌈R⌉) ⌈R⌉)
    fun _ => Set.finite_Icc _ _).subset fun y hy => ?_
  rw [Set.mem_setOf_eq, ← norm_toC_eq] at hy
  intro i _
  have h : |(y i : ℝ)| ≤ R := by
    refine le_trans ?_ hy
    fin_cases i
    · exact Complex.abs_re_le_norm (toC y)
    · exact Complex.abs_im_le_norm (toC y)
  have h' := abs_le.1 (h.trans (Int.le_ceil R))
  exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

theorem card_Icc_floor_le {a W : ℝ} (hW : 0 ≤ W) :
    ((Finset.Icc ⌊2 * a⌋ ⌊2 * (a + W)⌋).card : ℝ) ≤ 2 * W + 2 := by
  have hle : ⌊2 * a⌋ ≤ ⌊2 * (a + W)⌋ := Int.floor_mono (by linarith)
  rw [Int.card_Icc]
  have h0 : 0 ≤ ⌊2 * (a + W)⌋ + 1 - ⌊2 * a⌋ := by omega
  have hc : (((⌊2 * (a + W)⌋ + 1 - ⌊2 * a⌋).toNat : ℕ) : ℝ)
      = (⌊2 * (a + W)⌋ : ℝ) + 1 - (⌊2 * a⌋ : ℝ) := by
    have h : (((⌊2 * (a + W)⌋ + 1 - ⌊2 * a⌋).toNat : ℕ) : ℤ) = ⌊2 * (a + W)⌋ + 1 - ⌊2 * a⌋ :=
      Int.toNat_of_nonneg h0
    exact_mod_cast h
  rw [hc]
  have h1 := Int.floor_le (2 * (a + W))
  have h2 := Int.lt_floor_add_one (2 * a)
  linarith

/-- Two lattice points never share a cell of side one half. -/
theorem card_le_of_box {ν : ℂ} (hν : ‖ν‖ = 1) (S : Finset Z2) {a b U V : ℝ} (hU : 0 ≤ U)
    (hV : 0 ≤ V) (h : ∀ y ∈ S, a ≤ Inner.inner ℝ ν (toC y) ∧ Inner.inner ℝ ν (toC y) ≤ a + U ∧
      b ≤ Inner.inner ℝ (Complex.I * ν) (toC y) ∧ Inner.inner ℝ (Complex.I * ν) (toC y) ≤ b + V) :
    (S.card : ℝ) ≤ (2 * U + 2) * (2 * V + 2) := by
  set f : Z2 → ℤ × ℤ := fun y =>
    (⌊2 * Inner.inner ℝ ν (toC y)⌋, ⌊2 * Inner.inner ℝ (Complex.I * ν) (toC y)⌋) with hf
  have hinj : Set.InjOn f S := by
    intro y _ z _ hyz
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst hyz)
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd hyz)
    have h1' := abs_lt.1 h1
    have h2' := abs_lt.1 h2
    have hn := norm_sq_frame hν (toC (y - z))
    rw [toC_sub, inner_sub_right, inner_sub_right] at hn
    have hsmall : ‖toC y - toC z‖ ^ 2 < 1 := by
      rw [hn]
      nlinarith [h1'.1, h1'.2, h2'.1, h2'.2]
    rw [← toC_sub, Complex.sq_norm, Complex.normSq_apply] at hsmall
    have hz : (y 0 - z 0) * (y 0 - z 0) + (y 1 - z 1) * (y 1 - z 1) < 1 := by
      have : (((y 0 - z 0) * (y 0 - z 0) + (y 1 - z 1) * (y 1 - z 1) : ℤ) : ℝ) < 1 := by
        simpa [toC] using hsmall
      exact_mod_cast this
    have ha : y 0 - z 0 = 0 := mul_self_eq_zero.1
      (by nlinarith [mul_self_nonneg (y 0 - z 0), mul_self_nonneg (y 1 - z 1)])
    have hb : y 1 - z 1 = 0 := mul_self_eq_zero.1
      (by nlinarith [mul_self_nonneg (y 0 - z 0), mul_self_nonneg (y 1 - z 1)])
    funext i
    fin_cases i
    · exact sub_eq_zero.1 ha
    · exact sub_eq_zero.1 hb
  have himg : S.image f ⊆ (Finset.Icc ⌊2 * a⌋ ⌊2 * (a + U)⌋) ×ˢ
      (Finset.Icc ⌊2 * b⌋ ⌊2 * (b + V)⌋) := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h1, h2, h3, h4⟩ := h y hy
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩,
      Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have hc := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, Finset.card_product] at hc
  have hc' : (S.card : ℝ) ≤ ((Finset.Icc ⌊2 * a⌋ ⌊2 * (a + U)⌋).card : ℝ)
      * ((Finset.Icc ⌊2 * b⌋ ⌊2 * (b + V)⌋).card : ℝ) := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul (card_Icc_floor_le hU) (card_Icc_floor_le hV) (Nat.cast_nonneg _)
    (by linarith))

/-- A level away from finitely many intervals. -/
theorem exists_free_level (T : Finset ℝ) {ρ Λ : ℝ} (hρ : 0 < ρ) (hΛ : (T.card : ℝ) * (5 * ρ) ≤ 2 * Λ) :
    ∃ τ : ℝ, |τ| ≤ Λ ∧ ∀ u ∈ T, 2 * ρ < |τ - u| := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ j ∈ Finset.range (T.card + 1), ∃ u ∈ T, |(-Λ + (j : ℝ) * (5 * ρ)) - u| ≤ 2 * ρ := by
    intro j hj
    have hj' : (j : ℝ) ≤ T.card := by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : (j : ℝ) * (5 * ρ) ≤ 2 * Λ :=
      (mul_le_mul_of_nonneg_right hj' (by linarith)).trans hΛ
    have h2 : 0 ≤ (j : ℝ) * (5 * ρ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact hcon _ (abs_le.2 ⟨by linarith, by linarith⟩)
  choose! g hgT hg using hex
  have hinj : Set.InjOn g (Finset.range (T.card + 1)) := by
    intro i hi j hj hij
    by_contra hne
    have h1 := abs_le.1 (hg i hi)
    have h2 := abs_le.1 (hg j hj)
    rw [hij] at h1
    rcases Nat.lt_or_ge i j with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (lt_of_le_of_ne h (Ne.symm hne))
      nlinarith
  have := Finset.card_le_card_of_injOn g hgT hinj
  rw [Finset.card_range] at this
  omega

/-! ### Large radii -/

theorem eventually_large (M : ℝ) (hM : 1 ≤ M) : ∀ᶠ r : ℝ in atTop,
    M ≤ (⌈Real.log r⌉₊ : ℝ) ∧ Real.log r ≤ (⌈Real.log r⌉₊ : ℝ) ∧ 0 ≤ Real.log r ∧
      M * (⌈Real.log r⌉₊ : ℝ) ^ 400 ≤ Real.sqrt r := by
  have hK : (0 : ℝ) < M * 2 ^ 400 := by positivity
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 800)).def
    (c := 1 / (M * 2 ^ 400) ^ 2) (by positivity)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop M,
    eventually_ge_atTop (0 : ℝ)] with r h1 h2 h3
  have hlog1 : 1 ≤ Real.log r := hM.trans h2
  have hceil := Nat.le_ceil (Real.log r)
  have hceil' : (⌈Real.log r⌉₊ : ℝ) ≤ 2 * Real.log r := by
    have := Nat.ceil_lt_add_one (a := Real.log r) (by linarith)
    linarith
  refine ⟨h2.trans hceil, hceil, by linarith, ?_⟩
  have hpow : (M * 2 ^ 400 * Real.log r ^ 400) ^ 2 ≤ r := by
    rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _), id, Real.norm_of_nonneg h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (M * 2 ^ 400))
    have h5 : (M * 2 ^ 400) ^ 2 * (1 / (M * 2 ^ 400) ^ 2 * r) = r := by
      rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero _ hK.ne'), one_mul]
    rw [h5] at h4
    have h6 : (M * 2 ^ 400 * Real.log r ^ 400) ^ 2 = (M * 2 ^ 400) ^ 2 * Real.log r ^ 800 := by
      rw [mul_pow, ← pow_mul]
    rw [h6]
    exact h4
  refine le_trans ?_ (Real.le_sqrt_of_sq_le hpow)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil' _) (by linarith)

/-! ### Sites near the rectangle -/

/-- Within one of the rectangle the depth is the coordinate `s` up to two. -/
theorem near_geom {ν : ℂ} (hν : ‖ν‖ = 1) {r H : ℝ} (y : Z2)
    (hs : |r - Inner.inner ℝ ν (toC y)| ≤ H + 1)
    (ht : |Inner.inner ℝ (Complex.I * ν) (toC y)| ≤ Real.sqrt r + 1)
    (hH : H + 1 ≤ r / 2) (hr : 3 ≤ Real.sqrt r) :
    r - Inner.inner ℝ ν (toC y) - 2 ≤ r - zdNorm y ∧
      r - zdNorm y ≤ r - Inner.inner ℝ ν (toC y) ∧
      r / 2 ≤ Inner.inner ℝ ν (toC y) ∧ r / 2 ≤ zdNorm y ∧ zdNorm y ≤ 2 * r := by
  have hr0 : 0 ≤ r := by
    rcases le_or_gt 0 r with h | h
    · exact h
    · rw [Real.sqrt_eq_zero_of_nonpos h.le] at hr
      linarith
  have hsq := Real.sq_sqrt hr0
  have hr9 : 9 ≤ r := by nlinarith
  have hs' := abs_le.1 hs
  have ht' := abs_le.1 ht
  set a := Inner.inner ℝ ν (toC y) with ha
  set t := Inner.inner ℝ (Complex.I * ν) (toC y) with htdef
  have ha2 : r / 2 ≤ a := by linarith [hs'.2]
  have ha0 : 0 ≤ a := by linarith
  have hn := norm_sq_frame hν (toC y)
  rw [norm_toC_eq, ← ha, ← htdef] at hn
  have hnn : 0 ≤ zdNorm y := by
    rw [← norm_toC_eq]
    exact norm_nonneg _
  have hlow : a ≤ zdNorm y := by
    nlinarith [sq_nonneg t]
  have ht2 : t ^ 2 ≤ 4 * a := by
    have h1 : t ^ 2 ≤ (Real.sqrt r + 1) ^ 2 := by nlinarith [ht'.1, ht'.2]
    have h2 : (Real.sqrt r + 1) ^ 2 ≤ 2 * r := by nlinarith
    linarith
  have hup : zdNorm y ≤ a + 2 := by
    nlinarith
  exact ⟨by linarith, by linarith, ha2, by linarith, by linarith [hs'.1]⟩

/-- Near the rectangle every allowed shift points outwards. -/
theorem near_direction {ν : ℂ} (hν : ‖ν‖ = 1) {r η H Λ : ℝ} (hη : 0 < η) (y w : Z2)
    (hs : |r - Inner.inner ℝ ν (toC y)| ≤ H + 1)
    (ht : |Inner.inner ℝ (Complex.I * ν) (toC y)| ≤ Real.sqrt r + 1)
    (hH : H + 1 ≤ r / 2) (hr : 3 ≤ Real.sqrt r) (hr24 : 24 ≤ r) (hwn : zdNorm w ≤ Λ)
    (hwν : η / 2 ≤ Inner.inner ℝ ν (toC w)) (hΛ : 48 * Λ ≤ η * Real.sqrt r) :
    η / 3 * zdNorm y ≤ Inner.inner ℝ (toC y) (toC w) := by
  obtain ⟨g1, -, g3, -, -⟩ := near_geom hν y hs ht hH hr
  have hr0 : 0 ≤ r := by linarith
  have hsq := Real.sq_sqrt hr0
  have hΛ0 : 0 ≤ Λ := le_trans (by rw [← norm_toC_eq]; exact norm_nonneg _) hwn
  have h1 : |Inner.inner ℝ (Complex.I * ν) (toC w)| ≤ Λ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_I_mul hν, one_mul, norm_toC_eq]
    exact hwn
  have h2 : |Inner.inner ℝ (Complex.I * ν) (toC y) * Inner.inner ℝ (Complex.I * ν) (toC w)|
      ≤ (Real.sqrt r + 1) * Λ := by
    rw [abs_mul]
    exact mul_le_mul ht h1 (abs_nonneg _) (by positivity)
  have h3 := (abs_le.1 h2).1
  set a := Inner.inner ℝ ν (toC y) with ha
  have h4 : a * (η / 2) ≤ a * Inner.inner ℝ ν (toC w) :=
    mul_le_mul_of_nonneg_left hwν (by linarith)
  have h5 : (Real.sqrt r + 1) * Λ ≤ η * r / 24 := by
    have h6 : (Real.sqrt r + 1) * Λ ≤ 2 * Real.sqrt r * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ0
    have h7 := mul_le_mul_of_nonneg_left hΛ (Real.sqrt_nonneg r)
    have h8 : Real.sqrt r * (η * Real.sqrt r) = η * r := by
      linear_combination η * hsq
    rw [h8] at h7
    linarith
  rw [inner_frame hν, ← ha]
  have h9 : zdNorm y ≤ a + 2 := by linarith
  have h10 := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ η / 3 by linarith)
  have h11 := mul_le_mul_of_nonneg_left g3 hη.le
  have h12 := mul_le_mul_of_nonneg_left hr24 hη.le
  nlinarith

end LongPathAux

open LongPathAux

set_option maxHeartbeats 1600000 in
open Classical in
theorem longPath_of (hS : ShapeLog) (hC : CutLemma) (hZ : SizeBound) (hI : Interior) : LongPath := by
  intro v _hv η hη ν hν _hνv
  obtain ⟨CS, rS, hCS, -, hshape⟩ := hS
  obtain ⟨cZ, CZ, rZ, -, hCZ, hsize⟩ := hZ
  obtain ⟨CI, rI, hCI, hint⟩ := hI (η / 3) (by linarith)
  have hvn : 0 ≤ zdNorm v := by
    rw [← norm_toC_eq]
    exact norm_nonneg _
  set M : ℝ := 100 + CS + zdNorm v + 6 * CI * (1 + zdNorm v) / η + 48 * CI / η + 48 / η
    + 9000 * CZ with hM
  have hp1 : 0 ≤ 6 * CI * (1 + zdNorm v) / η := by positivity
  have hp2 : 0 ≤ 48 * CI / η := by positivity
  have hp3 : 0 ≤ 48 / η := by positivity
  have hM100 : 100 ≤ M := by rw [hM]; linarith
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_large M (by linarith))
  refine ⟨max r₁ (max rS (max rZ rI)), fun G hG hcross => ?_⟩
  have hGr1 : r₁ ≤ G.r := le_trans (le_max_left _ _) hG
  have hGrS : rS ≤ G.r := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hG
  have hGrZ : rZ ≤ G.r :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hG
  have hGrI : rI ≤ G.r :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hG
  obtain ⟨hkM, hklog, hlog0, hsqrt⟩ := hr₁ G.r hGr1
  set k : ℝ := (⌈Real.log G.r⌉₊ : ℝ) with hk
  have hell : (ell G.r : ℝ) = k ^ 4 := by
    rw [ell, Nat.cast_pow]
  set L : ℝ := (ell G.r : ℝ) with hL
  set r : ℝ := G.r with hr
  have hk100 : 100 ≤ k := hM100.trans hkM
  have hk1 : 1 ≤ k := by linarith
  have hkL : k ≤ L := by
    rw [hell]
    exact le_self_pow₀ hk1 (by norm_num)
  have hL100 : 100 ≤ L := hk100.trans hkL
  have hL1 : 1 ≤ L := by linarith
  have hlog2 : Real.log r ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ hlog0 hklog 2
  have hk2L : k ^ 2 ≤ L := by
    rw [hell]
    exact pow_le_pow_right₀ hk1 (by norm_num)
  have hML : M ≤ L := hkM.trans hkL
  -- powers of `L` against the square root
  have hbig : M * L ^ 100 ≤ Real.sqrt r := by
    have : L ^ 100 = k ^ 400 := by rw [hell, ← pow_mul]
    rw [this]
    exact hsqrt
  have hpow : ∀ n ≤ 100, M * L ^ n ≤ Real.sqrt r := fun n hn =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hn) (by linarith)) hbig
  have hsq100 : 100 ≤ Real.sqrt r := by
    have := hpow 0 (by norm_num)
    rw [pow_zero, mul_one] at this
    linarith
  have hr0 : 0 ≤ r := by
    rcases le_or_gt 0 r with h | h
    · exact h
    · rw [Real.sqrt_eq_zero_of_nonpos h.le] at hsq100
      linarith
  have hsq := Real.sq_sqrt hr0
  have hr10 : 100 * Real.sqrt r ≤ r := by nlinarith
  set H : ℝ := L ^ 12 with hH
  have hH1 : 1 ≤ H := one_le_pow₀ hL1
  have hLH : L ≤ H := le_self_pow₀ hL1 (by norm_num)
  have hHsq : H ≤ Real.sqrt r := by
    have h1 : 1 * L ^ 12 ≤ M * L ^ 12 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [one_mul] at h1
    exact h1.trans (hpow 12 (by norm_num))
  have hHr : H + 1 ≤ r / 2 := by linarith
  have h3 : 3 ≤ Real.sqrt r := by linarith
  have hr24 : 24 ≤ r := by linarith
  have hsmallL : CS * Real.log r < L := by
    have h1 : CS * Real.log r ≤ CS * k := mul_le_mul_of_nonneg_left hklog hCS.le
    have h2 : CS * k < k * k := mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by rw [hM]; linarith) hkM) (by linarith)
    have h4 : k * k ≤ L := by rw [← sq]; exact hk2L
    linarith
  -- sites outside the occupied set
  have houtA : ∀ y : Z2, r - zdNorm y < -L → ∀ w, y ∉ Dset G w := by
    intro y hy w hmem
    have hA : y ∉ G.A := fun hA => by
      have h1 : zdNorm y < r + CS * Real.log r := (hshape G hGrS).2 hA
      linarith
    have hv0 : G.v y = 0 := Nat.eq_zero_of_not_pos fun h => hA (Deviation.mem_of_pos G y h)
    have h0 : visits G y = 0 := by simp [visits, hv0, hA]
    have h1 : visits G (y - w) < visits G y := hmem
    omega
  -- deep sites
  have hdeep : ∀ y w : Z2, r / 2 ≤ zdNorm y → zdNorm y ≤ 2 * r → zdNorm w ≤ L ^ 10 →
      η / 3 * zdNorm y ≤ Inner.inner ℝ (toC y) (toC w) → 0 < r - zdNorm y →
      CI * (1 + zdNorm w * Real.log r ^ 2) < η / 3 / 2 * (r - zdNorm y) → y ∉ Dset G w := by
    intro y w h1 h2 h4 h5 h6 h7 hmem
    have h := hint G hGrI y w h1 h2 h4 h5 h6
    have hU : G.U y < G.U (y - w) := by
      rw [← hr] at h
      linarith
    have hv : G.v y < G.v (y - w) := by
      unfold Agg.U at hU
      have : (G.v y : ℝ) < G.v (y - w) := by linarith
      exact_mod_cast this
    have hle : visits G y ≤ visits G (y - w) := by
      have hi : G.A.indicator (fun _ => 1) y ≤ 1 :=
        Set.indicator_le_self' (fun _ _ => Nat.zero_le _) y
      unfold visits
      omega
    exact absurd (show visits G (y - w) < visits G y from hmem) (not_lt.2 hle)
  -- the allowed shifts
  have hWfin : {w : Z2 | zdNorm w ≤ L ^ 10 ∧ η / 2 ≤ Inner.inner ℝ ν (toC w)}.Finite :=
    (finite_ball (L ^ 10)).subset fun w hw => hw.1
  set W := hWfin.toFinset with hW
  have memW : ∀ w, w ∈ W ↔ zdNorm w ≤ L ^ 10 ∧ η / 2 ≤ Inner.inner ℝ ν (toC w) := fun w => by
    rw [hW, Set.Finite.mem_toFinset]
    exact Iff.rfl
  have hWcard : (W.card : ℝ) ≤ 36 * L ^ 20 := by
    have hL10 : 1 ≤ L ^ 10 := one_le_pow₀ hL1
    have h := card_le_of_box (ν := 1) norm_one W (a := -L ^ 10) (b := -L ^ 10) (U := 2 * L ^ 10)
      (V := 2 * L ^ 10) (by positivity) (by positivity) (fun w hw => by
        have h1 := ((memW w).1 hw).1
        rw [← norm_toC_eq] at h1
        have h2 := abs_le.1 ((Complex.abs_re_le_norm (toC w)).trans h1)
        have h4 := abs_le.1 ((Complex.abs_im_le_norm (toC w)).trans h1)
        simp only [inner_eq, Complex.one_re, Complex.one_im, mul_one, Complex.I_re,
          Complex.I_im, one_mul, zero_mul, add_zero, zero_add]
        exact ⟨h2.1, by linarith [h2.2], h4.1, by linarith [h4.2]⟩)
    have h5 : (2 * (2 * L ^ 10) + 2) * (2 * (2 * L ^ 10) + 2) ≤ (6 * L ^ 10) * (6 * L ^ 10) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    refine h.trans (h5.trans (le_of_eq ?_))
    ring
  have hvW : v ∈ W := by
    refine (memW v).2 ⟨?_, _hνv⟩
    have h1 : zdNorm v ≤ L := le_trans (by rw [hM]; linarith) hML
    exact h1.trans (le_self_pow₀ hL1 (by norm_num))
  -- the rectangle
  have hRfin : {y : Z2 | |r - Inner.inner ℝ ν (toC y)| ≤ H ∧
      |Inner.inner ℝ (Complex.I * ν) (toC y)| ≤ Real.sqrt r}.Finite := by
    refine (finite_ball (2 * r)).subset fun y hy => ?_
    exact (near_geom hν y (hy.1.trans (by linarith)) (hy.2.trans (by linarith)) hHr h3).2.2.2.2
  set B : Z2 → Finset Z2 := fun w => hRfin.toFinset.filter fun y => y ∈ Dset G w with hB
  have memB : ∀ w y, y ∈ B w ↔ (|r - Inner.inner ℝ ν (toC y)| ≤ H ∧
      |Inner.inner ℝ (Complex.I * ν) (toC y)| ≤ Real.sqrt r) ∧ y ∈ Dset G w := fun w y => by
    simp only [hB, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  set E : Z2 → Finset Z2 := fun w =>
    (B w).filter fun x => G.v x = 0 ∨ topSite (fun y => (G.v y : ℤ)) x ∉ B w with hE
  -- the exceptional sites of one shift
  have hEcard : ∀ w ∈ W, ((E w).card : ℝ) ≤ 48 * CZ * H ^ 3 := by
    intro w hw
    obtain ⟨hwn, hwν⟩ := (memW w).1 hw
    have h0 : (0 : Z2) ∉ B w := by
      intro h
      have h1 := ((memB w 0).1 h).1.1
      have h2 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
      rw [h2, inner_zero_right, sub_zero, abs_of_nonneg hr0] at h1
      linarith
    have hcut := (hC G w).1 (B w) (fun y hy => ((memB w y).1 hy).2) h0
    set O := ((B w).biUnion fun x => Finset.univ.image fun d => x + step d).filter
      (fun y => y ∈ Dset G w ∧ y ∉ B w) with hO
    have hOfacts : ∀ y ∈ O, |r - Inner.inner ℝ ν (toC y)| ≤ H ∧
        Real.sqrt r < |Inner.inner ℝ (Complex.I * ν) (toC y)| ∧
        |Inner.inner ℝ (Complex.I * ν) (toC y)| ≤ Real.sqrt r + 1 := by
      intro y hy
      rw [hO, Finset.mem_filter, Finset.mem_biUnion] at hy
      obtain ⟨⟨x, hx, hxy⟩, hyD, hyB⟩ := hy
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hxy
      obtain ⟨⟨hxs, hxt⟩, -⟩ := (memB w x).1 hx
      have d1 := abs_le.1 (abs_inner_step_sub hν x d)
      have d2 := abs_le.1 (abs_inner_step_sub (norm_I_mul hν) x d)
      have hxs' := abs_le.1 hxs
      have hxt' := abs_le.1 hxt
      have hys : |r - Inner.inner ℝ ν (toC (x + step d))| ≤ H + 1 :=
        abs_le.2 ⟨by linarith [d1.2, hxs'.1], by linarith [d1.1, hxs'.2]⟩
      have hyt : |Inner.inner ℝ (Complex.I * ν) (toC (x + step d))| ≤ Real.sqrt r + 1 :=
        abs_le.2 ⟨by linarith [d2.1, hxt'.1], by linarith [d2.2, hxt'.2]⟩
      have hsH : |r - Inner.inner ℝ ν (toC (x + step d))| ≤ H := by
        obtain ⟨g1, g2, -, g4, g5⟩ := near_geom hν _ hys hyt hHr h3
        refine abs_le.2 ⟨?_, ?_⟩
        · by_contra hcon
          rw [not_le] at hcon
          exact houtA (x + step d) (by linarith) w hyD
        · by_contra hcon
          rw [not_le] at hcon
          have hH4 : 100 ≤ H := hL100.trans hLH
          have hdepth : H / 2 ≤ r - zdNorm (x + step d) := by linarith
          have hdir := near_direction hν hη (x + step d) w hys hyt hHr h3 hr24 hwn hwν (by
            have h1 : 48 * L ^ 10 ≤ η * (M * L ^ 10) := by
              have h2 : 48 ≤ η * M := by
                have h4 : η * (48 / η) = 48 := by field_simp
                have h5 : 48 / η ≤ M := by rw [hM]; linarith
                have h6 := mul_le_mul_of_nonneg_left h5 hη.le
                linarith
              have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L ^ 10 by positivity)
              linarith
            exact h1.trans (mul_le_mul_of_nonneg_left (hpow 10 (by norm_num)) hη.le))
          refine hdeep (x + step d) w g4 g5 hwn hdir (by linarith) ?_ hyD
          have h1 : zdNorm w * Real.log r ^ 2 ≤ L ^ 10 * L :=
            mul_le_mul hwn (hlog2.trans hk2L) (sq_nonneg _) (by positivity)
          have h2 : L ^ 10 * L = L ^ 11 := by ring
          have h4 : 1 ≤ L ^ 11 := one_le_pow₀ hL1
          have h5 : CI * (1 + zdNorm w * Real.log r ^ 2) ≤ CI * (2 * L ^ 11) :=
            mul_le_mul_of_nonneg_left (by linarith) hCI.le
          have h6 : 48 * CI < η * L := by
            have h7 : η * (48 * CI / η) = 48 * CI := by field_simp
            have h8 : 48 * CI / η < L := lt_of_lt_of_le (by rw [hM]; linarith) hML
            have := mul_lt_mul_of_pos_left h8 hη
            linarith
          have h9 := mul_lt_mul_of_pos_right h6 (show 0 < L ^ 11 by positivity)
          have h10 : η * L * L ^ 11 = η * H := by rw [hH]; ring
          have h11 := mul_le_mul_of_nonneg_left hdepth (show (0 : ℝ) ≤ η / 3 / 2 by linarith)
          nlinarith
      refine ⟨hsH, ?_, hyt⟩
      by_contra hcon
      rw [not_lt] at hcon
      exact hyB ((memB w _).2 ⟨⟨hsH, hcon⟩, hyD⟩)
    have hOvisits : ∀ y ∈ O, (visits G y : ℝ) ≤ CZ * H ^ 2 := by
      intro y hy
      obtain ⟨o1, -, o3⟩ := hOfacts y hy
      obtain ⟨g1, g2, -, g4, g5⟩ := near_geom hν y (o1.trans (by linarith)) o3 hHr h3
      have o1' := abs_le.1 o1
      have hsz := hsize G hGrZ y g4 g5
      rw [← hr, ← hL] at hsz
      rcases lt_or_ge (r - zdNorm y) (-L) with h | h
      · have hA : y ∉ G.A := fun hA => by
          have h1 : zdNorm y < r + CS * Real.log r := (hshape G hGrS).2 hA
          linarith
        have hv0 : G.v y = 0 := Nat.eq_zero_of_not_pos fun h => hA (Deviation.mem_of_pos G y h)
        have h0 : visits G y = 0 := by simp [visits, hv0, hA]
        rw [h0, Nat.cast_zero]
        positivity
      rcases le_or_gt (r - zdNorm y) L with h' | h'
      · exact (hsz.1 (abs_le.2 ⟨h, h'⟩)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) hLH 2) hCZ.le)
      · exact ((hsz.2 h'.le).2).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (g2.trans o1'.2) 2) hCZ.le)
    have hOcard : (O.card : ℝ) ≤ 48 * H := by
      set O1 := O.filter fun y => 0 ≤ Inner.inner ℝ (Complex.I * ν) (toC y) with hO1
      set O2 := O.filter fun y => ¬ 0 ≤ Inner.inner ℝ (Complex.I * ν) (toC y) with hO2
      have hsplit : O1.card + O2.card = O.card :=
        Finset.card_filter_add_card_filter_not _
      have hstrip : ∀ (S : Finset Z2) (b : ℝ), S ⊆ O →
          (∀ y ∈ S, b ≤ Inner.inner ℝ (Complex.I * ν) (toC y) ∧
            Inner.inner ℝ (Complex.I * ν) (toC y) ≤ b + 1) → (S.card : ℝ) ≤ 24 * H := by
        intro S b hSO hSb
        have h := card_le_of_box hν S (a := r - H) (b := b) (U := 2 * H) (V := 1) (by positivity)
          zero_le_one (fun y hy => by
            have o1 := abs_le.1 (hOfacts y (hSO hy)).1
            exact ⟨by linarith [o1.2], by linarith [o1.1], (hSb y hy).1, (hSb y hy).2⟩)
        linarith
      have c1 := hstrip O1 (Real.sqrt r) (Finset.filter_subset _ _) (fun y hy => by
        obtain ⟨hyO, hy0⟩ := Finset.mem_filter.1 hy
        obtain ⟨-, o2, o3⟩ := hOfacts y hyO
        rw [abs_of_nonneg hy0] at o2 o3
        exact ⟨o2.le, o3⟩)
      have c2 := hstrip O2 (-Real.sqrt r - 1) (Finset.filter_subset _ _) (fun y hy => by
        obtain ⟨hyO, hy0⟩ := Finset.mem_filter.1 hy
        obtain ⟨-, o2, o3⟩ := hOfacts y hyO
        rw [abs_of_neg (not_le.1 hy0)] at o2 o3
        exact ⟨by linarith, by linarith⟩)
      have : (O.card : ℝ) = (O1.card : ℝ) + (O2.card : ℝ) := by exact_mod_cast hsplit.symm
      linarith
    have hsum : ((∑ y ∈ O, visits G y : ℕ) : ℝ) ≤ (O.card : ℝ) * (CZ * H ^ 2) := by
      rw [Nat.cast_sum]
      exact (Finset.sum_le_card_nsmul O _ _ hOvisits).trans_eq (nsmul_eq_mul _ _)
    have hcut' : (E w).card ≤ ∑ y ∈ O, visits G y := hcut
    calc ((E w).card : ℝ) ≤ ((∑ y ∈ O, visits G y : ℕ) : ℝ) := by exact_mod_cast hcut'
      _ ≤ (O.card : ℝ) * (CZ * H ^ 2) := hsum
      _ ≤ 48 * H * (CZ * H ^ 2) := mul_le_mul_of_nonneg_right hOcard (by positivity)
      _ = 48 * CZ * H ^ 3 := by ring
  -- all exceptional sites, and a free level
  set J := W.biUnion E with hJ
  have hJcard : (J.card : ℝ) ≤ 1728 * CZ * L ^ 56 := by
    have h1 : (J.card : ℝ) ≤ ∑ w ∈ W, ((E w).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ w ∈ W, ((E w).card : ℝ) ≤ (W.card : ℝ) * (48 * CZ * H ^ 3) :=
      (Finset.sum_le_card_nsmul W _ _ hEcard).trans_eq (nsmul_eq_mul _ _)
    have h4 : (W.card : ℝ) * (48 * CZ * H ^ 3) ≤ 36 * L ^ 20 * (48 * CZ * H ^ 3) :=
      mul_le_mul_of_nonneg_right hWcard (by positivity)
    have h5 : 36 * L ^ 20 * (48 * CZ * H ^ 3) = 1728 * CZ * L ^ 56 := by rw [hH]; ring
    linarith
  set T := J.image fun y => Inner.inner ℝ (Complex.I * ν) (toC y) with hT
  have hfree : (T.card : ℝ) * (5 * L ^ 10) ≤ 2 * (Real.sqrt r / 2) := by
    have h1 : (T.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_image_le
    have h2 : (T.card : ℝ) * (5 * L ^ 10) ≤ 1728 * CZ * L ^ 56 * (5 * L ^ 10) :=
      mul_le_mul_of_nonneg_right (h1.trans hJcard) (by positivity)
    have h4 : 1728 * CZ * L ^ 56 * (5 * L ^ 10) = 8640 * CZ * L ^ 66 := by ring
    have h5 : 8640 * CZ * L ^ 66 ≤ M * L ^ 66 :=
      mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (by positivity)
    have h6 := hpow 66 (by norm_num)
    linarith
  obtain ⟨τ, hτ, hτJ⟩ := exists_free_level T (ρ := L ^ 10) (Λ := Real.sqrt r / 2)
    (by positivity) hfree
  obtain ⟨y₀, hy₀D, hy₀s, hy₀t⟩ := hcross τ hτ
  rw [← hr] at hy₀s
  rw [← hL] at hy₀s
  set u : Z2 → ℤ := fun y => (G.v y : ℤ) with hu
  set p : ℕ → Z2 := fun n => (topSite u)^[n] y₀ with hp
  have hpsucc : ∀ n, p (n + 1) = topSite u (p n) := fun n =>
    Function.iterate_succ_apply' (topSite u) n y₀
  have h2LH : 2 * L ≤ H := by
    have h1 : 2 * L ≤ L * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : L * L ≤ H := by rw [← sq]; exact pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hL9 : L ^ 9 + 1 ≤ 2 * L ^ 10 := by
    have h1 : L ^ 9 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
    have h2 : 1 ≤ L ^ 10 := one_le_pow₀ hL1
    linarith
  have hcast : ∀ n, n ≤ ell G.r ^ 9 → (n : ℝ) ≤ L ^ 9 := fun n hn => by
    rw [hL, hr]
    exact_mod_cast hn
  have htsmall : ∀ n, n ≤ ell G.r ^ 9 → ∀ y : Z2,
      |Inner.inner ℝ (Complex.I * ν) (toC y) - τ| ≤ (n : ℝ) + 1 →
      |Inner.inner ℝ (Complex.I * ν) (toC y)| ≤ Real.sqrt r := by
    intro n hn y hy
    have h1 := abs_le.1 hy
    have h2 := abs_le.1 hτ
    have h4 := hcast n hn
    have h5 : 4 * L ^ 9 ≤ M * L ^ 9 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h6 := hpow 9 (by norm_num)
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hnotJ : ∀ n, n < ell G.r ^ 9 →
      |Inner.inner ℝ (Complex.I * ν) (toC (p n)) - τ| ≤ (n : ℝ) + 1 → p n ∉ J := by
    intro n hn ht hmem
    have h1 := hτJ _ (Finset.mem_image_of_mem (fun y => Inner.inner ℝ (Complex.I * ν) (toC y)) hmem)
    rw [abs_sub_comm] at h1
    have h2 := hcast n hn.le
    linarith
  have hpath : ∀ n, n ≤ ell G.r ^ 9 →
      p n ∈ B v ∧ |Inner.inner ℝ (Complex.I * ν) (toC (p n)) - τ| ≤ (n : ℝ) + 1 := by
    intro n
    induction n with
    | zero =>
      intro _
      have h0 : |Inner.inner ℝ (Complex.I * ν) (toC (p 0)) - τ| ≤ ((0 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_zero, zero_add]
        exact hy₀t
      exact ⟨(memB v _).2 ⟨⟨hy₀s.trans h2LH, htsmall 0 (Nat.zero_le _) _ h0⟩, hy₀D⟩, h0⟩
    | succ n ih =>
      intro hn
      have hn' : n < ell G.r ^ 9 := hn
      obtain ⟨hmem, ht⟩ := ih hn'.le
      have hE' : p n ∉ E v := fun h =>
        hnotJ n hn' ht (Finset.mem_biUnion.2 ⟨v, hvW, h⟩)
      have hnext : topSite u (p n) ∈ B v := by
        by_contra hcon
        exact hE' (Finset.mem_filter.2 ⟨hmem, Or.inr hcon⟩)
      rw [← hpsucc] at hnext
      refine ⟨hnext, ?_⟩
      have hstep := abs_inner_step_sub (norm_I_mul hν) (p n) (topDir (u (p n)))
      have h1 : p n + step (topDir (u (p n))) = p (n + 1) := (hpsucc n).symm
      rw [h1] at hstep
      have h2 := abs_le.1 hstep
      have h4 := abs_le.1 ht
      rw [Nat.cast_succ]
      exact abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩
  -- the top arrow of any shift stays in its set along the path
  have hstay : ∀ w ∈ W, ∀ n, n < ell G.r ^ 9 → p n ∈ B w → p (n + 1) ∈ B w ∧ 0 < G.v (p n) := by
    intro w hw n hn hmem
    have hE' : p n ∉ E w := fun h =>
      hnotJ n hn (hpath n hn.le).2 (Finset.mem_biUnion.2 ⟨w, hw, h⟩)
    refine ⟨?_, ?_⟩
    · rw [hpsucc]
      by_contra hcon
      exact hE' (Finset.mem_filter.2 ⟨hmem, Or.inr hcon⟩)
    · exact Nat.pos_of_ne_zero fun h => hE' (Finset.mem_filter.2 ⟨hmem, Or.inl h⟩)
  have hpos : ∀ n, n < ell G.r ^ 9 → 0 < G.v (p n) := fun n hn =>
    (hstay v hvW n hn (hpath n hn.le).1).2
  have hinj : Set.InjOn p (Set.Iic (ell G.r ^ 9)) := by
    have hcycle : ∀ i j, i < j → j ≤ ell G.r ^ 9 → p i ≠ p j := by
      intro i j hij hj heq
      have hv : ∀ m, m ≤ j → 0 < G.v (p m) := by
        intro m hm
        rcases lt_or_eq_of_le hm with h | rfl
        · exact hpos m (by omega)
        · rw [← heq]
          exact hpos i (by omega)
      have hchain : ∀ m, i + 1 ≤ m → m ≤ j → Relation.TransGen
          (fun a b => a ∈ {x | (0 : ℤ) < u x} ∧ b ∈ {x | (0 : ℤ) < u x} ∧ b = topSite u a)
          (p i) (p m) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          intro h
          exact Relation.TransGen.single ⟨Int.natCast_pos.2 (hv i (by omega)),
            Int.natCast_pos.2 (hv (i + 1) h), hpsucc i⟩
        | succ m hm ih =>
          intro h
          exact (ih (by omega)).tail ⟨Int.natCast_pos.2 (hv m (by omega)),
            Int.natCast_pos.2 (hv (m + 1) h), hpsucc m⟩
      have hac := AggregateAcyclic_holds G.n G.A G.v G.isAgg
      have h := hchain j hij le_rfl
      rw [← heq] at h
      refine hac (p i) (Relation.TransGen.mono (fun a b hab => ?_) _ _ h)
      exact ⟨Int.natCast_pos.1 hab.1, Int.natCast_pos.1 hab.2.1, hab.2.2⟩
    intro i hi j hj hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hcycle i j h hj)
    · exact h
    · exact absurd hij.symm (hcycle j i h hi)
  refine ⟨p, hinj, fun n _ => hpsucc n, fun n hn => ?_, ?_⟩
  · obtain ⟨hmem, -⟩ := hpath n hn
    obtain ⟨⟨hs, ht⟩, hD⟩ := (memB v _).1 hmem
    refine ⟨hD, ?_, hs, ht⟩
    have hys : |r - Inner.inner ℝ ν (toC (p n))| ≤ H + 1 := hs.trans (by linarith)
    have hyt : |Inner.inner ℝ (Complex.I * ν) (toC (p n))| ≤ Real.sqrt r + 1 :=
      ht.trans (by linarith)
    obtain ⟨-, -, -, g4, g5⟩ := near_geom hν _ hys hyt hHr h3
    refine abs_le.2 ⟨?_, ?_⟩
    · by_contra hcon
      rw [not_le] at hcon
      exact houtA (p n) hcon v hD
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨hvn10, hvν⟩ := (memW v).1 hvW
      have hdir := near_direction hν hη (p n) v hys hyt hHr h3 hr24 hvn10 hvν (by
        have h1 : 48 * L ^ 10 ≤ η * (M * L ^ 10) := by
          have h2 : 48 ≤ η * M := by
            have h4 : η * (48 / η) = 48 := by field_simp
            have h5 : 48 / η ≤ M := by rw [hM]; linarith
            have h6 := mul_le_mul_of_nonneg_left h5 hη.le
            linarith
          have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ L ^ 10 by positivity)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (hpow 10 (by norm_num)) hη.le))
      refine hdeep (p n) v g4 g5 hvn10 hdir (by linarith) ?_ hD
      have h1 : zdNorm v * Real.log r ^ 2 ≤ zdNorm v * k ^ 2 := mul_le_mul_of_nonneg_left hlog2 hvn
      have h2 : 1 ≤ k ^ 2 := one_le_pow₀ hk1
      have h4 : CI * (1 + zdNorm v * Real.log r ^ 2) ≤ CI * ((1 + zdNorm v) * k ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hCI.le
      have h5 : 6 * CI * (1 + zdNorm v) < η * k ^ 2 := by
        have h6 : η * (6 * CI * (1 + zdNorm v) / η) = 6 * CI * (1 + zdNorm v) := by field_simp
        have h7 : 6 * CI * (1 + zdNorm v) / η < k ^ 2 := by
          have h8 : 6 * CI * (1 + zdNorm v) / η < k := lt_of_lt_of_le (by rw [hM]; linarith) hkM
          exact h8.trans_le (le_self_pow₀ hk1 two_ne_zero)
        have := mul_lt_mul_of_pos_left h7 hη
        linarith
      have h9 := mul_lt_mul_of_pos_right h5 (show 0 < k ^ 2 by positivity)
      have h10 : η * k ^ 2 * k ^ 2 = η * L := by rw [hell]; ring
      have h11 := mul_le_mul_of_nonneg_left hcon.le (show (0 : ℝ) ≤ η / 3 / 2 by linarith)
      nlinarith
  · intro w hwn hwν i j hij hj hiD
    have hw : w ∈ W := (memW w).2 ⟨hwn, hwν⟩
    have hiB : p i ∈ B w := (memB w _).2 ⟨((memB v _).1 (hpath i (hij.trans hj)).1).1, hiD⟩
    have h : ∀ m, i ≤ m → m ≤ ell G.r ^ 9 → p m ∈ B w := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => hiB
      | succ m _ ih =>
        intro h
        exact (hstay w hw m (by omega) (ih (by omega))).1
    exact ((memB w _).1 (h j hij hj)).2

end AlignedRotor.FourSectors
