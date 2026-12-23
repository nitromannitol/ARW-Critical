import FourSectors.Statements

/-!
Amplification: a violation of the comparison in one direction, repeated along one long path, becomes a shift so long
that the visit sizes contradict it. Hence the comparison holds in every direction.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter

namespace AmplifyProofs

private lemma norm_toC_eq (y : Z2) : ‖toC y‖ = zdNorm y := by
  rw [zdNorm, ← Real.sqrt_sq (norm_nonneg (toC y)), Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]
  simp only [toC]; ring_nf

private lemma toC_add (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

private lemma toC_sub (a b : Z2) : toC (a - b) = toC a - toC b := by
  apply Complex.ext <;> simp [toC]

private lemma norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  have h : ‖toC (step d)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; fin_cases d <;> simp [toC, step]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

private lemma ell_pow_eventually : ∀ᶠ r : ℝ in atTop, (ell r : ℝ) ^ 42 ≤ r := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 168)).def (show (0 : ℝ) < 1 / 2 ^ 168 by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with r hr he
  have hr0 : 0 < r := (Real.exp_pos 1).trans_le he
  have h1 : 1 ≤ Real.log r := by rw [Real.le_log_iff_exp_le hr0]; exact he
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _), id_eq, Real.norm_of_nonneg hr0.le] at hr
  have h2 : (⌈Real.log r⌉₊ : ℝ) ≤ 2 * Real.log r := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log r by linarith)
    linarith
  calc (ell r : ℝ) ^ 42 = (⌈Real.log r⌉₊ : ℝ) ^ 168 := by rw [ell, Nat.cast_pow, ← pow_mul]
    _ ≤ (2 * Real.log r) ^ 168 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 168
    _ = 2 ^ 168 * Real.log r ^ 168 := mul_pow _ _ _
    _ ≤ 2 ^ 168 * (1 / 2 ^ 168 * r) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = r := by rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero _ two_ne_zero), one_mul]

private lemma log_le_ell {r : ℝ} (hr : 1 ≤ Real.log r) : Real.log r ≤ ell r := by
  have h : Real.log r ^ 4 ≤ (ell r : ℝ) := by
    rw [ell, Nat.cast_pow]; exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 4
  exact (le_self_pow₀ hr (by norm_num)).trans h

private lemma abs_re_le_one {ν : ℂ} (hν : ‖ν‖ = 1) {b : ℝ} (h : BadlyApprox ν b) : b ≤ 1 := by
  have hd : (![1, 0] : Z2) ≠ 0 := fun h => by simpa using congrFun h 0
  have h1 := h _ hd
  have e : toC (![1, 0] : Z2) = 1 := by apply Complex.ext <;> simp [toC]
  have e2 : zdNorm (![1, 0] : Z2) = 1 := by rw [← norm_toC_eq, e, norm_one]
  have h2 := abs_real_inner_le_norm ν (toC (![1, 0] : Z2))
  rw [e2, mul_one] at h1
  rw [e, norm_one, mul_one, hν] at h2
  exact h1.trans (by rwa [e])

/-- The last vertex, shifted by a long vector that has a large product with `ν`, lies deep inside. -/
private lemma deep {ν : ℂ} (hν : ‖ν‖ = 1) {z w : Z2} {r L W β : ℝ} (hr : 0 ≤ r) (hz : |r - zdNorm z| ≤ L)
    (hs : |r - Inner.inner ℝ ν (toC z)| ≤ L ^ 12) (ht : |Inner.inner ℝ (Complex.I * ν) (toC z)| ≤ Real.sqrt r)
    (hw : zdNorm w ≤ W) (hβ : β ≤ Inner.inner ℝ ν (toC w)) (hβ0 : 0 ≤ β) (hβr : β ≤ r) (hLr : L ^ 12 ≤ r)
    (hsmall : 2 * r * L + L ^ 2 + 2 * L ^ 12 * β + 2 * Real.sqrt r * W + W ^ 2 ≤ r * β) :
    zdNorm (z - w) ≤ r - β / 2 := by
  have hW : 0 ≤ W := by
    refine le_trans ?_ hw
    rw [← norm_toC_eq]; exact norm_nonneg _
  have hzw : ‖toC z - toC w‖ ^ 2 = ‖toC z‖ ^ 2 - 2 * Inner.inner ℝ (toC z) (toC w) + ‖toC w‖ ^ 2 :=
    norm_sub_sq_real _ _
  have hsplit : Inner.inner ℝ (toC z) (toC w) = Inner.inner ℝ ν (toC z) * Inner.inner ℝ ν (toC w)
      + Inner.inner ℝ (Complex.I * ν) (toC z) * Inner.inner ℝ (Complex.I * ν) (toC w) := by
    have h1 : ν.re * ν.re + ν.im * ν.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hν, one_pow]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
    linear_combination -((toC z).re * (toC w).re + (toC z).im * (toC w).im) * h1
  have hIw : |Inner.inner ℝ (Complex.I * ν) (toC w)| ≤ W := by
    have h := abs_real_inner_le_norm (Complex.I * ν) (toC w)
    rw [norm_mul, Complex.norm_I, hν, one_mul, one_mul, norm_toC_eq] at h
    exact h.trans hw
  have hP : r - L ^ 12 ≤ Inner.inner ℝ ν (toC z) := by linarith [(abs_le.1 hs).2]
  have hmain : (r - L ^ 12) * β ≤ Inner.inner ℝ ν (toC z) * Inner.inner ℝ ν (toC w) :=
    mul_le_mul hP hβ hβ0 (le_trans (by linarith) hP)
  have hcross : -(Real.sqrt r * W) ≤
      Inner.inner ℝ (Complex.I * ν) (toC z) * Inner.inner ℝ (Complex.I * ν) (toC w) := by
    have h : |Inner.inner ℝ (Complex.I * ν) (toC z) * Inner.inner ℝ (Complex.I * ν) (toC w)|
        ≤ Real.sqrt r * W := by
      rw [abs_mul]; exact mul_le_mul ht hIw (abs_nonneg _) (Real.sqrt_nonneg _)
    exact (abs_le.1 h).1
  have hzN : zdNorm z ≤ r + L := by linarith [(abs_le.1 hz).1]
  have hz2 : ‖toC z‖ ^ 2 ≤ (r + L) ^ 2 := by
    rw [norm_toC_eq]
    exact pow_le_pow_left₀ (by rw [← norm_toC_eq]; exact norm_nonneg _) hzN 2
  have hw2 : ‖toC w‖ ^ 2 ≤ W ^ 2 := by
    rw [norm_toC_eq]
    exact pow_le_pow_left₀ (by rw [← norm_toC_eq]; exact norm_nonneg _) hw 2
  rw [← norm_toC_eq, toC_sub]
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith [sq_nonneg β]

end AmplifyProofs

open AmplifyProofs

theorem amplify_of (hC : Crossing) (hP : LongPath) (hS : SizeBound) : DirectionAll := by
  intro v hv η hη
  by_contra hnot
  obtain ⟨ν, b, hν, hb, hbad, hνv, hcross⟩ := hC v hv η hη hnot
  obtain ⟨r₁, hpath⟩ := hP v hv η hη ν hν hνv
  obtain ⟨c, C, r₂, hc, hC0, hsize⟩ := hS
  obtain ⟨r₃, hpow⟩ := eventually_atTop.1 ell_pow_eventually
  have hb1 : b ≤ 1 := abs_re_le_one hν hbad
  have hv0 : 0 ≤ zdNorm v := by rw [← norm_toC_eq]; exact norm_nonneg _
  set M : ℝ := max 8 (max (zdNorm v) (max (C + 2) (max (6 / b) (4 * (C + 1) / (c * b ^ 2))))) with hM
  obtain ⟨G, hG, hdata⟩ := hcross (max r₁ (max r₂ (max r₃ (Real.exp M))))
  have h1 : r₁ ≤ G.r := (le_max_left _ _).trans hG
  have h2 : r₂ ≤ G.r := (le_max_left _ _).trans ((le_max_right _ _).trans hG)
  have h3 : r₃ ≤ G.r := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hG))
  have h4 : Real.exp M ≤ G.r := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hG))
  obtain ⟨p, hinj, hstep, hp, hinherit⟩ := hpath G h1 hdata
  have h42 := hpow _ h3
  set L : ℕ := ell G.r with hL
  have hr0 : 0 < G.r := (Real.exp_pos _).trans_le h4
  have hMl : M ≤ Real.log G.r := by rw [Real.le_log_iff_exp_le hr0]; exact h4
  have hM8 : (8 : ℝ) ≤ M := le_max_left _ _
  have hML : M ≤ (L : ℝ) := hMl.trans (hL ▸ log_le_ell (by linarith))
  have hL8 : (8 : ℝ) ≤ L := hM8.trans hML
  have hLv : zdNorm v ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hML)
  have hLC : C + 2 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hML))
  have hLb : 6 / b ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hML)))
  have hLc : 4 * (C + 1) / (c * b ^ 2) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hML)))
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hmono : ∀ i j : ℕ, i ≤ j → (L : ℝ) ^ i ≤ (L : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hL1 h
  have hLr : ∀ i ≤ 42, (L : ℝ) ^ i ≤ G.r := fun i hi => (hmono i 42 hi).trans h42
  have hL1r : (L : ℝ) ≤ G.r := by simpa using hLr 1 (by norm_num)
  -- eight copies of any lower power fit below a higher one
  have h8 : ∀ i j : ℕ, i < j → 8 * (L : ℝ) ^ i ≤ (L : ℝ) ^ j := by
    intro i j h
    calc 8 * (L : ℝ) ^ i ≤ L * (L : ℝ) ^ i := by gcongr
      _ = (L : ℝ) ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ (L : ℝ) ^ j := hmono _ _ h
  have hvisit : ∀ k ≤ L ^ 9, G.r / 2 ≤ zdNorm (p k) ∧ (visits G (p k) : ℝ) ≤ C * (L : ℝ) ^ 2 := by
    intro k hk
    have hnear := abs_le.1 (hp k hk).2.1
    have h8L : 8 * (L : ℝ) ≤ G.r := by
      have := (h8 1 2 (by norm_num)).trans (hLr 2 (by norm_num))
      rwa [pow_one] at this
    have hlow : G.r / 2 ≤ zdNorm (p k) := by linarith [hnear.2]
    exact ⟨hlow, (hsize G h2 (p k) hlow (by linarith [hnear.1])).1 (hp k hk).2.1⟩
  -- consecutive vertices are neighbours
  have hdist : ∀ i n : ℕ, i + n ≤ L ^ 9 → zdNorm (p (i + n) - p i) ≤ n := by
    intro i n
    induction n with
    | zero =>
      intro _
      rw [← norm_toC_eq, add_zero, sub_self]
      have : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
      simp [this]
    | succ n ih =>
      intro h
      have hk := hstep (i + n) (by omega)
      have e : p (i + (n + 1)) - p i = (p (i + n) - p i)
          + step (topDir ((fun y => (G.v y : ℤ)) (p (i + n)))) := by
        rw [← add_assoc, hk, topSite]; abel
      rw [← norm_toC_eq, e, toC_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_toC_step, norm_toC_eq]
      push_cast
      linarith [ih (by omega)]
  have h9 : L ^ 9 = L ^ 6 * L ^ 3 := by rw [← pow_add]
  -- one block gives a longer shift
  have hblocks : ∀ m : ℕ, m ≤ L ^ 6 → ∃ w : Z2, zdNorm w ≤ zdNorm v + m * (L : ℝ) ^ 3 ∧
      Inner.inner ℝ ν (toC v) + m * (b / (L : ℝ) ^ 3) ≤ Inner.inner ℝ ν (toC w) ∧
      ∀ k, m * L ^ 3 ≤ k → k ≤ L ^ 9 → p k ∈ Dset G w := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨v, by simp, by simp, fun k _ hk => (hp k hk).1⟩
    | succ m ih =>
      intro hm
      obtain ⟨w, hwn, hwν, hwD⟩ := ih (by omega)
      have hend : (m + 1) * L ^ 3 ≤ L ^ 9 := h9 ▸ Nat.mul_le_mul_right _ hm
      have hsplit : (m + 1) * L ^ 3 = m * L ^ 3 + L ^ 3 := by ring
      set B := Finset.Ico (m * L ^ 3) ((m + 1) * L ^ 3) with hB
      have hcard : (Finset.range (⌊C * (L : ℝ) ^ 2⌋₊ + 1)).card < B.card := by
        rw [Finset.card_range, hB, Nat.card_Ico, hsplit, Nat.add_sub_cancel_left]
        have hfl : (⌊C * (L : ℝ) ^ 2⌋₊ : ℝ) ≤ C * (L : ℝ) ^ 2 := Nat.floor_le (by positivity)
        have hcube : (C + 2) * (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := by
          rw [pow_succ' (L : ℝ) 2]; gcongr
        have hsq : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
        have : (⌊C * (L : ℝ) ^ 2⌋₊ : ℝ) + 1 < (L : ℝ) ^ 3 := by nlinarith
        exact_mod_cast this
      have hmaps : ∀ k ∈ B, visits G (p k) ∈ Finset.range (⌊C * (L : ℝ) ^ 2⌋₊ + 1) := by
        intro k hk
        rw [hB, Finset.mem_Ico] at hk
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.le_floor (hvisit k (by omega)).2
      obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      rw [hB, Finset.mem_Ico] at hi hj
      have hne : p j - p i ≠ 0 := by
        intro h
        exact hij (hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) (sub_eq_zero.1 h).symm)
      have hlen : zdNorm (p j - p i) ≤ (L : ℝ) ^ 3 := by
        rcases le_total i j with h | h
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
          refine (hdist i n (by omega)).trans ?_
          exact_mod_cast (show n ≤ L ^ 3 by omega)
        · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [← norm_toC_eq, toC_sub, norm_sub_rev, ← toC_sub, norm_toC_eq]
          refine (hdist j n (by omega)).trans ?_
          exact_mod_cast (show n ≤ L ^ 3 by omega)
      have hsep : b / (L : ℝ) ^ 3 ≤ |Inner.inner ℝ ν (toC (p j - p i))| := by
        rw [div_le_iff₀ (by positivity)]
        exact (hbad _ hne).trans (mul_le_mul_of_nonneg_left hlen (abs_nonneg _))
      -- name the two vertices by their product with `ν`
      obtain ⟨x, y, k₀, hy, hk₀, hxD, hF, hdlen, hdν⟩ : ∃ (x y : Z2) (k₀ : ℕ), y = p k₀ ∧
          k₀ < (m + 1) * L ^ 3 ∧ x ∈ Dset G w ∧ visits G y = visits G x ∧ zdNorm (y - x) ≤ (L : ℝ) ^ 3 ∧
          b / (L : ℝ) ^ 3 ≤ Inner.inner ℝ ν (toC (y - x)) := by
        rcases le_total 0 (Inner.inner ℝ ν (toC (p j - p i))) with h | h
        · exact ⟨p i, p j, j, rfl, hj.2, hwD i hi.1 (by omega), heq.symm, hlen, by rwa [abs_of_nonneg h] at hsep⟩
        · refine ⟨p j, p i, i, rfl, hi.2, hwD j hj.1 (by omega), heq, ?_, ?_⟩
          · rwa [← norm_toC_eq, toC_sub, norm_sub_rev, ← toC_sub, norm_toC_eq]
          · rw [abs_of_nonpos h] at hsep
            rwa [toC_sub, ← neg_sub (toC (p j)), inner_neg_right, ← toC_sub]
      have hshift : y - (w + (y - x)) = x - w := by abel
      have hyD : y ∈ Dset G (w + (y - x)) := by
        show visits G (y - (w + (y - x))) < visits G y
        rw [hshift, hF]; exact hxD
      have hn : zdNorm (w + (y - x)) ≤ zdNorm v + ((m + 1 : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
        rw [← norm_toC_eq, toC_add]
        refine (norm_add_le _ _).trans ?_
        rw [norm_toC_eq, norm_toC_eq]
        push_cast
        linarith
      have hν' : Inner.inner ℝ ν (toC v) + ((m + 1 : ℕ) : ℝ) * (b / (L : ℝ) ^ 3)
          ≤ Inner.inner ℝ ν (toC (w + (y - x))) := by
        rw [toC_add, inner_add_right]
        push_cast
        linarith
      have h10 : zdNorm (w + (y - x)) ≤ (L : ℝ) ^ 10 := by
        refine hn.trans ?_
        have e1 : ((m + 1 : ℕ) : ℝ) * (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 9 := by exact_mod_cast hend
        have e2 : (L : ℝ) ≤ (L : ℝ) ^ 9 := le_self_pow₀ hL1 (by norm_num)
        have e3 := h8 9 10 (by norm_num)
        have e4 : (0 : ℝ) ≤ (L : ℝ) ^ 9 := by positivity
        linarith
      have hhalf : η / 2 ≤ Inner.inner ℝ ν (toC (w + (y - x))) := by
        refine hνv.trans (le_trans (le_add_of_nonneg_right ?_) hν')
        positivity
      refine ⟨w + (y - x), hn, hν', fun k hk hk9 => ?_⟩
      exact hinherit _ h10 hhalf k₀ k (by omega) hk9 (hy ▸ hyD)
  obtain ⟨w, hwn, hwν, hwD⟩ := hblocks (L ^ 6) le_rfl
  -- the contradiction at the last vertex
  have hzD : p (L ^ 9) ∈ Dset G w := hwD _ h9.ge le_rfl
  set z : Z2 := p (L ^ 9) with hz
  obtain ⟨hzlow, hzvis⟩ := hvisit (L ^ 9) le_rfl
  rw [← hz] at hzlow hzvis
  set β : ℝ := b * (L : ℝ) ^ 3 with hβ
  have hW : zdNorm w ≤ 2 * (L : ℝ) ^ 9 := by
    have e1 : ((L ^ 6 : ℕ) : ℝ) * (L : ℝ) ^ 3 = (L : ℝ) ^ 9 := by push_cast; rw [← pow_add]
    have e2 : (L : ℝ) ≤ (L : ℝ) ^ 9 := le_self_pow₀ hL1 (by norm_num)
    rw [e1] at hwn
    linarith
  have hβw : β ≤ Inner.inner ℝ ν (toC w) := by
    have e1 : ((L ^ 6 : ℕ) : ℝ) * (b / (L : ℝ) ^ 3) = β := by
      have : (L : ℝ) ≠ 0 := by positivity
      rw [hβ]; push_cast; field_simp
    rw [e1] at hwν
    linarith
  have hβ0 : 0 ≤ β := by positivity
  have hβ3 : β ≤ (L : ℝ) ^ 3 := mul_le_of_le_one_left (by positivity) hb1
  have hbL : 6 ≤ b * (L : ℝ) ^ 2 := by
    have e1 : 6 ≤ b * (L : ℝ) := by rwa [div_le_iff₀' hb] at hLb
    exact e1.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by norm_num)) hb.le)
  have hβr : β ≤ G.r := hβ3.trans (hLr 3 (by norm_num))
  have hsqrt : 8 * (L : ℝ) ^ 9 ≤ Real.sqrt G.r := by
    refine (h8 9 21 (by norm_num)).trans (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul]; exact h42
  have hsmall : 2 * G.r * L + (L : ℝ) ^ 2 + 2 * (L : ℝ) ^ 12 * β + 2 * Real.sqrt G.r * (2 * (L : ℝ) ^ 9)
      + (2 * (L : ℝ) ^ 9) ^ 2 ≤ G.r * β := by
    have e1 : 8 * (L : ℝ) ^ 2 ≤ G.r := (h8 2 3 (by norm_num)).trans (hLr 3 (by norm_num))
    have e2 : 2 * (L : ℝ) ^ 12 * β ≤ G.r / 4 := by
      have : (L : ℝ) ^ 12 * β ≤ (L : ℝ) ^ 15 := by
        rw [show (L : ℝ) ^ 15 = (L : ℝ) ^ 12 * (L : ℝ) ^ 3 by rw [← pow_add]]
        gcongr
      have := (h8 15 16 (by norm_num)).trans (hLr 16 (by norm_num))
      have hpos : (0 : ℝ) ≤ (L : ℝ) ^ 15 := by positivity
      linarith
    have e3 : 2 * Real.sqrt G.r * (2 * (L : ℝ) ^ 9) ≤ G.r / 2 := by
      have := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg G.r)
      rw [Real.mul_self_sqrt hr0.le] at this
      linarith
    have e4 : (2 * (L : ℝ) ^ 9) ^ 2 ≤ G.r / 2 := by
      rw [mul_pow, ← pow_mul]
      have := (h8 18 19 (by norm_num)).trans (hLr 19 (by norm_num))
      norm_num
      linarith
    have e5 : 6 * (G.r * L) ≤ G.r * β := by
      have : 6 * (L : ℝ) ≤ β := by
        rw [hβ, pow_succ (L : ℝ) 2, ← mul_assoc]; gcongr
      have := mul_le_mul_of_nonneg_left this hr0.le
      linarith only [this]
    have e6 : G.r ≤ G.r * L := le_mul_of_one_le_right hr0.le hL1
    linarith
  have hsL : (L : ℝ) ^ 12 ≤ G.r := hLr 12 (by norm_num)
  obtain ⟨-, hznear, hzs, hzt⟩ := hp (L ^ 9) le_rfl
  rw [← hz] at hznear hzs hzt
  have hdeep : zdNorm (z - w) ≤ G.r - β / 2 :=
    deep hν hr0.le hznear hzs hzt hW hβw hβ0 hβr hsL hsmall
  have hfar : G.r / 2 ≤ zdNorm (z - w) := by
    have e1 : zdNorm z - zdNorm w ≤ zdNorm (z - w) := by
      rw [← norm_toC_eq, ← norm_toC_eq, ← norm_toC_eq, toC_sub]; exact norm_sub_norm_le _ _
    have e2 : 8 * (L : ℝ) ^ 9 ≤ G.r := (h8 9 10 (by norm_num)).trans (hLr 10 (by norm_num))
    have e3 : (L : ℝ) ≤ (L : ℝ) ^ 9 := le_self_pow₀ hL1 (by norm_num)
    have e4 := (abs_le.1 hznear).2
    linarith
  have hdepth : (L : ℝ) ≤ G.r - zdNorm (z - w) := by
    have : 6 * (L : ℝ) ≤ β := by
      rw [hβ, pow_succ (L : ℝ) 2, ← mul_assoc]; gcongr
    linarith
  have hlow := ((hsize G h2 (z - w) hfar (by linarith)).2 hdepth).1
  have hlt : (visits G (z - w) : ℝ) < visits G z := by exact_mod_cast (show visits G (z - w) < visits G z from hzD)
  have hbig : C * (L : ℝ) ^ 2 < c * (β / 2) ^ 2 := by
    have e1 : 4 * (C + 1) ≤ (L : ℝ) * (c * b ^ 2) := by rwa [div_le_iff₀ (by positivity)] at hLc
    have e2 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ hL1 (by norm_num)
    have e3 : 4 * (C + 1) ≤ c * b ^ 2 * (L : ℝ) ^ 4 := by
      refine e1.trans ?_
      rw [mul_comm]; gcongr
    have e4 : c * (β / 2) ^ 2 = c * b ^ 2 * (L : ℝ) ^ 4 / 4 * (L : ℝ) ^ 2 := by rw [hβ]; ring
    rw [e4]
    have e5 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    exact mul_lt_mul_of_pos_right (by linarith) e5
  have hsq : c * (β / 2) ^ 2 ≤ c * (G.r - zdNorm (z - w)) ^ 2 := by
    have : β / 2 ≤ G.r - zdNorm (z - w) := by linarith
    gcongr
  linarith

end AlignedRotor.FourSectors
