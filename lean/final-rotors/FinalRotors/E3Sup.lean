/-
Symmetry in final rotors: the periodic parts of the reference fields are `O(|q|²)`, for every index.
The centred currents and gradients are orthogonal on the torus and their sum is bounded, so each is `O(|q|)`
at every edge; a periodic function of mean zero with such steps is `O(|q|²)`.
-/
import FinalRotors.E3
import FinalRotors.G1a0

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace E3Sup

/-- A function on the integers with steps of at most `B`. -/
theorem int_lip (g : ℤ → ℝ) (B : ℝ) (h : ∀ n, |g (n + 1) - g n| ≤ B) (m n : ℤ) :
    |g n - g m| ≤ B * |((n - m : ℤ) : ℝ)| := by
  have up : ∀ (a : ℤ) (t : ℕ), |g (a + t) - g a| ≤ B * t := by
    intro a t
    induction t with
    | zero => simp
    | succ t ih =>
      have s := h (a + t)
      have e : a + ((t + 1 : ℕ) : ℤ) = a + t + 1 := by push_cast; ring
      rw [e]
      have := abs_sub_le (g (a + t + 1)) (g (a + t)) (g a)
      push_cast
      linarith
  rcases le_total m n with hmn | hmn
  · obtain ⟨t, rfl⟩ := Int.le.dest hmn
    refine (up m t).trans_eq ?_
    rw [add_sub_cancel_left, Int.cast_natCast, Nat.abs_cast]
  · obtain ⟨t, rfl⟩ := Int.le.dest hmn
    rw [abs_sub_comm]
    refine (up n t).trans_eq ?_
    rw [show n - (n + (t : ℤ)) = -(t : ℤ) by ring, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]

/-- A function on the lattice with steps of at most `B` is Lipschitz for the `ℓ¹` distance. -/
theorem lat_lip (g : Z2 → ℝ) (B : ℝ) (h : ∀ (i : Fin 2) x, |g (x + unitStep i) - g x| ≤ B) (x y : Z2) :
    |g y - g x| ≤ B * (|((y 0 - x 0 : ℤ) : ℝ)| + |((y 1 - x 1 : ℤ) : ℝ)|) := by
  have s0 : ∀ n : ℤ, |g ![n + 1, x 1] - g ![n, x 1]| ≤ B := by
    intro n
    have e : ![n + 1, x 1] = ![n, x 1] + unitStep 0 := by
      funext i; fin_cases i <;> simp [unitStep]
    rw [e]; exact h 0 _
  have s1 : ∀ n : ℤ, |g ![y 0, n + 1] - g ![y 0, n]| ≤ B := by
    intro n
    have e : ![y 0, n + 1] = ![y 0, n] + unitStep 1 := by
      funext i; fin_cases i <;> simp [unitStep]
    rw [e]; exact h 1 _
  have h0 := int_lip (fun n => g ![n, x 1]) B s0 (x 0) (y 0)
  have h1 := int_lip (fun n => g ![y 0, n]) B s1 (x 1) (y 1)
  have ex : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
  have ey : ![y 0, y 1] = y := by funext i; fin_cases i <;> rfl
  simp only [ex, ey] at h0 h1
  refine (abs_sub_le _ (g ![y 0, x 1]) _).trans ?_
  rw [add_comm, mul_add]
  exact add_le_add h0 h1

/-- A site of the fundamental set has coordinates of size at most `2 |q|`. -/
theorem coord_le {q : Z2} (hq : 0 < ‖toC q‖) {x : Z2} (hx : x ∈ fund q) (i : Fin 2) :
    |(x i : ℝ)| ≤ 2 * ‖toC q‖ := by
  obtain ⟨a0, a1, b0, b1⟩ := hx
  have n : NN q = ‖toC q‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have p : ‖toC x‖ * ‖toC q‖ ≤ 2 * ‖toC q‖ * ‖toC q‖ := by
    have e : ‖toC x‖ * ‖toC q‖ = ‖toC x * (starRingEnd ℂ) (toC q)‖ := by
      rw [norm_mul, Complex.norm_conj]
    rw [e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg a0, abs_of_nonneg b0]
    nlinarith
  have l := le_of_mul_le_mul_right p hq
  refine le_trans ?_ l
  fin_cases i
  · have h := Complex.abs_re_le_norm (toC x)
    simpa [toC] using h
  · have h := Complex.abs_im_le_norm (toC x)
    simpa [toC] using h

/-- A periodic function of mean zero with steps of at most `B` is at most `8 B |q|`. -/
theorem sup_of_mean {q : Z2} (hq0 : q ≠ 0) (hq : 0 < ‖toC q‖) (g : Z2 → ℝ)
    (per : ∀ x z, g (x + mulG q z) = g x) (mz : ∑ᶠ x ∈ fund q, g x = 0) (B : ℝ) (B0 : 0 ≤ B)
    (hB : ∀ (i : Fin 2) x, |g (x + unitStep i) - g x| ≤ B) (f : Z2) : |g f| ≤ 8 * B * ‖toC q‖ := by
  set s := (G1a0.fund_finite hq0).toFinset with hs
  have mem : ∀ x, x ∈ s ↔ x ∈ fund q := fun x => (G1a0.fund_finite hq0).mem_toFinset
  have zero : ∑ x ∈ s, g x = 0 := by
    rw [← finsum_mem_eq_finite_toFinset_sum g (G1a0.fund_finite hq0)]; exact mz
  set r := G1a0.red q f with hr
  have rs : r ∈ s := (mem _).2 (G1a0.red_mem hq0 f)
  have gf : g f = g r := by
    conv_lhs => rw [G1a0.eq_red_add q f]
    rw [per]
  have c0 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨r, rs⟩
  have e : (s.card : ℝ) * g r = ∑ y ∈ s, (g r - g y) := by
    rw [Finset.sum_sub_distrib, zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
  have le : ∀ y ∈ s, |g r - g y| ≤ 8 * B * ‖toC q‖ := by
    intro y hy
    refine (lat_lip g B hB y r).trans ?_
    have d : ∀ i, |((r i - y i : ℤ) : ℝ)| ≤ 4 * ‖toC q‖ := by
      intro i
      push_cast
      refine (abs_sub _ _).trans ?_
      have h1 := coord_le hq ((mem _).1 rs) i
      have h2 := coord_le hq ((mem _).1 hy) i
      linarith
    have := mul_le_mul_of_nonneg_left (add_le_add (d 0) (d 1)) B0
    linarith
  have h : (s.card : ℝ) * |g r| ≤ s.card * (8 * B * ‖toC q‖) := by
    rw [← abs_of_pos c0, ← abs_mul, abs_of_pos c0, e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum le).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [gf]
  exact le_of_mul_le_mul_left h c0

/-- A periodic field without divergence is orthogonal to the gradient of a periodic function. -/
theorem orth {q : Z2} (hq : q ≠ 0) (F : Fin 2 → Z2 → ℝ) (Fp : Periodic q F) (Fd : ∀ x, divg F x = 0)
    (P : Z2 → ℝ) (Pp : ∀ x z, P (x + mulG q z) = P x) :
    ∑ x ∈ (G1a0.fund_finite hq).toFinset, ∑ i : Fin 2, F i x * (P (x + unitStep i) - P x) = 0 := by
  set s := (G1a0.fund_finite hq).toFinset with hs
  have shift : ∀ i : Fin 2, ∑ x ∈ s, F i x * P (x + unitStep i) = ∑ x ∈ s, F i (x - unitStep i) * P x := by
    intro i
    have h := G1a0.sum_shift hq (fun x => F i (x - unitStep i) * P x) (fun x z => by
      show F i (x + mulG q z - unitStep i) * P (x + mulG q z) = F i (x - unitStep i) * P x
      rw [add_sub_right_comm, Fp, Pp]) (unitStep i)
    rw [finsum_mem_eq_finite_toFinset_sum _ (G1a0.fund_finite hq),
      finsum_mem_eq_finite_toFinset_sum _ (G1a0.fund_finite hq)] at h
    simpa only [add_sub_cancel_right] using h
  have split : ∑ x ∈ s, ∑ i : Fin 2, F i x * (P (x + unitStep i) - P x)
      = ∑ i : Fin 2, ∑ x ∈ s, (F i (x - unitStep i) - F i x) * P x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, shift i]
  rw [split, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := Fd x
  simp only [divg, Fin.sum_univ_two] at h ⊢
  linear_combination (-(P x)) * h

/-- The centred current and the centred gradient are at most `2 |q|` on every edge. -/
theorem edge_le {q m : Z2} (h5 : 5 ≤ ‖toC q‖) (T : TorusFields q m) (k : Z2) (i : Fin 2) (x : Z2) :
    |T.E0 k i x| ≤ 2 * ‖toC q‖ ∧ |T.al0 k i x| ≤ 2 * ‖toC q‖ := by
  have q0 : q ≠ 0 := by
    intro h
    have : toC q = 0 := by rw [h]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    linarith
  obtain ⟨P, Pp, Pg⟩ := T.al0_grad k
  set s := (G1a0.fund_finite q0).toFinset with hs
  have comp : Compatible k k := fun j => Or.inl (sub_self _)
  set c : ℂ := (toC k + hhalf - toC k) / (starRingEnd ℂ) (toC q) with hc
  have cs : ‖c‖ ≤ 1 / 5 := by
    rw [hc, add_sub_cancel_left, norm_div, Complex.norm_conj]
    have h1 : ‖hhalf‖ ≤ 1 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      norm_num [hhalf]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have sum1 : ∀ (j : Fin 2) (y : Z2), |T.E0 k j y + T.al0 k j y| ≤ 1 := by
    intro j y
    have cj : |constField c j y| ≤ 1 / 5 := by
      unfold constField
      split_ifs
      · exact (Complex.abs_re_le_norm _).trans cs
      · exact (Complex.abs_im_le_norm _).trans cs
    have h := T.half k k comp j y
    rw [← hc] at h
    obtain ⟨c1, c2⟩ := abs_le.1 cj
    rw [abs_le]
    rcases h with h | h <;> constructor <;> linarith
  have o := orth q0 (T.E0 k) (T.E0_per k) (T.E0_div k) P Pp
  have o' : ∑ y ∈ s, ∑ j : Fin 2, T.E0 k j y * T.al0 k j y = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_) o
    rw [Pg]
  have card : (s.card : ℝ) = NN q := by
    rw [← G1a0.fund_ncard q0, Set.ncard_eq_toFinset_card _ (G1a0.fund_finite q0)]
  have total : ∑ y ∈ s, ∑ j : Fin 2, (T.E0 k j y ^ 2 + T.al0 k j y ^ 2) ≤ 2 * NN q := by
    have e : ∑ y ∈ s, ∑ j : Fin 2, (T.E0 k j y ^ 2 + T.al0 k j y ^ 2)
        = ∑ y ∈ s, ∑ j : Fin 2, (T.E0 k j y + T.al0 k j y) ^ 2
          - 2 * ∑ y ∈ s, ∑ j : Fin 2, T.E0 k j y * T.al0 k j y := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, o', mul_zero, sub_zero]
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun y _ => ?_).trans_eq ?_
    · rw [Fin.sum_univ_two]
      have h0 := (sq_le_one_iff_abs_le_one _).2 (sum1 0 y)
      have h1 := (sq_le_one_iff_abs_le_one _).2 (sum1 1 y)
      linarith
    · rw [Finset.sum_const, nsmul_eq_mul, card, mul_comm]
  -- reduce to the fundamental set
  set r := G1a0.red q x with hr
  have rs : r ∈ s := (G1a0.fund_finite q0).mem_toFinset.2 (G1a0.red_mem q0 x)
  have eE : T.E0 k i x = T.E0 k i r := by
    conv_lhs => rw [G1a0.eq_red_add q x]
    rw [T.E0_per]
  have eA : T.al0 k i x = T.al0 k i r := by
    rw [Pg, Pg]
    conv_lhs => rw [G1a0.eq_red_add q x]
    rw [add_right_comm, Pp, Pp]
  have one : T.E0 k i r ^ 2 + T.al0 k i r ^ 2 ≤ 2 * NN q := by
    have nn : ∀ y (j : Fin 2), 0 ≤ T.E0 k j y ^ 2 + T.al0 k j y ^ 2 := fun y j => by positivity
    refine le_trans ?_ total
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun j _ => nn y j) rs)
    exact Finset.single_le_sum (f := fun j => T.E0 k j r ^ 2 + T.al0 k j r ^ 2) (fun j _ => nn r j)
      (Finset.mem_univ i)
  have n : NN q = ‖toC q‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have q' : 0 ≤ 2 * ‖toC q‖ := by positivity
  have sq : ∀ a : ℝ, a ^ 2 ≤ 2 * NN q → |a| ≤ 2 * ‖toC q‖ := by
    intro a ha
    refine abs_le_of_sq_le_sq ?_ q'
    rw [n] at ha
    nlinarith [sq_nonneg ‖toC q‖]
  rw [eE, eA]
  exact ⟨sq _ (by nlinarith [sq_nonneg (T.al0 k i r)]), sq _ (by nlinarith [sq_nonneg (T.E0 k i r)])⟩

/-- Every position is a vertex or the midpoint of an edge leaving a vertex to the right or upwards. -/
theorem pos_cases (p : MidPos) : (∃ x, p = vpos x) ∨ ∃ x d, p = mpos x d := by
  obtain ⟨p, hp⟩ := p
  set x : Z2 := fun i => p i / 2 with hx
  have e0 : x 0 = p 0 / 2 := rfl
  have e1 : x 1 = p 1 / 2 := rfl
  rcases Int.emod_two_eq_zero_or_one (p 0) with h0 | h0 <;>
    rcases Int.emod_two_eq_zero_or_one (p 1) with h1 | h1
  · refine Or.inl ⟨x, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i <;> simp [vpos] <;> omega
  · refine Or.inr ⟨x, 1, Subtype.ext (funext fun i => ?_)⟩
    simp only [mpos, Pi.add_apply, Pi.smul_apply]
    fin_cases i <;> simp [step] <;> omega
  · refine Or.inr ⟨x, 0, Subtype.ext (funext fun i => ?_)⟩
    simp only [mpos, Pi.add_apply, Pi.smul_apply]
    fin_cases i <;> simp [step] <;> omega
  · omega

end E3Sup

open E3Sup in
/-- The periodic parts of the stream, of the potential and of the rotor potential are `O(|q|²)`. -/
theorem e3_sup_holds : e3_sup := by
  refine ⟨40, fun q m h5 T R => ?_⟩
  have hq : 0 < ‖toC q‖ := by linarith
  have q0 : q ≠ 0 := by
    intro h
    have : toC q = 0 := by rw [h]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at hq
    exact lt_irrefl _ hq
  have B0 : 0 ≤ 2 * ‖toC q‖ := by positivity
  have sq : ‖toC q‖ ≤ ‖toC q‖ ^ 2 := by nlinarith
  have big : 8 * (2 * ‖toC q‖) * ‖toC q‖ ≤ 40 * ‖toC q‖ ^ 2 := by nlinarith
  refine ⟨fun k H hH f => ?_, fun ℓ P hP x => ?_, fun k ℓ hkl U hU p => ?_⟩
  · obtain ⟨per, grad, mz⟩ := hH
    refine (sup_of_mean q0 hq H per mz _ B0 (fun i y => ?_) f).trans big
    rw [grad]
    unfold dualRot
    split_ifs
    · rw [abs_neg]; exact (edge_le h5 T k _ _).1
    · exact (edge_le h5 T k _ _).1
  · obtain ⟨per, grad, mz⟩ := hP
    refine (sup_of_mean q0 hq P per mz _ B0 (fun i y => ?_) x).trans big
    rw [← grad]
    exact (edge_le h5 T ℓ _ _).2
  · have half : ∀ (t : Fin 4) (y : Z2) (d : Fin 4), |halfStep T t k ℓ y d| ≤ 2 * ‖toC q‖ := by
      intro t y d
      have a : |pdir d t| ≤ 1 := by
        unfold pdir
        have h : ((d - t : Fin 4).val : ℝ) ≤ 4 := by exact_mod_cast (d - t : Fin 4).isLt.le
        have h0 : (0 : ℝ) ≤ ((d - t : Fin 4).val : ℝ) := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      have b : |stepVal (T.E0 k) y d| ≤ 2 * ‖toC q‖ := by
        unfold stepVal
        split_ifs <;> (try rw [abs_neg]) <;> exact (edge_le h5 T k _ _).1
      have c : |((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re|
          ≤ 1 / 5 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        have st : ‖toC (step d)‖ = 1 := by
          fin_cases d <;> simp [toC, step, Complex.norm_def, Complex.normSq_apply]
        have v : ‖toC ℓ + hhalf - toC k‖ ≤ 1 := by
          have one : ∀ j, |((ℓ j : ℤ) : ℝ) + 1 / 2 - (k j : ℝ)| = 1 / 2 := by
            intro j
            rcases hkl j with h | h
            · have : (ℓ j : ℝ) = k j := by exact_mod_cast sub_eq_zero.1 h
              rw [this, add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            · have : (ℓ j : ℝ) = k j - 1 := by
                have h' : ℓ j = k j - 1 := by omega
                exact_mod_cast h'
              rw [this, show (k j : ℝ) - 1 + 1 / 2 - k j = -(1 / 2) by ring, abs_neg,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have re : (toC ℓ + hhalf - toC k).re = (ℓ 0 : ℝ) + 1 / 2 - k 0 := by simp [toC, hhalf]
          have im : (toC ℓ + hhalf - toC k).im = (ℓ 1 : ℝ) + 1 / 2 - k 1 := by simp [toC, hhalf]
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          rw [re, im, one 0, one 1]
          norm_num
        rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_conj, st, mul_one, div_le_iff₀ hq]
        linarith
      unfold halfStep
      obtain ⟨a1, a2⟩ := abs_le.1 a
      obtain ⟨b1, b2⟩ := abs_le.1 b
      obtain ⟨c1, c2⟩ := abs_le.1 c
      rw [abs_le]
      constructor <;> linarith
    have V : ∀ x, |R.V k ℓ x| ≤ 32 * ‖toC q‖ ^ 2 := by
      intro x
      have step_le : ∀ (i : Fin 2) (y : Z2), |R.V k ℓ (y + unitStep i) - R.V k ℓ y| ≤ 4 * ‖toC q‖ := by
        intro i y
        obtain ⟨d, hd⟩ : ∃ d : Fin 4, step d = unitStep i := by
          fin_cases i
          · exact ⟨0, by funext j; fin_cases j <;> simp [step, unitStep]⟩
          · exact ⟨1, by funext j; fin_cases j <;> simp [step, unitStep]⟩
        have g := R.grad k ℓ hkl y d
        rw [hd] at g
        have h1 := half (R.Ta k ℓ y) y d
        have h2 := half (R.Ta k ℓ (y + unitStep i)) (y + unitStep i) (d + 2)
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨b1, b2⟩ := abs_le.1 h2
        rw [abs_le]
        constructor <;> linarith
      refine (sup_of_mean q0 hq (R.V k ℓ) (R.V_per k ℓ) (R.V_mean k ℓ) _ (by positivity) step_le x).trans_eq ?_
      ring
    rcases pos_cases p with ⟨x, rfl⟩ | ⟨x, d, rfl⟩
    · rw [hU.1]
      exact (V x).trans (by nlinarith [sq_nonneg ‖toC q‖])
    · rw [hU.2]
      refine (abs_add_le _ _).trans ((add_le_add (V x) (half _ _ _)).trans ?_)
      nlinarith

end FinalRotors

#print axioms FinalRotors.e3_sup_holds
