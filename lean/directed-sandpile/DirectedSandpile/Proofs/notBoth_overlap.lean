-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The two killed walks overlap (l. 963-969 of the text).
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs
import DirectedSandpile.Proofs.killed_average_le
import DirectedSandpile.Proofs.WalkExit
import DirectedSandpile.Proofs.walk_l1

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem notBoth_overlap_walk_nonneg (k : ℕ) (y : Site d) : 0 ≤ walk d k y := by
  induction k generalizing y with
  | zero => simp only [walk]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [walk]
    exact div_nonneg (add_nonneg (ih y)
      (Finset.sum_nonneg fun i _ => add_nonneg (ih _) (ih _))) (by positivity)

theorem notBoth_overlap_walk_finite (k : ℕ) : (Function.support (walk d k)).Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton (0 : Site d)).subset fun y hy => ?_
    by_contra h
    have h' : y ≠ 0 := h
    exact hy (by simp [walk, h'])
  | succ k ih =>
    refine (ih.union (Set.finite_iUnion fun i : Fin d =>
      (ih.preimage (f := fun y => y + unit i) (add_left_injective _).injOn).union
        (ih.preimage (f := fun y => y - unit i) sub_left_injective.injOn))).subset fun y hy => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, Function.mem_support, not_or,
      not_exists, not_not] at h
    apply hy
    have h1 : ∀ i : Fin d, walk d k (y + unit i) = 0 := fun i => (h.2 i).1
    have h2 : ∀ i : Fin d, walk d k (y - unit i) = 0 := fun i => (h.2 i).2
    simp [walk, nbr, h.1, h1, h2]

theorem notBoth_overlap_walk_mass (k : ℕ) : ∑' y : Site d, walk d k y = 1 := by
  induction k with
  | zero =>
    rw [tsum_eq_single (0 : Site d)]
    · simp [walk]
    · intro y hy; simp [walk, hy]
  | succ k ih =>
    have had := killed_average_le_adjoint _ (notBoth_overlap_walk_finite (d := d) k)
      (fun _ => (1 : ℝ))
    have hD : (0 : ℝ) < 2 * d + 1 := by positivity
    have e : ∀ y : Site d, walk d (k + 1) y =
        (walk d k y + nbr (walk d k) y) * 1 / (2 * d + 1) := fun y => by
      rw [mul_one]; simp only [walk]
    have e' : ∀ w : Site d, walk d k w * ((1 : ℝ) + nbr (fun _ : Site d => (1 : ℝ)) w) =
        walk d k w * (2 * d + 1) := fun w => by
      rw [killed_average_le_nbr_one, add_comm]
    rw [tsum_congr e, tsum_div_const, had.2, tsum_congr e', tsum_mul_right, ih, one_mul,
      div_self hD.ne']

theorem notBoth_overlap_le_walk (x : Site d) (ρ : ℝ) (k : ℕ) (y : Site d) :
    killed d x ρ k y ≤ walk d k (y - x) := by
  induction k generalizing y with
  | zero => simp only [killed, walk, sub_eq_zero]; exact le_rfl
  | succ k ih =>
    have hD : (0 : ℝ) < 2 * d + 1 := by positivity
    simp only [killed, walk]
    split_ifs
    · refine div_le_div_of_nonneg_right (add_le_add (ih y) ?_) hD.le
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
      · rw [sub_add_eq_add_sub]; exact ih _
      · rw [sub_right_comm]; exact ih _
    · exact div_nonneg (add_nonneg (notBoth_overlap_walk_nonneg k _)
        (Finset.sum_nonneg fun i _ => add_nonneg (notBoth_overlap_walk_nonneg k _)
          (notBoth_overlap_walk_nonneg k _))) hD.le

theorem notBoth_overlap_shift_finite (k : ℕ) (x : Site d) :
    (Function.support fun y => walk d k (y - x)).Finite :=
  (notBoth_overlap_walk_finite k).preimage (f := fun y => y - x) sub_left_injective.injOn

theorem notBoth_overlap_shift_mass (k : ℕ) (x : Site d) :
    ∑' y : Site d, walk d k (y - x) = 1 := by
  rw [← notBoth_overlap_walk_mass (d := d) k]
  exact (Equiv.subRight x).tsum_eq (walk d k)

theorem notBoth_overlap_norm_le (v : Site d) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, |(v i : ℝ)| ≤ b) : ‖toRd v‖ ≤ Real.sqrt d * b := by
  have h1 : ‖toRd v‖ ^ 2 ≤ (Real.sqrt d * b) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i, ‖(toRd v) i‖ ^ 2 ≤ ∑ _i : Fin d, b ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [toRd] using h i
      _ = d * b ^ 2 := by simp
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hb) h1

/-- The `l¹` distance of the two walks, for `k₁ ≤ k₀`. -/
theorem notBoth_overlap_l1 (hd : 1 ≤ d) (m : ℕ) (hm : 1 ≤ m) (x0 x1 : Site d)
    (hx0 : ∀ i, -(m : ℤ) < x0 i ∧ x0 i ≤ m) (hx1 : ∀ i, -(m : ℤ) < x1 i ∧ x1 i ≤ m)
    (k0 k1 : ℕ) (hk1 : 144 * d ^ 3 * m ^ 2 < k1) (hle : k1 ≤ k0)
    (hk : (k0 : ℤ) - k1 < (m : ℤ) ^ 2) :
    ∑' y : Site d, |walk d k0 (y - x0) - walk d k1 (y - x1)| ≤ 1 / 2 := by
  have hk1pos : 1 ≤ k1 := by omega
  set r := k0 - k1 with hr
  have hk0 : k0 = k1 + r := by omega
  have e : ∑' y : Site d, |walk d k0 (y - x0) - walk d k1 (y - x1)| =
      ∑' w : Site d, |walk d (k1 + r) (w - (x0 - x1)) - walk d k1 w| := by
    rw [← (Equiv.addRight x1).tsum_eq
      (fun y => |walk d k0 (y - x0) - walk d k1 (y - x1)|), hk0]
    refine tsum_congr fun w => ?_
    have a : w + x1 - x0 = w - (x0 - x1) := by abel
    simp only [Equiv.coe_addRight, a, add_sub_cancel_right]
  rw [e]
  refine (DirectedSandpile.walk_l1 (d := d) k1 r hk1pos (x0 - x1)).trans ?_
  have hsd : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : ‖toRd (x0 - x1)‖ ≤ Real.sqrt d * (2 * m) := by
    refine notBoth_overlap_norm_le _ _ (by positivity) fun i => ?_
    have h0 := hx0 i
    have h1 := hx1 i
    have : |(x0 - x1) i| ≤ 2 * (m : ℤ) := by
      rw [abs_le, Pi.sub_apply]; omega
    exact_mod_cast this
  have hrm : Real.sqrt r ≤ m := by
    have : r ≤ m ^ 2 := by
      have h' : (r : ℤ) < (m : ℤ) ^ 2 := by omega
      exact_mod_cast h'.le
    calc Real.sqrt r ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by exact_mod_cast this)
      _ = m := Real.sqrt_sq (by positivity)
  have hk1' : 12 * d * Real.sqrt d * m ≤ Real.sqrt k1 := by
    have h' : (12 * d * Real.sqrt d * m) ^ 2 ≤ (k1 : ℝ) := by
      have : (12 * d * Real.sqrt d * m) ^ 2 = 144 * (d : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      rw [this]; exact_mod_cast hk1.le
    calc 12 * d * Real.sqrt d * m
        = Real.sqrt ((12 * d * Real.sqrt d * m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt k1 := Real.sqrt_le_sqrt h'
  have hkpos : 0 < Real.sqrt k1 := Real.sqrt_pos.2 (by exact_mod_cast hk1pos)
  rw [div_le_iff₀ hkpos]
  have h1 : ‖toRd (x0 - x1)‖ + Real.sqrt r ≤ 3 * Real.sqrt d * m := by
    have : (m : ℝ) ≤ Real.sqrt d * m := le_mul_of_one_le_left (by positivity) hsd
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * d by positivity)
  nlinarith [hk1']

theorem notBoth_overlap (hd : 1 ≤ d) (L m : ℕ) (hm : 1 ≤ m)
    (hL : 128 * (144 * d ^ 3 + 1) ≤ L ^ 2) (x0 x1 : Site d)
    (hx0 : ∀ i, -(m : ℤ) < x0 i ∧ x0 i ≤ m) (hx1 : ∀ i, -(m : ℤ) < x1 i ∧ x1 i ≤ m)
    (k0 k1 : ℕ) (hk0 : 144 * d ^ 3 * m ^ 2 < k0 ∧ k0 ≤ (144 * d ^ 3 + 1) * m ^ 2)
    (hk1 : 144 * d ^ 3 * m ^ 2 < k1 ∧ k1 ≤ (144 * d ^ 3 + 1) * m ^ 2)
    (hk : (k0 : ℤ) - k1 < (m : ℤ) ^ 2 ∧ (k1 : ℤ) - k0 < (m : ℤ) ^ 2) :
    let ρ : ℝ := ((L * m : ℕ) : ℝ) / 4
    (1 / 2 ≤ ∑' y : Site d, min (killed d x0 ρ k0 y) (killed d x1 ρ k1 y)) ∧
      (∀ y, killed d x0 ρ k0 y ≠ 0 → ‖toRd y‖ ≤ ((L * m : ℕ) : ℝ) / 2) ∧
      ∀ y, killed d x1 ρ k1 y ≠ 0 → ‖toRd y‖ ≤ ((L * m : ℕ) : ℝ) / 2 := by
  intro ρ
  have hLpos : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hL
    · exact h
  have hρ : 0 < ρ := by
    have : (0 : ℝ) < ((L * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hLpos hm
    simp only [ρ]; positivity
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- `L ≥ 4 √d`
  have h4 : Real.sqrt d * m ≤ ρ := by
    have h16 : 16 * d ≤ L ^ 2 := by
      have : d ≤ d ^ 3 := Nat.le_self_pow three_ne_zero d
      omega
    have h16' : (4 * Real.sqrt d) ^ 2 ≤ (L : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      norm_num
      exact_mod_cast h16
    have := le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg L) h16'
    have := mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) m)
    simp only [ρ]; push_cast; linarith
  have hsupp : ∀ (x : Site d), (∀ i, -(m : ℤ) < x i ∧ x i ≤ m) → ∀ (k : ℕ) (y : Site d),
      killed d x ρ k y ≠ 0 → ‖toRd y‖ ≤ ((L * m : ℕ) : ℝ) / 2 := by
    intro x hx k y hy
    have h1 := killed_average_le_ball x ρ hρ.le k y hy
    have h2 : ‖toRd x‖ ≤ Real.sqrt d * m := by
      refine notBoth_overlap_norm_le _ _ (Nat.cast_nonneg _) fun i => ?_
      have := hx i
      have : |x i| ≤ (m : ℤ) := by rw [abs_le]; omega
      exact_mod_cast this
    have e : toRd y = toRd (y - x) + toRd x := by
      ext i; simp [toRd]
    have h3 : ‖toRd y‖ ≤ ρ + ρ := by
      rw [e]; exact (norm_add_le _ _).trans (add_le_add h1 (h2.trans h4))
    simp only [ρ] at h3
    linarith
  refine ⟨?_, hsupp x0 hx0 k0, hsupp x1 hx1 k1⟩
  set p0 : Site d → ℝ := fun y => walk d k0 (y - x0) with hp0
  set p1 : Site d → ℝ := fun y => walk d k1 (y - x1) with hp1
  set n0 : Site d → ℝ := killed d x0 ρ k0 with hn0
  set n1 : Site d → ℝ := killed d x1 ρ k1 with hn1
  have sp0 : Summable p0 := summable_of_hasFiniteSupport (notBoth_overlap_shift_finite k0 x0)
  have sp1 : Summable p1 := summable_of_hasFiniteSupport (notBoth_overlap_shift_finite k1 x1)
  have sn0 : Summable n0 := summable_of_hasFiniteSupport (killed_average_le_finite x0 ρ k0)
  have sn1 : Summable n1 := summable_of_hasFiniteSupport (killed_average_le_finite x1 ρ k1)
  have sabs : Summable fun y => |p0 y - p1 y| := (sp0.sub sp1).abs
  have hl1 : ∑' y, |p0 y - p1 y| ≤ 1 / 2 := by
    rcases le_total k1 k0 with h | h
    · exact notBoth_overlap_l1 hd m hm x0 x1 hx0 hx1 k0 k1 hk1.1 h hk.1
    · have := notBoth_overlap_l1 hd m hm x1 x0 hx1 hx0 k1 k0 hk0.1 h hk.2
      rw [tsum_congr fun y => abs_sub_comm (p0 y) (p1 y)]
      exact this
  have hexit : ∀ (x : Site d) (k : ℕ), k ≤ (144 * d ^ 3 + 1) * m ^ 2 →
      ∑' y : Site d, (walk d k (y - x) - killed d x ρ k y) ≤ 1 / 8 := by
    intro x k hkK
    refine (DirectedSandpile.walk_exit (d := d) x ρ hρ k).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hN : 128 * k ≤ (L * m) ^ 2 := by
      calc 128 * k ≤ 128 * ((144 * d ^ 3 + 1) * m ^ 2) := Nat.mul_le_mul_left _ hkK
        _ = (128 * (144 * d ^ 3 + 1)) * m ^ 2 := by ring
        _ ≤ L ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ hL
        _ = (L * m) ^ 2 := by ring
    have hR : (128 : ℝ) * k ≤ ((L * m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hN
    simp only [ρ]
    nlinarith [hR]
  have e0 : ∑' y, (p0 y - n0 y) ≤ 1 / 8 := hexit x0 k0 hk0.2
  have e1 : ∑' y, (p1 y - n1 y) ≤ 1 / 8 := hexit x1 k1 hk1.2
  have m0 : ∑' y, p0 y = 1 := notBoth_overlap_shift_mass k0 x0
  have m1 : ∑' y, p1 y = 1 := notBoth_overlap_shift_mass k1 x1
  have smin : Summable fun y => min (n0 y) (n1 y) := by
    refine Summable.of_nonneg_of_le (fun y => le_min ?_ ?_) (fun y => min_le_left _ _) sn0
    · exact killed_average_le_nonneg _ _ _ _
    · exact killed_average_le_nonneg _ _ _ _
  have hpt : ∀ y, (p0 y + p1 y - |p0 y - p1 y|) / 2 - (p0 y - n0 y) - (p1 y - n1 y) ≤
      min (n0 y) (n1 y) := by
    intro y
    have a : n0 y ≤ p0 y := notBoth_overlap_le_walk x0 ρ k0 y
    have b : n1 y ≤ p1 y := notBoth_overlap_le_walk x1 ρ k1 y
    have c1 := le_abs_self (p0 y - p1 y)
    have c2 := neg_le_abs (p0 y - p1 y)
    exact le_min (by linarith) (by linarith)
  have sa : Summable fun y => (p0 y + p1 y - |p0 y - p1 y|) / 2 :=
    ((sp0.add sp1).sub sabs).div_const _
  have sb : Summable fun y => p0 y - n0 y := sp0.sub sn0
  have sc : Summable fun y => p1 y - n1 y := sp1.sub sn1
  have hsum := ((sa.sub sb).sub sc).tsum_le_tsum hpt smin
  rw [(sa.sub sb).tsum_sub sc, sa.tsum_sub sb, tsum_div_const, (sp0.add sp1).tsum_sub sabs,
    sp0.tsum_add sp1, m0, m1] at hsum
  linarith

end DirectedSandpile
