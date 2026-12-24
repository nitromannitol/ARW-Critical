/-
Proves wn_modulus.
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.FinalBounds
import DirectedSandpile.Proofs.WalkBasics
import DirectedSandpile.Proofs.walk_l1

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The average of `f` at the position of the walk started at `x`, at time `k`. -/
private noncomputable def wn_modulus_avg (k : ℕ) (f : Site d → ℝ) (x : Site d) : ℝ :=
  ∑' y : Site d, walk d k (y - x) * f y

private theorem wn_modulus_finite (k : ℕ) (x : Site d) :
    (Function.support fun y : Site d => walk d k (y - x)).Finite := by
  refine ((walk_basic (d := d) k).2.1.image fun w => w + x).subset fun y hy => ?_
  exact ⟨y - x, hy, sub_add_cancel y x⟩

private theorem wn_modulus_summable (k : ℕ) (f : Site d → ℝ) (x : Site d) :
    Summable fun y : Site d => walk d k (y - x) * f y :=
  summable_of_hasFiniteSupport
    ((wn_modulus_finite k x).subset (Function.support_mul_subset_left _ _))

private theorem wn_modulus_mass (k : ℕ) (x : Site d) : ∑' y : Site d, walk d k (y - x) = 1 := by
  rw [← (walk_basic (d := d) k).2.2]
  exact (Equiv.subRight x).tsum_eq (walk d k)

private theorem wn_modulus_avg_zero (f : Site d → ℝ) (x : Site d) :
    wn_modulus_avg 0 f x = f x := by
  unfold wn_modulus_avg
  rw [tsum_eq_single x]
  · simp [walk]
  · intro y hy
    simp [walk, sub_eq_zero, hy]

private theorem wn_modulus_avg_succ (k : ℕ) (f : Site d → ℝ) (x : Site d) :
    wn_modulus_avg (k + 1) f x =
      (wn_modulus_avg k f x + nbr (wn_modulus_avg k f) x) / (2 * (d : ℝ) + 1) := by
  have hs := wn_modulus_summable k f
  have h : ∀ y : Site d, walk d (k + 1) (y - x) * f y =
      (walk d k (y - x) * f y + ∑ i : Fin d, (walk d k (y - (x + unit i)) * f y +
        walk d k (y - (x - unit i)) * f y)) / (2 * (d : ℝ) + 1) := by
    intro y
    simp only [walk, nbr]
    rw [div_mul_eq_mul_div, add_mul, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : y - x + unit i = y - (x - unit i) := by abel
    have h2 : y - x - unit i = y - (x + unit i) := by abel
    rw [h1, h2]
    ring
  unfold wn_modulus_avg nbr
  simp_rw [h]
  rw [tsum_div_const,
    Summable.tsum_add (hs x) (summable_sum fun i _ => (hs _).add (hs _)),
    Summable.tsum_finsetSum (fun i _ => (hs _).add (hs _))]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hs _).tsum_add (hs _)

private theorem wn_modulus_avg_abs (k : ℕ) (f : Site d → ℝ) (x : Site d) (C : ℝ)
    (hf : ∀ y, |f y| ≤ C) : |wn_modulus_avg k f x| ≤ C := by
  have h1 : HasSum (fun y : Site d => walk d k (y - x) * C) C := by
    have h2 : Summable fun y : Site d => walk d k (y - x) :=
      summable_of_hasFiniteSupport (wn_modulus_finite k x)
    have h := h2.hasSum.mul_right C
    rwa [wn_modulus_mass, one_mul] at h
  unfold wn_modulus_avg
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h1 fun y => ?_
  have h0 : 0 ≤ walk d k (y - x) := (walk_basic (d := d) k).1 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (hf y) h0

private theorem wn_modulus_avg_sub (k r : ℕ) (hk : 1 ≤ k) (f : Site d → ℝ) (x x' : Site d)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ y, |f y| ≤ C) :
    |wn_modulus_avg (k + r) f x' - wn_modulus_avg k f x| ≤
      C * (2 * d * (‖toRd (x' - x)‖ + Real.sqrt r) / Real.sqrt k) := by
  set D : Site d → ℝ := fun y => walk d (k + r) (y - x') - walk d k (y - x) with hD
  have hDfin : (Function.support fun y => |D y|).Finite := by
    refine ((wn_modulus_finite (k + r) x').union (wn_modulus_finite k x)).subset fun y hy => ?_
    have hy' : D y ≠ 0 := by simpa using hy
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hy' (by simp [hD, h.1, h.2])
  have hsum : ∑' y, |D y| ≤ 2 * d * (‖toRd (x' - x)‖ + Real.sqrt r) / Real.sqrt k := by
    refine le_of_eq_of_le ?_ (walk_l1 (d := d) k r hk (x' - x))
    rw [← (Equiv.addRight x).tsum_eq fun y => |D y|]
    refine tsum_congr fun u => ?_
    have h1 : u + x - x' = u - (x' - x) := by abel
    simp only [hD, Equiv.coe_addRight, add_sub_cancel_right, h1]
  have hDs : Summable fun y => |D y| := summable_of_hasFiniteSupport hDfin
  have h1 : HasSum (fun y => |D y| * C) ((∑' y, |D y|) * C) := hDs.hasSum.mul_right C
  have h2 : wn_modulus_avg (k + r) f x' - wn_modulus_avg k f x = ∑' y, D y * f y := by
    unfold wn_modulus_avg
    rw [← (wn_modulus_summable _ _ _).tsum_sub (wn_modulus_summable _ _ _)]
    exact tsum_congr fun y => by simp only [hD]; ring
  rw [h2]
  have h3 : ‖∑' y, D y * f y‖ ≤ (∑' y, |D y|) * C := by
    refine tsum_of_norm_bounded h1 fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)
  rw [Real.norm_eq_abs] at h3
  rw [mul_comm C]
  exact h3.trans (mul_le_mul_of_nonneg_right hsum hC)

private theorem wn_modulus_sqrt_sum (N : ℕ) :
    ∑ i ∈ Finset.range N, (Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have ha : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have h2 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
    have h3 : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt N := by
      rw [inv_eq_one_div, div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt N)]
    linarith

/-- `T Φ_n = -n δ₀` at the times `≥ 0`. -/
private theorem wn_modulus_T_Phi (n : ℕ) (z : Pt d) (hz : 0 ≤ z.1) :
    T (PhiN n) z = -(chips n z : ℝ) := by
  obtain ⟨t, x⟩ := z
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  have hd : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  unfold T
  cases k with
  | zero =>
    have h : ∀ y : Site d, PhiN n (((0 : ℕ) : ℤ) - 1, y) = 0 := fun y => by simp [PhiN]
    simp only [h]
    by_cases hx : x = 0
    · subst hx
      simp [PhiN, walk, chips, nbr, Prod.ext_iff]
      field_simp
      ring
    · simp [PhiN, walk, chips, nbr, Prod.ext_iff, hx]
  | succ j =>
    have h : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have h1 : ∀ y : Site d, PhiN n ((j : ℤ), y) = (n : ℝ) / (2 * (d : ℝ) + 1) * walk d j y :=
      fun y => by simp [PhiN]
    have h2 : PhiN n (((j + 1 : ℕ) : ℤ), x) =
        (n : ℝ) / (2 * (d : ℝ) + 1) * walk d (j + 1) x := by
      unfold PhiN
      rw [ite_eq_right (by omega), Int.toNat_natCast]
    have h3 : chips n ((((j + 1 : ℕ) : ℤ), x) : Pt d) = 0 := by
      unfold chips
      rw [ite_eq_right]
      intro h
      have := congrArg Prod.fst h
      simp only [Prod.fst_zero] at this
      omega
    have h4 : nbr (fun y => (n : ℝ) / (2 * (d : ℝ) + 1) * walk d j y) x =
        (n : ℝ) / (2 * (d : ℝ) + 1) * nbr (walk d j) x := by
      unfold nbr
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h, h1, h2, h3, h4, walk, Int.cast_zero, neg_zero]
    field_simp
    ring

private theorem wn_modulus_T_wn (η : Config d) (n : ℕ) (z : Pt d) (hz : 0 ≤ z.1) :
    T (wn η n) z = (final η n z : ℝ) - (η z : ℝ) := by
  have h1 : T (wn η n) z = ((T (odo η n) z : ℤ) : ℝ) - T (PhiN n) z := by
    unfold T wn nbr
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [h1, wn_modulus_T_Phi n z hz]
  unfold final
  push_cast
  ring

/-- The source term `g = -T w_n / (2d+1)` of the proof. -/
private noncomputable def wn_modulus_g (η : Config d) (n j : ℕ) (y : Site d) : ℝ :=
  -T (wn η n) ((j : ℤ), y) / (2 * (d : ℝ) + 1)

private theorem wn_modulus_step (η : Config d) (n k : ℕ) (x : Site d) :
    wn η n ((k : ℤ), x) = wn_modulus_g η n k x +
      (wn η n ((k : ℤ) - 1, x) + nbr (fun y => wn η n ((k : ℤ) - 1, y)) x) /
        (2 * (d : ℝ) + 1) := by
  have hd : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  unfold wn_modulus_g T
  simp only
  field_simp
  ring

/-- eq. duhamel. -/
private theorem wn_modulus_duhamel (η : Config d) (n N : ℕ) (x : Site d) :
    wn η n ((N : ℤ), x) =
      ∑ j ∈ Finset.range (N + 1), wn_modulus_avg (N - j) (wn_modulus_g η n j) x := by
  induction N generalizing x with
  | zero =>
    have h : ∀ y : Site d, wn η n (((0 : ℕ) : ℤ) - 1, y) = 0 := fun y => by
      simp [wn, odo, PhiN]
    rw [wn_modulus_step]
    simp only [h]
    simp [nbr, wn_modulus_avg_zero]
  | succ N ih =>
    have h : ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) := by push_cast; ring
    rw [wn_modulus_step, h, Finset.sum_range_succ _ (N + 1), Nat.sub_self, wn_modulus_avg_zero,
      add_comm]
    congr 1
    have h1 : ∀ j ∈ Finset.range (N + 1),
        wn_modulus_avg (N + 1 - j) (wn_modulus_g η n j) x =
          (wn_modulus_avg (N - j) (wn_modulus_g η n j) x +
            nbr (wn_modulus_avg (N - j) (wn_modulus_g η n j)) x) / (2 * (d : ℝ) + 1) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show N + 1 - j = N - j + 1 by omega, wn_modulus_avg_succ]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib]
    congr 2
    · exact ih x
    · simp only [nbr, ih]
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]

theorem wn_modulus (hd : 1 ≤ d) (η : Config d) (n : ℕ) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η)
    (hmax : ηmax ≤ 2 * (d : ℤ)) (z z' : Pt d) (hz : 0 ≤ z.1) (hzz : z.1 ≤ z'.1) :
    |wn η n z' - wn η n z| ≤ Czero d ηmin *
      (4 * d * (‖toRd (z'.2 - z.2)‖ + Real.sqrt ((z'.1 : ℝ) - z.1)) * Real.sqrt z.1 +
        ((z'.1 : ℝ) - z.1) + 2) := by
  have _ := hd
  obtain ⟨t, x⟩ := z
  obtain ⟨t', x'⟩ := z'
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  obtain ⟨r, rfl⟩ := Int.le.dest hzz
  simp only
  have hr : (((N : ℤ) + (r : ℤ) : ℤ) : ℝ) - ((N : ℤ) : ℝ) = (r : ℝ) := by push_cast; ring
  rw [hr, Int.cast_natCast, ← Nat.cast_add N r]
  set C := Czero d ηmin with hCdef
  have hC : 0 ≤ C := by
    rw [hCdef]
    unfold Czero
    positivity
  have hg : ∀ j y, |wn_modulus_g η n j y| ≤ C := by
    intro j y
    have h1 := abs_final_sub_le η n ηmin ηmax hη hmax ((j : ℤ), y) (Int.natCast_nonneg j)
    have h2 : |(final η n ((j : ℤ), y) : ℝ) - (η ((j : ℤ), y) : ℝ)| ≤
        2 * (d : ℝ) + |(ηmin : ℝ)| := by
      exact_mod_cast h1
    have hq : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    rw [hCdef]
    unfold wn_modulus_g Czero
    rw [wn_modulus_T_wn η n _ (Int.natCast_nonneg j), abs_div, abs_neg, abs_of_pos hq]
    exact div_le_div_of_nonneg_right h2 hq.le
  rw [wn_modulus_duhamel η n (N + r) x', wn_modulus_duhamel η n N x]
  set A : ℕ → ℝ := fun j => wn_modulus_avg (N + r - j) (wn_modulus_g η n j) x' with hA
  set B : ℕ → ℝ := fun j => wn_modulus_avg (N - j) (wn_modulus_g η n j) x with hB
  have hsplit : ∑ j ∈ Finset.range (N + r + 1), A j - ∑ j ∈ Finset.range (N + 1), B j =
      ∑ j ∈ Finset.range N, (A j - B j) + ∑ i ∈ Finset.range (r + 1), A (N + i) - B N := by
    rw [add_assoc N r 1, Finset.sum_range_add A N (r + 1), Finset.sum_range_succ B N,
      Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  set D := ‖toRd (x' - x)‖ + Real.sqrt r with hDdef
  have hD : 0 ≤ D := by positivity
  have h1 : |∑ j ∈ Finset.range N, (A j - B j)| ≤ C * (2 * d * D) * (2 * Real.sqrt N) := by
    have h2 : ∀ j ∈ Finset.range N,
        |A j - B j| ≤ C * (2 * d * D) * (Real.sqrt ((N - j : ℕ) : ℝ))⁻¹ := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h3 := wn_modulus_avg_sub (N - j) r (by omega) (wn_modulus_g η n j) x x' C hC (hg j)
      rw [show N - j + r = N + r - j by omega] at h3
      refine h3.trans_eq ?_
      rw [← hDdef]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : ∑ j ∈ Finset.range N, (Real.sqrt ((N - j : ℕ) : ℝ))⁻¹ =
        ∑ i ∈ Finset.range N, (Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹ := by
      rw [← Finset.sum_range_reflect (fun i => (Real.sqrt ((i + 1 : ℕ) : ℝ))⁻¹) N]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [show N - 1 - j + 1 = N - j by omega]
    rw [h4]
    exact wn_modulus_sqrt_sum N
  have h5 : |∑ i ∈ Finset.range (r + 1), A (N + i)| ≤ ((r : ℝ) + 1) * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h6 := Finset.sum_le_card_nsmul (Finset.range (r + 1)) (fun i => |A (N + i)|) C
      fun i _ => wn_modulus_avg_abs _ _ _ _ (hg _)
    simpa using h6
  have h7 : |B N| ≤ C := wn_modulus_avg_abs _ _ _ _ (hg _)
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h5)) h7).trans_eq ?_
  ring

end DirectedSandpile
