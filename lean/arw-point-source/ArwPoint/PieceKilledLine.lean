/-
The bounds for the walk killed on a segment. The kernel is a subprobability; the method of images
bounds the `ℓ¹` norm of its differences, and hence the kernel; the energy identity and the spectrum
of the walk bound the `ℓ²` norm of the differences.
-/
import ArwPoint.KilledImages

open scoped Matrix Nat

namespace ArwPoint

/-! ## The kernel is a subprobability -/

open scoped Matrix.Norms.Operator in
private lemma hasSum_exp_entry {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (x y : n) : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * (A ^ k) x y) (NormedSpace.exp A x y) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
    (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap
  exact h

private lemma lineWalk_nonneg (s : ℕ) (x y : Fin s) : 0 ≤ lineWalk s x y := by
  unfold lineWalk
  rw [Matrix.of_apply]
  split_ifs <;> norm_num

private lemma sum_lineWalk_le (s : ℕ) (x : Fin s) : ∑ y, lineWalk s x y ≤ 1 := by
  have hx := x.isLt
  have e : ∀ y : Fin s, lineWalk s x y
      ≤ (if (y : ℤ) = x - 1 then (1 : ℝ) / 2 else 0)
        + (if (y : ℤ) = x + 1 then (1 : ℝ) / 2 else 0) := fun y => by
    unfold lineWalk
    rw [Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have one : ∀ c : ℤ, ∑ y : Fin s, (if (y : ℤ) = c then (1 : ℝ) / 2 else 0) ≤ 1 / 2 := by
    intro c
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (by norm_num) (Nat.cast_le_one.2 (Finset.card_le_one.2 ?_))
    intro a ha b hb
    have := (Finset.mem_filter.1 ha).2
    have := (Finset.mem_filter.1 hb).2
    exact Fin.ext (by omega)
  refine (Finset.sum_le_sum fun y _ => e y).trans ?_
  rw [Finset.sum_add_distrib]
  linarith [one (x - 1), one (x + 1)]

private lemma lineWalk_pow (s k : ℕ) :
    (∀ x y : Fin s, 0 ≤ (lineWalk s ^ k) x y) ∧ ∀ x : Fin s, ∑ y, (lineWalk s ^ k) x y ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [Matrix.one_apply]
  | succ k ih =>
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (ih.1 x z) (lineWalk_nonneg s z y)
    · simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum fun z _ => ?_) (ih.2 x)
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (ih.1 x z) (sum_lineWalk_le s z)

private lemma exp_walk_eq (s : ℕ) (t : ℝ) (x y : Fin s) :
    NormedSpace.exp (t • (lineWalk s - 1)) x y
      = NormedSpace.exp (t • lineWalk s) x y * Real.exp (-t) := by
  have e : t • (lineWalk s - 1)
      = t • lineWalk s + Matrix.diagonal (fun _ : Fin s => -t) := by
    rw [smul_sub, sub_eq_add_neg, Matrix.smul_one_eq_diagonal, Matrix.diagonal_neg]
  have hc : Commute (t • lineWalk s) (Matrix.diagonal (fun _ : Fin s => -t)) := by
    rw [← Matrix.scalar_apply]
    exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm
  rw [e, Matrix.exp_add_of_commute _ _ hc, Matrix.exp_diagonal, Matrix.mul_diagonal,
    Pi.coe_exp, Real.exp_eq_exp_ℝ]

private lemma exp_nonneg_row (s : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : Fin s) :
    (∀ y, 0 ≤ NormedSpace.exp (t • (lineWalk s - 1)) x y)
      ∧ ∑ y, NormedSpace.exp (t • (lineWalk s - 1)) x y ≤ 1 := by
  have hS : ∀ y, HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * (t ^ k * (lineWalk s ^ k) x y))
      (NormedSpace.exp (t • lineWalk s) x y) := fun y => by
    refine (hasSum_exp_entry (t • lineWalk s) x y).congr_fun fun k => ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  refine ⟨fun y => ?_, ?_⟩
  · rw [exp_walk_eq]
    exact mul_nonneg ((hS y).nonneg fun k => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg ht k) ((lineWalk_pow s k).1 x y))) (Real.exp_pos _).le
  · simp only [exp_walk_eq]
    rw [← Finset.sum_mul]
    have hsum : ∑ y, NormedSpace.exp (t • lineWalk s) x y ≤ Real.exp t := by
      have hexp : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹ * t ^ k) (Real.exp t) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t
      refine hasSum_le (fun k => ?_) (hasSum_sum fun y _ => hS y) hexp
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg ht k)
        ((lineWalk_pow s k).2 x)) (by positivity)
    refine (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-! ## The differences of the kernel -/

/-- A window of length `s + 2` and its translates by `2 s + 2` are disjoint. -/
private lemma sum_period_le (g : ℤ → ℝ) (h0 : ∀ k, 0 ≤ g k) (hg : Summable g) (s : ℕ) (c : ℤ) :
    ∑ y ∈ Finset.Icc (-1 : ℤ) s, ∑' m : ℤ, g (y + c + m * (2 * s + 2)) ≤ ∑' k, g k := by
  set e : Finset.Icc (-1 : ℤ) s × ℤ → ℤ := fun p => p.1 + c + p.2 * (2 * s + 2) with he
  have inj : Function.Injective e := by
    rintro ⟨⟨y, hy⟩, m⟩ ⟨⟨y', hy'⟩, m'⟩ h
    simp only [he] at h
    rw [Finset.mem_Icc] at hy hy'
    have hm : m = m' := by
      rcases lt_trichotomy m m' with hlt | heq | hlt
      · have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hlt)
          (show (0 : ℤ) ≤ 2 * s + 2 by positivity)
        rw [add_mul] at this
        omega
      · exact heq
      · have := mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hlt)
          (show (0 : ℤ) ≤ 2 * s + 2 by positivity)
        rw [add_mul] at this
        omega
    subst hm
    have : y = y' := by omega
    subst this
    rfl
  have hs : Summable fun p => g (e p) := hg.comp_injective inj
  have h := tsum_comp_le_tsum_of_inj hg h0 inj
  simp only [Function.comp_def] at h
  rw [hs.tsum_prod, tsum_fintype] at h
  rw [← Finset.sum_coe_sort]
  exact h

private lemma l1_diff_le (hF : FreeLine) (C : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hsum : Summable fun k => |freeLine t (k + 1) - freeLine t k|)
    (hC : ∑' k, |freeLine t (k + 1) - freeLine t k| ≤ C / Real.sqrt (1 + t))
    (s : ℕ) (x : Fin s) :
    ∑ y ∈ Finset.Icc (-1 : ℤ) s, |killedLine s t x (y + 1) - killedLine s t x y|
      ≤ 2 * C / Real.sqrt (1 + t) := by
  set g : ℤ → ℝ := fun k => |freeLine t (k + 1) - freeLine t k| with hg
  set N : ℤ := 2 * s + 2 with hN
  have hinj : ∀ a : ℤ, Function.Injective fun m : ℤ => a + m * N := fun a m m' h =>
    mul_right_cancel₀ (show N ≠ 0 by omega) (add_left_cancel h)
  have hgs : ∀ a : ℤ, Summable fun m : ℤ => g (a + m * N) := fun a => hsum.comp_injective (hinj a)
  have key : ∀ y ∈ Finset.Icc (-1 : ℤ) s, |killedLine s t x (y + 1) - killedLine s t x y|
      ≤ (∑' m : ℤ, g (y + -x + m * N)) + ∑' m : ℤ, g (y + (x + 2) + m * N) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    have h0 : ∀ a : ℤ, 0 ≤ ∑' m : ℤ, g (a + m * N) := fun a => tsum_nonneg fun _ => abs_nonneg _
    rcases hy.2.eq_or_lt with h | h
    · have e : ∀ z : ℤ, (s : ℤ) ≤ z → killedLine s t x z = 0 := fun z hz => by
        unfold killedLine
        exact dite_eq_right (by omega)
      rw [e y (by omega), e (y + 1) (by omega), sub_zero, abs_zero]
      exact add_nonneg (h0 _) (h0 _)
    have hS := summable_freeLine_period hF s ht
    rw [killedLine_eq_reflLine hF s ht x y hy.1 hy.2,
      killedLine_eq_reflLine hF s ht x (y + 1) (by omega) (by omega)]
    unfold reflLine
    rw [← ((hS _).sub (hS _)).tsum_sub ((hS _).sub (hS _))]
    have e : ∀ m : ℤ,
        freeLine t (y + 1 - x + m * (2 * s + 2)) - freeLine t (y + 1 + x + 2 + m * (2 * s + 2))
          - (freeLine t (y - x + m * (2 * s + 2)) - freeLine t (y + x + 2 + m * (2 * s + 2)))
        = (freeLine t (y + -x + m * N + 1) - freeLine t (y + -x + m * N))
          - (freeLine t (y + (x + 2) + m * N + 1) - freeLine t (y + (x + 2) + m * N)) := by
      intro m
      rw [hN]
      ring_nf
    rw [tsum_congr e, ← (hgs _).tsum_add (hgs _), ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((hgs _).add (hgs _)).hasSum fun m => ?_
    rw [Real.norm_eq_abs]
    exact abs_sub _ _
  have hper := fun c => sum_period_le g (fun _ => abs_nonneg _) hsum s c
  refine (Finset.sum_le_sum key).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (hper _) (hper _)).trans ?_
  rw [mul_div_assoc, two_mul]
  exact add_le_add hC hC

/-! ## Sums over the segment with its two ends -/

private lemma sum_Icc_eq_range (s : ℕ) (F : ℤ → ℝ) :
    ∑ y ∈ Finset.Icc (-1 : ℤ) s, F y = ∑ i ∈ Finset.range (s + 2), F (i - 1) := by
  refine Finset.sum_nbij' (fun y => (y + 1).toNat) (fun i => (i : ℤ) - 1) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_Icc, Finset.mem_range] at hy ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro y hy
    rw [Finset.mem_Icc] at hy
    omega
  · intro i _
    omega
  · intro y hy
    rw [Finset.mem_Icc] at hy
    congr 1
    omega

private lemma two_mul_abs_le (g : ℕ → ℝ) (M n : ℕ) (hn : n ≤ M) (h0 : g 0 = 0) (hM : g M = 0) :
    2 * |g n| ≤ ∑ i ∈ Finset.range M, |g (i + 1) - g i| := by
  have h1 : |g n| ≤ ∑ i ∈ Finset.range n, |g (i + 1) - g i| := by
    have := Finset.abs_sum_le_sum_abs (fun i => g (i + 1) - g i) (Finset.range n)
    rwa [Finset.sum_range_sub, h0, sub_zero] at this
  have h2 : |g n| ≤ ∑ i ∈ Finset.Ico n M, |g (i + 1) - g i| := by
    have := Finset.abs_sum_le_sum_abs (fun i => g (i + 1) - g i) (Finset.Ico n M)
    rwa [Finset.sum_Ico_eq_sub _ hn, Finset.sum_range_sub, Finset.sum_range_sub, hM, h0,
      sub_zero, zero_sub, abs_neg, sub_zero] at this
  rw [← Finset.sum_range_add_sum_Ico _ hn]
  linarith

private lemma sum_sq_diff (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (g (i + 1) - g i) ^ 2
      = (∑ i ∈ Finset.range n, 2 * (g (i + 1) * (g (i + 1) - (g i + g (i + 2)) / 2)))
        + (g (n + 1) ^ 2 - g (n + 1) * g n) + (g 0 ^ 2 - g 0 * g 1) := by
  induction n with
  | zero =>
    simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]
    ring

/-! ## The spectrum -/

private lemma mul_exp_le {t z : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ z) (h2 : z ≤ 2) :
    z * Real.exp (-t * z) ≤ 4 / (1 + t) := by
  rw [le_div_iff₀ (by linarith), neg_mul]
  have h1 : Real.exp (-(t * z)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht h0))
  have h3 : t * z * Real.exp (-(t * z)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (t * z)]
  have h4 := mul_le_of_le_one_right h0 h1
  linarith

private lemma spectral_bound {n : Type*} [Fintype n] [DecidableEq n] (L : Matrix n n ℝ)
    (hL : L.IsHermitian) (t B : ℝ)
    (h : ∀ k, hL.eigenvalues k * Real.exp (-t * hL.eigenvalues k) ≤ B) (x : n) :
    (L * NormedSpace.exp ((-(2 * t)) • L)) x x ≤ B * NormedSpace.exp ((-t) • L) x x := by
  set U := Unitary.toUnits hL.eigenvectorUnitary with hU
  set ev := hL.eigenvalues with hev
  set W : Matrix n n ℝ := (U : Matrix n n ℝ) with hW
  have hinv : ((U⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = Wᵀ := by
    rw [hW, hU]
    exact (Matrix.star_eq_conjTranspose _).trans (Matrix.conjTranspose_eq_transpose_of_trivial _)
  have hsp : L = W * Matrix.diagonal ev * Wᵀ := by
    rw [← hinv]
    exact hL.spectral_theorem
  have hexp : ∀ c : ℝ, NormedSpace.exp (c • L)
      = W * Matrix.diagonal (fun k => Real.exp (c * ev k)) * Wᵀ := fun c => by
    have e : c • L = W * Matrix.diagonal (c • ev) * ((U⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := by
      conv_lhs => rw [hsp]
      rw [hinv, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, hW, Matrix.exp_units_conj, ← hW, hinv, Matrix.exp_diagonal]
    congr 3
    funext k
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul]
  have hWW : Wᵀ * W = 1 := by
    rw [← hinv, hW]
    exact U.inv_mul
  have entry : ∀ d : n → ℝ, (W * Matrix.diagonal d * Wᵀ) x x = ∑ k, W x k ^ 2 * d k := fun d => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hprod : L * NormedSpace.exp ((-(2 * t)) • L)
      = W * Matrix.diagonal (fun k => ev k * Real.exp (-(2 * t) * ev k)) * Wᵀ := by
    rw [hexp]
    conv_lhs => arg 1; rw [hsp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᵀ W, hWW, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal ev),
      Matrix.diagonal_mul_diagonal]
  rw [hprod, hexp, entry, entry, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have e : Real.exp (-(2 * t) * ev k) = Real.exp (-t * ev k) * Real.exp (-t * ev k) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  have := mul_le_mul_of_nonneg_right (h k)
    (mul_nonneg (sq_nonneg (W x k)) (Real.exp_pos (-t * ev k)).le)
  nlinarith

private lemma isHermitian_lineGen (s : ℕ) : (1 - lineWalk s).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [star_trivial, lineWalk, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    eq_comm (a := j), or_comm]

private lemma eigenvalues_mem (s : ℕ) (hL : (1 - lineWalk s).IsHermitian) (k : Fin s) :
    0 ≤ hL.eigenvalues k ∧ hL.eigenvalues k ≤ 2 := by
  set u : Fin s → ℝ := ⇑(hL.eigenvectorBasis k) with hu
  have hne : u ≠ 0 := fun h => by
    have h0 : hL.eigenvectorBasis k = 0 := by
      ext i
      exact congrFun h i
    exact hL.eigenvectorBasis.orthonormal.ne_zero k h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|) ⟨i, Finset.mem_univ i⟩
  have hj0 : 0 < |u j| := (abs_pos.2 hi).trans_le (hj i (Finset.mem_univ i))
  have heq := congrFun (hL.mulVec_eigenvectorBasis k) j
  rw [← hu, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at heq
  have hP : |(lineWalk s *ᵥ u) j| ≤ |u j| := by
    change |∑ z, lineWalk s j z * u z| ≤ |u j|
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun z => lineWalk s j z * |u j|) fun z _ => ?_) ?_
    · rw [abs_mul, abs_of_nonneg (lineWalk_nonneg s j z)]
      exact mul_le_mul_of_nonneg_left (hj z (Finset.mem_univ z)) (lineWalk_nonneg s j z)
    · rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (sum_lineWalk_le s j)
  have h1 : |1 - hL.eigenvalues k| * |u j| ≤ 1 * |u j| := by
    rw [← abs_mul, one_mul, sub_mul, one_mul,
      show u j - hL.eigenvalues k * u j = (lineWalk s *ᵥ u) j by linarith]
    exact hP
  have h2 := abs_le.1 (le_of_mul_le_mul_right h1 hj0)
  constructor <;> linarith [h2.1, h2.2]

/-- The quadratic form of the generator along a row of the heat kernel is a diagonal entry. -/
private lemma sum_row_gen (s : ℕ) (t : ℝ) (x : Fin s) :
    ∑ y, NormedSpace.exp (t • (lineWalk s - 1)) x y
        * ((lineWalk s - 1) *ᵥ fun z => NormedSpace.exp (t • (lineWalk s - 1)) x z) y
      = -((1 - lineWalk s) * NormedSpace.exp ((-(2 * t)) • (1 - lineWalk s))) x x := by
  set A := lineWalk s - 1 with hA
  set E := NormedSpace.exp (t • A) with hE
  have hsymA : A.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [hA, lineWalk, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      eq_comm (a := j), or_comm]
  have hsymE : ∀ i j, E i j = E j i := fun i j => ((hsymA.smul t).exp).apply j i
  have hc : Commute A E := ((Commute.refl A).smul_right t).exp_right
  have h2 : E * E = NormedSpace.exp ((2 * t) • A) := by
    rw [hE, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
  have h3 : E * A * E = A * NormedSpace.exp ((2 * t) • A) := by
    rw [← hc.eq, Matrix.mul_assoc, h2]
  have e : (-(2 * t)) • (1 - lineWalk s) = (2 * t) • A := by
    rw [hA, neg_smul, ← smul_neg, neg_sub]
  have eneg : -((1 - lineWalk s) * NormedSpace.exp ((2 * t) • A))
      = A * NormedSpace.exp ((2 * t) • A) := by
    rw [← Matrix.neg_mul, neg_sub]
  rw [e, ← Matrix.neg_apply, eneg, ← h3, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Matrix.mul_apply]
  change ∑ z, A y z * E x z = ∑ z, A y z * E z x
  exact Finset.sum_congr rfl fun z _ => congrArg (A y z * ·) (hsymE x z)

/-! ## The bounds -/

theorem PieceKilledLine_holds : PieceKilledLine := by
  intro hF
  obtain ⟨C, hC⟩ := id hF
  refine ⟨8 * C, fun s t _ ht x => ?_⟩
  obtain ⟨hnn, -, h0, hsum, hl1⟩ := hC t ht
  have hr : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have hC0 : 0 ≤ C := by
    have := (hnn 0).trans h0
    rwa [le_div_iff₀ hr, zero_mul] at this
  have hrow := exp_nonneg_row s t ht x
  have hL1 := l1_diff_le hF C ht hsum hl1 s x
  -- the values of the kernel
  have hin : ∀ y : Fin s, killedLine s t x y = NormedSpace.exp (t • (lineWalk s - 1)) x y := by
    intro y
    have h : (0 : ℤ) ≤ (y : ℤ) ∧ (y : ℤ).toNat < s := by
      have := y.isLt
      omega
    unfold killedLine
    rw [dite_eq_left h]
    congr 1
  have hout : ∀ y : ℤ, ¬(0 ≤ y ∧ y.toNat < s) → killedLine s t x y = 0 := fun y hy => by
    unfold killedLine
    exact dite_eq_right hy
  set g : ℕ → ℝ := fun i => killedLine s t x ((i : ℤ) - 1) with hg
  have hg0 : g 0 = 0 := hout _ (by omega)
  have hgs : g (s + 1) = 0 := hout _ (by omega)
  have hgs' : g (s + 2) = 0 := hout _ (by omega)
  have hgin : ∀ y : Fin s, g (y + 1) = NormedSpace.exp (t • (lineWalk s - 1)) x y := fun y => by
    rw [← hin]
    simp [hg]
  have hdiff : ∀ F : ℝ → ℝ, F 0 = 0 →
      ∑ y ∈ Finset.Icc (-1 : ℤ) s, F (killedLine s t x (y + 1) - killedLine s t x y)
        = ∑ i ∈ Finset.range (s + 1), F (g (i + 1) - g i) := by
    intro F hF0
    have e : ∀ i : ℕ, F (killedLine s t x ((i : ℤ) - 1 + 1) - killedLine s t x ((i : ℤ) - 1))
        = F (g (i + 1) - g i) := fun i => by
      simp only [hg, Nat.cast_add, Nat.cast_one, sub_add_cancel, add_sub_cancel_right]
    rw [sum_Icc_eq_range s (fun y => F (killedLine s t x (y + 1) - killedLine s t x y)),
      Finset.sum_congr rfl fun i _ => e i, Finset.sum_range_succ, hgs, hgs', sub_zero, hF0,
      add_zero]
  have hsup : ∀ y : ℤ, 0 ≤ killedLine s t x y ∧ killedLine s t x y ≤ C / Real.sqrt (1 + t) := by
    intro y
    by_cases hy : 0 ≤ y ∧ y.toNat < s
    swap
    · rw [hout y hy]
      exact ⟨le_rfl, div_nonneg hC0 hr.le⟩
    obtain ⟨k, rfl⟩ : ∃ k : Fin s, (k : ℤ) = y := ⟨⟨y.toNat, hy.2⟩, Int.toNat_of_nonneg hy.1⟩
    refine ⟨(hin k).symm ▸ hrow.1 k, ?_⟩
    have h := two_mul_abs_le g (s + 1) (k + 1) (by have := k.isLt; omega) hg0 hgs
    rw [← hdiff abs abs_zero] at h
    have e : g (k + 1) = killedLine s t x k := by simp [hg]
    rw [e] at h
    have h' := h.trans hL1
    rw [mul_div_assoc] at h'
    linarith [le_abs_self (killedLine s t x k)]
  have h8 : ∀ a : ℝ, 0 ≤ a → a ≤ 8 → a * C / Real.sqrt (1 + t) ≤ 8 * C / Real.sqrt (1 + t) :=
    fun a _ ha => by gcongr
  refine ⟨fun y => ⟨(hsup y).1, ?_⟩, ?_, ?_, ?_⟩
  · exact (hsup y).2.trans (by simpa using h8 1 zero_le_one (by norm_num))
  · have e : Finset.Ico (0 : ℤ) s = (Finset.range s).map Nat.castEmbedding := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
      constructor
      · intro hy
        exact ⟨y.toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        omega
    rw [e, Finset.sum_map, ← Fin.sum_univ_eq_sum_range]
    simp only [Nat.castEmbedding_apply, hin]
    exact hrow.2
  · exact hL1.trans (h8 2 zero_le_two (by norm_num))
  · have hid : ∑ i ∈ Finset.range (s + 1), (g (i + 1) - g i) ^ 2
        = 2 * ((1 - lineWalk s) * NormedSpace.exp ((-(2 * t)) • (1 - lineWalk s))) x x := by
      rw [sum_sq_diff, hgs, hg0, ← Fin.sum_univ_eq_sum_range
        (fun i => 2 * (g (i + 1) * (g (i + 1) - (g i + g (i + 2)) / 2)))]
      have e : ∀ y : Fin s, 2 * (g (y + 1) * (g (y + 1) - (g y + g (y + 2)) / 2))
          = -2 * (NormedSpace.exp (t • (lineWalk s - 1)) x y
            * ((lineWalk s - 1) *ᵥ fun z => NormedSpace.exp (t • (lineWalk s - 1)) x z) y) := by
        intro y
        have hv : (fun z : Fin s => NormedSpace.exp (t • (lineWalk s - 1)) x z)
            = fun z : Fin s => killedLine s t x z := funext fun z => (hin z).symm
        have h1 : g y = killedLine s t x ((y : ℤ) - 1) := rfl
        have h2 : g (y + 2) = killedLine s t x ((y : ℤ) + 1) := by
          simp only [hg]
          congr 1
          push_cast
          ring
        rw [hv, lineWalk_mulVec s (killedLine s t x) (hout _ (by omega)) (hout _ (by omega)),
          hgin, hin, h1, h2]
        ring
      rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, sum_row_gen]
      ring
    rw [hdiff (· ^ 2) (by norm_num), hid]
    have hH := isHermitian_lineGen s
    have hsp := spectral_bound _ hH t (4 / (1 + t)) (fun k =>
      mul_exp_le ht (eigenvalues_mem s hH k).1 (eigenvalues_mem s hH k).2) x
    have ep : (-t) • (1 - lineWalk s) = t • (lineWalk s - 1) := by
      rw [neg_smul, ← smul_neg, neg_sub]
    rw [ep, ← hin] at hsp
    have e32 : (1 + t) ^ ((3 : ℝ) / 2) = (1 + t) * Real.sqrt (1 + t) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    calc 2 * ((1 - lineWalk s) * NormedSpace.exp ((-(2 * t)) • (1 - lineWalk s))) x x
        ≤ 2 * (4 / (1 + t) * (C / Real.sqrt (1 + t))) := by
          refine mul_le_mul_of_nonneg_left (hsp.trans ?_) zero_le_two
          exact mul_le_mul_of_nonneg_left (hsup x).2 (div_nonneg (by norm_num) (by linarith))
      _ = 8 * C / (1 + t) ^ ((3 : ℝ) / 2) := by
          rw [e32]
          simp only [div_eq_mul_inv, mul_inv]
          ring

end ArwPoint
