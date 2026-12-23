/-
The gradient of a finitely supported function from its Laplacian, by the differences of the potential
kernel: second differences for the part that is a divergence, first differences for the part on the shell.
-/
import FinalRotors.H2
import AlignedRotor.Harmonic
import AlignedRotor.KernelDifferences

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit AlignedRotor.Harmonic Complex

namespace H2Grad

/-! ### The norm -/

theorem zd_nonneg (x : Z2) : 0 ≤ zdNorm x := Real.sqrt_nonneg _

theorem zd_unitStep (i : Fin 2) : zdNorm (unitStep i) = 1 := by
  fin_cases i <;> simp [zdNorm, unitStep, Fin.sum_univ_two]

theorem toC_sub2 (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem zd_sub_le (x y : Z2) : zdNorm (x - y) ≤ zdNorm x + zdNorm y := by
  simp only [zdNorm_eq_norm, toC_sub2]
  exact norm_sub_le _ _

theorem zd_le_sub (x y : Z2) : zdNorm y - zdNorm x ≤ zdNorm (x - y) := by
  simp only [zdNorm_eq_norm, toC_sub2]
  rw [norm_sub_rev]
  exact norm_sub_norm_le _ _

/-- A unit step changes `1 + |w|` by at most a factor two. -/
theorem one_add_le_two (w : Z2) (k : Fin 2) : 1 + zdNorm (w + unitStep k) ≤ 2 * (1 + zdNorm w) := by
  have h : zdNorm (w + unitStep k) ≤ zdNorm w + 1 := by
    have e : toC (w + unitStep k) = toC w + toC (unitStep k) := by
      apply Complex.ext <;> simp [toC]
    rw [← zd_unitStep k]
    simp only [zdNorm_eq_norm, e]
    exact norm_add_le _ _
  have := zd_nonneg w
  linarith

theorem sq_coords (y : Z2) (j : Fin 2) : zdNorm y ^ 2 = (y j : ℝ) ^ 2 + (y j.rev : ℝ) ^ 2 := by
  unfold zdNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  fin_cases j
  · rfl
  · exact add_comm _ _

theorem abs_coord_le (y : Z2) (j : Fin 2) : |(y j : ℝ)| ≤ zdNorm y := by
  refine abs_le_of_sq_le_sq ?_ (zd_nonneg y)
  rw [sq_coords y j]
  have := sq_nonneg (y j.rev : ℝ)
  linarith

theorem mem_square_of_le {y : Z2} {N : ℕ} (h : zdNorm y ≤ N) : y ∈ square 0 N := by
  refine mem_square.2 fun i => ?_
  have h1 := (abs_coord_le y i).trans h
  simp only [Pi.zero_apply, sub_zero]
  exact_mod_cast h1

/-! ### Two counts -/

/-- The sum of `(1 + |y|)^(-2)` over a square grows like the logarithm. -/
theorem sum_inv_sq (N : ℕ) : ∑ y ∈ square 0 N, ((1 + zdNorm y) ^ 2)⁻¹ ≤ 1 + 8 * Real.log (N + 1) := by
  induction N with
  | zero =>
    have : square 0 0 = {0} := by
      ext x
      simp [mem_square, funext_iff]
    simp [this, zdNorm]
  | succ N ih =>
    have hsub : square 0 N ⊆ square 0 (N + 1) := fun x hx => mem_square.2 fun i => by
      have := mem_square.1 hx i
      push_cast
      omega
    have hcard : ((square 0 (N + 1) \ square 0 N).card : ℝ) = 8 * N + 8 := by
      rw [Finset.card_sdiff_of_subset hsub, card_square, card_square,
        Nat.cast_sub (Nat.pow_le_pow_left (by omega) 2)]
      push_cast
      ring
    have hterm : ∀ y ∈ square 0 (N + 1) \ square 0 N,
        ((1 + zdNorm y) ^ 2)⁻¹ ≤ (((N : ℝ) + 2) ^ 2)⁻¹ := by
      intro y hy
      rw [Finset.mem_sdiff, mem_square, mem_square, not_forall] at hy
      obtain ⟨_, i, hi⟩ := hy
      have hi' : (N : ℤ) + 1 ≤ |y i| := by
        simp only [Pi.zero_apply, sub_zero, not_le] at hi
        omega
      have h1 : (N : ℝ) + 1 ≤ zdNorm y := by
        refine le_trans ?_ (abs_coord_le y i)
        exact_mod_cast hi'
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hshell : ∑ y ∈ square 0 (N + 1) \ square 0 N, ((1 + zdNorm y) ^ 2)⁻¹ ≤ 8 * ((N : ℝ) + 2)⁻¹ := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    have hlog : ((N : ℝ) + 2)⁻¹ ≤ Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((N : ℝ) + 1) / ((N : ℝ) + 2) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have e : ((N : ℝ) + 1) / ((N : ℝ) + 2) - 1 = -((N : ℝ) + 2)⁻¹ := by
        rw [div_sub_one (by positivity), inv_eq_one_div, ← neg_div]
        congr 1
        ring
      linarith
    have e : (((N + 1 : ℕ) : ℝ) + 1) = (N : ℝ) + 2 := by push_cast; ring
    rw [← Finset.sum_sdiff hsub, e]
    linarith

/-- The part of a shell where one coordinate is large. -/
theorem card_side (r c : ℝ) (hc : 0 ≤ c) (hr : 2 * c + 1 ≤ r) (S : Finset Z2) (j : Fin 2)
    (hS : ∀ y ∈ S, |zdNorm y - r| ≤ c) (hj : ∀ y ∈ S, (r - c) / 2 ≤ |(y j : ℝ)|) :
    S.card ≤ (2 * ⌈8 * c⌉₊ + 1) * ((2 * ⌈r + c⌉₊ + 1) * 2) := by
  set L := ⌈8 * c⌉₊ with hL
  set M := ⌈r + c⌉₊ with hM
  set key : Z2 → ℤ × Bool := fun y => (y j.rev, decide (0 ≤ y j)) with hkey
  have hcoord : ∀ i : Fin 2, i = j ∨ i = j.rev := fun i => by
    revert i; fin_cases j <;> decide
  refine (Finset.card_le_mul_card_image (f := key) S (2 * L + 1) fun k hk => ?_).trans
    (Nat.mul_le_mul_left _ ?_)
  · obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hk
    have hfib : ∀ y ∈ S.filter (fun y => key y = key y0),
        y ∈ S ∧ y j.rev = y0 j.rev ∧ (0 ≤ y j ↔ 0 ≤ y0 j) := fun y hy => by
      rw [Finset.mem_filter] at hy
      simp only [hkey, Prod.mk.injEq, decide_eq_decide] at hy
      exact ⟨hy.1, hy.2.1, hy.2.2⟩
    refine (Finset.card_le_card_of_injOn (fun y => y j) (t := Finset.Icc (y0 j - L) (y0 j + L))
      (fun y hy => ?_) (fun y hy z hz h => ?_)).trans (by rw [Int.card_Icc]; omega)
    · obtain ⟨hyS, hrev, hsign⟩ := hfib y hy
      have key2 : ∀ w ∈ S, w j.rev = y0 j.rev →
          (r - c) ^ 2 ≤ |(w j : ℝ)| ^ 2 + (y0 j.rev : ℝ) ^ 2 ∧
          |(w j : ℝ)| ^ 2 + (y0 j.rev : ℝ) ^ 2 ≤ (r + c) ^ 2 := fun w hw h => by
        have h1 := abs_le.1 (hS w hw)
        have e : |(w j : ℝ)| ^ 2 + (y0 j.rev : ℝ) ^ 2 = zdNorm w ^ 2 := by
          rw [sq_coords w j, sq_abs, h]
        rw [e]
        exact ⟨pow_le_pow_left₀ (by linarith) (by linarith [h1.1]) 2,
          pow_le_pow_left₀ (zd_nonneg _) (by linarith [h1.2]) 2⟩
      have a := key2 y hyS hrev
      have b := key2 y0 hy0 rfl
      have ha := hj y hyS
      have hb := hj y0 hy0
      set p := |(y j : ℝ)| with hp
      set q := |(y0 j : ℝ)| with hq
      have hpq : |p - q| ≤ 8 * c := by
        have h1 : |p - q| * (p + q) ≤ 4 * r * c := by
          have e : |p - q| * (p + q) = |p ^ 2 - q ^ 2| := by
            rw [← abs_of_nonneg (show 0 ≤ p + q by positivity), ← abs_mul]
            congr 1
            ring
          rw [e, abs_le]
          constructor <;> nlinarith [a.1, a.2, b.1, b.2]
        have h2 : r / 2 ≤ p + q := by linarith
        have h3 : |p - q| * (r / 2) ≤ 4 * r * c :=
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans h1
        have hr0 : 0 < r := by linarith
        nlinarith
      have hdiff : |((y j - y0 j : ℤ) : ℝ)| ≤ (L : ℝ) := by
        refine le_trans (le_of_eq ?_) (hpq.trans (Nat.le_ceil _))
        rw [hp, hq, Int.cast_sub]
        rcases le_or_gt 0 (y j) with h | h
        · have h' := hsign.1 h
          rw [abs_of_nonneg (show (0 : ℝ) ≤ y j by exact_mod_cast h),
            abs_of_nonneg (show (0 : ℝ) ≤ y0 j by exact_mod_cast h')]
        · have h' : y0 j < 0 := not_le.1 fun h0 => (not_le.2 h) (hsign.2 h0)
          rw [abs_of_neg (show (y j : ℝ) < 0 by exact_mod_cast h),
            abs_of_neg (show (y0 j : ℝ) < 0 by exact_mod_cast h'), ← abs_neg]
          congr 1
          ring
      have hZ : |y j - y0 j| ≤ (L : ℤ) := by exact_mod_cast hdiff
      rw [abs_le] at hZ
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · obtain ⟨-, h1, -⟩ := hfib y hy
      obtain ⟨-, h2, -⟩ := hfib z hz
      funext i
      rcases hcoord i with rfl | rfl
      · exact h
      · rw [h1, h2]
  · have hsub : S.image key ⊆ Finset.Icc (-(M : ℤ)) M ×ˢ (Finset.univ : Finset Bool) := by
      intro k hk
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      have h1 := abs_le.1 (hS y hy)
      have h2 : |(y j.rev : ℝ)| ≤ (M : ℝ) :=
        (abs_coord_le y _).trans (le_trans (by linarith [h1.2]) (Nat.le_ceil _))
      have h3 : |y j.rev| ≤ (M : ℤ) := by exact_mod_cast h2
      rw [abs_le] at h3
      exact Finset.mem_Icc.2 h3
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    congr 1
    omega

/-- A shell of constant width has `O(r)` sites. -/
theorem card_shell (r c : ℝ) (hc : 0 ≤ c) (hr : 2 * c + 3 ≤ r) (S : Finset Z2)
    (hS : ∀ y ∈ S, |zdNorm y - r| ≤ c) : (S.card : ℝ) ≤ 20 * (2 * (⌈8 * c⌉₊ : ℝ) + 1) * r := by
  set T : Fin 2 → Finset Z2 := fun j => S.filter fun y => (r - c) / 2 ≤ |(y j : ℝ)| with hT
  have hcover : S ⊆ T 0 ∪ T 1 := by
    intro y hy
    simp only [hT, Finset.mem_union, Finset.mem_filter]
    by_contra h
    simp only [not_or, not_and, not_le] at h
    have h0 := h.1 hy
    have h1 := h.2 hy
    have h2 := abs_le.1 (hS y hy)
    have h3 : (r - c) ^ 2 ≤ zdNorm y ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [h2.1]) 2
    have e : zdNorm y ^ 2 = |(y 0 : ℝ)| ^ 2 + |(y 1 : ℝ)| ^ 2 := by
      rw [sq_coords y 0, sq_abs, sq_abs, show (0 : Fin 2).rev = 1 from rfl]
    have h4 := pow_lt_pow_left₀ h0 (abs_nonneg _) two_ne_zero
    have h5 := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
    have h6 : 0 < (r - c) ^ 2 := pow_pos (by linarith) 2
    nlinarith
  have hside : ∀ j, (T j).card ≤ (2 * ⌈8 * c⌉₊ + 1) * ((2 * ⌈r + c⌉₊ + 1) * 2) := fun j =>
    card_side r c hc (by linarith) (T j) j (fun y hy => hS y (Finset.mem_filter.1 hy).1)
      (fun y hy => (Finset.mem_filter.1 hy).2)
  have hcard : S.card ≤ (2 * ⌈8 * c⌉₊ + 1) * (4 * (2 * ⌈r + c⌉₊ + 1)) := by
    refine (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans ?_)
    refine (add_le_add (hside 0) (hside 1)).trans (le_of_eq ?_)
    ring
  have hM : (⌈r + c⌉₊ : ℝ) ≤ r + c + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h := (Nat.cast_le (α := ℝ)).2 hcard
  push_cast at h
  refine h.trans ?_
  have h1 : 4 * (2 * (⌈r + c⌉₊ : ℝ) + 1) ≤ 20 * r := by linarith
  calc (2 * (⌈8 * c⌉₊ : ℝ) + 1) * (4 * (2 * (⌈r + c⌉₊ : ℝ) + 1))
      ≤ (2 * (⌈8 * c⌉₊ : ℝ) + 1) * (20 * r) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 20 * (2 * (⌈8 * c⌉₊ : ℝ) + 1) * r := by ring

end H2Grad

open H2Grad

theorem kernelGradient_holds : kernelGradient := by
  intro Cs
  obtain ⟨C1, h1⟩ := kernelDifferences_holds 1 le_rfl
  obtain ⟨C2, h2⟩ := kernelDifferences_holds 2 one_le_two
  set c : ℝ := max Cs 0 with hcdef
  set c1 : ℝ := max C1 0 with hc1def
  set c2 : ℝ := max C2 0 with hc2def
  have hc : 0 ≤ c := le_max_right _ _
  have hc1 : 0 ≤ c1 := le_max_right _ _
  have hc2 : 0 ≤ c2 := le_max_right _ _
  set A : ℝ := c * c1 * (1 + c) * (20 * (2 * (⌈8 * c⌉₊ : ℝ) + 1)) with hAdef
  set B : ℝ := 16 * c2 * (9 + 8 * Real.log 4) with hBdef
  refine ⟨max A B, 2 * c + 3, fun r hr f g β hfs hlap hβ hβs hg hgs D x hD hDr hx i => ?_⟩
  have hr0 : 0 < r := by linarith
  have hD0 : 0 < D := by linarith
  set N : ℕ := ⌈2 * r + c⌉₊ with hN
  have hNr : 2 * r + c ≤ N := Nat.le_ceil _
  set e : Z2 := unitStep i with he
  set a : Z2 → ℝ := fun w => potentialKernel 2 (w + e) - potentialKernel 2 w with ha
  -- the supports
  have hβc : ∀ k y, β k y ≠ 0 → zdNorm y ≤ r + c := fun k y h =>
    (hβs k y h).trans (by have : Cs ≤ c := le_max_left _ _; linarith)
  have hβ0 : ∀ k, ∀ y ∉ square 0 N, β k y = 0 := fun k y hy => by
    by_contra h
    exact hy (mem_square_of_le (by linarith [hβc k y h]))
  have hgc : ∀ y, g y ≠ 0 → |zdNorm y - r| ≤ c := fun y h => (hgs y h).trans (le_max_left _ _)
  have hg0 : ∀ y ∉ square 0 N, g y = 0 := fun y hy => by
    by_contra h
    have := (abs_le.1 (hgc y h)).2
    exact hy (mem_square_of_le (by linarith))
  -- the representation
  set S : Finset Z2 := hfs.toFinset with hS
  have hf0 : ∀ y ∉ S, f y = 0 := fun y hy => by
    by_contra h
    exact hy (hfs.mem_toFinset.2 h)
  set T : Finset Z2 := S ∪ Finset.univ.biUnion fun d : Fin 4 => S.image fun y => y - step d with hT
  have hlap0 : ∀ y ∉ T, lap f y = 0 := fun y hy => by
    rw [hT, Finset.mem_union, not_or] at hy
    refine Finset.sum_eq_zero fun d _ => ?_
    have h' : y + step d ∉ S := fun h => hy.2 (Finset.mem_biUnion.2
      ⟨d, Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩⟩)
    rw [hf0 _ h', hf0 _ hy.1, sub_zero]
  have hsum : ∀ K : Z2 → ℝ, Summable fun y => K y * lap f y := fun K =>
    summable_of_zero_off T fun y hy => by rw [hlap0 y hy, mul_zero]
  have hgrad : f (x + e) - f x = ∑' y, a (x - y) * lap f y := by
    rw [← kernel_representation f S hf0 (x + e), ← kernel_representation f S hf0 x,
      ← (hsum _).tsum_sub (hsum _)]
    refine tsum_congr fun y => ?_
    simp only [ha]
    rw [sub_add_eq_add_sub, sub_mul]
  have sg : Summable fun y => a (x - y) * g y :=
    summable_of_zero_off (square 0 N) fun y hy => by rw [hg0 y hy, mul_zero]
  have sβ : ∀ k, Summable fun y => a (x - y) * β k y := fun k =>
    summable_of_zero_off (square 0 N) fun y hy => by rw [hβ0 k y hy, mul_zero]
  have sβ' : ∀ k, Summable fun y => a (x - (y + unitStep k)) * β k y := fun k =>
    summable_of_zero_off (square 0 N) fun y hy => by rw [hβ0 k y hy, mul_zero]
  have sβs : ∀ k, Summable fun y => a (x - y) * β k (y - unitStep k) := fun k => by
    refine (Equiv.addRight (unitStep k)).summable_iff.1 ((sβ' k).congr fun y => ?_)
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
  have hshift : ∀ k, ∑' y, a (x - y) * β k (y - unitStep k) = ∑' y, a (x - (y + unitStep k)) * β k y := by
    intro k
    rw [← (Equiv.addRight (unitStep k)).tsum_eq (fun y => a (x - y) * β k (y - unitStep k))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hsplit : ∑' y, a (x - y) * lap f y = ∑' y, a (x - y) * g y
      + ∑ k : Fin 2, ∑' y, (a (x - y) - a (x - (y + unitStep k))) * β k y := by
    have sk : ∀ k, Summable fun y => a (x - y) * β k y - a (x - y) * β k (y - unitStep k) := fun k =>
      (sβ k).sub (sβs k)
    have hk : ∀ k, ∑' y, (a (x - y) * β k y - a (x - y) * β k (y - unitStep k))
        = ∑' y, (a (x - y) - a (x - (y + unitStep k))) * β k y := fun k => by
      rw [(sβ k).tsum_sub (sβs k), hshift, ← (sβ k).tsum_sub (sβ' k)]
      exact tsum_congr fun y => by ring
    simp only [← hk]
    rw [← Summable.tsum_finsetSum fun k _ => sk k,
      ← sg.tsum_add (summable_sum fun k _ => sk k)]
    refine tsum_congr fun y => ?_
    rw [hlap, mul_add]
    unfold divg
    rw [Finset.mul_sum]
    simp only [mul_sub]
  -- the shell
  have hshell : |∑' y, a (x - y) * g y| ≤ A * (r / D) := by
    set Sh : Finset Z2 := (square 0 N).filter fun y => |zdNorm y - r| ≤ c with hSh
    have e1 : ∑' y, a (x - y) * g y = ∑ y ∈ Sh, a (x - y) * g y := by
      refine tsum_eq_sum fun y hy => ?_
      have : g y = 0 := by
        by_contra h
        have hyN : y ∈ square 0 N := by
          by_contra h'
          exact h (hg0 y h')
        exact hy (Finset.mem_filter.2 ⟨hyN, hgc y h⟩)
      rw [this, mul_zero]
    have hterm : ∀ y ∈ Sh, |a (x - y) * g y| ≤ c1 * ((1 + c) / D) * c := by
      intro y hy
      have hys := (Finset.mem_filter.1 hy).2
      have h0 := zd_nonneg (x - y)
      have hfar : D ≤ (1 + c) * (1 + zdNorm (x - y)) := by
        have h3 : D - c ≤ zdNorm (x - y) := by
          have h4 := zd_le_sub x y
          have h5 := (abs_le.1 hys).1
          linarith
        rcases le_or_gt D c with h | h
        · nlinarith [mul_nonneg hc h0]
        · nlinarith [mul_nonneg hc (show 0 ≤ D - c by linarith),
            mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + c by linarith)]
      have hinv : (1 + zdNorm (x - y))⁻¹ ≤ (1 + c) / D := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hD0, one_mul]
        exact hfar
      have h6 := h1 [e] rfl (fun w hw => by rw [List.mem_singleton.1 hw]; exact zd_unitStep i) (x - y)
      have h7 : |a (x - y)| ≤ C1 / (1 + zdNorm (x - y)) ^ 1 := h6
      have h8 : |a (x - y)| ≤ c1 * ((1 + c) / D) := by
        refine h7.trans ?_
        rw [pow_one, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 (by linarith))).trans
          (mul_le_mul_of_nonneg_left hinv hc1)
      rw [abs_mul]
      exact mul_le_mul h8 ((hg y).trans (le_max_left _ _)) (abs_nonneg _)
        (mul_nonneg hc1 (div_nonneg (by linarith) hD0.le))
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := card_shell r c hc hr Sh fun y hy => (Finset.mem_filter.1 hy).2
    refine (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg hc1 (div_nonneg (by linarith) hD0.le)) hc)).trans (le_of_eq ?_)
    rw [hAdef]
    ring
  -- the divergence
  have hlog : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le hr0]
    have := Real.exp_one_lt_d9
    linarith
  have hdiv : ∀ k : Fin 2, |∑' y, (a (x - y) - a (x - (y + unitStep k))) * β k y|
      ≤ 8 * c2 * (1 + 8 * Real.log (N + 1)) := by
    intro k
    set Dk : Finset Z2 := (square 0 N).filter fun y => zdNorm y ≤ r + c with hDk
    have e1 : ∑' y, (a (x - y) - a (x - (y + unitStep k))) * β k y
        = ∑ y ∈ Dk, (a (x - y) - a (x - (y + unitStep k))) * β k y := by
      refine tsum_eq_sum fun y hy => ?_
      have : β k y = 0 := by
        by_contra h
        have hyN : y ∈ square 0 N := by
          by_contra h'
          exact h (hβ0 k y h')
        exact hy (Finset.mem_filter.2 ⟨hyN, hβc k y h⟩)
      rw [this, mul_zero]
    have hterm : ∀ y ∈ Dk, |(a (x - y) - a (x - (y + unitStep k))) * β k y|
        ≤ 8 * c2 * ((1 + zdNorm (x - y)) ^ 2)⁻¹ := by
      intro y _
      set w : Z2 := x - (y + unitStep k) with hw
      have hwk : w + unitStep k = x - y := by rw [hw]; abel
      have h6 := h2 [unitStep k, e] rfl (fun v hv => by
        rcases List.mem_cons.1 hv with h | h
        · rw [h]; exact zd_unitStep k
        · rw [List.mem_singleton.1 h]; exact zd_unitStep i) w
      have h7 : |a (w + unitStep k) - a w| ≤ C2 / (1 + zdNorm w) ^ 2 := h6
      rw [hwk] at h7
      have h0 := zd_nonneg w
      have h0' := zd_nonneg (x - y)
      have htwo : 1 + zdNorm (x - y) ≤ 2 * (1 + zdNorm w) := by
        rw [← hwk]; exact one_add_le_two w k
      have hinv : ((1 + zdNorm w) ^ 2)⁻¹ ≤ 4 * ((1 + zdNorm (x - y)) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2), one_mul]
        have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + zdNorm (x - y)) htwo 2
        nlinarith
      have h8 : |a (x - y) - a w| ≤ 4 * c2 * ((1 + zdNorm (x - y)) ^ 2)⁻¹ := by
        refine h7.trans ?_
        rw [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right (le_max_left C2 0) (inv_nonneg.2 (sq_nonneg _))).trans ?_
        refine (mul_le_mul_of_nonneg_left hinv hc2).trans (le_of_eq ?_)
        ring
      rw [abs_mul]
      refine (mul_le_mul h8 (hβ k y) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hc2) (inv_nonneg.2 (sq_nonneg _)))).trans (le_of_eq ?_)
      ring
    have hsq : ∑ y ∈ Dk, ((1 + zdNorm (x - y)) ^ 2)⁻¹ ≤ 1 + 8 * Real.log (N + 1) := by
      have himg : ∑ y ∈ Dk, ((1 + zdNorm (x - y)) ^ 2)⁻¹
          = ∑ w ∈ Dk.image fun y => x - y, ((1 + zdNorm w) ^ 2)⁻¹ :=
        (Finset.sum_image (g := fun y => x - y) (f := fun w => ((1 + zdNorm w) ^ 2)⁻¹)
          fun _ _ _ _ h => sub_right_injective h).symm
      rw [himg]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
        fun _ _ _ => inv_nonneg.2 (sq_nonneg _)) (sum_inv_sq N)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      have hy' := (Finset.mem_filter.1 hy).2
      refine mem_square_of_le ((zd_sub_le x y).trans ?_)
      linarith
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hlogN : 1 + 8 * Real.log (N + 1) ≤ (9 + 8 * Real.log 4) * Real.log r := by
    have hN1 : (N : ℝ) + 1 ≤ 4 * r := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * r + c by linarith)).le
      rw [← hN] at this
      linarith
    have h := Real.log_le_log (by positivity) hN1
    rw [Real.log_mul (by norm_num) hr0.ne'] at h
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left hlog h4]
  -- together
  rw [hgrad, hsplit]
  refine (abs_add_le _ _).trans ?_
  have hD2 : |∑ k : Fin 2, ∑' y, (a (x - y) - a (x - (y + unitStep k))) * β k y| ≤ B * Real.log r := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hdiv k).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hBdef]
    have := mul_le_mul_of_nonneg_left hlogN (show (0 : ℝ) ≤ 16 * c2 by positivity)
    push_cast
    linarith
  have hrD : 0 ≤ r / D := div_nonneg hr0.le hD0.le
  refine (add_le_add hshell hD2).trans ?_
  have h3 := mul_le_mul_of_nonneg_right (le_max_left A B) hrD
  have h4 := mul_le_mul_of_nonneg_right (le_max_right A B) (show 0 ≤ Real.log r by linarith)
  linarith

end FinalRotors

#print axioms FinalRotors.kernelGradient_holds
