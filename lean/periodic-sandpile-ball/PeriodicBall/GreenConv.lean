import PeriodicBall.GreenBounds
import LaplacianGrowth.Growth.ExternalDLA.HighDimKesten

/-!
# Row 1: the two convolutions (lines 416-424, 551-563)

`g * E` for the errors of a count with few fired cells, by summation by parts, and `g * p` for a signed input
on a small ball. Both solve the Poisson equation on the lattice.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open LaplacianGrowth Real

variable {d : ℕ}

/-- `∑_{|z|_∞ ≤ n} (1 + |z|_∞)^{1-d} ≤ d 2^d (n + 1)`: the sites of maximum norm `k` are at most `d 2^d (1+k)^{d-1}`.
The proof is that of `HighDimKesten.sum_zdCube_rpow_le`, with the exponent `1 - d` in place of `2 - d`. -/
theorem sum_cube_rpow_le (hd : 1 ≤ d) (n : ℕ) :
    ∑ z ∈ zdCube d 0 n, (1 + (Digraph.supNormZ z : ℝ)) ^ (1 - (d : ℝ)) ≤ d * 2 ^ d * ((n : ℝ) + 1) := by
  have hmaps : ∀ z ∈ zdCube d 0 n, Digraph.supNormZ z ∈ Finset.range (n + 1) := fun z hz =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (ExternalDLA.HighDimAncestral.mem_zdCube_zero_iff.1 hz))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h2d : (2 : ℝ) * d * 2 ^ (d - 1) = d * 2 ^ d := by
    have : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this]
    ring
  have hfib : ∀ k ∈ Finset.range (n + 1),
      ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k, (1 + (Digraph.supNormZ z : ℝ)) ^ (1 - (d : ℝ)) ≤
        d * 2 ^ d := by
    intro k _
    have hcongr : ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k, (1 + (Digraph.supNormZ z : ℝ)) ^ (1 - (d : ℝ)) =
        ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k, (1 + (k : ℝ)) ^ (1 - (d : ℝ)) :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = k).card : ℝ) ≤
        2 * d * (2 * k + 1) ^ (d - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hsub : (zdCube d 0 n).filter (fun z => Digraph.supNormZ z = 0) ⊆ zdCube d 0 0 := fun z hz =>
          ExternalDLA.HighDimAncestral.mem_zdCube_zero_iff.2 (Finset.mem_filter.1 hz).2.le
        have h1 := Finset.card_le_card hsub
        rw [card_zdCube, mul_zero, zero_add, one_pow] at h1
        have h1' : (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = 0).card : ℝ) ≤ 1 := by
          exact_mod_cast h1
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
        linarith
      · have hsub : (zdCube d 0 n).filter (fun z => Digraph.supNormZ z = k) ⊆
            zdCube d 0 k \ zdCube d 0 (k - 1) := fun z hz =>
          (ExternalDLA.HighDimAncestral.mem_zdCube_sdiff_iff hk1).2 (Finset.mem_filter.1 hz).2
        have hle : (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = k).card : ℝ) ≤
            ((zdCube d 0 k \ zdCube d 0 (k - 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        exact hle.trans (ExternalDLA.HighDimAncestral.card_sdiff_zdCube_le hk1)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpow1 : (2 * (k : ℝ) + 1) ^ (d - 1) ≤ 2 ^ (d - 1) * (1 + k) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpow2 : ((1 : ℝ) + k) ^ (d - 1) * (1 + k) ^ (1 - (d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      have : (((d - 1 : ℕ) : ℝ) + (1 - (d : ℝ))) = 0 := by
        rw [Nat.cast_sub hd]
        push_cast
        ring
      rw [this, Real.rpow_zero]
    calc (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = k).card : ℝ) * (1 + (k : ℝ)) ^ (1 - (d : ℝ))
        ≤ (2 * d * (2 * k + 1) ^ (d - 1)) * (1 + (k : ℝ)) ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (2 * d * (2 ^ (d - 1) * (1 + k) ^ (d - 1))) * (1 + (k : ℝ)) ^ (1 - (d : ℝ)) := by gcongr
      _ = 2 * d * 2 ^ (d - 1) * (((1 : ℝ) + k) ^ (d - 1) * (1 + k) ^ (1 - (d : ℝ))) := by ring
      _ = d * 2 ^ d := by rw [hpow2, h2d, mul_one]
  refine (Finset.sum_le_sum hfib).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- A set of at most `r^d` cells has weight `∑ (1 + |x - y|)^{1-d} = O(r)`. -/
theorem sum_weight_le (hd : 1 ≤ d) (S : Finset (Cell d)) (x : Cell d) {r : ℝ} (hr : 1 ≤ r)
    (hS : (S.card : ℝ) ≤ r ^ d) :
    ∑ y ∈ S, (1 + zdNorm (x - y)) ^ (1 - (d : ℝ)) ≤ (d * 2 ^ (d + 1) + 1) * r := by
  have hexp : 1 - (d : ℝ) ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hr0 : 0 < r := by linarith
  set k := ⌊r⌋₊ with hk
  have hkr : (k : ℝ) ≤ r := Nat.floor_le hr0.le
  have hrk : r < k + 1 := Nat.lt_floor_add_one r
  have h1 : ∑ y ∈ S, (1 + zdNorm (x - y)) ^ (1 - (d : ℝ))
      ≤ ∑ y ∈ S, (1 + (Digraph.supNormZ (x - y) : ℝ)) ^ (1 - (d : ℝ)) :=
    Finset.sum_le_sum fun y _ => rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [ExternalDLA.HighDimKesten.supNormZ_le_zdNorm (x - y)]) hexp
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (fun y => Digraph.supNormZ (x - y) ≤ k)]
  have near : ∑ y ∈ S with Digraph.supNormZ (x - y) ≤ k,
      (1 + (Digraph.supNormZ (x - y) : ℝ)) ^ (1 - (d : ℝ)) ≤ d * 2 ^ d * ((k : ℝ) + 1) := by
    refine le_trans ?_ (sum_cube_rpow_le hd k)
    have hinj : Set.InjOn (fun y : Cell d => x - y) (S.filter fun y => Digraph.supNormZ (x - y) ≤ k) :=
      fun a _ b _ h => sub_right_injective h
    rw [← Finset.sum_image (f := fun z => (1 + (Digraph.supNormZ z : ℝ)) ^ (1 - (d : ℝ))) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact ExternalDLA.HighDimAncestral.mem_zdCube_zero_iff.2 (Finset.mem_filter.1 hy).2
  have far : ∑ y ∈ S with ¬ Digraph.supNormZ (x - y) ≤ k,
      (1 + (Digraph.supNormZ (x - y) : ℝ)) ^ (1 - (d : ℝ)) ≤ r := by
    have hterm : ∀ y ∈ S.filter fun y => ¬ Digraph.supNormZ (x - y) ≤ k,
        (1 + (Digraph.supNormZ (x - y) : ℝ)) ^ (1 - (d : ℝ)) ≤ r ^ (1 - (d : ℝ)) := by
      intro y hy
      have h2 : k + 1 ≤ Digraph.supNormZ (x - y) := by
        have := (Finset.mem_filter.1 hy).2
        omega
      have h3 : (k : ℝ) + 1 ≤ (Digraph.supNormZ (x - y) : ℝ) := by exact_mod_cast h2
      exact rpow_le_rpow_of_nonpos hr0 (by linarith) hexp
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hc : ((S.filter fun y => ¬ Digraph.supNormZ (x - y) ≤ k).card : ℝ) ≤ r ^ d :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hS
    refine (mul_le_mul_of_nonneg_right hc (rpow_nonneg hr0.le _)).trans (le_of_eq ?_)
    rw [← rpow_natCast, ← rpow_add hr0, add_sub_cancel, rpow_one]
  have hd2 : (0 : ℝ) ≤ d * 2 ^ d := by positivity
  have hk2 : (k : ℝ) + 1 ≤ 2 * r := by linarith
  refine (add_le_add (near.trans (mul_le_mul_of_nonneg_left hk2 hd2)) far).trans (le_of_eq ?_)
  rw [pow_succ]
  ring

/-- A convolution with a finitely supported input is a finite sum. -/
theorem conv_eq_sum (f : Cell d → ℤ) (T : Finset (Cell d)) (hT : ∀ y, f y ≠ 0 → y ∈ T) (x : Cell d) :
    conv f x = ∑ y ∈ T, gfun d (x - y) * (f y : ℝ) := by
  refine finsum_eq_sum_of_support_subset _ fun y hy => hT y fun h => hy ?_
  simp [h]

theorem head_sub (x y : Cell d) (i : Fin ((zd d).deg x)) :
    (zd d).head x i - y = (zd d).head (x - y) i := by
  simp only [zd]
  split_ifs <;> abel

/-- The Poisson equation for a finitely supported input. -/
theorem laplacian_conv
    (hg : ∀ x : Cell d, (zd d).laplacian (gfun d) x = -(if x = 0 then 2 * (d : ℝ) else 0))
    (f : Cell d → ℤ) (T : Finset (Cell d)) (hT : ∀ y, f y ≠ 0 → y ∈ T) (x : Cell d) :
    (zd d).laplacian (conv f) x = -(2 * d * (f x : ℝ)) := by
  have e : conv f = fun z => ∑ y ∈ T, gfun d (z - y) * (f y : ℝ) := funext (conv_eq_sum f T hT)
  have h1 : (zd d).laplacian (conv f) x = ∑ y ∈ T, (zd d).laplacian (gfun d) (x - y) * (f y : ℝ) := by
    rw [e]
    unfold Digraph.laplacian
    have hR : ∀ y ∈ T, (∑ i : Fin ((zd d).deg (x - y)),
          (gfun d ((zd d).head (x - y) i) - gfun d (x - y))) * (f y : ℝ)
        = ∑ i : Fin ((zd d).deg x),
          (gfun d ((zd d).head x i - y) * (f y : ℝ) - gfun d (x - y) * (f y : ℝ)) := by
      intro y _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [head_sub, sub_mul]
    rw [Finset.sum_congr rfl hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm
  rw [h1]
  have h2 : ∀ y ∈ T, (zd d).laplacian (gfun d) (x - y) * (f y : ℝ)
      = if x = y then -(2 * (d : ℝ) * (f y : ℝ)) else 0 := by
    intro y _
    rw [hg]
    simp only [sub_eq_zero]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have h0 : f x = 0 := by
      by_contra hne
      exact h (hT x hne)
    simp [h0]

theorem bitR_zero (i : Dir d) : bitR 0 i = 0 := by
  unfold bitR
  rw [Int.zero_emod, if_neg (by omega)]

theorem abs_bitR_le (p : ℤ) (i : Dir d) : |(bitR p i : ℝ)| ≤ 1 := by
  unfold bitR
  split_ifs <;> simp

/-- A finite set that carries the errors of a count supported on `S`. -/
def errSet (S : Finset (Cell d)) : Finset (Cell d) :=
  S ∪ Finset.univ.biUnion fun i : Dir d => S.image fun y => y + step i

theorem mem_errSet (F : Cell d → ℤ) (S : Finset (Cell d)) (hS : ∀ y, F y ≠ 0 → y ∈ S) (y : Cell d)
    (hy : errE F y ≠ 0) : y ∈ errSet S := by
  unfold errE at hy
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  unfold errSet
  rw [Finset.mem_union, Finset.mem_biUnion]
  by_cases h1 : F y = 0
  · by_cases h2 : F (y - step i) = 0
    · exact absurd (by rw [h1, h2, sub_self]) hi
    · exact Or.inr ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨y - step i, hS _ h2, sub_add_cancel _ _⟩⟩
  · exact Or.inl (hS y h1)

/-- Summation by parts. -/
theorem conv_errE (F : Cell d → ℤ) (S : Finset (Cell d)) (hS : ∀ y, F y ≠ 0 → y ∈ S) (x : Cell d) :
    conv (errE F) x = ∑ i : Dir d, ∑ y ∈ S,
      (bitR (F y) i : ℝ) * (gfun d (x - y) - gfun d (x - y - step i)) := by
  have h0 : ∀ y, y ∉ S → ∀ i : Dir d, (bitR (F y) i : ℝ) = 0 := by
    intro y hy i
    have : F y = 0 := by
      by_contra hne
      exact hy (hS y hne)
    rw [this, bitR_zero, Int.cast_zero]
  rw [conv_eq_sum (errE F) (errSet S) (mem_errSet F S hS)]
  have h1 : ∀ y ∈ errSet S, gfun d (x - y) * (errE F y : ℝ) =
      ∑ i : Dir d, (gfun d (x - y) * (bitR (F y) i : ℝ)
        - gfun d (x - y) * (bitR (F (y - step i)) i : ℝ)) := by
    intro y _
    unfold errE
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_sub, mul_sub]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a1 : ∑ y ∈ errSet S, gfun d (x - y) * (bitR (F y) i : ℝ)
      = ∑ y ∈ S, gfun d (x - y) * (bitR (F y) i : ℝ) := by
    refine (Finset.sum_subset ?_ fun y _ hy => ?_).symm
    · exact Finset.subset_union_left
    · rw [h0 y hy, mul_zero]
  have a2 : ∑ y ∈ errSet S, gfun d (x - y) * (bitR (F (y - step i)) i : ℝ)
      = ∑ y ∈ S, gfun d (x - y - step i) * (bitR (F y) i : ℝ) := by
    have hinj : Set.InjOn (fun y : Cell d => y + step i) S := fun a _ b _ h => add_right_cancel h
    have hsub : S.image (fun y => y + step i) ⊆ errSet S := by
      intro y hy
      unfold errSet
      rw [Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨i, Finset.mem_univ _, hy⟩
    rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [add_sub_cancel_right, sub_add_eq_sub_sub]
    · intro y _ hy
      rw [h0 (y - step i) (fun h => hy (Finset.mem_image.2 ⟨y - step i, h, sub_add_cancel _ _⟩)),
        mul_zero]
  rw [Finset.sum_sub_distrib, a1, a2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Row 1 from rows 6 and 8. The statement of row 8 is not used: the bounds of `b_i` come from the
definition. -/
theorem row01_of (h6 : Row06) (_h8 : Row08) : Row01 := by
  intro d hd A
  obtain ⟨hlap, _, _, hgrad, hlog, hbdd⟩ := h6
  have hd1 : 1 ≤ d := by omega
  have hd0 : d ≠ 0 := by omega
  obtain ⟨Cg, hCg⟩ := hgrad d hd
  have hω : 0 < unitBallVolume d := GreenContinuum.unitBallVolume_pos d
  have hK : 0 < bigK d := by
    unfold bigK
    positivity
  have hKR : (0 : ℝ) < bigK d := by exact_mod_cast hK
  set A1 := max A 1 with hA1
  have hA11 : (1 : ℝ) ≤ A1 := le_max_right _ _
  set A0 := max A 0 with hA0
  have hA00 : (0 : ℝ) ≤ A0 := le_max_right _ _
  -- the size of `g` at distance `O(n)`
  have hg : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (z : Cell d), ‖cellPoint z‖ ≤ 2 * A0 * n →
      |gfun d z| ≤ B * log (2 + n) := by
    have hlog2 : 0 < log 2 := log_pos one_lt_two
    have hln : ∀ n : ℕ, log 2 ≤ log (2 + n) := fun n =>
      log_le_log two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    rcases Nat.lt_or_ge d 3 with h3 | h3
    · have hd2 : d = 2 := by omega
      subst hd2
      obtain ⟨C, hC⟩ := hlog
      set L := log (2 + 2 * A0) with hL
      have hL0 : 0 ≤ L := log_nonneg (by linarith)
      refine ⟨max C 0 * (L / log 2 + 1), mul_nonneg (le_max_right _ _)
        (add_nonneg (div_nonneg hL0 hlog2.le) zero_le_one), fun n z hz => ?_⟩
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have hz0 : 0 ≤ ‖cellPoint z‖ := norm_nonneg _
      have h1 : log (2 + ‖cellPoint z‖) ≤ L + log (2 + n) := by
        rw [hL, ← log_mul (by positivity) (by positivity)]
        refine log_le_log (by positivity) ?_
        nlinarith [mul_nonneg hA00 hn0]
      have h2 : L ≤ L / log 2 * log (2 + n) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left (hln n) hL0
      refine (hC z).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left C 0) (log_nonneg (by linarith))).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) (le_max_right _ _)
      rw [add_mul, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := hbdd d h3
      refine ⟨max C 0 / log 2, div_nonneg (le_max_right _ _) hlog2.le, fun n z _ => ?_⟩
      refine (hC z).trans ((le_max_left C 0).trans ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left (hln n) (le_max_right _ _)
  obtain ⟨B, hB0, hB⟩ := hg
  set Ca := (Fintype.card (Dir d) : ℝ) * (max Cg 0 * ((d * 2 ^ (d + 1) + 1) *
    (A1 * unitBallVolume d) ^ (1 / (d : ℝ)))) with hCa
  set Cb := (3 : ℝ) ^ d * (B * ((bigD d : ℝ) + 1)) with hCb
  have hCa0 : 0 ≤ Ca := by
    have : (0 : ℝ) ≤ max Cg 0 := le_max_right _ _
    have hA10 : (0 : ℝ) ≤ A1 := by linarith
    positivity
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨Ca + Cb, bigK d, fun n hn => ⟨?_, ?_⟩⟩
  · intro F hF hcard x
    set S := hF.toFinset with hSdef
    have hS : ∀ y, F y ≠ 0 → y ∈ S := fun y hy => by
      rw [hSdef, Set.Finite.mem_toFinset]
      exact hy
    refine ⟨?_, laplacian_conv (hlap d hd) (errE F) (errSet S) (mem_errSet F S hS) x⟩
    set m := (n : ℝ) / bigK d with hm
    have hm1 : 1 ≤ m := by
      rw [hm, one_le_div hKR]
      exact_mod_cast hn
    have hm0 : 0 ≤ m := by linarith
    have hAm : 1 ≤ A1 * m := one_le_mul_of_one_le_of_one_le hA11 hm1
    have hAm0 : 0 ≤ A1 * m := by linarith
    set r := (A1 * m) ^ (1 / (d : ℝ)) with hr
    have hr1 : 1 ≤ r := one_le_rpow hAm (by positivity)
    have hrd : r ^ d = A1 * m := by
      rw [hr, one_div]
      exact rpow_inv_natCast_pow hAm0 hd0
    have hScard : (S.card : ℝ) ≤ r ^ d := by
      rw [hrd, hSdef, ← Set.ncard_eq_toFinset_card _ hF]
      exact hcard.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0)
    have hrn : r = (A1 * unitBallVolume d) ^ (1 / (d : ℝ)) * rn d n := by
      have hA10 : (0 : ℝ) ≤ A1 := by linarith
      unfold rn
      rw [← hm, hr, ← mul_rpow (mul_nonneg hA10 hω.le) (div_nonneg hm0 hω.le)]
      congr 1
      field_simp
    have hrn0 : 0 ≤ rn d n := by
      unfold rn
      exact rpow_nonneg (div_nonneg (by positivity) hω.le) _
    have hterm : ∀ i : Dir d, |∑ y ∈ S, (bitR (F y) i : ℝ) * (gfun d (x - y) - gfun d (x - y - step i))|
        ≤ max Cg 0 * ((d * 2 ^ (d + 1) + 1) * r) := by
      intro i
      have h1 : ∀ y ∈ S, |(bitR (F y) i : ℝ) * (gfun d (x - y) - gfun d (x - y - step i))|
          ≤ max Cg 0 * (1 + zdNorm (x - y)) ^ (1 - (d : ℝ)) := by
        intro y _
        have h2 := hCg (x - y) i
        rw [norm_cellPoint] at h2
        have h3 := h2.trans (mul_le_mul_of_nonneg_right (le_max_left Cg 0)
          (rpow_nonneg (by linarith [BallExit.zdNorm_nonneg (x - y)]) _))
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_bitR_le _ _)).trans h3
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_weight_le hd1 S x hr1 hScard) (le_max_right _ _)
    have hmain : |conv (errE F) x| ≤ Ca * rn d n := by
      rw [conv_errE F S hS]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans
        (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hrn, hCa]
      ring
    exact hmain.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCb0) hrn0)
  · intro ℓ p hp x
    obtain ⟨hℓ1, hℓA, hpb⟩ := hp
    set T := (zdCube d 0 ℓ).filter fun y => ‖cellPoint y‖ ≤ ℓ with hTdef
    have hT : ∀ y, p y ≠ 0 → y ∈ T := by
      intro y hy
      have h1 : ‖cellPoint y‖ ≤ ℓ := by
        by_contra h
        have h2 := hpb y
        unfold onBall at h2
        rw [if_neg h] at h2
        exact hy (abs_nonpos_iff.1 h2)
      rw [hTdef, Finset.mem_filter]
      refine ⟨ExternalDLA.HighDimAncestral.mem_zdCube_zero_iff.2 ?_, h1⟩
      have h3 := ExternalDLA.HighDimKesten.supNormZ_le_zdNorm y
      rw [← norm_cellPoint] at h3
      exact_mod_cast h3.trans h1
    refine ⟨laplacian_conv (hlap d hd) p T hT x, fun hx => ?_⟩
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hL0 : 0 ≤ log (2 + n) := log_nonneg (by linarith)
    have hℓn : (ℓ : ℝ) ≤ A0 * n := by
      refine hℓA.trans ((mul_le_mul_of_nonneg_right (le_max_left A 0) (log_natCast_nonneg n)).trans ?_)
      exact mul_le_mul_of_nonneg_left (log_le_self hn0) hA00
    have h1 : ∀ y ∈ T, |gfun d (x - y) * (p y : ℝ)| ≤ (B * log (2 + n)) * ((bigD d : ℝ) + 1) := by
      intro y hy
      have hy1 : ‖cellPoint y‖ ≤ ℓ := (Finset.mem_filter.1 hy).2
      have hxy : ‖cellPoint (x - y)‖ ≤ 2 * A0 * n := by
        have e : cellPoint (x - y) = cellPoint x - cellPoint y := by
          ext j
          simp [cellPoint]
        rw [e]
        have h2 : ‖cellPoint x‖ ≤ A0 * n := hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn0)
        exact (norm_sub_le _ _).trans (by linarith)
      have hpy : |(p y : ℝ)| ≤ (bigD d : ℝ) + 1 := by
        have h2 := hpb y
        unfold onBall at h2
        rw [if_pos hy1] at h2
        exact_mod_cast h2
      rw [abs_mul]
      exact mul_le_mul (hB n _ hxy) hpy (abs_nonneg _) (mul_nonneg hB0 hL0)
    have hTcard : (T.card : ℝ) ≤ 3 ^ d * (ℓ : ℝ) ^ d := by
      have h2 : T.card ≤ (3 * ℓ) ^ d := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [card_zdCube]
        exact Nat.pow_le_pow_left (by omega) _
      rw [← mul_pow]
      exact_mod_cast h2
    have hmain : |conv p x| ≤ Cb * (ℓ : ℝ) ^ d * log (2 + n) := by
      rw [conv_eq_sum p T hT]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
      rw [nsmul_eq_mul]
      have h3 : 0 ≤ (B * log (2 + n)) * ((bigD d : ℝ) + 1) :=
        mul_nonneg (mul_nonneg hB0 hL0) (by positivity)
      refine (mul_le_mul_of_nonneg_right hTcard h3).trans (le_of_eq ?_)
      rw [hCb]
      ring
    refine hmain.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCa0)
      (by positivity)) hL0

end LaplacianGrowth.PeriodicBall

#print axioms LaplacianGrowth.PeriodicBall.row01_of
