/-
Four steps of the lemma on the missed particle (l.640-646).

The Green function of the network restricted to a set of sites of the box is bounded as the free
one, and the walk leaves the set with probability at most one.
The mean total reward of a walk for the reward on the cube is bounded, and small far from the cube.
The mean total reward for the reward on the jumps into a site is at most the Green function there.
The last term of the penalty bound is of the order of the loss.
-/
import Hyperuniformity.MissSteps
import Hyperuniformity.MissGreen
import Hyperuniformity.LatticeSums

open MeasureTheory
open scoped ENNReal NNReal Matrix Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

namespace MissGreen

variable (d : ℕ) [NeZero d]

omit [NeZero d] in
/-- A sum over the sites of `U` of a function of the point is at most its sum over a larger set. -/
private lemma sum_le_points {ι : Type} [Fintype ι] (e : ι → Site d) (he : Function.Injective e)
    (T : Finset (Site d)) (hT : ∀ j, e j ∈ T) (f : Site d → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ j, f (e j) ≤ ∑ z ∈ T, f z := by
  rw [← Finset.sum_image (g := e) fun a _ b _ h => he h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hf z
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hz
  exact hT j

private lemma inv_fintype {W : Type} [DecidableEq W] (F G : Fintype W) (M : Matrix W W ℝ) :
    (letI := F; M⁻¹) = (letI := G; M⁻¹) := by
  cases Subsingleton.elim F G
  rfl

/-- A walk reward is nonnegative. -/
private lemma walkReward_nonneg (S : Sys) (v : ∀ k, S.A k → ℝ≥0) (j : S.V) :
    0 ≤ S.walkReward v j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Least.green_nonneg _ S.transient j k)
    (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _))

private lemma green_gridSys (lam : ℝ) (hlam : 0 < lam) (V : Finset (Site d)) :
    (gridSys d V lam hlam).net.green = greenMat d V := by
  change (1 - (gridNet d V).P)⁻¹ = (1 - walk d V)⁻¹
  rw [GridNetWalk_holds d V]

omit [NeZero d] in
private lemma greenAt_coe (V : Finset (Site d)) (j k : V) :
    greenAt d V j k = greenMat d V j k := by
  unfold greenAt
  rw [dite_eq_left ⟨j.2, k.2⟩]

/-- A walk reward of the walk on `V`, written over the sites of `V`. -/
private lemma walkReward_grid (lam : ℝ) (hlam : 0 < lam) (V : Finset (Site d))
    (v : V → Fin d × Bool → ℝ≥0) (j : V) :
    (gridSys d V lam hlam).walkReward v j
      = ∑ k : V, greenMat d V j k
          * ∑ a : Fin d × Bool, ((gridNet d V).p k a).toReal * (v k a : ℝ) := by
  rw [← green_gridSys d lam hlam V]
  rfl

private lemma steps_sum (V : Finset (Site d)) (k : V) :
    ∑ a : Fin d × Bool, ((gridNet d V).p k a).toReal = 1 := by
  have h2 : ∑ a : Fin d × Bool, (gridNet d V).p k a = 1 := by
    rw [← ((gridNet d V).p k).tsum_coe]
    exact (tsum_eq_sum fun a ha => absurd (Finset.mem_univ a) ha).symm
  rw [← ENNReal.toReal_sum fun a _ => ((gridNet d V).p k).apply_ne_top a, h2, ENNReal.toReal_one]

/-- The mean total reward for the cube is the Green function summed over the cube. -/
private lemma walkReward_cube (lam : ℝ) (hlam : 0 < lam) (V : Finset (Site d)) (L : ℕ)
    (y : Site d) (j : V) :
    (gridSys d V lam hlam).walkReward (cubeReward d L V y) j
      = ((L : ℝ) ^ 2)⁻¹
        * ∑ k : V, if (k : Site d) - y ∈ cube d L then greenMat d V j k else 0 := by
  rw [walkReward_grid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 : ∀ a, (cubeReward d L V y k a : ℝ)
      = if (k : Site d) - y ∈ cube d L then ((L : ℝ) ^ 2)⁻¹ else 0 := by
    intro a
    unfold cubeReward
    split_ifs <;> simp
  simp only [h3]
  rw [← Finset.sum_mul, steps_sum, one_mul]
  split_ifs <;> ring

omit [NeZero d] in
private lemma sum_far (hd : 3 ≤ d) (L : ℕ) (hL : 2 ≤ L) (y : Site d) (hy : y ∈ cube d L)
    (j : Site d) (K : ℕ) (hK : 4 ≤ K) (hj : j ∉ box d (K * L)) :
    ∑ z ∈ cube d L, (1 + (supNorm (j - (z + y)) : ℝ)) ^ ((2 : ℤ) - d)
      ≤ (L : ℝ) ^ 2 * 2 ^ (d - 2) * (K : ℝ) ^ ((2 : ℤ) - d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have en : (2 : ℤ) - ((n + 2 : ℕ) : ℤ) = -(n : ℤ) := by
    push_cast
    ring
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hbig : K * L < supNorm j := by
    by_contra h
    exact hj (GreenFreeCut.mem_box_of _ _ (not_lt.1 h))
  have hterm : ∀ z ∈ cube (n + 2) L,
      (1 + (supNorm (j - (z + y)) : ℝ)) ^ (-(n : ℤ)) ≤ (((K : ℝ) * L / 2) ^ n)⁻¹ := by
    intro z hz
    have h1 := GreenFreeCut.supNorm_add_le (j - (z + y)) (z + y)
    rw [sub_add_cancel] at h1
    have h2 := GreenFreeCut.supNorm_add_le z y
    have h3 := Sums.supNorm_cube hz
    have h4 := Sums.supNorm_cube hy
    have h5 : 4 * L ≤ K * L := Nat.mul_le_mul_right L hK
    have h6 : K * L ≤ 2 * supNorm (j - (z + y)) := by omega
    have h7 : (K : ℝ) * L ≤ 2 * (supNorm (j - (z + y)) : ℝ) := by exact_mod_cast h6
    rw [zpow_neg, zpow_natCast]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) n)
  have hcard : (cube (n + 2) L).card = L ^ (n + 2) := by
    rw [cube, Pi.card_Icc]
    simp
  rw [en, show n + 2 - 2 = n from rfl]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
  rw [hcard, nsmul_eq_mul, zpow_neg, zpow_natCast, div_pow, mul_pow]
  push_cast
  field_simp
  ring

end MissGreen

open MissGreen

theorem MissRestrict_holds : MissRestrict := by
  intro free d _ hd
  obtain ⟨C, hC, h⟩ := restrict_green d free hd
  exact ⟨C, hC, fun V U => ⟨h V U,
    fun x => exit_le_one (gridNet d V) (GridTransient_holds d V) U x⟩⟩

theorem MissRewardW_holds : MissRewardW := by
  intro d _ lam hlam V i j
  refine ⟨walkReward_nonneg _ _ _, ?_⟩
  have e : (gridNet d V).green = greenMat d V := green_gridSys d lam hlam V
  have hw : (gridSys d V lam hlam).walkReward (intoReward d V i) j
      = ((gridNet d V).green * (gridNet d V).P) j i := by
    rw [walkReward_grid, Matrix.mul_apply, e]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold Net.P
    rw [Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (gridNet d V).head k a = some i ↔ a ∈ marksInto d V (i : Site d) k := by
      unfold gridNet marksInto
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · simp [Subtype.ext_iff]
      · simp only [false_iff]
        exact fun e => h (e ▸ i.2)
    unfold intoReward
    by_cases h : a ∈ marksInto d V (i : Site d) k
    · rw [ite_eq_left h, ite_eq_left (e.2 h)]
      simp
    · rw [ite_eq_right h, ite_eq_right (mt e.1 h)]
      simp
  have hinv : (gridNet d V).green * (1 - (gridNet d V).P) = 1 :=
    Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (Stops.det_ne_zero _ (GridTransient_holds d V)))
  rw [mul_sub, mul_one] at hinv
  have h := congrFun (congrFun hinv j) i
  rw [Matrix.sub_apply] at h
  have h1 : 0 ≤ (1 : Matrix V V ℝ) j i := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have eg : greenAt d V j i = (gridNet d V).green j i := by rw [greenAt_coe, e]
  rw [hw, eg]
  linarith

theorem MissRewardV_holds : MissRewardV := by
  intro free sums d _ hd lam hlam
  obtain ⟨_, Cg, _, hCg, hfree, hle, _⟩ := free d hd
  obtain ⟨C3, h3⟩ := (sums d hd).2.2
  set M := max C3 (2 ^ (d - 2)) with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨Cg * M, mul_pos hCg hM0, fun L hL y hy V j => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set S3 := ∑ z ∈ cube d L, (1 + (supNorm ((j : Site d) - (z + y)) : ℝ)) ^ ((2 : ℤ) - d) with hS
  have key : (gridSys d V lam hlam).walkReward (cubeReward d L V y) j
      ≤ ((L : ℝ) ^ 2)⁻¹ * (Cg * S3) := by
    rw [walkReward_cube]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set f : Site d → ℝ := fun z =>
      if z - y ∈ cube d L then Cg * (1 + (supNorm ((j : Site d) - z) : ℝ)) ^ ((2 : ℤ) - d) else 0
      with hf
    have hf0 : ∀ z, 0 ≤ f z := by
      intro z
      simp only [hf]
      split_ifs
      · exact mul_nonneg hCg.le (zpow_nonneg (by positivity) _)
      · exact le_rfl
    have h1 : ∀ k : V, (if (k : Site d) - y ∈ cube d L then greenMat d V j k else 0) ≤ f k := by
      intro k
      simp only [hf]
      split_ifs
      · rw [← greenAt_coe]
        exact (hle V j k).trans (hfree _ _).2
      · exact le_rfl
    refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
    refine (sum_le_points d (fun k : V => (k : Site d)) Subtype.val_injective
      (V ∪ (cube d L).image (· + y)) (fun k => Finset.mem_union_left _ k.2) f hf0).trans ?_
    rw [hS, Finset.mul_sum]
    have h2 : ∑ z ∈ V ∪ (cube d L).image (· + y), f z = ∑ z ∈ (cube d L).image (· + y),
        if z ∈ V ∪ (cube d L).image (· + y) then f z else 0 := by
      rw [Finset.sum_ite_of_true fun z hz => Finset.mem_union_right _ hz]
      refine (Finset.sum_subset Finset.subset_union_right fun z _ hz => ?_).symm
      simp only [hf]
      refine ite_eq_right fun h => hz (Finset.mem_image.2 ⟨z - y, h, sub_add_cancel z y⟩)
    rw [h2, Finset.sum_ite_of_true fun z hz => Finset.mem_union_right _ hz,
      Finset.sum_image fun a _ b _ h => add_right_cancel h]
    refine le_of_eq (Finset.sum_congr rfl fun z hz => ?_)
    simp only [hf, add_sub_cancel_right]
    exact ite_eq_left hz
  refine ⟨?_, fun K hK hj => ?_⟩
  · refine key.trans ?_
    have h4 : S3 ≤ M * (L : ℝ) ^ 2 :=
      (h3 L hL y hy j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ((L : ℝ) ^ 2)⁻¹ * (Cg * S3)
        ≤ ((L : ℝ) ^ 2)⁻¹ * (Cg * (M * (L : ℝ) ^ 2)) := by
          gcongr
      _ = Cg * M := by field_simp
  · refine key.trans ?_
    have h4 : S3 ≤ (L : ℝ) ^ 2 * M * (K : ℝ) ^ ((2 : ℤ) - d) := by
      refine (sum_far d hd L hL y hy j K hK hj).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (Nat.cast_nonneg _) _)
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    calc ((L : ℝ) ^ 2)⁻¹ * (Cg * S3)
        ≤ ((L : ℝ) ^ 2)⁻¹ * (Cg * ((L : ℝ) ^ 2 * M * (K : ℝ) ^ ((2 : ℤ) - d))) := by
          gcongr
      _ = Cg * M * (K : ℝ) ^ ((2 : ℤ) - d) := by field_simp

theorem MissLast_holds : MissLast := by
  intro free sums d _ hd lam hlam K
  obtain ⟨_, Cg, _, hCg, hfree, hle, _⟩ := free d hd
  obtain ⟨CV, hCV, hV⟩ := MissRewardV_holds free sums d hd lam hlam
  obtain ⟨CR, hCR, hR⟩ := restrict_green d free hd
  obtain ⟨C4, h4⟩ := (sums d hd).2.1 K
  set M := max C4 1 with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨CR * Cg * CV * M, by positivity, fun L hL y hy V U hU i hi => ?_⟩
  set f : Site d → ℝ := fun z =>
    (1 + (supNorm (z - ((i.1 : V) : Site d)) : ℝ)) ^ (4 - 2 * (d : ℤ)) with hf
  have hf0 : ∀ z, 0 ≤ f z := fun z => zpow_nonneg (by positivity) _
  have hterm : ∀ j : U, ((gridSys d V lam hlam).net.restrict U).green i j
        * (1 - (gridSys d V lam hlam).s j.1)
        * (gridSys d V lam hlam).walkReward (intoReward d V i.1) j.1
        * (gridSys d V lam hlam).walkReward (cubeReward d L V y) j.1
      ≤ CR * Cg * CV * f ((j.1 : V) : Site d) := by
    intro j
    set x : ℝ := 1 + (supNorm (((j.1 : V) : Site d) - ((i.1 : V) : Site d)) : ℝ) with hx
    have hx0 : 0 < x := by positivity
    have hG := hR V U i j
    rw [Sums.supNorm_comm, ← hx] at hG
    have hw := MissRewardW_holds d lam hlam V i.1 j.1
    have hw2 : (gridSys d V lam hlam).walkReward (intoReward d V i.1) j.1
        ≤ Cg * x ^ ((2 : ℤ) - d) := hw.2.trans ((hle V _ _).trans (hfree _ _).2)
    have hs0 := (gridSys d V lam hlam).s_pos j.1
    have hs1 := (gridSys d V lam hlam).s_lt j.1
    have hxp : 0 ≤ x ^ ((2 : ℤ) - d) := zpow_nonneg hx0.le _
    have e : f ((j.1 : V) : Site d) = x ^ ((2 : ℤ) - d) * x ^ ((2 : ℤ) - d) := by
      rw [← zpow_add₀ hx0.ne']
      simp only [hf, ← hx]
      congr 1
      ring
    have h1 : ((gridSys d V lam hlam).net.restrict U).green i j
          * (1 - (gridSys d V lam hlam).s j.1) ≤ CR * x ^ ((2 : ℤ) - d) := by
      have hs : 1 - (gridSys d V lam hlam).s j.1 ≤ 1 := sub_le_self _ hs0.le
      -- the two sides may carry different proofs that `U` is finite
      convert (mul_le_of_le_one_right hG.1 hs).trans hG.2 using 4
      exact congrFun (congrFun (inv_fintype _ _ _) i) j
    refine (mul_le_mul (mul_le_mul h1 hw2 hw.1 (mul_nonneg hCR.le hxp))
      (hV L hL y hy V j.1).1 (walkReward_nonneg _ _ _)
      (mul_nonneg (mul_nonneg hCR.le hxp) (mul_nonneg hCg.le hxp))).trans_eq ?_
    rw [e]
    ring
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum]
  have h5 := sum_le_points d (fun j : U => ((j.1 : V) : Site d))
    (Subtype.val_injective.comp Subtype.val_injective) (box d (K * L))
    (fun j => hU j.1 j.2) f hf0
  have hloss : 0 ≤ loss d L := zero_le_one.trans (Sums.one_le_loss d hL)
  have h6 : ∑ z ∈ box d (K * L), f z ≤ M * loss d L :=
    (h4 L hL _ hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hloss)
  rw [mul_assoc (CR * Cg * CV)]
  exact mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)

end ArwLower
