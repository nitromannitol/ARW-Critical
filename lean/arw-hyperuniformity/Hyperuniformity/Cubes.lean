/-
Translation invariance and the triangle inequality (lower.tex l.715). The test `f_v` is an average,
with nonnegative weights `phi`, of the number of particles in translates of the cube. The total
weight is of order `L ^ d` and all translates of the count have the same variance in the limit.
-/
import Hyperuniformity.Inner
import ArwStacks.GreenBasic

open MeasureTheory ProbabilityTheory
open scoped Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

variable {d K L : ℕ}

/-! ### The total weight -/

private lemma greenMat_comm (V : Finset (Site d)) (i j : V) :
    greenMat d V i j = greenMat d V j i := by
  have hw : (walk d V).transpose = walk d V := by
    ext a b
    have h : Adj (b : Site d) a ↔ Adj (a : Site d) b := by
      unfold Adj
      rw [Finset.sum_congr rfl fun k _ => show ((b : Site d) k - (a : Site d) k).natAbs
        = ((a : Site d) k - (b : Site d) k).natAbs by omega]
    simp only [Matrix.transpose_apply, walk, Matrix.of_apply, h]
  have hg : (greenMat d V).transpose = greenMat d V := by
    unfold greenMat
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hw]
  conv_lhs => rw [← hg]
  rfl

private lemma box_subset_shift (n : ℕ) :
    box d n ⊆ ArwDensity.shift d (fun _ => -(n : ℤ)) (ArwDensity.cube d (2 * n + 1)) := by
  intro x hx
  unfold box at hx
  rw [Fintype.mem_piFinset] at hx
  unfold ArwDensity.shift
  rw [Finset.mem_map]
  refine ⟨fun k => x k + n, ?_, ?_⟩
  · unfold ArwDensity.cube
    rw [Fintype.mem_piFinset]
    intro k
    have h := Finset.mem_Icc.1 (hx k)
    rw [Finset.mem_Ico]
    push_cast
    omega
  · funext k
    simp

private lemma cube_subset_box (hK : 1 ≤ K) : cube d L ⊆ box d (K * L) := by
  intro x hx
  unfold cube at hx
  rw [Finset.mem_Icc] at hx
  unfold box
  rw [Fintype.mem_piFinset]
  intro k
  have h1 : (1 : ℤ) ≤ x k := hx.1 k
  have h2 : x k ≤ (L : ℤ) := hx.2 k
  have h3 : (L : ℤ) ≤ ((K * L : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left L hK
  rw [Finset.mem_Icc]
  omega

private lemma card_cube : (cube d L).card = L ^ d := by
  unfold cube
  rw [Pi.card_Icc]
  simp

private lemma phi_off {x : Site d} (hx : x ∉ box d (K * L)) : phi d K L x = 0 := by
  unfold phi
  rw [Finset.sum_eq_zero fun z _ => ?_, zero_div]
  unfold greenAt
  exact dite_eq_right (not_and_of_not_left _ hx)

/-- The total weight of `phi` in the box, from a bound of the potential of one. -/
private lemma phi_mass {C : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hpot : ∀ i : box d (K * L), pot d (box d (K * L)) (fun _ => 1) i
      ≤ C * ((2 * (K * L) + 1 : ℕ) : ℝ) ^ 2)
    (hg : ∀ i j : box d (K * L), 0 ≤ greenMat d (box d (K * L)) i j) :
    (∀ x, 0 ≤ phi d K L x) ∧
      ∑ x ∈ box d (K * L), phi d K L x ≤ 9 * C * (K : ℝ) ^ 2 * (L : ℝ) ^ d := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨fun x => ?_, ?_⟩
  · unfold phi
    refine div_nonneg (Finset.sum_nonneg fun z _ => ?_) (by positivity)
    unfold greenAt
    split
    · exact hg _ _
    · exact le_rfl
  have hcol : ∀ z ∈ cube d L, ∑ x ∈ box d (K * L), greenAt d (box d (K * L)) x z
      ≤ 9 * C * (K : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    intro z hz
    have hz' := cube_subset_box hK hz
    have e : ∑ x ∈ box d (K * L), greenAt d (box d (K * L)) x z
        = pot d (box d (K * L)) (fun _ => 1) ⟨z, hz'⟩ := by
      rw [← Finset.sum_coe_sort]
      unfold pot Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold greenAt
      rw [dite_eq_left ⟨x.2, hz'⟩, mul_one, Subtype.coe_eta, greenMat_comm]
    rw [e]
    refine (hpot _).trans ?_
    have h1 : 1 ≤ K * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have h2 : ((2 * (K * L) + 1 : ℕ) : ℝ) ≤ 3 * ((K : ℝ) * L) := by
      have : 2 * (K * L) + 1 ≤ 3 * (K * L) := by omega
      exact_mod_cast this
    calc C * ((2 * (K * L) + 1 : ℕ) : ℝ) ^ 2 ≤ C * (3 * ((K : ℝ) * L)) ^ 2 := by gcongr
      _ = 9 * C * (K : ℝ) ^ 2 * (L : ℝ) ^ 2 := by ring
  unfold phi
  rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum hcol).trans_eq ?_
  rw [Finset.sum_const, card_cube, nsmul_eq_mul]
  push_cast
  ring

/-! ### The test as an average of translated counts -/

private lemma sum_translate (ω : Site d → Bool) {y : Site d} (hy : y ∈ cube d L) :
    ∑ j ∈ box d ((K + 1) * L), phi d K L (j - y) * Sys.num (ω j)
      = ∑ x ∈ box d (K * L), phi d K L x * Sys.num (ω (y + x)) := by
  have hsub : (box d (K * L)).map (Equiv.addRight y).toEmbedding ⊆ box d ((K + 1) * L) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hj
    have hy' := Finset.mem_Icc.1 hy
    unfold box at hx ⊢
    rw [Fintype.mem_piFinset] at hx ⊢
    intro k
    have h := Finset.mem_Icc.1 (hx k)
    have h1 : (1 : ℤ) ≤ y k := hy'.1 k
    have h2 : y k ≤ (L : ℤ) := hy'.2 k
    have e : (((K + 1) * L : ℕ) : ℤ) = ((K * L : ℕ) : ℤ) + L := by push_cast; ring
    simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, Pi.add_apply, Finset.mem_Icc, e]
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.toEmbedding_apply, Equiv.coe_addRight, add_sub_cancel_right, add_comm y x]
  · intro j _ hj
    rw [phi_off, zero_mul]
    intro h
    exact hj (Finset.mem_map.2 ⟨j - y, h, sub_add_cancel j y⟩)

private lemma fTest_eq (ω : Site d → Bool) :
    fTest d K L ω = ((L : ℝ) ^ d)⁻¹ *
      ∑ x ∈ box d (K * L), phi d K L x * count (cube d L) (fun y => ω (y + x)) := by
  have hc : ∀ x : Site d, count (cube d L) (fun y => ω (y + x))
      = ∑ y ∈ cube d L, Sys.num (ω (y + x)) := fun x => rfl
  unfold fTest testWeight
  calc ∑ j ∈ box d ((K + 1) * L),
          (∑ y ∈ cube d L, phi d K L (j - y)) / (L : ℝ) ^ d * Sys.num (ω j)
      = ((L : ℝ) ^ d)⁻¹ * ∑ y ∈ cube d L,
          ∑ j ∈ box d ((K + 1) * L), phi d K L (j - y) * Sys.num (ω j) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, div_eq_inv_mul, mul_assoc]
    _ = ((L : ℝ) ^ d)⁻¹ * ∑ y ∈ cube d L,
          ∑ x ∈ box d (K * L), phi d K L x * Sys.num (ω (y + x)) := by
        rw [Finset.sum_congr rfl fun y hy => sum_translate ω hy]
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [hc, Finset.mul_sum]

/-! ### Variances -/

/-- The triangle inequality for the standard deviation, with nonnegative weights. -/
private lemma variance_comb_le {Ω ι : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (a : ι → ℝ) (X : ι → Ω → ℝ) (v : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hv : ∀ i ∈ s, variance (X i) μ ≤ v) :
    variance (fun ω => ∑ i ∈ s, a i * X i ω) μ ≤ (∑ i ∈ s, a i) ^ 2 * v := by
  rw [variance_fun_sum' fun i hi => (hX i hi).const_mul (a i), sq, Finset.sum_mul_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha i hi) (ha j hj))
  have h0 := variance_nonneg (X i - X j) μ
  rw [variance_sub (hX i hi) (hX j hj)] at h0
  have h1 := hv i hi
  have h2 := hv j hj
  linarith

private lemma measurable_count (B : Finset (Site d)) : Measurable (count B) := by
  unfold count
  refine Finset.measurable_sum _ fun x _ => ?_
  exact (measurable_of_finite fun b : Bool => if b then (1 : ℝ) else 0).comp (measurable_pi_apply x)

private lemma memLp_count (μ : Measure (Site d → Bool)) [IsProbabilityMeasure μ]
    (B : Finset (Site d)) (x : Site d) : MemLp (fun ω => count B (fun y => ω (y + x))) 2 μ := by
  have hm : Measurable fun ω : Site d → Bool => fun y => ω (y + x) :=
    Measurable.of_eval fun y => measurable_pi_apply (y + x)
  refine MemLp.of_bound ((measurable_count B).comp hm).aestronglyMeasurable (B.card : ℝ)
    (ae_of_all _ fun ω => ?_)
  unfold count
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num)]
  refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split <;> norm_num).trans ?_
  simp

/-- `W2`: the variance of the test is at most a constant times that of the count in the cube. -/
theorem PieceCubes_holds : PieceCubes := by
  intro _ d _ hd lam _ K hK
  obtain ⟨C, hC, hG⟩ := GreenBasic_holds d (by omega)
  refine ⟨(9 * C * (K : ℝ) ^ 2) ^ 2 + 1, by positivity, fun μ hμ L hL => ?_⟩
  obtain ⟨hprob, hinv, -⟩ := hμ
  have hK1 : 1 ≤ K := by omega
  obtain ⟨hpot, hg⟩ := hG (2 * (K * L) + 1) (by omega) _ _ (box_subset_shift (d := d) (K * L))
  obtain ⟨hphi, hmass⟩ := phi_mass hC.le hK1 (by omega) hpot fun i j => (hg i j).1
  set v := variance (count (cube d L)) μ with hv
  have htr : ∀ x : Site d, variance (fun ω => count (cube d L) (fun y => ω (y + x))) μ = v := by
    intro x
    have hm : Measurable fun ω : Site d → Bool => fun y => ω (y + x) :=
      Measurable.of_eval fun y => measurable_pi_apply (y + x)
    have h := variance_map (μ := μ) (X := count (cube d L))
      (measurable_count _).aemeasurable hm.aemeasurable
    rw [hinv x] at h
    exact h.symm
  have h := variance_comb_le (μ := μ) (box d (K * L)) (phi d K L)
    (fun x ω => count (cube d L) (fun y => ω (y + x))) v (fun x _ => hphi x)
    (fun x _ => memLp_count μ _ x) (fun x _ => (htr x).le)
  have e : fTest d K L = fun ω => ((L : ℝ) ^ d)⁻¹ *
      ∑ x ∈ box d (K * L), phi d K L x * count (cube d L) (fun y => ω (y + x)) :=
    funext fTest_eq
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hsum0 : 0 ≤ ∑ x ∈ box d (K * L), phi d K L x := Finset.sum_nonneg fun x _ => hphi x
  rw [e, variance_const_mul]
  calc (((L : ℝ) ^ d)⁻¹) ^ 2 * variance (fun ω =>
          ∑ x ∈ box d (K * L), phi d K L x * count (cube d L) (fun y => ω (y + x))) μ
      ≤ (((L : ℝ) ^ d)⁻¹) ^ 2 * ((9 * C * (K : ℝ) ^ 2 * (L : ℝ) ^ d) ^ 2 * v) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg _)
        gcongr
    _ = (9 * C * (K : ℝ) ^ 2) ^ 2 * v := by field_simp
    _ ≤ ((9 * C * (K : ℝ) ^ 2) ^ 2 + 1) * v := by gcongr; linarith

end ArwLower
