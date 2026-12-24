/-
The errors of one release step for a term with a centred bit (rule (1), lines 213-215 of the text),
and the two facts on `Z_{jx}` which both error rows use.
-/
import LongRange.StageBReleasePoly
import LongRange.StageBReleaseRoot
import LongRange.Release.ErrTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

namespace ErrCentredRow

theorem bigZ_nonneg_row : BigZNonneg :=
  fun _ _ _ _ _ _ _ hnet hp hlam hr D β j x => bigZ_nonneg hnet hp hlam hr D β j x

theorem bigZ_drop : BigZDrop := by
  intro hH lam hlam q
  have hs0 : 0 < lam / (1 + lam) := div_pos hlam (by linarith)
  have hs1 : lam / (1 + lam) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hinv : 1 ≤ (lam / (1 + lam))⁻¹ := (one_le_inv₀ hs0).2 hs1
  refine ⟨(lam / (1 + lam))⁻¹ ^ (q + 2 ^ (2 * q)), pow_pos (inv_pos.2 hs0) _, ?_⟩
  intro V _ _ P p r β hnet hp hr S j x hj hS
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hZ : 0 ≤ bigZ P p lam (2 * q) r β j ∅ x :=
    bigZ_nonneg hnet ⟨hp0.le, hp.2.le⟩ hlam hr _ β j x
  have h : bigZ P p lam (2 * q) r β j S x ≤
      (lam / (1 + lam))⁻¹ ^ (S.card + (2 ^ (2 * q) - 1)) * bigZ P p lam (2 * q) r β j ∅ x := by
    unfold bigZ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hH V P p lam (2 * q) j hnet.1 hnet.2.1 hp0 hp.2 hlam hnet.2.2.2 S hj x _)
      (patWeight_nonneg' hr a)
  have h2 := Nat.one_le_two_pow (n := 2 * q)
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv (by omega)) hZ)

theorem site_sum : SiteSum := by
  intro V _ _ g hg τ J X hJ hX
  have hf : ∀ j x : V, 0 ≤ if Has τ j ∧ Has τ x then g j x else 0 := fun j x => by
    split
    exacts [hg j x, le_rfl]
  calc ∑ j ∈ J, ∑ x ∈ X, g j x
      = ∑ j ∈ J, ∑ x ∈ X, if Has τ j ∧ Has τ x then g j x else 0 :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun x hx =>
          (ite_eq_left ⟨hJ j hj, hX x hx⟩).symm
    _ ≤ ∑ j ∈ J, ∑ x, if Has τ j ∧ Has τ x then g j x else 0 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_univ_sum_of_nonneg fun x => hf j x
    _ ≤ ∑ j, ∑ x, if Has τ j ∧ Has τ x then g j x else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => Finset.sum_nonneg fun x _ => hf j x

theorem err_centred : ErrCentred := by
  intro hI hO hH lam hlam q
  obtain ⟨K, hK, hrel⟩ := hO lam hlam q
  obtain ⟨c, hc, hdrop⟩ := bigZ_drop hH lam hlam q
  refine ⟨K * c, mul_pos hK hc, ?_⟩
  intro V _ _ P p r β hnet hp hr S F C hFS hSC hS hC hne
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hZ : ∀ j x : V, 0 ≤ bigZ P p lam (2 * q) r β j ∅ x :=
    fun j x => bigZ_nonneg hnet ⟨hp0.le, hp.2.le⟩ hlam hr _ β j x
  set N := StepOne.chain P p lam with hN
  set D := bigD N r β S F C with hD
  set φ : V → ℝ := fun j => relMean N r β S j (phiOne P (sOf lam) p r (2 * q) S F C j) with hφ
  have hCS : ∀ j ∈ C, j ∉ S := fun j hj hjS => Finset.disjoint_left.1 hSC hjS hj
  have hstep : ∑ τ' : Term V, step P (sOf lam) p r (2 * q) (S, F, C) τ' * dval N r β τ' =
      (C.card : ℝ)⁻¹ * ∑ j ∈ C, φ j := by
    have h1 : ∀ j ∈ C, φ j = ∑ τ' : Term V,
        put r S j (phiOne P (sOf lam) p r (2 * q) S F C j) τ' * dval N r β τ' := fun j hj =>
      hI V P p lam r β hnet hp0 hp.2 hlam hr S j (hCS j hj) _ fun x b =>
        phiRel_update P _ p r _ S F j _ x b hFS (hCS j hj)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    rw [step, ite_eq_right hne.ne_empty, stepOne, mul_assoc, Finset.sum_mul]
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  have herr : err P p lam r (2 * q) β (S, F, C) = (C.card : ℝ)⁻¹ * ∑ j ∈ C, (D - φ j) := by
    have hk : kept N r β (S, F, C) = 0 := ite_eq_right hne.ne_empty
    have hd : dval N r β (S, F, C) = D := rfl
    unfold err
    rw [← hN, hk, hd, hstep, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hcard, sub_zero]
  have hone : ∀ j ∈ C, |D - φ j| ≤ K * c * ∑ x ∈ F ∪ C, bigZ P p lam (2 * q) r β j ∅ x := by
    intro j hj
    have h := hrel V P p r β hnet hp hr S F C hFS hSC hS hC j hj
    rw [Finset.insert_eq_of_mem (Finset.mem_union_right F hj)] at h
    rw [mul_assoc, Finset.mul_sum (F ∪ C) _ c]
    exact h.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => hdrop V P p r β hnet hp hr S j x (hCS j hj) hS) hK.le)
  have hsites : ∑ j ∈ C, ∑ x ∈ F ∪ C, bigZ P p lam (2 * q) r β j ∅ x ≤
      ∑ j, ∑ x, if Has (S, F, C) j ∧ Has (S, F, C) x then bigZ P p lam (2 * q) r β j ∅ x
        else 0 := by
    refine site_sum V _ hZ (S, F, C) C (F ∪ C) (fun j hj => Or.inr (Or.inr hj)) fun x hx => ?_
    rcases Finset.mem_union.1 hx with h | h
    exacts [Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hinv : (C.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hne.card_pos)
  calc |err P p lam r (2 * q) β (S, F, C)|
      = (C.card : ℝ)⁻¹ * |∑ j ∈ C, (D - φ j)| := by
        rw [herr, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    _ ≤ |∑ j ∈ C, (D - φ j)| := mul_le_of_le_one_left (abs_nonneg _) hinv
    _ ≤ ∑ j ∈ C, K * c * ∑ x ∈ F ∪ C, bigZ P p lam (2 * q) r β j ∅ x :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hone)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsites (mul_pos hK hc).le

end ErrCentredRow

theorem ErrCentredPiece_holds : ErrCentredPiece :=
  ⟨ErrCentredRow.bigZ_nonneg_row, ErrCentredRow.bigZ_drop, ErrCentredRow.site_sum,
    ErrCentredRow.err_centred⟩

end Release
end StageB
end ArwLongrange
