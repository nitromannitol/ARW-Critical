/-
After the first release, the terms which release again are bounded by a weight in which a closed
path returns to the root (lines 217-221): `FirstDomPiece`. It uses the class of grown weights and
the law of the positions.
-/
import LongRange.Release.FirstDomClass
import LongRange.Release.ForestClassPiece
import LongRange.Release.LawChangePiece
import LongRange.StageBReleaseRoot

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- **The weight after the first release** (lines 217-221). -/
theorem FirstDomPiece_holds : FirstDomPiece := by
  intro hGrow hCyc hStep lam hlam D c hc
  have hForest : ForestClass := ForestClass_holds hGrow
  have hLaw : LawChange := LawChange_holds
  obtain ⟨K, hK0, hSB⟩ := hStep lam hlam 1 D
  obtain ⟨C0, hC0, hcl⟩ := retW_class hForest hCyc D c hc
  have hC0' : 0 < C0 := by linarith
  refine ⟨K * 2 ^ D * C0, by positivity, ?_⟩
  intro V _ _ _ P ε p r hK _ hp hr _
  have hcard : ((Finset.univ.erase (0 : Fin (2 ^ D))).card : ℝ) ≤ 2 ^ D := by
    have h := Finset.card_erase_le (s := Finset.univ) (a := (0 : Fin (2 ^ D)))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hscale : ∀ x : ℝ, 0 ≤ x →
      K * ((Finset.univ.erase (0 : Fin (2 ^ D))).card * x) ≤ K * 2 ^ D * x := fun x hx => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hx) hK0.le
  have hsum := slots_scale V P _ _ _ _ _ K hK0.le (slots_sum V P (2 ^ D)
    (Finset.univ.erase (0 : Fin (2 ^ D))) (fun k => retW P D k.1) _ _ _
    fun k => hcl V P ε hK k.1 (Finset.ne_of_mem_erase k.2))
  rw [Fintype.card_coe,
    show (fun x => K * ∑ k : Finset.univ.erase (0 : Fin (2 ^ D)), retW P D k.1 x)
      = fun x => K * ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), retW P D k x from
    funext fun x => congrArg (K * ·) (Finset.sum_coe_sort _ fun k => retW P D k x)] at hsum
  have hm : Slots P (K * 2 ^ D * C0 * ε ^ 2) (K * 2 ^ D * C0 * ε ^ 2) (K * 2 ^ D * C0)
      (fun z => K * ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), retW P D k z) :=
    slots_mono V P _ _ _ _ _ _ _ _ hK.nonneg hsum
      ((hscale _ (by positivity)).trans_eq (by ring))
      ((hscale _ (by positivity)).trans_eq (by ring)) (hscale _ hC0'.le)
  refine ⟨_, hm, fun τ => ?_⟩
  dsimp only
  split_ifs with hτ
  · rw [abs_zero]
    exact Finset.sum_nonneg fun x _ => by
      split_ifs
      exacts [hm.nonneg x, le_rfl]
  have hmu : mu P (sOf lam) p r D 1 τ = ∑ v : V, step P (sOf lam) p r D (∅, ∅, {v}) τ :=
    sum_mu_zero P (sOf lam) p r D (fun τ0 => step P (sOf lam) p r D τ0 τ)
  have hstep : ∀ v : V, |step P (sOf lam) p r D (∅, ∅, {v}) τ| ≤
      K * ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
        ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)),
          (if posY D v Y k = v ∧ sites τ ⊆ Finset.univ.image (fun l : Fin (2 ^ D) => posY D v Y l)
            then (1 : ℝ) else 0) := by
    intro v
    have hv : Valid 1 D ((∅, ∅, {v}) : Term V) := ⟨by simp, by simp, by simp, by simp⟩
    have h := hSB V P p r hK.nonneg hK.sum hK.shift hp hr _ hv τ
    have hsites : sites ((∅, ∅, {v}) : Term V) = {v} := by simp [sites]
    rw [ite_eq_right, zero_add, hsites, Finset.sum_singleton] at h
    · refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y _ =>
        mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => hK.nonneg _ _)) hK0.le)
      split_ifs with hh
      · obtain ⟨⟨y, hy, k, hk, hky⟩, hsub⟩ := hh
        rw [Finset.mem_singleton] at hy
        rw [Finset.mem_Ico] at hk
        have hk0 : (⟨k, hk.2⟩ : Fin (2 ^ D)) ∈ Finset.univ.erase 0 :=
          Finset.mem_erase.2 ⟨fun h => by
            have := congrArg Fin.val h
            simp at this
            omega, Finset.mem_univ _⟩
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => by split_ifs <;> norm_num) hk0)
        split_ifs with hc
        · exact le_rfl
        refine absurd ⟨hky.trans hy, fun w hw => ?_⟩ hc
        rcases Finset.mem_union.1 (hsub hw) with h | h
        · rw [Finset.mem_singleton] at h
          exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, by
            rw [h, Fin.val_zero, posY, heapPos.eq_1]⟩
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
          exact Finset.mem_image.2 ⟨⟨l, Finset.mem_range.1 hl⟩, Finset.mem_univ _, rfl⟩
      · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    · rintro ⟨j, hj, hτ'⟩
      rw [Finset.mem_singleton] at hj
      subst hj
      exact hτ ⟨j, by rw [hτ']; simp⟩
  have hlaw : ∀ v : V, ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
        ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)),
          (if posY D v Y k = v ∧ sites τ ⊆ Finset.univ.image (fun l : Fin (2 ^ D) => posY D v Y l)
            then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), ∑ z : Fin (2 ^ D) → V,
        (if z 0 = v then ∏ l ∈ Finset.univ.erase 0, P (z (halfAddr l)) (z l) else 0) *
          (if z k = v ∧ sites τ ⊆ Finset.univ.image z then (1 : ℝ) else 0) := by
    intro v
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => hLaw V P D v hK.shift hK.sum
      (fun z => if z k = v ∧ sites τ ⊆ Finset.univ.image z then (1 : ℝ) else 0)
  have hk : ∀ k : Fin (2 ^ D), ∑ v : V, ∑ z : Fin (2 ^ D) → V,
        (if z 0 = v then ∏ l ∈ Finset.univ.erase 0, P (z (halfAddr l)) (z l) else 0) *
          (if z k = v ∧ sites τ ⊆ Finset.univ.image z then (1 : ℝ) else 0) =
      ∑ z : Fin (2 ^ D) → V, if sites τ ⊆ Finset.univ.image z then retW P D k z else 0 := by
    intro k
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (z 0)]
    · unfold retW
      by_cases h1 : z k = z 0 <;> by_cases h2 : sites τ ⊆ Finset.univ.image z <;> simp [h1, h2]
    · intro v _ hv
      rw [ite_eq_right (Ne.symm hv), zero_mul]
    · simp
  refine (le_of_eq (congrArg abs hmu)).trans ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun v _ => hstep v).trans_eq ?_))
  simp only [hlaw]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hk]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

end Release
end StageB
end ArwLongrange
