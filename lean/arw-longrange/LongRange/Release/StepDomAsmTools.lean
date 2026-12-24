/-
Facts for one release step on the classes of weights (line 215): a sum covered by a weight is
bounded tuple by tuple, the two rules over the covered terms, and the weight after new labels.
-/
import LongRange.StageBReleaseStep
import LongRange.Release.SlotTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A sum against `f`, which is covered by the weight `m`, is bounded tuple by tuple. -/
lemma stepDom_triangle (n : ℕ) (m : (Fin n → V) → ℝ) (f g B : Term V → ℝ)
    (hB : ∀ τ, 0 ≤ B τ)
    (hf : ∀ τ, |f τ| ≤ ∑ x : Fin n → V, if sites τ ⊆ Finset.univ.image x then m x else 0)
    (hg : ∀ τ, f τ ≠ 0 → |g τ| ≤ B τ) :
    |∑ τ, f τ * g τ| ≤ ∑ x : Fin n → V, m x *
      ∑ τ ∈ Finset.univ.filter (fun τ => sites τ ⊆ Finset.univ.image x), B τ := by
  have h : ∀ τ, |f τ * g τ| ≤
      ∑ x : Fin n → V, if sites τ ⊆ Finset.univ.image x then m x * B τ else 0 := by
    intro τ
    rw [abs_mul]
    have h1 : |f τ| * |g τ| ≤ |f τ| * B τ := by
      by_cases h0 : f τ = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hg τ h0) (abs_nonneg _)
    refine h1.trans ((mul_le_mul_of_nonneg_right (hf τ) (hB τ)).trans_eq ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [ite_mul, zero_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun τ _ => h τ).trans_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.sum_filter]

/-- Rule (1) over the covered terms: the new term has the sites of the old one. -/
lemma stepDom_first (n : ℕ) (x : Fin n → V) (τ' : Term V) (u : ℝ) (hu : 0 ≤ u) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Term V => sites τ ⊆ Finset.univ.image x),
        (if ∃ j ∈ τ.2.2, τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j) then u else 0) ≤
      8 ^ n * (if sites τ' ⊆ Finset.univ.image x then u else 0) := by
  have h0 : 0 ≤ (if sites τ' ⊆ Finset.univ.image x then u else 0) := by
    split_ifs
    exacts [hu, le_rfl]
  refine (Finset.sum_le_card_nsmul _ _ (if sites τ' ⊆ Finset.univ.image x then u else 0)
    fun τ hτ => ?_).trans ?_
  · by_cases h : ∃ j ∈ τ.2.2, τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j)
    · have hs : sites τ' ⊆ Finset.univ.image x := by
        obtain ⟨j, hj, rfl⟩ := h
        refine Finset.Subset.trans (fun y hy => ?_) (Finset.mem_filter.1 hτ).2
        simp only [sites, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at hy ⊢
        rcases hy with ((rfl | hy) | (rfl | hy)) | ⟨-, hy⟩ <;> tauto
      rw [ite_eq_left h, ite_eq_left hs]
    · rw [ite_eq_right h]
      exact h0
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_terms_covered V n x) h0

variable [AddCommGroup V]

omit [Fintype V] [DecidableEq V] in
lemma stepDom_pathW {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (D : ℕ)
    (Y : Fin (2 ^ D) → V) : 0 ≤ pathW P D Y :=
  Finset.prod_nonneg fun _ _ => hP _ _

open Classical in
/-- The visits over the covered terms: the released site is at a label `i`, and some address
lands on a label `i'`. -/
lemma stepDom_second {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (n D : ℕ) (x : Fin n → V)
    (τ' : Term V) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Term V => sites τ ⊆ Finset.univ.image x),
      ∑ j ∈ sites τ, ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
        (if (∃ y ∈ sites τ, Visits D (posY D j Y) y) ∧
            sites τ' ⊆ sites τ ∪ (Finset.range (2 ^ D)).image (posY D j Y) then (1 : ℝ) else 0) ≤
    8 ^ n * ∑ i : Fin n, ∑ i' : Fin n, ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)),
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
        (if posY D (x i) Y k = x i' then
          (if sites τ' ⊆ Finset.univ.image (Fin.append x (fun l : Fin (2 ^ D) => posY D (x i) Y l))
            then 1 else 0) else 0) := by
  set G : Fin n → Fin n → Fin (2 ^ D) → (Fin (2 ^ D) → V) → ℝ := fun i i' k Y => pathW P D Y *
    (if posY D (x i) Y k = x i' then
      (if sites τ' ⊆ Finset.univ.image (Fin.append x (fun l : Fin (2 ^ D) => posY D (x i) Y l))
        then 1 else 0) else 0) with hG
  have hG0 : ∀ i i' k Y, 0 ≤ G i i' k Y := by
    intro i i' k Y
    refine mul_nonneg (stepDom_pathW hP D Y) ?_
    split_ifs <;> norm_num
  set S : ℝ := ∑ i, ∑ i', ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), ∑ Y, G i i' k Y with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hG0 _ _ _ _
  refine (Finset.sum_le_card_nsmul _ _ S fun τ hτ => ?_).trans ?_
  swap
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_terms_covered V n x) hS0
  have hsub := (Finset.mem_filter.1 hτ).2
  set H : V → ℝ := fun j => ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
    (if (∃ y ∈ sites τ, Visits D (posY D j Y) y) ∧
      sites τ' ⊆ sites τ ∪ (Finset.range (2 ^ D)).image (posY D j Y) then (1 : ℝ) else 0) with hH
  have hH0 : ∀ j, 0 ≤ H j := fun j => Finset.sum_nonneg fun Y _ =>
    mul_nonneg (stepDom_pathW hP D Y) (by split_ifs <;> norm_num)
  have hcov : ∑ j ∈ sites τ, H j ≤ ∑ i, H (x i) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hH0 j).trans
      (Finset.sum_image_le_of_nonneg fun j _ => hH0 j)
  refine hcov.trans (Finset.sum_le_sum fun i _ => ?_)
  have hswap : ∑ i', ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), ∑ Y, G i i' k Y =
      ∑ Y, ∑ i', ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), G i i' k Y := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 ^ D) → V)))]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hR0 : 0 ≤ ∑ i', ∑ k ∈ Finset.univ.erase (0 : Fin (2 ^ D)), G i i' k Y :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hG0 _ _ _ _
  by_cases h : (∃ y ∈ sites τ, Visits D (posY D (x i) Y) y) ∧
      sites τ' ⊆ sites τ ∪ (Finset.range (2 ^ D)).image (posY D (x i) Y)
  swap
  · rw [ite_eq_right h, mul_zero]
    exact hR0
  obtain ⟨⟨y, hy, k, hk, hky⟩, hs⟩ := h
  obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 (hsub hy)
  rw [Finset.mem_Ico] at hk
  have hall : sites τ' ⊆
      Finset.univ.image (Fin.append x (fun l : Fin (2 ^ D) => posY D (x i) Y l)) := by
    intro z hz
    rcases Finset.mem_union.1 (hs hz) with hz | hz
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (hsub hz)
      exact Finset.mem_image.2 ⟨Fin.castAdd _ a, Finset.mem_univ _, by rw [Fin.append_left, ha]⟩
    · obtain ⟨l, hl, hlz⟩ := Finset.mem_image.1 hz
      exact Finset.mem_image.2 ⟨Fin.natAdd n ⟨l, Finset.mem_range.1 hl⟩, Finset.mem_univ _,
        by rw [Fin.append_right]; exact hlz⟩
  have hk0 : (⟨k, hk.2⟩ : Fin (2 ^ D)) ≠ 0 := by
    intro h0
    have := congrArg Fin.val h0
    simp at this
    omega
  have h1 : G i i' ⟨k, hk.2⟩ Y = pathW P D Y * 1 := by
    simp only [hG]
    rw [ite_eq_left (show posY D (x i) Y k = x i' from hky.trans hi'.symm), ite_eq_left hall]
  refine (mul_le_mul_of_nonneg_left (c := (1 : ℝ)) (by split_ifs <;> norm_num)
    (stepDom_pathW hP D Y)).trans ?_
  rw [← h1]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun _ _ => hG0 _ a _ _)
    (Finset.mem_univ i'))
  exact Finset.single_le_sum (fun a _ => hG0 i i' a Y)
    (Finset.mem_erase.2 ⟨hk0, Finset.mem_univ _⟩)

omit [AddCommGroup V] in
/-- The weight of label tuples is covered after `2 ^ D` further labels carry it. -/
lemma stepDom_padded {n N : ℕ} (m : (Fin n → V) → ℝ) (w : (Fin (n + N) → V) → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hm : ∀ x : Fin n → V, ∑ z : Fin N → V, w (Fin.append x z) = m x)
    (A : Finset V) :
    ∑ x : Fin n → V, m x * (if A ⊆ Finset.univ.image x then 1 else 0) ≤
      ∑ y : Fin (n + N) → V, w y * (if A ⊆ Finset.univ.image y then 1 else 0) := by
  rw [← (Fin.appendEquiv n N).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← hm x, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hw _)
  change _ ≤ if A ⊆ Finset.univ.image (Fin.append x z) then (1 : ℝ) else 0
  by_cases h : A ⊆ Finset.univ.image x
  · have h' : A ⊆ Finset.univ.image (Fin.append x z) := fun a ha => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h ha)
      exact Finset.mem_image.2 ⟨Fin.castAdd _ i, Finset.mem_univ _, by rw [Fin.append_left, hi]⟩
    rw [ite_eq_left h, ite_eq_left h']
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end Release
end StageB
end ArwLongrange
