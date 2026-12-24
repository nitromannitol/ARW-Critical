/-
One release step on the classes of weights (line 215): a term covered by a tuple of labels is one of
at most `8 ^ n`, its step is bounded by rule (1) or by a visit, and the grown weights cover both.
-/
import LongRange.Release.StepDomAsmTools

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

/-- One release step on the classes of weights (line 215). -/
theorem StepDomAsmPiece_holds : StepDomAsmPiece := by
  intro hgraft hgrow hbound lam hlam q D n c hc
  obtain ⟨K, hK, hb⟩ := hbound lam hlam q D
  obtain ⟨-, -, hPad, hVisit⟩ := hgraft hgrow
  set M : ℝ := (1 + 2 * c) ^ (2 ^ D) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  set T := Fin n × Fin n × {k : Fin (2 ^ D) // k ≠ 0}
  set N : ℝ := (Fintype.card (Option T) : ℝ) with hN
  have hN1 : 1 ≤ N := Nat.one_le_cast.2 (Fintype.card_pos (α := Option T))
  set B0 : ℝ := 8 ^ n * (2 + K) with hB0
  have hB00 : 0 < B0 := by positivity
  refine ⟨N * B0 * M, by positivity, ?_⟩
  intro V _ _ _ P ε p r hker hε1 hp hr hrs a b e ha hb' he f hf hval
  obtain ⟨m, hm, hfm⟩ := hf
  have hP := hker.nonneg
  have hε : 0 ≤ ε := (hP 0 0).trans (hker.le 0 0)
  have hbd := hb V P p r hP hker.sum hker.shift hp hr
  set u : ℝ := |sOf lam - r| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu2 : u ≤ 2 * ε := by rwa [hu, abs_sub_comm]
  set W : Term V → Term V → ℝ := fun τ τ' => ∑ j ∈ sites τ, ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
    (open Classical in
      if (∃ y ∈ sites τ, Visits D (posY D j Y) y) ∧
          sites τ' ⊆ sites τ ∪ (Finset.range (2 ^ D)).image (posY D j Y) then 1 else 0) with hW
  set R : Term V → Term V → ℝ := fun τ τ' =>
    (if ∃ j ∈ τ.2.2, τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j) then u else 0) +
      K * W τ τ' with hR
  have hR0 : ∀ τ τ', 0 ≤ R τ τ' := by
    intro τ τ'
    refine add_nonneg (by split_ifs; exacts [hu0, le_rfl]) (mul_nonneg hK.le ?_)
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun Y _ =>
      mul_nonneg (stepDom_pathW hP D Y) (by split_ifs <;> norm_num)
  have key : ∀ τ', |∑ τ : Term V, f τ * step P (sOf lam) p r D τ τ'| ≤
      ∑ x : Fin n → V, m x *
        ∑ τ ∈ Finset.univ.filter (fun τ => sites τ ⊆ Finset.univ.image x), R τ τ' :=
    fun τ' => stepDom_triangle n m f _ _ (fun τ => hR0 τ τ') hfm
      fun τ h => hbd τ (hval τ h) τ'
  have hC0 : 0 ≤ N * B0 * M * ε := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hz : ∀ τ', ∑ τ : Term V, f τ * step P (sOf lam) p r D τ τ' = 0 := by
      intro τ'
      refine abs_nonpos_iff.1 ((key τ').trans_eq (Finset.sum_eq_zero fun x _ => ?_))
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ hτ => ?_)
      have : IsEmpty (Fin n) := by rw [h0]; infer_instance
      have hs : sites τ = ∅ := by
        have := (Finset.mem_filter.1 hτ).2
        rwa [Finset.univ_eq_empty, Finset.image_empty, Finset.subset_empty] at this
      have h3 : τ.2.2 = ∅ := by
        unfold sites at hs
        exact (Finset.union_eq_empty.1 hs).2
      simp [hR, hW, hs, h3]
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun i z => ?_, fun i k z w _ _ => ?_⟩, fun τ' => ?_⟩
    · rw [Finset.sum_const_zero]
      positivity
    · rw [Finset.sum_const_zero]
      have h1 := hP z w
      positivity
    · simp only [hz, abs_zero]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> exact le_rfl
  obtain ⟨w0, hw0, hw0m⟩ := hPad V P ε c hker hc n D m a b e ha hb' he hm ⟨0, hpos⟩
  have hV := fun t : T => hVisit V P ε c hker hc n D m a b e ha hb' he hm t.1 t.2.1 t.2.2.1 t.2.2.2
  choose w1 hw1 hw1F using hV
  set X : ℝ := a + b + ε ^ 2 * e with hX
  have hX0 : 0 ≤ X := by positivity
  set κ : ℝ := B0 * ε with hκ
  have hα : 8 ^ n * u ≤ κ := by
    rw [hκ, hB0, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hu2.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) hε
  have hβ : K * 8 ^ n * ε ≤ κ := by
    rw [hκ, hB0, mul_comm K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hε
  have hsc : ∀ (t : ℝ) (w : (Fin (n + 2 ^ D) → V) → ℝ), 0 ≤ t → t ≤ κ →
      Slots P a (M * X) e w → Slots P (κ * a) (κ * (M * X)) (κ * e) (fun y => t * w y) := by
    intro t w ht htk h
    refine slots_mono V P _ _ _ _ _ _ _ _ hP (slots_scale V P _ w _ _ _ t ht h)
      (mul_le_mul_of_nonneg_right htk ha)
      (mul_le_mul_of_nonneg_right htk (mul_nonneg (by linarith) hX0))
      (mul_le_mul_of_nonneg_right htk he)
  set w : Option T → (Fin (n + 2 ^ D) → V) → ℝ := fun o y =>
    o.elim (8 ^ n * u * w0 y) (fun t => K * 8 ^ n * ε * w1 t y) with hw
  have hws : ∀ o, Slots P (κ * a) (κ * (M * X)) (κ * e) (w o) := by
    rintro (_ | t)
    · exact hsc _ w0 (by positivity) hα hw0
    · exact hsc _ (w1 t) (by positivity) hβ (hw1 t)
  have hNκ : N * κ ≤ N * B0 * M * ε := by
    have h1 : N * κ * 1 ≤ N * κ * M := mul_le_mul_of_nonneg_left hM1 (by positivity)
    rw [mul_one] at h1
    exact h1.trans_eq (by rw [hκ]; ring)
  refine ⟨fun y => ∑ o, w o y, slots_mono V P _ _ _ _ _ _ _ _ hP
    (slots_sum V P _ (Option T) w _ _ _ hws) ?_ (le_of_eq (by rw [← hN, hκ]; ring)) ?_,
    fun τ' => ?_⟩
  · rw [← hN, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNκ ha
  · rw [← hN, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hNκ he
  set F : (Fin (n + 2 ^ D) → V) → ℝ := fun y =>
    if sites τ' ⊆ Finset.univ.image y then 1 else 0 with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => by simp only [hF]; split_ifs <;> norm_num
  set G : T → (Fin n → V) → ℝ := fun t x => ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
    (if posY D (x t.1) Y t.2.2.1 = x t.2.1
      then F (Fin.append x (fun l => posY D (x t.1) Y l)) else 0) with hG
  have hstep : ∀ x : Fin n → V,
      ∑ τ ∈ Finset.univ.filter (fun τ => sites τ ⊆ Finset.univ.image x), R τ τ' ≤
        8 ^ n * u * (if sites τ' ⊆ Finset.univ.image x then 1 else 0) +
          K * 8 ^ n * ∑ t : T, G t x := by
    intro x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc K]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hK.le)
    · refine (stepDom_first n x τ' u hu0).trans_eq ?_
      split_ifs <;> ring
    · refine (stepDom_second hP n D x τ').trans_eq ?_
      congr 1
      simp only [T, hG, hF, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_subtype (p := fun k => k ≠ 0) (Finset.univ.erase (0 : Fin (2 ^ D))) (by simp) _
  have hsum : ∀ y, ∑ o, w o y = 8 ^ n * u * w0 y + ∑ t : T, K * 8 ^ n * ε * w1 t y :=
    fun y => Fintype.sum_option _
  have hRHS : (∑ y : Fin (n + 2 ^ D) → V,
      if sites τ' ⊆ Finset.univ.image y then ∑ o, w o y else 0) =
      8 ^ n * u * ∑ y, w0 y * F y + K * 8 ^ n * ∑ t : T, ε * ∑ y, w1 t y * F y := by
    have h1 : ∀ y : Fin (n + 2 ^ D) → V,
        (if sites τ' ⊆ Finset.univ.image y then ∑ o, w o y else 0) =
          8 ^ n * u * (w0 y * F y) + ∑ t : T, K * 8 ^ n * (ε * (w1 t y * F y)) := by
      intro y
      have h2 : (if sites τ' ⊆ Finset.univ.image y then ∑ o, w o y else 0) =
          (∑ o, w o y) * F y := by
        simp only [hF, mul_ite, mul_one, mul_zero]
      rw [h2, hsum, add_mul, Finset.sum_mul, mul_assoc]
      exact congrArg _ (Finset.sum_congr rfl fun t _ => by ring)
    simp only [h1, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hRHS]
  refine (key τ').trans ((Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hstep x) (hm.nonneg x)).trans ?_)
  have h1 : ∑ x, m x * (8 ^ n * u * (if sites τ' ⊆ Finset.univ.image x then 1 else 0) +
      K * 8 ^ n * ∑ t : T, G t x) =
      8 ^ n * u * ∑ x, m x * (if sites τ' ⊆ Finset.univ.image x then 1 else 0) +
        K * 8 ^ n * ∑ t : T, ∑ x, m x * G t x := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset T)), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [h1]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hw1F t F hF0) (by positivity))
  exact stepDom_padded m w0 hw0.nonneg hw0m _

end Release
end StageB
end ArwLongrange
