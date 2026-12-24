/-
The operators of one segment, second part: the followed steps of a good path, the sum of the first
powers of `segOp`, and the bound on the path.
-/
import Threshold.SegmentExpand

open ArwMonotonicity

namespace ArwThreshold

open Segment

variable {b q : ℕ}

/-! ### The path -/

private lemma Fop_path {w : Fin q → Fin b × Bool} (hw : GoodSeg w) (g : Site b → ℝ) :
    (∀ i < q, Fop w g (pos w i) = g (pos w (i + 1))) ∧
      ∀ y, (∀ i < q, y ≠ pos w i) → Fop w g y = 0 := by
  classical
  refine ⟨fun i hi => ?_, fun y hy => ?_⟩
  · unfold Fop
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right]
      intro h
      rcases lt_or_gt_of_ne hji with h' | h'
      · exact hw.1 j i h' hi.le h.symm
      · exact hw.1 i j h' (Finset.mem_range.1 hj).le h
    · exact fun h => absurd (Finset.mem_range.2 hi) h
  · exact Finset.sum_eq_zero fun i hi => ite_eq_right (hy i (Finset.mem_range.1 hi))

/-! ### The sum of the first powers -/

private lemma triangle_le {N : ℕ} (T : ℕ → ℕ → ℝ) (hT : ∀ m k, 0 ≤ T m k) :
    ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range n, T m (n - 1 - m)
      ≤ ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (N + 1), T m k := by
  rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun m => Finset.Ico (m + 1) (N + 1))
    (fun n m => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_le_sum fun m _ => ?_
  have h : ∀ k, m + 1 + k - 1 - m = k := fun k => by omega
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun k _ _ => hT m k

private lemma segSum_le {a : ℝ} (ha : 0 ≤ a) (w : Fin q → Fin b × Bool) {g : Site b → ℝ}
    (hg : ∀ y, 0 ≤ g y) (ℓ : ℕ) (y : Site b) :
    segSum a w ℓ g y ≤ (∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g y)
      + ∑ m ∈ Finset.range (2 * ℓ), Pop^[m] (fun z => a * Fop w (segSum a w ℓ g) z) y := by
  have hpos := iterate_segOp_nonneg ha w hg
  have hF : ∀ k z, 0 ≤ a * Fop w ((segOp a w)^[k] g) z := by
    intro k z
    have h0 : Fop w 0 z = 0 := congrFun (map_zero (fopL w)) z
    exact mul_nonneg ha (h0 ▸ Fop_mono w (hpos k) z)
  have hT : ∀ m k, 0 ≤ Pop^[m] (fun z => a * Fop w ((segOp a w)^[k] g) z) y := by
    intro m k
    have h0 : Pop^[m] (0 : Site b → ℝ) y = 0 := by
      have := congrFun (map_zero ((popL : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ)) ^ m)) y
      rwa [Module.End.pow_apply, coe_popL] at this
    exact h0 ▸ iterate_Pop_mono (hF k) m y
  have hsum : ∀ m, Pop^[m] (fun z => a * Fop w (segSum a w ℓ g) z) y
      = ∑ k ∈ Finset.range (2 * ℓ + 1),
          Pop^[m] (fun z => a * Fop w ((segOp a w)^[k] g) z) y := by
    intro m
    have e : (fun z => a * Fop w (segSum a w ℓ g) z)
        = ∑ k ∈ Finset.range (2 * ℓ + 1), fun z => a * Fop w ((segOp a w)^[k] g) z := by
      have e' : segSum a w ℓ g = ∑ k ∈ Finset.range (2 * ℓ + 1), (segOp a w)^[k] g := by
        funext z
        rw [Finset.sum_apply]
        rfl
      have e'' : Fop w (segSum a w ℓ g)
          = ∑ k ∈ Finset.range (2 * ℓ + 1), Fop w ((segOp a w)^[k] g) := by
        rw [e']
        exact map_sum (fopL w) _ _
      funext z
      rw [e'', Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    have h := congrFun (map_sum ((popL : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ)) ^ m)
      (fun k z => a * Fop w ((segOp a w)^[k] g) z) (Finset.range (2 * ℓ + 1))) y
    simp only [Finset.sum_apply, Module.End.pow_apply, coe_popL] at h
    rw [e]
    exact h
  unfold segSum at hsum ⊢
  rw [Finset.sum_congr rfl fun n _ => first_step a w g n y, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  rw [Finset.sum_congr rfl fun m _ => hsum m]
  exact triangle_le (fun m k => Pop^[m] (fun z => a * Fop w ((segOp a w)^[k] g) z) y) hT

private lemma path_le {w : Fin q → Fin b × Bool} {ℓ : ℕ} {C0 h a : ℝ} {g : Site b → ℝ}
    (hw : GoodSeg w) (hS : ShortBounds C0 ℓ (vset w)) (hh : 1 ≤ h) (hC : 8 * h * C0 ≤ b)
    (ha : 0 ≤ a) (ha1 : a ≤ 1 - 1 / (4 * h)) (hg : ∀ y, 0 ≤ g y) (B : ℝ)
    (hB : ∀ i ≤ q, ∑ j ∈ Finset.Icc i q,
        a ^ (j - i) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g (pos w j) ≤ B)
    (i : ℕ) (hi : i ≤ q) : segSum a w ℓ g (pos w i) ≤ 2 * B := by
  classical
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range (q + 1))
    (fun i => segSum a w ℓ g (pos w i)) ⟨0, by simp⟩
  set M := segSum a w ℓ g (pos w i₀) with hM
  have hMmax : ∀ j ≤ q, segSum a w ℓ g (pos w j) ≤ M := fun j hj =>
    hmax j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ => iterate_segOp_nonneg ha w hg n _
  have hC0 : 0 ≤ C0 / b :=
    le_trans (Finset.sum_nonneg fun j _ => by unfold hit; positivity) (hS.1 0)
  have h4h : 0 < 4 * h := by linarith
  have ha' : a ≤ 1 := ha1.trans (by have := one_div_pos.2 h4h; linarith)
  have h4a : 4 * h * a + 1 ≤ 4 * h := by
    have := mul_le_mul_of_nonneg_left ha1 h4h.le
    rw [mul_sub, mul_one_div_cancel h4h.ne'] at this
    linarith
  set c := M * (C0 / b) with hc
  have hc0 : 0 ≤ c := mul_nonneg hM0 hC0
  have hFle : ∀ z, a * Fop w (segSum a w ℓ g) z ≤ M * (if z ∈ vset w then (1 : ℝ) else 0) := by
    intro z
    by_cases hz : ∃ j < q, z = pos w j
    · obtain ⟨j, hj, rfl⟩ := hz
      have hmem : pos w j ∈ vset w :=
        Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
      rw [(Fop_path hw _).1 j hj, ite_eq_left hmem, mul_one]
      have h1 := mul_le_mul_of_nonneg_left (hMmax (j + 1) hj) ha
      exact h1.trans (mul_le_of_le_one_left hM0 ha')
    · push Not at hz
      rw [(Fop_path hw _).2 z hz, mul_zero]
      positivity
  have hlater : ∀ y, ∑ m ∈ Finset.range (2 * ℓ - 1),
      Pop^[m + 1] (fun z => a * Fop w (segSum a w ℓ g) z) y ≤ c := by
    intro y
    have h1 : ∀ m, Pop^[m + 1] (fun z => a * Fop w (segSum a w ℓ g) z) y
        ≤ M * hit y (vset w) (m + 1) := by
      intro m
      refine (iterate_Pop_mono hFle (m + 1) y).trans_eq ?_
      have h2 := congrFun (map_smul ((popL : (Site b → ℝ) →ₗ[ℝ] (Site b → ℝ)) ^ (m + 1)) M
        (fun z => if z ∈ vset w then (1 : ℝ) else 0)) y
      simp only [Pi.smul_apply, smul_eq_mul, Module.End.pow_apply, coe_popL] at h2
      rw [← iterate_Pop_hit]
      exact h2
    refine (Finset.sum_le_sum fun m _ => h1 m).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hS.1 y)) hM0
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [add_comm 1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun j _ _ => by unfold hit; positivity
  have hrec : ∀ j ≤ q, segSum a w ℓ g (pos w j)
      ≤ (∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g (pos w j))
        + a * Fop w (segSum a w ℓ g) (pos w j) + c := by
    intro j _
    refine (segSum_le ha w hg ℓ (pos w j)).trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl ?_
    have hF0 : 0 ≤ a * Fop w (segSum a w ℓ g) (pos w j) := by
      refine mul_nonneg ha (Finset.sum_nonneg fun k _ => ?_)
      split
      · exact Finset.sum_nonneg fun n _ => iterate_segOp_nonneg ha w hg n _
      · exact le_rfl
    rcases Nat.eq_zero_or_pos (2 * ℓ) with h0 | h0
    · rw [h0, Finset.sum_range_zero]
      exact add_nonneg hF0 hc0
    · obtain ⟨N, hN⟩ : ∃ N, 2 * ℓ = N + 1 := ⟨2 * ℓ - 1, by omega⟩
      have h1 := hlater (pos w j)
      rw [show 2 * ℓ - 1 = N by omega] at h1
      rw [hN, Finset.sum_range_succ', Function.iterate_zero_apply, add_comm]
      exact add_le_add le_rfl h1
  have key : ∀ j ≤ q, segSum a w ℓ g (pos w j)
      ≤ (∑ k ∈ Finset.Icc j q,
          a ^ (k - j) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g (pos w k)) + 4 * h * c := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      have hF : Fop w (segSum a w ℓ g) (pos w q) = 0 :=
        (Fop_path hw _).2 _ fun k hk h => hw.1 k q hk le_rfl h.symm
      have h1 := hrec q le_rfl
      rw [hF, mul_zero, add_zero] at h1
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
      exact h1.trans (add_le_add le_rfl (le_mul_of_one_le_left hc0 (by linarith)))
    | of_succ j hj ih =>
      have h1 := hrec j hj.le
      rw [(Fop_path hw _).1 j hj] at h1
      have e : Finset.Icc j q = insert j (Finset.Icc (j + 1) q) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have e' : ∑ k ∈ Finset.Icc (j + 1) q,
            a ^ (k - j) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g (pos w k)
          = a * ∑ k ∈ Finset.Icc (j + 1) q,
            a ^ (k - (j + 1)) * ∑ r ∈ Finset.range (2 * ℓ + 1), Pop^[r] g (pos w k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have : k - j = k - (j + 1) + 1 := by
          have := (Finset.mem_Icc.1 hk).1
          omega
        rw [this, pow_succ']
        ring
      rw [e, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, e']
      have h2 := mul_le_mul_of_nonneg_left ih ha
      have h3 := mul_le_mul_of_nonneg_right h4a hc0
      nlinarith [h1, h2, h3]
  have hhalf : 4 * h * c ≤ M / 2 := by
    have h1 : 4 * h * (C0 / b) ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · have hb' : (0 : ℝ) < b := by exact_mod_cast hb
        rw [mul_div_assoc', div_le_iff₀ hb']
        linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hM0
    rw [hc]
    linarith [show 4 * h * (M * (C0 / b)) = M * (4 * h * (C0 / b)) by ring]
  have hi₀' : i₀ ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi₀)
  have h1 := (key i₀ hi₀').trans (add_le_add (hB i₀ hi₀') hhalf)
  have h2 := hMmax i hi
  linarith

theorem SegmentOpsPiece_holds : SegmentOpsPiece := by
  intro b q w
  refine ⟨fun S r y => iterate_Pop_hit S r y, fun a ha f g h y => segOp_mono ha w h y,
    fun a c f g => ?_, fun a g n y => first_step a w g n y, fun a g n y => last_step a w g n y,
    fun hw g => Fop_path hw g, fun a ha g hg ℓ y => segSum_le ha w hg ℓ y, ?_⟩
  · rw [← coe_segL, map_add, map_smul]
  · intro ℓ C0 h a g hw hS _ hh hC ha ha1 hg B hB i hi
    exact path_le hw hS hh hC ha ha1 hg B hB i hi

end ArwThreshold
