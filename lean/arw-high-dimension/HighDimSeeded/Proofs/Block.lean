/-
Step 4 of the steering lemma: in one block of `q` steps the walk advances by `α √(q/d)` in a
given direction and stays within `A √(q/d)` of its start, with probability at least `p₁`.
-/
import HighDimSeeded.Proofs.Moment

set_option autoImplicit false

namespace ArwHighDim.Seeded

open Moment in
set_option maxHeartbeats 400000 in
theorem BlockStmt_holds : BlockStmt := by
  intro moment h C₁ hh hC
  obtain ⟨A₂, A₄, hA₂, hA₄, hmom⟩ := moment h C₁ hh hC
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set α₁ : ℝ := 1 / (128 * Real.sqrt A₄) with hα₁
  have hsA : 0 < Real.sqrt A₄ := Real.sqrt_pos.2 hA₄
  have hα : 0 < α₁ := by rw [hα₁]; positivity
  refine ⟨α₁ / 2, α₁ ^ 2 / 6, 12 / α₁ + 16 * h,
    max (max (2 * Real.sqrt A₂) (16 * h / α₁)) 1, by positivity, by positivity, by positivity,
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro S _ _ _ T ξ ϖ d H q hq θ hθ s
  set ρ : ℝ := Real.sqrt (q / d) with hρ
  have hρ1 : 1 ≤ ρ := le_trans (le_max_right _ _) hq
  have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ1
  have hρ16 : 16 * h ≤ α₁ * ρ := by
    have : 16 * h / α₁ ≤ ρ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hq
    rw [div_le_iff₀ hα] at this
    linarith
  have hsq : ρ ^ 2 = q / d := Real.sq_sqrt (by positivity)
  have hqd : 4 * A₂ ≤ (q : ℝ) / d := by
    have : 2 * Real.sqrt A₂ ≤ ρ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hq
    have h2 := pow_le_pow_left₀ (by positivity) this 2
    rw [mul_pow, Real.sq_sqrt hA₂.le, hsq] at h2
    linarith
  clear_value α₁ ρ
  -- the walk as an expectation
  set E : (S → ℤ × ℤ → ℝ) → ℝ := fun Φ => (Qop T ξ ^ q) Φ s 0 with hE
  have Eadd : ∀ Φ Ψ, E (Φ + Ψ) = E Φ + E Ψ := fun Φ Ψ => by simp [hE]
  have Esmul : ∀ (c : ℝ) Φ, E (c • Φ) = c * E Φ := fun c Φ => by simp [hE]
  have Emono : ∀ Φ Ψ : S → ℤ × ℤ → ℝ, (∀ t y, Φ t y ≤ Ψ t y) → E Φ ≤ E Ψ :=
    fun Φ Ψ hle => Q_mono H.1 ξ hle q s 0
  have hconst : ∀ (c : ℝ) (k : ℕ) (t : S) (y : ℤ × ℤ),
      (Qop T ξ ^ k) (fun _ _ => c) t y = c := by
    intro c k t y
    rw [Q_state ξ (fun _ => c)]
    exact le_antisymm (pow_le H.1 H.2.1 _ _ (fun _ => le_rfl) _ _)
      (le_pow H.1 H.2.1 _ _ (fun _ => le_rfl) _ _)
  have Econst : ∀ c : ℝ, E (fun _ _ => c) = c := fun c => hconst c q s 0
  set M := mart T ξ θ s with hM
  obtain ⟨m1, m2lo, m2hi, m4⟩ := hmom S T ξ ϖ d H q hqd θ hθ s
  have e1 : E M = 0 := (walkE_eq ξ _ q s 0).symm.trans m1
  have e2lo : ρ ^ 2 / 4 ≤ E (fun t y => M t y ^ 2) := by
    rw [hsq]; exact m2lo.trans_eq (walkE_eq ξ _ q s 0)
  have e2hi : E (fun t y => M t y ^ 2) ≤ 3 * ρ ^ 2 := by
    rw [hsq]; exact (walkE_eq ξ _ q s 0).symm.trans_le m2hi
  have e4 : E (fun t y => M t y ^ 4) ≤ A₄ * (ρ ^ 2) ^ 2 := by
    rw [hsq]; exact (walkE_eq ξ _ q s 0).symm.trans_le m4
  clear_value E M
  -- the first absolute moment
  have eabs : 4 * α₁ * ρ ≤ E (fun t y => |M t y|) := by
    set l : ℝ := 3 * Real.sqrt A₄ * ρ with hl
    have hl0 : 0 < l := by positivity
    have hl2 : l ^ 2 = 9 * A₄ * ρ ^ 2 := by
      rw [hl, mul_pow, mul_pow, Real.sq_sqrt hA₄.le]; ring
    have hpt : ∀ t y, M t y ^ 2
        ≤ (l • (fun t y => |M t y|) + (1 / l ^ 2) • (fun t y => M t y ^ 4) :
          S → ℤ × ℤ → ℝ) t y := by
      intro t y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases le_total |M t y| l with hc | hc
      · have : M t y ^ 2 ≤ l * |M t y| := by
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        have h4 : 0 ≤ 1 / l ^ 2 * M t y ^ 4 := by positivity
        linarith
      · have : M t y ^ 2 ≤ 1 / l ^ 2 * M t y ^ 4 := by
          rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ hl0.le hc 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (M t y)]
        have h4 : 0 ≤ l * |M t y| := by positivity
        linarith
    have := Emono _ _ hpt
    rw [Eadd, Esmul, Esmul] at this
    have h4 : 1 / l ^ 2 * E (fun t y => M t y ^ 4) ≤ ρ ^ 2 / 9 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), hl2]
      exact e4.trans_eq (by ring)
    have h5 : 5 * ρ ^ 2 / 36 ≤ l * E (fun t y => |M t y|) := by linarith
    have h6 : l * (4 * α₁ * ρ) ≤ 5 * ρ ^ 2 / 36 := by
      have : l * (4 * α₁ * ρ) = 3 * ρ ^ 2 / 32 := by
        rw [hl, hα₁]; field_simp; ring
      rw [this]
      nlinarith [sq_nonneg ρ]
    exact le_of_mul_le_mul_left (h6.trans h5) hl0
  -- the walk ends high with probability at least `α₁² / 3`
  set I : S → ℤ × ℤ → ℝ := fun t y => if α₁ * ρ ≤ M t y then 1 else 0 with hI
  have hprob : α₁ ^ 2 / 3 ≤ E I := by
    have hpos : E ((1 / 2 : ℝ) • (fun t y => |M t y|) + (1 / 2 : ℝ) • M)
        ≤ E ((fun _ _ => α₁ * ρ) + (fun t y => M t y * I t y)) := by
      refine Emono _ _ fun t y => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hI]
      have ha : 0 ≤ α₁ * ρ := by positivity
      split_ifs with hc
      · rw [abs_of_nonneg (ha.trans hc)]; linarith
      · rcases abs_cases (M t y) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith [not_le.1 hc]
    rw [Eadd, Eadd, Esmul, Esmul, Econst, e1] at hpos
    have hmi : α₁ * ρ ≤ E (fun t y => M t y * I t y) := by linarith
    have hcs : E (fun t y => M t y * I t y)
        ≤ E ((α₁ / (6 * ρ)) • (fun t y => M t y ^ 2) + (3 * ρ / (2 * α₁)) • I) := by
      refine Emono _ _ fun t y => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hI2 : I t y * I t y = I t y := by simp only [hI]; split_ifs <;> norm_num
      have key : α₁ / (6 * ρ) * M t y ^ 2 + 3 * ρ / (2 * α₁) * I t y - M t y * I t y
          = α₁ / (6 * ρ) * (M t y - 3 * ρ / α₁ * I t y) ^ 2 := by
        have : α₁ / (6 * ρ) * (M t y - 3 * ρ / α₁ * I t y) ^ 2
            = α₁ / (6 * ρ) * M t y ^ 2 - M t y * I t y
              + 3 * ρ / (2 * α₁) * (I t y * I t y) := by field_simp; ring
        rw [this, hI2]; ring
      have : 0 ≤ α₁ / (6 * ρ) * (M t y - 3 * ρ / α₁ * I t y) ^ 2 := by positivity
      linarith
    rw [Eadd, Esmul, Esmul] at hcs
    have h2 : α₁ / (6 * ρ) * E (fun t y => M t y ^ 2) ≤ α₁ * ρ / 2 := by
      refine (mul_le_mul_of_nonneg_left e2hi (by positivity)).trans_eq ?_
      field_simp; ring
    have h3 : α₁ * ρ / 2 ≤ 3 * ρ / (2 * α₁) * E I := by linarith
    have h4 : 3 * ρ / (2 * α₁) * (α₁ ^ 2 / 3) = α₁ * ρ / 2 := by field_simp
    exact le_of_mul_le_mul_left (h4.trans_le h3) (by positivity)
  -- the two coordinate martingales and the maximal inequality
  set l : ℝ := 6 * ρ / α₁ with hl
  have hl0 : 0 < l := by rw [hl]; positivity
  clear_value l
  set N₁ := mart T ξ (1, 0) s with hN₁
  set N₂ := mart T ξ (0, 1) s with hN₂
  set R : S → ℤ × ℤ → ℝ :=
    (1 / l ^ 2) • ((fun t y => N₁ t y ^ 2) + (fun t y => N₂ t y ^ 2)) with hR
  have u1 : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have u2 : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  have hER : E R ≤ α₁ ^ 2 / 6 := by
    have b : ∀ e : ℝ × ℝ, e.1 ^ 2 + e.2 ^ 2 = 1 →
        E (fun t y => mart T ξ e s t y ^ 2) ≤ 3 * ρ ^ 2 := by
      intro e he
      rw [hsq, hE]
      exact (walkE_eq ξ _ q s 0).symm.trans_le (hmom S T ξ ϖ d H q hqd e he s).2.2.1
    rw [hR, Esmul, Eadd]
    refine (mul_le_mul_of_nonneg_left (add_le_add (b _ u1) (b _ u2)) (by positivity)).trans_eq ?_
    rw [hl]; field_simp; ring
  have hsub : ∀ (k : ℕ) (t : S) (y : ℤ × ℤ), R t y ≤ (Qop T ξ ^ k) R t y := by
    intro k t y
    have b : ∀ e : ℝ × ℝ, e.1 ^ 2 + e.2 ^ 2 = 1 →
        mart T ξ e s t y ^ 2 ≤ (Qop T ξ ^ k) (fun t y => mart T ξ e s t y ^ 2) t y := by
      intro e he
      rw [Q_sq H hh hC e he s k t y]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        le_pow H.1 H.2.1 _ 0 (bvar_nonneg H e) i t)
    rw [hR, map_smul, map_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (b _ u1) (b _ u2)) (by positivity)
  have hR0 : ∀ t y, 0 ≤ R t y := fun t y => by
    simp only [hR, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    positivity
  have hI1 : ∀ t y, I t y ≤ 1 := fun t y => by simp only [hI]; split_ifs <;> norm_num
  clear_value I R
  have hg : ∀ (e : ℝ × ℝ), e.1 ^ 2 + e.2 ^ 2 = 1 → ∀ t y,
      |mart T ξ e s t y - vdot e y| ≤ 8 * h := by
    intro e he t y
    have a := abs_le.1 (abs_corr_le H hh hC e he t)
    have b := abs_le.1 (abs_corr_le H hh hC e he s)
    unfold mart
    exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
  set G : ℤ × ℤ → Prop := fun x => nrm (x.1, x.2) ≤ (12 / α₁ + 16 * h) * ρ with hG
  set F : S → ℤ × ℤ → ℝ := fun _ x => if α₁ / 2 * ρ ≤ vdot θ x then 1 else 0 with hF
  have hout : ∀ t y, ¬ G y → 1 ≤ R t y := by
    intro t y hy
    have far : ∀ e : ℝ × ℝ, e.1 ^ 2 + e.2 ^ 2 = 1 → (12 / α₁ + 16 * h) * ρ < |vdot e y| →
        l ^ 2 ≤ mart T ξ e s t y ^ 2 := by
      intro e he hbig
      have h8 : (8 : ℝ) * h ≤ 16 * h * ρ := by nlinarith
      have hsplit : (12 / α₁ + 16 * h) * ρ = 2 * l + 16 * h * ρ := by rw [hl]; ring
      have hlow : l ≤ |mart T ξ e s t y| := by
        have := abs_sub_abs_le_abs_sub (vdot e y) (mart T ξ e s t y)
        rw [abs_sub_comm (vdot e y)] at this
        linarith [hg e he t y]
      have := pow_le_pow_left₀ hl0.le hlow 2
      rwa [sq_abs] at this
    have big : l ^ 2 ≤ N₁ t y ^ 2 + N₂ t y ^ 2 := by
      simp only [hG, nrm, max_le_iff, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · have := far (1, 0) u1 (by simpa [vdot] using hy)
        rw [← hN₁] at this
        linarith [sq_nonneg (N₂ t y)]
      · have := far (0, 1) u2 (by simpa [vdot] using hy)
        rw [← hN₂] at this
        linarith [sq_nonneg (N₁ t y)]
    simp only [hR, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact (one_div_mul_cancel (pow_pos hl0 2).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left big (one_div_nonneg.2 (sq_nonneg l)))
  have hmax : ∀ (k : ℕ) (t : S) (y : ℤ × ℤ),
      (Qop T ξ ^ k) I t y - (Qop T ξ ^ k) R t y ≤ walkE T ξ G F k t y := by
    intro k
    induction k with
    | zero =>
      intro t y
      simp only [pow_zero, Module.End.one_apply, walkE]
      split_ifs with hy
      · have : I t y ≤ F t y := by
          simp only [hI, hF]
          split_ifs with a b
          · exact le_rfl
          · exfalso
            have := (abs_le.1 (hg θ hθ t y)).2
            rw [← hM] at this
            exact b (by linarith)
          · norm_num
          · exact le_rfl
        linarith [hR0 t y]
      · linarith [hI1 t y, hout t y hy]
    | succ k ih =>
      intro t y
      simp only [walkE]
      split_ifs with hy
      · simp only [pow_succ', Module.End.mul_apply, Qop_apply, ← Finset.sum_sub_distrib,
          ← mul_sub]
        exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u _) (H.1 t u)
      · have a : (Qop T ξ ^ (k + 1)) I t y ≤ 1 :=
          (Q_mono H.1 ξ (Ψ := fun _ _ => 1) hI1 (k + 1) t y).trans_eq (hconst 1 _ t y)
        linarith [hout t y hy, hsub (k + 1) t y]
  have : E I - E R ≤ walkE T ξ G F q s 0 := by
    rw [hE]
    exact hmax q s 0
  linarith

end ArwHighDim.Seeded
