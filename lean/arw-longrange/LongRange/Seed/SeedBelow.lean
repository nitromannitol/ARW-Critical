/-
A small multiple of the eigenvector `V_*` stays below the monotone iteration from `1`, and so below
`q₀`.

Text: line 154.
-/
import LongRange.StageBSeedParts
import LongRange.Tree.Fresh
import LongRange.Tree.RealOps

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ}

lemma rowSum_summable {l f : TState G h → ℝ} {B : ℝ} (hl : Summable l)
    (hl0 : ∀ t, 0 ≤ l t) (hf0 : ∀ t, 0 ≤ f t) (hf : ∀ t, f t ≤ B) :
    Summable fun t => l t * f t :=
  have _ := ‹AddCommGroup G›
  have _ := ‹DecidableEq G›
  Summable.of_nonneg_of_le (fun t => mul_nonneg (hl0 t) (hf0 t))
    (fun t => mul_le_mul_of_nonneg_left (hf t) (hl0 t)) (hl.mul_right B)

/-- A small multiple of the eigenvector stays below `q₀`. -/
lemma seed_below (ord : OrderPiece) (hh : 1 ≤ h) {P : G → ℝ} {δ s r p γ c BV : ℝ}
    (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {V : TState G h → ℝ} (hV0 : ∀ t, 0 ≤ V t)
    (hVB : ∀ t, V t ≤ BV) (hVz : ∀ t : TState G h, frontier t = 0 → V t = 0)
    (hVlow : ∀ t : TState G h, frontier t ≠ 0 → 1 / 2 ≤ V t)
    (hlin : ∀ t, meanOp P s r p (fun x => c * V x) t = c * (γ * V t))
    (hc : 0 ≤ c) (hcB : c * BV ≤ 1) (hg : 0 ≤ γ - 1)
    (hsmall : 4320 ^ (2 ^ h) * (c * BV) ^ 2 ≤ c * (γ - 1) / 2) (t : TState G h) :
    c * V t ≤ qz P s r p 0 t ∧ qz P s r p 0 t ≤ 1 := by
  have hf0 : ∀ t, 0 ≤ c * V t := fun t => mul_nonneg hc (hV0 t)
  have hf1 : ∀ t, c * V t ≤ 1 := fun t => (mul_le_mul_of_nonneg_left (hVB t) hc).trans hcB
  have hmono := fun g (hfg : ∀ t, c * V t ≤ g t) (hg1 : ∀ t, g t ≤ 1) =>
    (ord h hh G P δ hP s hs r hr p hp (fun x => c * V x) g hf0 hfg hg1).1
  have hsub : ∀ t, c * V t
      ≤ meanOp P s r p (fun x => c * V x) t
        - pairOp P s r p (fun x => c * V x) (fun x => c * V x) t := by
    intro t
    by_cases hW : frontier t = 0
    · rw [hVz t hW, mul_zero]
      exact (hmono _ (fun _ => le_rfl) hf1 t).1
    have hpair : pairOp P s r p (fun x => c * V x) (fun x => c * V x) t
        ≤ 4320 ^ (2 ^ h) * (c * BV) ^ 2 := by
      have H : Small s r p := by
        refine ⟨hs, ?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le]
        · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
      have key := norm_visits hP H (List.range' (2 ^ h) (2 ^ h))
        (g := fun T => if ((T 1).kids : ℕ) = 2 then
          (c * V (childState h T 0)) * (c * V (childState h T 1)) else 0)
        (B := (c * BV) ^ 2) (fun T => by
          have hb : ∀ x, c * V x ≤ c * BV := fun x => mul_le_mul_of_nonneg_left (hVB x) hc
          split_ifs
          · rw [Real.norm_of_nonneg (mul_nonneg (hf0 _) (hf0 _)), sq]
            exact mul_le_mul (hb _) (hb _) (hf0 _) ((hf0 (childState h T 0)).trans (hb _))
          · rw [norm_zero]
            positivity) t.tree
      rw [List.length_range'] at key
      exact (le_abs_self _).trans key
    have h1 := mul_le_mul_of_nonneg_left (hVlow t hW) (mul_nonneg hc hg)
    rw [hlin]
    linear_combination h1 + hpair + hsmall
  have hit : ∀ n t, c * V t ≤ (stepZ P s r p 0)^[n] (fun _ => (1 : ℝ)) t ∧
      (stepZ P s r p 0)^[n] (fun _ => (1 : ℝ)) t ≤ 1 := by
    intro n
    induction n with
    | zero => exact fun t => ⟨hf1 t, le_rfl⟩
    | succ n ih =>
      intro t
      set g := (stepZ P s r p 0)^[n] (fun _ => (1 : ℝ)) with hgdef
      have hstep : (stepZ P s r p 0)^[n + 1] (fun _ => (1 : ℝ)) t
          = meanOp P s r p g t - pairOp P s r p g g t := by
        rw [Function.iterate_succ_apply', ← hgdef]
        simp [stepZ]
      have := hmono g (fun t => (ih t).1) (fun t => (ih t).2) t
      rw [hstep]
      exact ⟨(hsub t).trans this.2.1, this.2.2⟩
  rw [qz, ite_eq_left rfl]
  exact ⟨le_ciInf fun n => (hit n t).1,
    ciInf_le ⟨c * V t, Set.forall_mem_range.2 fun n => (hit n t).1⟩ 0⟩

end StageB
end ArwLongrange
