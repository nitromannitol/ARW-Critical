/-
The entries of `M_h` and of `ν` at `τ = 1 / (2 d)` are nonnegative when `2 ^ (h + 1) ≤ d`: every
weight of a draw is a probability.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded

private lemma RationalNonneg_bit (x : MvPolynomial (Fin 3) ℝ) (b : Bool) (r p τ : ℝ)
    (h0 : 0 ≤ ev x r p τ) (h1 : ev x r p τ ≤ 1) : 0 ≤ ev (bitWeight x b) r p τ := by
  unfold bitWeight ev at *
  cases b <;> simp [h0, h1]

private lemma RationalNonneg_step (h d l : ℕ) (hd : 2 ^ (h + 1) ≤ d) (e : Step h) (r p : ℝ) :
    0 ≤ ev (stepWeight l e) r p (tauOf d) := by
  have hτ : 0 ≤ tauOf d := by unfold tauOf; positivity
  unfold stepWeight
  split
  · simpa [ev] using hτ
  split
  · rename_i h1 h2
    have hl : l < d := by
      have := e.1.isLt
      omega
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have : 2 * (l : ℝ) * tauOf d ≤ 1 := by
      unfold tauOf
      rw [mul_one_div, div_le_one (by positivity)]
      have : (l : ℝ) ≤ d := by exact_mod_cast hl.le
      linarith
    simp only [ev, map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val]
    linarith
  · simp [ev]

private lemma RationalNonneg_draw (lam : ℝ) (hlam : 0 < lam) (h d l : ℕ)
    (hd : 2 ^ (h + 1) ≤ d) (c : Draw h) (r p : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ ev (drawWeight lam l c) r p (tauOf d) := by
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by positivity)]
    linarith
  have a1 := RationalNonneg_step h d l hd c.1 r p
  have a2 := RationalNonneg_bit (MvPolynomial.C (sOf lam)) c.2.1 r p (tauOf d)
    (by simpa [ev] using hs0) (by simpa [ev] using hs1)
  have a3 := RationalNonneg_bit (MvPolynomial.X 0) c.2.2.1 r p (tauOf d)
    (by simpa [ev] using hr.1) (by simpa [ev] using hr.2)
  have a4 := fun b => RationalNonneg_bit (MvPolynomial.X 1) b r p (tauOf d)
    (by simpa [ev] using hp.1) (by simpa [ev] using hp.2)
  unfold drawWeight
  unfold ev at *
  simp only [map_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 a2) a3) (a4 _)) (a4 _)

private lemma RationalNonneg_explore (lam : ℝ) (hlam : 0 < lam) (h d : ℕ)
    (hd : 2 ^ (h + 1) ≤ d) (r p : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (Φ : Forest h → MvPolynomial (Fin 3) ℝ)
    (hΦ : ∀ F, 0 ≤ ev (Φ F) r p (tauOf d)) (ks : List ℕ) (F : Forest h) :
    0 ≤ ev (explore lam Φ ks F) r p (tauOf d) := by
  induction ks generalizing F with
  | nil => exact hΦ F
  | cons k ks ih =>
    rw [explore]
    split
    · unfold ev
      rw [map_sum]
      refine Finset.sum_nonneg fun c _ => ?_
      rw [map_mul]
      exact mul_nonneg (RationalNonneg_draw lam hlam h d _ hd c r p hr hp) (ih _)
    · exact ih F

theorem RationalNonnegStmt_holds : RationalNonnegStmt := by
  intro lam hlam h _ d hd r hr p hp
  have hs0 : 0 ≤ sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam ≤ 1 := by
    unfold sOf
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨fun t t' => ?_, fun t => ?_⟩
  · refine RationalNonneg_explore lam hlam h d hd r p hr hp _ (fun F => ?_) _ _
    unfold ev
    rw [map_sum]
    refine Finset.sum_nonneg fun w _ => ?_
    split <;> simp
  · unfold initAt stateInit
    unfold ev
    rw [map_sum]
    refine Finset.sum_nonneg fun c _ => ?_
    have a1 := RationalNonneg_bit (MvPolynomial.C (sOf lam)) c.1 r p (tauOf d)
      (by simpa [ev] using hs0) (by simpa [ev] using hs1)
    have a2 := RationalNonneg_bit (MvPolynomial.X 0) c.2.1 r p (tauOf d)
      (by simpa [ev] using hr.1) (by simpa [ev] using hr.2)
    have a3 := fun b => RationalNonneg_bit (MvPolynomial.X 1) b r p (tauOf d)
      (by simpa [ev] using hp.1) (by simpa [ev] using hp.2)
    have a4 := RationalNonneg_explore lam hlam h d hd r p hr hp
      (fun F => if canon F id = t.1 then 1 else 0)
      (fun F => by unfold ev; split <;> simp) (List.range' 1 (2 ^ h - 2))
      (fun k => if k = 0 then some (rootNode false c.1 c.2.1 c.2.2.1 c.2.2.2) else none)
    unfold ev at a1 a2 a3 a4
    simp only [map_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 a2) (a3 _)) (a3 _)) a4

end ArwHighDim.Seeded
