import ArwHockey.Kernel
import ArwHockey.WordLaw

/-!
The laws of the chain are probability laws, they increase stochastically with the number of
additions, the mean number of particles grows by at most one in each step, and after `k` additions
there are at most `k` particles.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-- The mean of `f` under the law of the chain, as an average over words. -/
lemma sum_chain_word (hW : WordLaw) (hd : 1 ≤ d) (hlam : 0 < lam) (hV : V.Nonempty) (k : ℕ)
    (f : (V → Bool) → ℝ) :
    ∑ y, f y * chain d lam V k y =
      (∑ w : Fin k → V, ∑ y, f y * law (grid d lam V) (cnt w) y) / (V.card : ℝ) ^ k := by
  simp only [hW d lam hd hlam V hV k, mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

theorem meanStepsPiece : MeanStepsPiece := by
  intro hW hS d lam hd hlam V hV k
  have hN := gridAdmissible d hd lam hlam V
  have hc : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hlaw := fun h : V → ℕ => lawIsProbability V (grid d lam V) hN h
  have hnn : ∀ j y, 0 ≤ chain d lam V j y := fun j y => by
    rw [hW d lam hd hlam V hV j y]
    exact div_nonneg (Finset.sum_nonneg fun w _ => (hlaw _).1 y) (pow_nonneg hc.le _)
  have hsum : ∑ y, chain d lam V k y = 1 := by
    have h := sum_chain_word hW hd hlam hV k (fun _ => 1)
    simp only [one_mul] at h
    rw [h, Finset.sum_congr rfl fun w _ => (hlaw (cnt w)).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, div_self (pow_ne_zero _ hc.ne')]
  refine ⟨⟨hnn k, hsum⟩, ?_, ?_, ?_⟩
  · intro f hf
    set g : (V → ℕ) → ℝ := fun h => ∑ y, f y * law (grid d lam V) h y with hg
    have hstep : ∀ (w : Fin k → V) (i : V),
        g (cnt w) ≤ g (cnt (Fin.snoc w i : Fin (k + 1) → V)) := fun w i => by
      refine inputMonotonicity V (grid d lam V) hN _ _ (fun v => ?_) f hf
      rw [cnt_snoc]
      exact Nat.le_add_right _ _
    have hwords : ∑ w : Fin (k + 1) → V, g (cnt w) =
        ∑ i : V, ∑ w : Fin k → V, g (cnt (Fin.snoc w i : Fin (k + 1) → V)) := by
      have h1 : ∑ w : Fin (k + 1) → V, g (cnt w) =
          ∑ p : V × (Fin k → V), g (cnt (Fin.snoc p.2 p.1 : Fin (k + 1) → V)) :=
        ((Fin.snocEquiv fun _ : Fin (k + 1) => V).sum_comp (fun w => g (cnt w))).symm
      rw [h1, Fintype.sum_prod_type]
    have hle : (V.card : ℝ) * ∑ w : Fin k → V, g (cnt w) ≤
        ∑ w : Fin (k + 1) → V, g (cnt w) := by
      have h : ∑ _i : V, ∑ w : Fin k → V, g (cnt w) ≤
          ∑ i : V, ∑ w : Fin k → V, g (cnt (Fin.snoc w i : Fin (k + 1) → V)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun w _ => hstep w i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← hwords] at h
      exact h
    rw [sum_chain_word hW hd hlam hV, sum_chain_word hW hd hlam hV,
      div_le_div_iff₀ (pow_pos hc _) (pow_pos hc _), pow_succ]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hle (pow_nonneg hc.le k))
    change (∑ w : Fin k → V, g (cnt w)) * ((V.card : ℝ) ^ k * V.card) =
      (V.card : ℝ) * (∑ w : Fin k → V, g (cnt w)) * (V.card : ℝ) ^ k
    ring
  · have hstep : ∀ x : V → Bool,
        ∑ y, driven d lam V (Pi.single x 1) y * (occ y : ℝ) ≤ (occ x : ℝ) + 1 := fun x => by
      have h : ∀ y, driven d lam V (Pi.single x 1) y * (occ y : ℝ) ≤
          driven d lam V (Pi.single x 1) y * ((occ x : ℝ) + 1) := fun y => by
        by_cases h0 : driven d lam V (Pi.single x 1) y = 0
        · simp [h0]
        · refine mul_le_mul_of_nonneg_left ?_ (step_nonneg hd hlam x y)
          exact_mod_cast hS d lam hd hlam V x y h0
      refine (Finset.sum_le_sum fun y _ => h y).trans_eq ?_
      rw [← Finset.sum_mul, sum_step hd hlam hV, one_mul]
    have h1 : meanCount (chain d lam V (k + 1)) =
        ∑ x, chain d lam V k x * ∑ y, driven d lam V (Pi.single x 1) y * (occ y : ℝ) := by
      unfold meanCount
      simp only [chain_succ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    have h2 : meanCount (chain d lam V k) + 1 =
        ∑ x, chain d lam V k x * ((occ x : ℝ) + 1) := by
      unfold meanCount
      simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum]
    rw [h1, h2]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (hnn k x)
  · clear hsum
    induction k with
    | zero =>
      intro y hy
      rw [chain_zero, Pi.single_apply] at hy
      split at hy
      · next h => subst h; simp [occ]
      · exact absurd rfl hy
    | succ k ih =>
      intro y hy
      rw [chain_succ] at hy
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
      exact (hS d lam hd hlam V x y h2).trans (Nat.add_le_add_right (ih x h1) 1)

#print axioms meanStepsPiece

end ArwHockey
