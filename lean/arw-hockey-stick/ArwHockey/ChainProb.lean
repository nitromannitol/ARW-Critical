import ArwHockey.Kernel

/-!
The path law is a probability law whose marginals are the laws of the chain.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

/-- A trajectory of `K + 1` steps is one of `K` steps followed by one step. -/
lemma pathLaw_snoc (K : ℕ) (γ : Fin (K + 1) → (V → Bool)) (z : V → Bool) :
    pathLaw d lam V (K + 1) (Fin.snoc γ z : Fin (K + 2) → (V → Bool)) =
      pathLaw d lam V K γ * driven d lam V (Pi.single (γ (Fin.last K)) 1) z := by
  unfold pathLaw
  have h0 : (Fin.snoc γ z : Fin (K + 2) → (V → Bool)) 0 = γ 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma pathLaw_nonneg (hd : 1 ≤ d) (hlam : 0 < lam) (K : ℕ) (γ : Fin (K + 1) → (V → Bool)) :
    0 ≤ pathLaw d lam V K γ := by
  unfold pathLaw
  refine mul_nonneg ?_ (Finset.prod_nonneg fun j _ => step_nonneg hd hlam _ _)
  split_ifs <;> norm_num

/-- The mean of a function of the state at time `k`. -/
lemma sum_pathLaw_apply (hd : 1 ≤ d) (hlam : 0 < lam) (hV : V.Nonempty) (K : ℕ) :
    ∀ (k : Fin (K + 1)) (f : (V → Bool) → ℝ),
      ∑ γ, pathLaw d lam V K γ * f (γ k) = ∑ y, chain d lam V k y * f y := by
  induction K with
  | zero =>
    intro k f
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hk
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (V → Bool)) _ _ fun γ => ?_
    have h : (Equiv.funUnique (Fin 1) (V → Bool)) γ = γ 0 := rfl
    rw [h, Fin.val_zero, chain_zero, Pi.single_apply]
    simp [pathLaw]
  | succ K ih =>
    intro k f
    have hsplit : ∑ γ, pathLaw d lam V (K + 1) γ * f (γ k) =
        ∑ γ : Fin (K + 1) → (V → Bool), ∑ z, pathLaw d lam V K γ *
          driven d lam V (Pi.single (γ (Fin.last K)) 1) z *
            f ((Fin.snoc γ z : Fin (K + 2) → (V → Bool)) k) := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv (Fin.snocEquiv fun _ : Fin (K + 2) => (V → Bool)) _ _
        fun p => ?_).symm
      have h : (Fin.snocEquiv fun _ : Fin (K + 2) => (V → Bool)) p = Fin.snoc p.2 p.1 := rfl
      rw [h, pathLaw_snoc]
    rw [hsplit]
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, mul_assoc, ← Finset.mul_sum, Fin.val_last]
      have h := ih (Fin.last K)
        (fun x => ∑ z, driven d lam V (Pi.single x 1) z * f z)
      rw [Fin.val_last] at h
      rw [h]
      simp only [chain_succ, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    | cast k =>
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      rw [← ih k f]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_step hd hlam hV, mul_one]

theorem chainProbPiece : ChainProbPiece := by
  intro hM d lam hd hlam V hV
  have hc : ∀ k : ℕ, (∀ y, 0 ≤ chain d lam V k y) ∧ ∑ y, chain d lam V k y = 1 :=
    fun k => (hM d lam hd hlam V hV k).1
  refine ⟨hc, fun K => ⟨pathLaw_nonneg hd hlam K, ?_, fun k y => ?_⟩⟩
  · have h := sum_pathLaw_apply hd hlam hV K 0 (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    exact (hc _).2
  · rw [Finset.sum_filter]
    have h := sum_pathLaw_apply hd hlam hV K k (fun x => if x = y then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y)]

#print axioms chainProbPiece

end ArwHockey
