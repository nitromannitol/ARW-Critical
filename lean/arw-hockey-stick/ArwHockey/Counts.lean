import ArwHockey.MeanSteps

/-!
The mean number of particles of the chain: it increases with the number of additions, and the
bound on the probability that one site is occupied bounds it by `n` times the threshold.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

variable {d : ℕ} {lam : ℝ} {V : Finset (Site d)}

lemma occ_mono {W : Type} [Fintype W] : Monotone (fun y : W → Bool => occ y) := by
  intro a b hab
  refine Finset.card_le_card fun v hv => ?_
  rw [Finset.mem_filter] at hv ⊢
  refine ⟨hv.1, le_antisymm le_top ?_⟩
  have := hab v
  rw [hv.2] at this
  exact this

lemma meanCount_eq_sum_sites {W : Type} [Fintype W] [DecidableEq W] (p : (W → Bool) → ℝ) :
    meanCount p = ∑ x : W, ∑ y ∈ Finset.univ.filter (fun y : W → Bool => y x = true), p y := by
  unfold meanCount occ
  simp only [Finset.card_filter, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  exact Finset.sum_comm

/-- The laws of the chain increase stochastically. -/
lemma chain_stochLE (hM : MeanSteps) (hd : 1 ≤ d) (hlam : 0 < lam) (hV : V.Nonempty)
    {j k : ℕ} (hjk : j ≤ k) : StochLE (chain d lam V j) (chain d lam V k) := by
  intro f hf
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((hM d lam hd hlam V hV _).2.1 f hf)

lemma meanCount_chain_mono (hM : MeanSteps) (hd : 1 ≤ d) (hlam : 0 < lam) (hV : V.Nonempty)
    {j k : ℕ} (hjk : j ≤ k) :
    meanCount (chain d lam V j) ≤ meanCount (chain d lam V k) := by
  have h := chain_stochLE hM hd hlam hV hjk (fun y => (occ y : ℝ))
    (fun a b hab => Nat.cast_le.mpr (occ_mono hab))
  simpa only [meanCount, mul_comm] using h

/-- After any number of additions the mean number of particles is at most `n` times the
threshold. -/
lemma meanCount_chain_le (hW : WordLaw) (hO : OneSiteBound) (hd : 1 ≤ d) (hlam : 0 < lam)
    (hV : V.Nonempty) (k : ℕ) :
    meanCount (chain d lam V k) ≤ (V.card : ℝ) * (rhoC d lam : ℝ) := by
  have hc : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have h1 : meanCount (chain d lam V k) =
      (∑ w : Fin k → V, meanCount (law (grid d lam V) (cnt w))) / (V.card : ℝ) ^ k := by
    have h := sum_chain_word hW hd hlam hV k (fun y => (occ y : ℝ))
    simpa only [meanCount, mul_comm] using h
  have h2 : ∀ w : Fin k → V,
      meanCount (law (grid d lam V) (cnt w)) ≤ (V.card : ℝ) * (rhoC d lam : ℝ) := fun w => by
    rw [meanCount_eq_sum_sites]
    refine (Finset.sum_le_sum fun x _ => hO d lam hd hlam V x (cnt w)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [h1, div_le_iff₀ (pow_pos hc _)]
  refine (Finset.sum_le_sum fun w _ => h2 w).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_comm]

end ArwHockey
