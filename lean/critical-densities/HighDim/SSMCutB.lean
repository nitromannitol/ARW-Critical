/-
The cut event `G_ℓ` and the event `G_V` differ on an event of probability `O(p^(ℓ+1))`, whatever
the law of the bits (driven.tex, l.304). The union bound is that of CutAgree.lean: it reads the
letters only, so the second factor of the product law is free.
-/
import HighDim.SSMPieces
import HighDim.CutAgree

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

open CutAux

/-- The union bound of l.304, for every law `ρ` of the bits. -/
private lemma diff_bound_any (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ K, 0 ≤ K ∧ ∀ (x : Matrix V V ℝ) (ρ : Measure (Bits V)) [IsProbabilityMeasure ρ] (p : ℝ),
      0 ≤ p → p * S ≤ 1 / 4 →
      (∀ i, (rowPMF (x i)).toMeasure {l : Letter V | l ≠ (none : Option V)}
        ≤ ENNReal.ofReal (p * S)) →
      (((net x).dirLaw.prod ρ) (Gcut x ℓ \ (net x).Gev)).toReal ≤ K * p ^ (ℓ + 1) := by
  set N := Fintype.card V with hN
  set a : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ N * (1 / 2) ^ m with ha
  have hsum : Summable a := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N (r := 1 / 2)
      (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    have h2 := ((summable_nat_add_iff 1).2 h1).mul_left 2
    refine h2.congr fun m => ?_
    simp only [ha, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have ha0 : ∀ m, 0 ≤ a m := fun m => by positivity
  set c : ℝ := 2 ^ N * ((ℓ : ℝ) + 2) ^ N * (2 * S) ^ (ℓ + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * ∑' m, a m, mul_nonneg hc0 (tsum_nonneg ha0), fun x ρ _ p hp hpS hr => ?_⟩
  set W : ℕ → Finset (V → ℕ) := fun m =>
    (Fintype.piFinset fun _ => Finset.range (m + 1)).filter fun w => ∑ i, w i = m with hW
  set E : ℕ → Set (Dirs fun _ : V => Letter V) := fun m =>
    ⋃ w ∈ W m, ⋃ U ∈ (places w).powersetCard m,
      {e | ∀ b ∈ U, e b.1 b.2 ≠ (none : Option V)} with hE
  have hcover : Gcut x ℓ \ (net x).Gev
      ⊆ (⋃ m, E (m + (ℓ + 1))) ×ˢ (Set.univ : Set (Bits V)) := by
    rintro om ⟨h1, h2⟩
    simp only [Net.Gev, Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at h2
    obtain ⟨w, hw, hv⟩ := h2
    have hv' : Viol x om w := hv
    have hm : ℓ < ∑ i, w i := by
      by_contra h
      exact h1 w hw (not_lt.1 h) hv'
    obtain ⟨U, hU, hne⟩ := viol_many x om w hv'
    refine ⟨Set.mem_iUnion.2 ⟨∑ i, w i - (ℓ + 1), ?_⟩, Set.mem_univ _⟩
    have e : ∑ i, w i - (ℓ + 1) + (ℓ + 1) = ∑ i, w i := by omega
    rw [e]
    refine Set.mem_iUnion₂.2 ⟨w, ?_, Set.mem_iUnion₂.2 ⟨U, hU, hne⟩⟩
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_, rfl⟩
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hEm : ∀ n, (net x).dirLaw (E n)
      ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ N * 2 ^ (n + N) * (p * S) ^ n) := by
    intro n
    have hW' : (W n).card ≤ (n + 1) ^ N := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [hN]
    have h1 : ∀ w ∈ W n, (net x).dirLaw (⋃ U ∈ (places w).powersetCard n,
        {e | ∀ b ∈ U, e b.1 b.2 ≠ (none : Option V)})
        ≤ (2 ^ (n + N) : ℕ) * ENNReal.ofReal (p * S) ^ n := by
      intro w hw
      have hwn : ∑ i, w i = n := (Finset.mem_filter.1 hw).2
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h2 : ∀ U ∈ (places w).powersetCard n, (net x).dirLaw
          {e | ∀ b ∈ U, e b.1 b.2 ≠ (none : Option V)} ≤ ENNReal.ofReal (p * S) ^ n := by
        intro U hU
        have := dir_ne_none x hr U
        rwa [(Finset.mem_powersetCard.1 hU).2] at this
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul, Finset.card_powersetCard]
      refine mul_le_mul_left (Nat.cast_le.2 ?_) _
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ?_)
      have := card_places w
      omega
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul]
    have hpS0 : 0 ≤ p * S := mul_nonneg hp hS
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ N * 2 ^ (n + N) by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ N by positivity),
      ENNReal.ofReal_pow hpS0, mul_assoc]
    refine mul_le_mul' ?_ (mul_le_mul' (le_of_eq ?_) le_rfl)
    · have e : ENNReal.ofReal (((n : ℝ) + 1) ^ N) = (((n + 1) ^ N : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [e]
      exact Nat.cast_le.2 hW'
    · have e : ENNReal.ofReal (2 ^ (n + N)) = ((2 ^ (n + N) : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [e]
  have hterm : ∀ m : ℕ, (((m + (ℓ + 1) : ℕ) : ℝ) + 1) ^ N * 2 ^ (m + (ℓ + 1) + N)
      * (p * S) ^ (m + (ℓ + 1)) ≤ c * p ^ (ℓ + 1) * a m := by
    intro m
    have hpS0 : 0 ≤ p * S := mul_nonneg hp hS
    have h1 : (((m + (ℓ + 1) : ℕ) : ℝ) + 1) ^ N ≤ (((ℓ : ℝ) + 2) * ((m : ℝ) + 1)) ^ N := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) ℓ),
        Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) ℓ]
    have h2 : (2 * (p * S)) ^ m ≤ (1 / 2) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have e : (2 : ℝ) ^ (m + (ℓ + 1) + N) * (p * S) ^ (m + (ℓ + 1))
        = 2 ^ N * (2 * S) ^ (ℓ + 1) * p ^ (ℓ + 1) * (2 * (p * S)) ^ m := by
      simp only [pow_add, mul_pow]
      ring
    rw [mul_assoc, e]
    calc _ ≤ (((ℓ : ℝ) + 2) * ((m : ℝ) + 1)) ^ N
          * (2 ^ N * (2 * S) ^ (ℓ + 1) * p ^ (ℓ + 1) * (1 / 2) ^ m) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            (by positivity)
      _ = c * p ^ (ℓ + 1) * a m := by
          simp only [hc, ha, mul_pow]
          ring
  have hle : ((net x).dirLaw.prod ρ) (Gcut x ℓ \ (net x).Gev)
      ≤ ENNReal.ofReal (c * p ^ (ℓ + 1) * ∑' m, a m) := by
    refine (measure_mono hcover).trans ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
    refine (measure_iUnion_le _).trans ?_
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (mul_nonneg hc0 (pow_nonneg hp _)) (ha0 m)) (hsum.mul_left _)]
    exact ENNReal.tsum_le_tsum fun m => (hEm _).trans (ENNReal.ofReal_le_ofReal (hterm m))
  refine (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg hc0 (pow_nonneg hp _)) (tsum_nonneg ha0)) hle).trans (le_of_eq ?_)
  ring

theorem cutB_holds : CutB := by
  intro V _ _ x hx ℓ
  set S := ∑ i, ∑ j, x i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hx i j
  obtain ⟨K, _, hK⟩ := diff_bound_any V ℓ hS0
  refine ⟨K, 1 / (4 * (1 + S)), by positivity, fun β _ t p hp => ?_⟩
  have hpS : p * S ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right hp.2 hS0).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hrow : ∀ i, ∑ j, (p • x) i j ≤ p * S := by
    intro i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hp.1
    exact Finset.single_le_sum (f := fun i => ∑ j, x i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hx i j) (Finset.mem_univ i)
  have hsub : ∀ i, ∑ j, (p • x) i j ≤ 1 := fun i => (hrow i).trans (hpS.trans (by norm_num))
  have : IsProbabilityMeasure (bitsT (V := V) β t) := by
    unfold bitsT
    infer_instance
  unfold mu Net.law
  refine hK (p • x) (bitsT β t) p hp.1 hpS fun i => ?_
  obtain ⟨o, ho⟩ : ∃ o : Letter V, o = (Option.none : Letter V) := ⟨_, rfl⟩
  have h4 : {l : Letter V | l ≠ (none : Option V)} = ({o} : Set (Letter V))ᶜ := by
    rw [ho]
    rfl
  have h5 := q_eval x hx hp.1 hsub i o
  have h6 : (q x i o).eval p = 1 - ∑ j, (p • x) i j := by
    rw [ho]
    simp only [q, Option.elim_none, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, mul_comm]
  have h7 := hrow i
  change (rowPMF ((p • x) i)).toMeasure {l : Letter V | l ≠ (none : Option V)}
    ≤ ENNReal.ofReal (p * S)
  generalize rowPMF ((p • x) i) = P at h5 ⊢
  rw [h4, prob_compl_eq_one_sub (measurableSet_singleton _), h5.1,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h5.2, h6]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ArwHighDim
