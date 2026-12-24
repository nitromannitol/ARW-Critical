import StoredChips.Claims.InvariantProbability

/-!
An invariant probability of the matrix of a rule exists, and every height below `B` can go up by
one.

A transition rises by at most one, so a path from `h` to `B` uses the step from `h` to `h + 1`. An
invariant probability is a limit point of the averages of the laws of the chain: no aperiodicity is
needed for this.
-/

open Filter
open scoped ENNReal Topology

namespace HeightStacks

open StoredChips (Rule)

/-- Every height below the largest one can go up by one. -/
theorem up_ne_zero (R : Rule) (h h' : Fin (R.B + 1)) (hh' : (h' : ℕ) = h + 1) : R.K h h' ≠ 0 := by
  have key : ∀ c, Relation.ReflTransGen (fun a b => R.K a b ≠ 0) h c → (h : ℕ) < c →
      R.K h h' ≠ 0 := by
    intro c hc
    induction hc with
    | refl => exact fun hlt => absurd hlt (lt_irrefl _)
    | @tail b c _ hbc ih =>
      intro hlt
      by_cases hb : (h : ℕ) < b
      · exact ih hb
      · have hj := R.jump _ _ hbc
        by_cases hbh : b = h
        · have hch : c = h' := Fin.ext (by omega)
          rwa [hbh, hch] at hbc
        · have : (b : ℕ) ≠ h := fun e => hbh (Fin.ext e)
          omega
  have := h'.isLt
  exact key (Fin.last R.B) (R.irreducible _ _) (by rw [Fin.val_last]; omega)

/-- The matrix of a rule has an invariant probability. -/
theorem exists_invariant (R : Rule) : ∃ mu : PMF (Fin (R.B + 1)), mu.bind R.K = mu := by
  let M : Fin (R.B + 1) → Fin (R.B + 1) → ℝ := fun s k => (R.K s k).toReal
  let v : ℕ → Fin (R.B + 1) → ℝ := fun t k =>
    ((fun x : PMF (Fin (R.B + 1)) => x.bind R.K)^[t] (PMF.pure 0) k).toReal
  have hsum1 : ∀ x : PMF (Fin (R.B + 1)), ∑ k, (x k).toReal = 1 := by
    intro x
    have h := x.tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun k _ => x.apply_ne_top k, h, ENNReal.toReal_one]
  have hmem : ∀ t, v t ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun t k _ =>
    ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ k)⟩
  have hbind : ∀ (x : PMF (Fin (R.B + 1))) k,
      (x.bind R.K k).toReal = ∑ s, (x s).toReal * M s k := by
    intro x k
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun s _ =>
      ENNReal.mul_ne_top (x.apply_ne_top s) ((R.K s).apply_ne_top k)]
    simp only [ENNReal.toReal_mul, M]
  have hstep : ∀ t k, ∑ s, v t s * M s k = v (t + 1) k := by
    intro t k
    simp only [v, Function.iterate_succ_apply']
    exact (hbind _ k).symm
  let w : ℕ → Fin (R.B + 1) → ℝ := fun n => ∑ t ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ • v t
  have hw : ∀ n, w n ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := fun n =>
    (convex_pi fun _ _ => convex_Icc _ _).sum_mem (fun _ _ => by positivity)
      (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        exact mul_inv_cancel₀ (by positivity))
      fun t _ => hmem t
  have hws : ∀ n, ∑ k, w n k = 1 := by
    intro n
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have h : ∀ t, ∑ k, v t k = 1 := fun t => hsum1 _
    simp only [← Finset.mul_sum, h, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hw
  have hk := tendsto_pi_nhds.1 hlim
  have has : ∑ k, a k = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun k _ => hk k) ?_
    simp [hws]
  have hdiff : ∀ n k, ∑ s, w n s * M s k - w n k = ((n : ℝ) + 1)⁻¹ * (v (n + 1) k - v 0 k) := by
    intro n k
    have h1 : ∑ s, w n s * M s k = ∑ t ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ * v (t + 1) k := by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by
        rw [← hstep, Finset.mul_sum]
        simp only [mul_assoc]
    have h2 : w n k = ∑ t ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ * v t k := by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t => v t k)]
  have h0 : ∀ k, Tendsto (fun n => ∑ s, w (φ n) s * M s k - w (φ n) k) atTop (𝓝 0) := by
    intro k
    refine squeeze_zero_norm (a := fun n => ((φ n : ℝ) + 1)⁻¹) (fun n => ?_) ?_
    · rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) (abs_le.2 ?_)
      have h1 := hmem (φ n + 1) k trivial
      have h2 := hmem 0 k trivial
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    · simpa [one_div, Function.comp_def] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have h1 : ∀ k, Tendsto (fun n => ∑ s, w (φ n) s * M s k - w (φ n) k) atTop
      (𝓝 (∑ s, a s * M s k - a k)) := by
    intro k
    exact (tendsto_finsetSum _ fun s _ => (hk s).mul_const _).sub (hk k)
  have hfix : ∀ k, ∑ s, a s * M s k = a k := fun k =>
    sub_eq_zero.1 (tendsto_nhds_unique (h1 k) (h0 k))
  have ha0 : ∀ s, 0 ≤ a s := fun s => (ha s trivial).1
  have htot : ∑ s, ENNReal.ofReal (a s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => ha0 s, has, ENNReal.ofReal_one]
  refine ⟨PMF.ofFintype (fun s => ENNReal.ofReal (a s)) htot, PMF.ext fun k => ?_⟩
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hbind]
  simp only [PMF.ofFintype_apply, ENNReal.toReal_ofReal (ha0 _)]
  exact hfix k

/-- Proof of `P1`. -/
theorem P1_holds : P1 := fun R =>
  ⟨exists_invariant R, fun h => up_ne_zero R h.castSucc h.succ (by simp)⟩

end HeightStacks
