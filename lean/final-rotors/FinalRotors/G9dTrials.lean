/-
The trials are fair, and Markov's inequality for the number of successes.
-/
import FinalRotors.G9d

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9dTrials

/-- A finer dyadic square determines the coarser one. -/
private theorem dyadOf_mono {k n : ℕ} (hk : k ≤ n) {z w : ℂ} (h : dyadOf n z = dyadOf n w) :
    dyadOf k z = dyadOf k w := by
  have co : ∀ x : ℝ, ⌊(2 : ℝ) ^ k * x⌋ = ⌊(2 : ℝ) ^ n * x⌋ / ((2 ^ (n - k) : ℕ) : ℤ) := by
    intro x
    rw [← Int.floor_div_natCast]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    push_cast
    field_simp
  have c0 : ⌊(2 : ℝ) ^ n * z.re⌋ = ⌊(2 : ℝ) ^ n * w.re⌋ := congrFun h 0
  have c1 : ⌊(2 : ℝ) ^ n * z.im⌋ = ⌊(2 : ℝ) ^ n * w.im⌋ := congrFun h 1
  unfold dyadOf
  rw [co z.re, co w.re, co z.im, co w.im, c0, c1]

/-- The run up to `m` indices is decided by the square of the level of `j0 + m + H`. -/
private theorem run_decided {A : Trials} {H : ℕ} {p : ℝ} (fair : A.Fair H p) (j0 m : ℕ) {lam z : ℂ} {N : ℕ}
    (hN : A.level (j0 + m + H) ≤ N) (same : dyadOf N lam = dyadOf N z) :
    A.run H j0 m lam = A.run H j0 m z := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    have prev := ih (le_trans (fair.mono (by omega)) hN)
    have fine : A.level (j0 + m + H) ≤ N := le_trans (fair.mono (by omega)) hN
    have coarse : A.level (j0 + m) ≤ N := le_trans (fair.mono (by omega)) fine
    have sq := dyadOf_mono coarse same
    have step : ∀ st, A.step H (j0 + m) st lam = A.step H (j0 + m) st z := by
      intro st
      have w : ∀ a t, (lam ∈ A.win (j0 + m) a t) = (z ∈ A.win (j0 + m) a t) := fun a t =>
        propext (fair.decided _ a t lam z (dyadOf_mono fine same))
      unfold Trials.step
      simp only [sq, w]
    have split : ∀ x, A.run H j0 (m + 1) x = A.step H (j0 + m) (A.run H j0 m x) x := by
      intro x
      simp [Trials.run, List.range_succ, List.foldl_append]
    rw [split, split, prev, step]

private theorem measurable_dyadOf (n : ℕ) : Measurable (dyadOf n) := by
  refine measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · exact Int.measurable_floor.comp (Complex.measurable_re.const_mul _)
  · exact Int.measurable_floor.comp (Complex.measurable_im.const_mul _)

/-- A function of a dyadic square is measurable. -/
private theorem measurable_of_dyad {β : Type*} [MeasurableSpace β] (n : ℕ) (f : ℂ → β)
    (h : ∀ lam z, dyadOf n lam = dyadOf n z → f lam = f z) : Measurable f := by
  set rep : Z2 → ℂ := fun a => ⟨(a 0 : ℝ) / 2 ^ n, (a 1 : ℝ) / 2 ^ n⟩ with hrep
  have hit : ∀ a, dyadOf n (rep a) = a := by
    intro a
    have co : ∀ k : ℤ, ⌊(2 : ℝ) ^ n * ((k : ℝ) / 2 ^ n)⌋ = k := fun k => by
      rw [mul_div_cancel₀ _ (by positivity), Int.floor_intCast]
    funext i
    revert i
    exact Fin.forall_fin_two.2 ⟨co _, co _⟩
  have e : f = (fun a => f (rep a)) ∘ dyadOf n := by
    funext lam
    exact h _ _ (hit _).symm
  rw [e]
  exact (measurable_of_countable _).comp (measurable_dyadOf n)

end G9dTrials

open G9dTrials in
theorem fewSuccesses_holds : fewSuccesses := by
  classical
  intro hexp hfacts A H j0 m p hH hp hp1 fair
  set c1 := -Real.log (1 - p * (1 - Real.exp (-1))) with hc1
  set F : ℂ → ℝ≥0∞ := fun lam =>
    ENNReal.ofReal (Real.exp (c1 * (A.run H j0 m lam).trials - (A.run H j0 m lam).succ)) with hF
  have meas : Measurable F := by
    refine measurable_of_dyad (A.level (j0 + m + H)) F fun lam z same => ?_
    rw [hF]
    simp only [run_decided fair j0 m le_rfl same]
  have total : ∫⁻ lam in usq, F lam ≤ 1 := hexp A H j0 m p hH hp hp1 fair
  have c10 : 0 ≤ c1 := by
    have he0 := Real.exp_pos (-1)
    have he1 : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have le : p * (1 - Real.exp (-1)) ≤ 1 - Real.exp (-1) := mul_le_of_le_one_left (by linarith) hp1
    have pos : 0 ≤ p * (1 - Real.exp (-1)) := mul_nonneg hp.le (by linarith)
    rw [hc1, neg_nonneg]
    exact Real.log_nonpos (by linarith) (by linarith)
  set a : ℝ := c1 * m / (10 * H) - 2 with ha
  set ε : ℝ≥0∞ := ENNReal.ofReal (Real.exp a) with hε
  have large : {lam ∈ usq | (A.run H j0 m lam).succ < 3 ∧
      m ≤ 10 * ((Finset.range m).filter fun k => A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card}
      ⊆ {lam | ε ≤ F lam} ∩ usq := by
    rintro lam ⟨hu, few, many⟩
    refine ⟨?_, hu⟩
    have count := (hfacts A H j0 m lam hH).1
    have le : m ≤ 10 * H * (A.run H j0 m lam).trials := by
      rw [mul_assoc]
      omega
    have Hr : (0 : ℝ) < 10 * H := by
      have : (0 : ℝ) < H := by exact_mod_cast hH
      positivity
    have trials : c1 * m / (10 * H) ≤ c1 * (A.run H j0 m lam).trials := by
      rw [div_le_iff₀ Hr, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ c10
      rw [mul_comm]
      exact_mod_cast le
    have two : ((A.run H j0 m lam).succ : ℝ) ≤ 2 := by
      exact_mod_cast (show (A.run H j0 m lam).succ ≤ 2 by omega)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by rw [ha]; linarith))
  have markov : ε * volume ({lam | ε ≤ F lam} ∩ usq) ≤ 1 := by
    rw [← Measure.restrict_apply (measurableSet_le measurable_const meas)]
    exact (mul_meas_ge_le_lintegral₀ meas.aemeasurable ε).trans total
  have e : ENNReal.ofReal (Real.exp (2 - c1 * m / (10 * H))) = ε⁻¹ := by
    rw [hε, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos a), ← Real.exp_neg]
    congr 2
    rw [ha]
    ring
  rw [e, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact (mul_le_mul_right (measure_mono large) _).trans markov

theorem diskTrials_holds : diskTrials := by
  classical
  intro hsub hwin σ σ0 σ1 D hD
  obtain ⟨H0, p, p0, p1, area⟩ := hwin σ σ0 σ1 D hD
  refine ⟨H0, p, p0, p1, fun H hH => ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b h
      change sqLevel D a ≤ sqLevel D b
      unfold sqLevel
      omega
    · intro j a t lam hlam
      simp only [goodTrials] at hlam ⊢
      split_ifs at hlam with h
      · have own : lam ∈ dyad (sqLevel D (j + H)) (dyadOf (sqLevel D (j + H)) lam) := rfl
        exact h.2.choose_spec.2.2.2.2.1 (hlam own)
      · exact hlam.elim
    · intro j a t lam z same
      change dyadOf (sqLevel D (j + H)) lam = dyadOf (sqLevel D (j + H)) z at same
      simp only [goodTrials]
      split_ifs with h
      · simp only [inner, Set.mem_setOf_eq, same]
      · rfl
    · rintro j a t ⟨hj, q, m, low, up, cop, dio, sub⟩
      have q0 : 0 < ‖toC q‖ := lt_of_lt_of_le (by positivity) low
      obtain ⟨z, inside, good⟩ := hsub t σ σ0 σ1 q m q0
      have ex : ∃ P, TrialDisk σ D j a t P :=
        ⟨(q, m, z), low, up, cop, dio, inside.trans sub, good⟩
      have h : D + 3 ≤ j ∧ ∃ P, TrialDisk σ D j a t P := ⟨hj, ex⟩
      simp only [goodTrials, dif_pos h]
      have spec := h.2.choose_spec
      exact area H j hH hj _ a _ (lt_of_lt_of_le (by positivity) spec.1) spec.2.1 spec.2.2.2.2.1
  · intro j lam t hlam
    simp only [goodTrials] at hlam
    split_ifs at hlam with h
    · have spec := h.2.choose_spec
      have own : lam ∈ dyad (sqLevel D (j + H)) (dyadOf (sqLevel D (j + H)) lam) := rfl
      have good := spec.2.2.2.2.2 lam (hlam own)
      exact ⟨_, _, spec.1, spec.2.1, spec.2.2.1, good.1, good.2.1, good.2.2, spec.2.2.2.1⟩
    · exact hlam.elim

end FinalRotors

#print axioms FinalRotors.fewSuccesses_holds
#print axioms FinalRotors.diskTrials_holds
