-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Facts which several steps of the removal of the barrier use: the exponential source built from a
bounded monotone function, and the pairing of a lattice field with a function of compact
support.
-/
import D4.Construction

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A source `e^{2d} j(b + d)`, `d = A + f - v`, with `j` bounded and nondecreasing and
`f` of logarithmic growth is allowed in lem:heat. -/
lemma isSource_exp_mul (j : ℝ → ℝ) (hjc : Continuous j) (hjm : Monotone j)
    (hj0 : ∀ z, 0 ≤ j z) (M : ℝ) (hjM : ∀ z, j z ≤ M) (f : E4 → ℝ) (hfc : Continuous f)
    (C : ℝ) (hfC : ∀ x, |f x| ≤ C * Real.log (2 + ‖x‖)) (A b : ℝ) :
    IsSource (fun y v => Real.exp (2 * (A + f y - v)) * j (b + (A + f y - v))) := by
  have hM : 0 ≤ M := (hj0 0).trans (hjM 0)
  have hc : Continuous fun q : E4 × ℝ => A + f q.1 - q.2 :=
    (continuous_const.add (hfc.comp continuous_fst)).sub continuous_snd
  have hcont : Continuous fun q : E4 × ℝ =>
      Real.exp (2 * (A + f q.1 - q.2)) * j (b + (A + f q.1 - q.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul hc)).mul
      (hjc.comp (continuous_const.add hc))
  refine ⟨hcont.measurable, fun y => ?_, fun y => ?_, fun y v _ => ?_, ?_⟩
  · exact (hcont.comp (Continuous.prodMk_right y)).continuousOn
  · intro v _ w _ hvw
    refine mul_le_mul ?_ (hjm (by linarith)) (hj0 _) (Real.exp_pos _).le
    exact Real.exp_le_exp.2 (by linarith)
  · exact mul_nonneg (Real.exp_pos _).le (hj0 _)
  · set k : ℕ := ⌈2 * C⌉₊ with hk
    refine ⟨Real.exp (2 * A) * 2 ^ k * M, k, fun y v hv => ?_⟩
    have hlog : 0 ≤ Real.log (2 + ‖y‖) :=
      Real.log_nonneg (by linarith [norm_nonneg y])
    have h1 : 2 * f y ≤ (k : ℝ) * Real.log (2 + ‖y‖) := by
      have h2 : 2 * f y ≤ 2 * C * Real.log (2 + ‖y‖) := by
        have := (le_abs_self (f y)).trans (hfC y)
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog)
    have h3 : Real.exp (2 * f y) ≤ 2 ^ k * (1 + ‖y‖) ^ k := by
      refine (Real.exp_le_exp.2 h1).trans ?_
      rw [Real.exp_nat_mul, Real.exp_log (by linarith [norm_nonneg y]), ← mul_pow]
      exact pow_le_pow_left₀ (by linarith [norm_nonneg y]) (by linarith [norm_nonneg y]) _
    have h4 : Real.exp (2 * (A + f y - v)) ≤ Real.exp (2 * A) * (2 ^ k * (1 + ‖y‖) ^ k) := by
      refine (Real.exp_le_exp.2 (show 2 * (A + f y - v) ≤ 2 * A + 2 * f y by linarith)).trans ?_
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have h5 := mul_le_mul h4 (hjM (b + (A + f y - v))) (hj0 _)
      (mul_nonneg (Real.exp_pos (2 * A)).le
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
          (pow_nonneg (by linarith [norm_nonneg y] : (0 : ℝ) ≤ 1 + ‖y‖) k)))
    exact h5.trans (le_of_eq (by ring))

/-- A lattice pairing is a finite sum over the cells. -/
lemma latticePairing_eq_sum (N : ℝ) (φ : E4 → ℝ) (hφ : Integrable φ) (s : Finset Z4)
    (hs : ∀ z, φ z ≠ 0 → cell N z ∈ s) (g : Z4 → ℝ) :
    latticePairing N g φ = ∑ x ∈ s, g x * ∫ z in cell N ⁻¹' {x}, φ z := by
  classical
  have hcell : Measurable (cell N) := by
    refine measurable_pi_iff.2 fun i => Int.measurable_floor.comp ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable).const_mul N
  have hm : ∀ x : Z4, MeasurableSet (cell N ⁻¹' {x}) := fun x =>
    hcell (measurableSet_singleton x)
  have e : ∀ z, embed N g z * φ z = ∑ x ∈ s, g x * (cell N ⁻¹' {x}).indicator φ z := by
    intro z
    show g (cell N z) * φ z = _
    by_cases hz : φ z = 0
    · rw [hz, mul_zero]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [Set.indicator_apply]
      split <;> simp [hz]
    · rw [Finset.sum_eq_single (cell N z)]
      · rw [Set.indicator_of_mem (show z ∈ cell N ⁻¹' {cell N z} from rfl)]
      · intro x _ hx
        rw [Set.indicator_of_notMem (show z ∉ cell N ⁻¹' {x} from fun h => hx h.symm), mul_zero]
      · intro h
        exact absurd (hs z hz) h
  unfold latticePairing
  simp_rw [e]
  rw [integral_finsetSum _ fun x _ => (hφ.indicator (hm x)).const_mul _]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, integral_indicator (hm x)]

end D4
