/-
The number of particles of `B_n` (paired.tex l.358): `CountTail`, by Chebyshev's inequality for
independent Poisson numbers.
-/
import PairedD1.Density.Box
import PairedD1.Density.Statements
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Nat

namespace ArwPaired

private lemma poisson_moment_one (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * (n : ℝ)) r := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * (n : ℝ)) 1
    (g := (r : ℝ) * 1)).1 (((hasSum_one_poissonMeasure r).mul_left (r : ℝ)).congr_fun fun n => by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp)
  simpa using h

private lemma poisson_moment_two (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * (n : ℝ) ^ 2)
      ((r : ℝ) * (r + 1)) := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * (n : ℝ) ^ 2) 1
    (g := (r : ℝ) * (r + 1))).1
    ((((poisson_moment_one r).add (hasSum_one_poissonMeasure r)).mul_left (r : ℝ)).congr_fun
      fun n => by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp)
  simpa using h

private lemma poisson_memLp (r : ℝ≥0) : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure r) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), integrable_poissonMeasure_iff]
  refine (poisson_moment_two r).summable.congr fun n => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]

private lemma poisson_mean (r : ℝ≥0) : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure r = r := by
  rw [integral_poissonMeasure]
  exact (poisson_moment_one r).tsum_eq

private lemma poisson_variance (r : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure r) = r := by
  rw [variance_eq_sub (poisson_memLp r), poisson_mean]
  simp only [Pi.pow_apply]
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  rw [(poisson_moment_two r).tsum_eq]
  ring

theorem CountTail_holds : CountTail := by
  intro r n
  set μ : Measure (Site 1 → ℕ) := Measure.infinitePi fun _ : Site 1 => poissonMeasure r with hμ
  set X : Site 1 → (Site 1 → ℕ) → ℝ := fun x ν => (ν x : ℝ) with hX
  have hev : ∀ x, MeasurePreserving (fun ν : Site 1 → ℕ => ν x) μ (poissonMeasure r) :=
    fun x => measurePreserving_eval_infinitePi (fun _ : Site 1 => poissonMeasure r) x
  have hL : ∀ x, MemLp (X x) 2 μ := fun x => (poisson_memLp r).comp_measurePreserving (hev x)
  have hmean : ∀ x, ∫ ν, X x ν ∂μ = r := by
    intro x
    have h := integral_map (μ := μ) (hev x).measurable.aemeasurable
      (f := fun k : ℕ => (k : ℝ)) (by fun_prop)
    rw [(hev x).map_eq, poisson_mean] at h
    exact h.symm
  have hvar : ∀ x, variance (X x) μ = r := by
    intro x
    have h := variance_map (μ := μ) (X := fun k : ℕ => (k : ℝ)) (Y := fun ν => ν x)
      (by fun_prop) (hev x).measurable.aemeasurable
    rw [(hev x).map_eq, poisson_variance] at h
    exact h.symm
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : Site 1 => poissonMeasure r)
      (X := fun _ (k : ℕ) => (k : ℝ)) (fun _ => by fun_prop)
  set S : (Site 1 → ℕ) → ℝ := ∑ x ∈ box 1 n, X x with hS
  have hSL : MemLp S 2 μ := memLp_finsetSum' _ fun x _ => hL x
  have hSmean : ∫ ν, S ν ∂μ = (r : ℝ) * (2 * n + 1) := by
    simp only [hS, Finset.sum_apply]
    rw [integral_finsetSum _ fun x _ => (hL x).integrable one_le_two]
    simp only [hmean, Finset.sum_const, card_box_line, nsmul_eq_mul]
    push_cast
    ring
  have hSvar : variance S μ = (r : ℝ) * (2 * n + 1) := by
    rw [hS, IndepFun.variance_sum (fun x _ => hL x) fun i _ j _ hij => hind.indepFun hij]
    simp only [hvar, Finset.sum_const, card_box_line, nsmul_eq_mul]
    push_cast
    ring
  have hc : (0 : ℝ) < 2 * n + 1 := by positivity
  set B : Set (Site 1 → ℕ) := {ν | ((r : ℝ) + 1) * (2 * n + 1) < ∑ x ∈ box 1 n, (ν x : ℝ)}
  have hsub : B ⊆ {ν | (2 * n + 1 : ℝ) ≤ |S ν - μ[S]|} := by
    intro ν hν
    have h0 : ((r : ℝ) + 1) * (2 * n + 1) < ∑ x ∈ box 1 n, (ν x : ℝ) := hν
    have h1 : ((r : ℝ) + 1) * (2 * n + 1) < S ν := by
      simpa only [hS, hX, Finset.sum_apply] using h0
    show (2 * n + 1 : ℝ) ≤ |S ν - ∫ ν, S ν ∂μ|
    rw [hSmean]
    exact le_trans (by linarith) (le_abs_self _)
  have key : μ B ≤ ENNReal.ofReal ((r : ℝ) / (2 * n + 1)) := by
    refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq hSL hc).trans_eq ?_)
    rw [hSvar]
    congr 1
    field_simp
  have e : {ω : SStacks 1 | ((r : ℝ) + 1) * (2 * n + 1) < ∑ x ∈ box 1 n, (ω.1 x : ℝ)}
      = B ×ˢ Set.univ := by
    ext ω
    simp [B]
  rw [e, pileLaw, Measure.prod_prod, measure_univ, mul_one]
  exact key

end ArwPaired
