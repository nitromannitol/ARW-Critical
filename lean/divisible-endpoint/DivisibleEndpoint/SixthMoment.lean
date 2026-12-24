/-
The sixth moment of a finite sum of independent, bounded, centred variables, by induction on
the number of terms. The second and fourth moments are in the library `LatticeProb`.
-/
import DivisibleEndpoint.Statements
import LatticeProb.Prob.MomentInequalities.Moments

open MeasureTheory ProbabilityTheory

namespace DivisibleEndpoint

universe u

private lemma integrable_pow_of_bounded {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ ω, |f ω| ≤ C)
    (k : ℕ) : Integrable (fun ω => f ω ^ k) P := by
  obtain ⟨C, hC⟩ := hb
  refine Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (C ^ k)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) k

/-- The moments of a sum of two independent bounded variables. -/
private lemma integral_add_pow_indep {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z S : Ω → ℝ} (hZ : Measurable Z) (hS : Measurable S)
    (hZb : ∃ C : ℝ, ∀ ω, |Z ω| ≤ C) (hSb : ∃ C : ℝ, ∀ ω, |S ω| ≤ C)
    (h : IndepFun Z S P) (n : ℕ) :
    ∫ ω, (Z ω + S ω) ^ n ∂P = ∑ k ∈ Finset.range (n + 1),
      (∫ ω, Z ω ^ k ∂P) * (∫ ω, S ω ^ (n - k) ∂P) * (n.choose k : ℝ) := by
  have hpow : ∀ p q : ℕ, IndepFun (fun ω => Z ω ^ p) (fun ω => S ω ^ q) P := fun p q =>
    h.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
  simp only [add_pow]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, (hpow _ _).integral_fun_mul_eq_mul_integral
      (hZ.pow_const _).aestronglyMeasurable (hS.pow_const _).aestronglyMeasurable]
  · intro k _
    exact ((hpow _ _).integrable_mul (integrable_pow_of_bounded hZ hZb _)
      (integrable_pow_of_bounded hS hSb _)).mul_const _

/-- **P1.** -/
theorem sixthMoment : SixthMoment.{u} := by
  intro Ω _ P hP ι Y hm hind hb h0 s
  classical
  have := hP
  set S : Finset ι → Ω → ℝ := fun t ω => ∑ i ∈ t, Y i ω with hSdef
  have hSm : ∀ t, Measurable (S t) := fun t => Finset.measurable_sum t fun i _ => hm i
  have hSb : ∀ t, ∃ C : ℝ, ∀ ω, |S t ω| ≤ C := fun t => by
    choose C hC using hb
    exact ⟨∑ i ∈ t, C i, fun ω =>
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => hC i ω)⟩
  have h4 : ∀ i, Integrable (fun ω => Y i ω ^ 4) P := fun i =>
    integrable_pow_of_bounded (hm i) (hb i) 4
  have hS1 : ∀ t, ∫ ω, S t ω ∂P = 0 := fun t =>
    LatticeProb.integral_sum_apply_eq_zero Y hm h4 h0 t
  have hstep : ∀ (j : ι) (t : Finset ι), j ∉ t → ∀ n : ℕ,
      ∫ ω, S (insert j t) ω ^ n ∂P = ∑ k ∈ Finset.range (n + 1),
        (∫ ω, Y j ω ^ k ∂P) * (∫ ω, S t ω ^ (n - k) ∂P) * (n.choose k : ℝ) := by
    intro j t hj n
    have h : ∀ ω, S (insert j t) ω = Y j ω + S t ω := fun ω => Finset.sum_insert hj
    simp only [h]
    exact integral_add_pow_indep (hm j) (hSm t) (hb j) (hSb t)
      (LatticeProb.indepFun_sum_apply Y hm hind hj) n
  -- the third moment is additive
  have hS3 : ∀ t : Finset ι, ∫ ω, S t ω ^ 3 ∂P = ∑ i ∈ t, ∫ ω, Y i ω ^ 3 ∂P := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [hSdef]
    | insert j t hj ih =>
      rw [hstep j t hj 3, Finset.sum_insert hj, ← ih]
      simp [Finset.sum_range_succ, h0 j, hS1 t, add_comm]
  have habs3 : ∀ i, |∫ ω, Y i ω ^ 3 ∂P| ≤ ∫ ω, |Y i ω| ^ 3 ∂P := fun i => by
    refine le_trans abs_integral_le_integral_abs (le_of_eq ?_)
    simp only [abs_pow]
  have heven : ∀ (i : ι) (k : ℕ), Even k → ∫ ω, |Y i ω| ^ k ∂P = ∫ ω, Y i ω ^ k ∂P :=
    fun i k hk => by simp only [hk.pow_abs]
  show ∫ ω, S s ω ^ 6 ∂P ≤ _
  induction s using Finset.induction_on with
  | empty => simp [hSdef]
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    set A2 := ∑ i ∈ t, ∫ ω, |Y i ω| ^ 2 ∂P with hA2
    set A3 := ∑ i ∈ t, ∫ ω, |Y i ω| ^ 3 ∂P with hA3
    set A4 := ∑ i ∈ t, ∫ ω, |Y i ω| ^ 4 ∂P with hA4
    set A6 := ∑ i ∈ t, ∫ ω, |Y i ω| ^ 6 ∂P with hA6
    set a2 := ∫ ω, |Y j ω| ^ 2 ∂P with ha2
    set a3 := ∫ ω, |Y j ω| ^ 3 ∂P with ha3
    set a4 := ∫ ω, |Y j ω| ^ 4 ∂P with ha4
    set a6 := ∫ ω, |Y j ω| ^ 6 ∂P with ha6
    have hnn : ∀ (i : ι) (k : ℕ), 0 ≤ ∫ ω, |Y i ω| ^ k ∂P := fun i k =>
      integral_nonneg fun ω => by positivity
    have h2 : ∫ ω, S t ω ^ 2 ∂P = A2 := by
      rw [hA2, Finset.sum_congr rfl fun i _ => heven i 2 even_two]
      exact LatticeProb.integral_sq_finsetSum Y hm hind h4 h0 t
    have h4t : ∫ ω, S t ω ^ 4 ∂P ≤ A4 + 3 * A2 ^ 2 := by
      rw [hA4, hA2, Finset.sum_congr rfl fun i _ => heven i 4 (by decide),
        Finset.sum_congr rfl fun i _ => heven i 2 even_two]
      exact LatticeProb.integral_pow_four_finsetSum_le Y hm hind h4 h0 t
    have h3t : |∫ ω, S t ω ^ 3 ∂P| ≤ A3 := by
      rw [hS3]
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => habs3 i)
    have hcross : (∫ ω, Y j ω ^ 3 ∂P) * (∫ ω, S t ω ^ 3 ∂P) ≤ a3 * A3 := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact mul_le_mul (habs3 j) h3t (abs_nonneg _) (hnn j 3)
    have hexp : ∫ ω, S (insert j t) ω ^ 6 ∂P
        = a6 + 15 * a4 * A2 + 20 * ((∫ ω, Y j ω ^ 3 ∂P) * ∫ ω, S t ω ^ 3 ∂P)
          + 15 * a2 * (∫ ω, S t ω ^ 4 ∂P) + ∫ ω, S t ω ^ 6 ∂P := by
      rw [hstep j t hj 6, ha6, ha4, ha2, heven j 6 (by decide), heven j 4 (by decide),
        heven j 2 even_two, ← h2]
      simp [Finset.sum_range_succ, h0 j, hS1 t, Nat.choose]
      ring
    have hA2n : 0 ≤ A2 := Finset.sum_nonneg fun i _ => hnn i 2
    have ha2n : 0 ≤ a2 := hnn j 2
    have ha4n : 0 ≤ a4 := hnn j 4
    have hm4 : 15 * a2 * (∫ ω, S t ω ^ 4 ∂P) ≤ 15 * a2 * (A4 + 3 * A2 ^ 2) :=
      mul_le_mul_of_nonneg_left h4t (by positivity)
    have r1 : 0 ≤ a4 * a2 := mul_nonneg ha4n ha2n
    have r2 : 0 ≤ A2 * a2 ^ 2 := mul_nonneg hA2n (sq_nonneg _)
    have r3 : 0 ≤ a2 ^ 3 := pow_nonneg ha2n 3
    rw [hexp]
    nlinarith [ih, hcross, hm4, r1, r2, r3, sq_nonneg a3]

end DivisibleEndpoint
