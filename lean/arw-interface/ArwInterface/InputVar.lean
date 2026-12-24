/-
The input term for independent uniform addition sites. When the `n` addition sites are
independent and uniform on `1, ..., n`, the input term is almost surely a sum of `n` independent
bounded terms, one for each addition. Each term is centred, so the input term is centred, and
its second moment is the sum of the second moments of the terms.
-/
import ArwInterface.VarPieces
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ArwInterface

/-- A function on the sites `1, ..., n`, extended by zero to all natural numbers. -/
private noncomputable def cut (n : ℕ) (h : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x ∈ Finset.Icc 1 n then h x else 0

/-- When every addition lands in `1, ..., n`, the input term is the sum over the additions of
the kernel at the addition site minus an `n`-th of the mean of the odometer. -/
private lemma inputA_eq {Ω : Type*} (n i : ℕ) (X : Fin n → Ω → ℕ) (ω : Ω) (hn : 1 ≤ n)
    (hX : ∀ r, X r ω ∈ Finset.Icc 1 n)
    (hsum : ∑ j ∈ Finset.Icc 1 n, greenK n i j = meanOdo n i) :
    inputA n i X ω = ∑ r, (greenK n i (X r ω) - meanOdo n i / n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  have h1 : ∑ j ∈ Finset.Icc 1 n,
      greenK n i j * ((Finset.univ.filter fun r => X r ω = j).card : ℝ)
      = ∑ r, greenK n i (X r ω) := by
    calc _ = ∑ j ∈ Finset.Icc 1 n, ∑ r ∈ Finset.univ with X r ω = j, greenK n i j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ r, greenK n i (X r ω) :=
          Finset.sum_fiberwise_of_maps_to' (fun r _ => hX r) _
  have h2 : inputA n i X ω = ∑ r, greenK n i (X r ω) - meanOdo n i := by
    rw [← h1, ← hsum, ← Finset.sum_sub_distrib]
    unfold inputA
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel₀ _ hn0]

/-- A site that is uniform on `1, ..., n` lies there almost surely. -/
private lemma ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (Y : Ω → ℕ) (hY : Measurable Y)
    (hunif : ∀ j ∈ Finset.Icc 1 n, P.real {ω | Y ω = j} = 1 / (n : ℝ)) :
    ∀ᵐ ω ∂P, Y ω ∈ Finset.Icc 1 n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  have hs : MeasurableSet (Y ⁻¹' (Finset.Icc 1 n : Set ℕ)) := hY (Finset.measurableSet _)
  have h0 : ∑ j ∈ Finset.Icc 1 n, P.real (Y ⁻¹' {j}) = ∑ _j ∈ Finset.Icc 1 n, 1 / (n : ℝ) :=
    Finset.sum_congr rfl hunif
  have h1 : P.real (Y ⁻¹' (Finset.Icc 1 n : Set ℕ)) = 1 := by
    rw [← sum_measureReal_preimage_singleton _ (fun j _ => hY (measurableSet_singleton j)),
      h0, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one_div_cancel hn0]
  have h2 : P (Y ⁻¹' (Finset.Icc 1 n : Set ℕ)) = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]; exact h1
  refine (ae_iff_measure_eq (p := fun ω => Y ω ∈ Finset.Icc 1 n) hs.nullMeasurableSet).2 ?_
  rw [measure_univ]
  exact h2

/-- The mean of a function of a uniform site, for a function extended by zero. -/
private lemma integral_cut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (Y : Ω → ℕ) (hY : Measurable Y)
    (hunif : ∀ j ∈ Finset.Icc 1 n, P.real {ω | Y ω = j} = 1 / (n : ℝ)) (h : ℕ → ℝ) :
    ∫ ω, cut n h (Y ω) ∂P = (∑ j ∈ Finset.Icc 1 n, h j) / n := by
  have hpt : ∀ ω, cut n h (Y ω)
      = ∑ j ∈ Finset.Icc 1 n, {ω | Y ω = j}.indicator (fun _ => h j) ω := by
    intro ω
    simp [cut, Set.indicator_apply]
  simp_rw [hpt]
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_indicator_const (h j)
      (show MeasurableSet {ω | Y ω = j} from hY (measurableSet_singleton j)), hunif j hj,
      smul_eq_mul]
    ring
  · intro j _
    exact (integrable_const (h j)).indicator (hY (measurableSet_singleton j))

/-- A function extended by zero is bounded by the sum of its absolute values on the sites. -/
private lemma norm_cut_le (n : ℕ) (h : ℕ → ℝ) (x : ℕ) :
    ‖cut n h x‖ ≤ ∑ j ∈ Finset.Icc 1 n, |h j| := by
  unfold cut
  split_ifs with hx
  · rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |h j|) (fun j _ => abs_nonneg _) hx
  · rw [norm_zero]
    exact Finset.sum_nonneg fun j _ => abs_nonneg (h j)

/-- For independent uniform addition sites the input term is the sum of `n` independent centred
terms, one for each addition, and its second moment is `∑ G_ij ^ 2 - m_i ^ 2 / n`. -/
theorem inputVar_of_varSums : VarSums → InputVar := by
  intro hV Ω _ P _ n i X hi hin hXm hind hunif
  have hn : 1 ≤ n := hi.trans hin
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  obtain ⟨hsum, -⟩ := hV n i hi hin
  refine ⟨fun ω hω => inputA_eq n i X ω hn hω hsum, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun x => greenK n i x - meanOdo n i / n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Ω → ℝ, Y = fun r ω => cut n f (X r ω) := ⟨_, rfl⟩
  -- The terms are measurable, bounded, independent and centred.
  have hYm : ∀ r, Measurable (Y r) := fun r => by
    rw [hY]; exact (measurable_of_countable (cut n f)).comp (hXm r)
  have hmem : ∀ r, MemLp (Y r) 2 P := fun r =>
    MemLp.of_bound (hYm r).aestronglyMeasurable (∑ j ∈ Finset.Icc 1 n, |f j|)
      (ae_of_all _ fun ω => by rw [hY]; exact norm_cut_le n f (X r ω))
  have hint : ∀ r, Integrable (Y r) P := fun r => (hmem r).integrable one_le_two
  have hindY : iIndepFun Y P := by
    rw [hY]; exact hind.comp (fun _ => cut n f) (fun _ => measurable_of_countable _)
  have hmean : ∀ r, ∫ ω, Y r ω ∂P = 0 := by
    intro r
    calc ∫ ω, Y r ω ∂P = ∫ ω, cut n f (X r ω) ∂P := by rw [hY]
      _ = (∑ j ∈ Finset.Icc 1 n, f j) / n := integral_cut (X r) (hXm r) (hunif r) f
      _ = 0 := by
        simp only [hf, Finset.sum_sub_distrib, hsum, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul, mul_div_cancel₀ _ hn0, sub_self, zero_div]
  have hsq : ∀ r, ∫ ω, Y r ω ^ 2 ∂P = (∑ j ∈ Finset.Icc 1 n, f j ^ 2) / n := by
    intro r
    calc ∫ ω, Y r ω ^ 2 ∂P = ∫ ω, cut n (fun x => f x ^ 2) (X r ω) ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          simp only [hY, cut]
          split_ifs <;> simp
      _ = _ := integral_cut (X r) (hXm r) (hunif r) _
  -- Almost surely the input term is the sum of the terms.
  have hae : inputA n i X =ᵐ[P] ∑ r, Y r := by
    have hall : ∀ᵐ ω ∂P, ∀ r, X r ω ∈ Finset.Icc 1 n :=
      ae_all_iff.2 fun r => ae_mem hn (X r) (hXm r) (hunif r)
    filter_upwards [hall] with ω hω
    rw [inputA_eq n i X ω hn hω hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [hY, cut, ite_eq_left (hω r), hf]
  have hS0 : ∫ ω, (∑ r, Y r) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun r _ => hint r]
    exact Finset.sum_eq_zero fun r _ => hmean r
  have hae2 : (fun ω => inputA n i X ω ^ 2) =ᵐ[P] fun ω => (∑ r, Y r) ω ^ 2 :=
    hae.mono fun ω h => by simp only [h]
  refine ⟨by rw [integral_congr_ae hae]; exact hS0, ?_⟩
  rw [integral_congr_ae hae2,
    ← variance_of_integral_eq_zero
      (Finset.aemeasurable_sum _ fun r _ => (hYm r).aemeasurable) hS0,
    IndepFun.variance_sum (fun r _ => hmem r) (fun r _ s _ hrs => hindY.indepFun hrs),
    Finset.sum_congr rfl fun r _ => variance_of_integral_eq_zero (hYm r).aemeasurable (hmean r),
    Finset.sum_congr rfl fun r _ => hsq r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn0]
  -- Expand the square of `G_ij - m_i / n` and use `∑ G_ij = m_i`.
  have hexp : ∑ j ∈ Finset.Icc 1 n, f j ^ 2
      = ∑ j ∈ Finset.Icc 1 n, greenK n i j ^ 2
        + (-2 * (meanOdo n i / n)) * ∑ j ∈ Finset.Icc 1 n, greenK n i j
        + ∑ _j ∈ Finset.Icc 1 n, (meanOdo n i / n) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hf]
    ring
  have h3 : (n : ℝ) * (meanOdo n i / n) ^ 2 = meanOdo n i * (meanOdo n i / n) := by
    rw [pow_two, ← mul_assoc, mul_div_cancel₀ _ hn0]
  rw [hexp, hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, h3]
  ring

end ArwInterface
