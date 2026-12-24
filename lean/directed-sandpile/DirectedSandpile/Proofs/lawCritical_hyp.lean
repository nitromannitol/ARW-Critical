-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs

/-! The law of the random translate of the periodic background is stationary, ergodic and
takes values between `0` and `2`. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

/-- The shift vector of an element of the period box. -/
private def lawCritical_hyp_vec (Y : ℕ × ℕ) : Pt 1 := ((Y.1 : ℤ), fun _ => (Y.2 : ℤ))

/-- The representative of `Y + z` in the period box. -/
private def lawCritical_hyp_red (z : Pt 1) (Y : ℕ × ℕ) : ℕ × ℕ :=
  ((((Y.1 : ℤ) + z.1) % 132).toNat, (((Y.2 : ℤ) + z.2 0) % 8).toNat)

/-- The period box. It is irreducible, so that nothing unfolds its `1056` elements. -/
@[irreducible] private def lawCritical_hyp_box : Finset (ℕ × ℕ) :=
  Finset.range 132 ×ˢ Finset.range 8

private theorem lawCritical_hyp_mem_box (Y : ℕ × ℕ) :
    Y ∈ lawCritical_hyp_box ↔ Y.1 < 132 ∧ Y.2 < 8 := by
  unfold lawCritical_hyp_box
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]

private theorem lawCritical_hyp_period (y : Pt 1) (a b : ℤ) :
    eta0 (y + (132 * a, fun _ => 8 * b)) = eta0 y := by
  have ht : (y.1 + 132 * a) % 132 = y.1 % 132 := by omega
  have hp : ∀ t : ℤ, (8 : ℤ) ∣ y.2 0 + 8 * b + t ↔ (8 : ℤ) ∣ y.2 0 + t := fun t => by omega
  have hm : ∀ t : ℤ, (8 : ℤ) ∣ y.2 0 + 8 * b - t ↔ (8 : ℤ) ∣ y.2 0 - t := fun t => by omega
  simp only [eta0, Prod.fst_add, Prod.snd_add, Pi.add_apply, ht, hp, hm]

private theorem lawCritical_hyp_shift (z : Pt 1) (Y : ℕ × ℕ) :
    shift z (shift (lawCritical_hyp_vec Y) eta0) =
      shift (lawCritical_hyp_vec (lawCritical_hyp_red z Y)) eta0 := by
  funext y
  have e : y + z + lawCritical_hyp_vec Y =
      y + lawCritical_hyp_vec (lawCritical_hyp_red z Y) +
        (132 * (((Y.1 : ℤ) + z.1) / 132), fun _ => 8 * (((Y.2 : ℤ) + z.2 0) / 8)) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [lawCritical_hyp_vec, lawCritical_hyp_red, Prod.fst_add]
      omega
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp only [lawCritical_hyp_vec, lawCritical_hyp_red, Prod.snd_add, Pi.add_apply]
      omega
  show eta0 (y + z + lawCritical_hyp_vec Y) =
    eta0 (y + lawCritical_hyp_vec (lawCritical_hyp_red z Y))
  rw [e, lawCritical_hyp_period]

private theorem lawCritical_hyp_inv (z : Pt 1) (Y : ℕ × ℕ)
    (hY : Y ∈ lawCritical_hyp_box) :
    lawCritical_hyp_red (-z) (lawCritical_hyp_red z Y) = Y := by
  rw [lawCritical_hyp_mem_box] at hY
  refine Prod.ext ?_ ?_
  · simp only [lawCritical_hyp_red, Prod.fst_neg]
    omega
  · simp only [lawCritical_hyp_red, Prod.snd_neg, Pi.neg_apply]
    omega

private theorem lawCritical_hyp_mem (z : Pt 1) (Y : ℕ × ℕ) :
    lawCritical_hyp_red z Y ∈ lawCritical_hyp_box := by
  rw [lawCritical_hyp_mem_box]
  simp only [lawCritical_hyp_red]
  omega

private theorem lawCritical_hyp_apply (S : Set (Config 1)) :
    lawCritical S = ∑ Y ∈ lawCritical_hyp_box,
      (1056 : ℝ≥0∞)⁻¹ * S.indicator 1 (shift (lawCritical_hyp_vec Y) eta0) := by
  unfold lawCritical lawCritical_hyp_box
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
  rfl

private theorem lawCritical_hyp_total :
    ∑ _Y ∈ lawCritical_hyp_box, (1056 : ℝ≥0∞)⁻¹ = 1 := by
  unfold lawCritical_hyp_box
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
    nsmul_eq_mul, show ((132 * 8 : ℕ) : ℝ≥0∞) = 1056 by norm_num]
  exact ENNReal.mul_inv_cancel (by norm_num) (ENNReal.ofNat_ne_top)

/-- l. 160: (H1) and (H2) with `η_max = 2`. -/
theorem lawCritical_hyp : Hyp lawCritical 0 2 := by
  have hsm : ∀ z : Pt 1, Measurable (shift z : Config 1 → Config 1) := fun z =>
    measurable_pi_iff.2 fun y => measurable_pi_apply (y + z)
  refine ⟨⟨?_⟩, fun z => ⟨hsm z, ?_⟩, fun S _ hinv => ?_, ?_⟩
  · rw [lawCritical_hyp_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact lawCritical_hyp_total
  · refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply (hsm z) hS, lawCritical_hyp_apply, lawCritical_hyp_apply]
    apply Finset.sum_nbij' (lawCritical_hyp_red z) (lawCritical_hyp_red (-z))
    · intro Y _
      exact lawCritical_hyp_mem z Y
    · intro Y _
      exact lawCritical_hyp_mem (-z) Y
    · intro Y hY
      exact lawCritical_hyp_inv z Y hY
    · intro Y hY
      have h := lawCritical_hyp_inv (-z) Y hY
      rw [neg_neg] at h
      exact h
    · intro Y _
      rw [← lawCritical_hyp_shift]
      rfl
  · have hmem : ∀ z : Pt 1, (shift z eta0 ∈ S ↔ eta0 ∈ S) := fun z => by
      conv_rhs => rw [← hinv z]
      rfl
    rw [lawCritical_hyp_apply]
    by_cases h0 : eta0 ∈ S
    · right
      rw [← lawCritical_hyp_total]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [Set.indicator_of_mem ((hmem _).2 h0), Pi.one_apply, mul_one]
    · left
      refine Finset.sum_eq_zero fun Y _ => ?_
      rw [Set.indicator_of_notMem (mt (hmem _).1 h0), mul_zero]
  · rw [ae_iff, lawCritical_hyp_apply]
    refine Finset.sum_eq_zero fun Y _ => ?_
    rw [Set.indicator_of_notMem, mul_zero]
    refine fun h => h fun z => ?_
    simp only [shift, eta0]
    split_ifs <;> omega

end DirectedSandpile
