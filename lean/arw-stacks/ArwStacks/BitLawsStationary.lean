/-
Independent bits and alternating bits with a fair phase are stationary under shifts.
-/
import ArwStacks.Sampler

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u

namespace BitLaws

/-- A product of copies of one law is invariant under translation of the index. -/
lemma shift_iid {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (n : ℤ) :
    Measure.map (fun (x : ℤ → X) k => x (n + k)) (Measure.infinitePi fun _ : ℤ => μ)
      = Measure.infinitePi fun _ : ℤ => μ := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : ℤ => X) (fun _ : ℤ => μ)
    (Equiv.addLeft n).symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : ℤ => X) (Equiv.addLeft n).symm :
      (ℤ → X) → (ℤ → X)) = fun x k => x (n + k) := by
    funext x k
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : ℤ => X) (Equiv.addLeft n).symm x (n + k)
    have h2 : (Equiv.addLeft n).symm (n + k) = k := by
      rw [Equiv.symm_apply_eq]
      rfl
    rwa [h2] at h1
  rwa [e] at h

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma iid (s : V → ℝ) : Stationary (iidBits s) := by
  refine ⟨by unfold iidBits; infer_instance, fun n => ?_⟩
  have hm : ∀ i : V, Measurable fun (x : ℤ → Bool) k => x (n i + k) := fun i =>
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  refine ⟨measurable_pi_iff.2 fun i => (hm i).comp (measurable_pi_apply i), ?_⟩
  unfold iidBits
  have h := Measure.infinitePi_map_pi
    (μ := fun i : V => Measure.infinitePi fun _ : ℤ => (coin (s i)).toMeasure)
    (f := fun i (x : ℤ → Bool) k => x (n i + k)) hm
  refine h.trans (congrArg _ (funext fun i => ?_))
  exact shift_iid _ _

lemma half_le : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
  have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h]
  exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)

/-- Flipping a fair coin by a constant keeps its law. -/
lemma coin_flip (c : Bool) :
    Measure.map (fun b => xor b c) (coin (1 / 2)).toMeasure = (coin (1 / 2)).toMeasure := by
  rw [PMF.toMeasure_map (fun b => xor b c) _ (measurable_of_finite _)]
  congr 1
  have h : ∀ b, coin (1 / 2) b = 2⁻¹ := by
    intro b
    cases b
    · change 1 - min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹
      rw [half_le, ENNReal.one_sub_inv_two]
    · change min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹
      exact half_le
  have h2 : ∀ b, coin (2⁻¹ : ℝ) b = 2⁻¹ := fun b => by
    rw [← one_div (2 : ℝ)]
    exact h b
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool, h, h b]
  cases b <;> cases c <;> simp [h2]

omit [Fintype V] [DecidableEq V] in
lemma parity : Stationary (parityBits (V := V)) := by
  set P : (V → Bool) → Bits V := fun h i k => xor (h i) (decide (Odd k)) with hP
  have hPm : Measurable P := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    exact (measurable_of_finite fun b : Bool => xor b (decide (Odd k))).comp (measurable_pi_apply i)
  have hpb : parityBits (V := V)
      = Measure.map P (Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure) := rfl
  have hprob : IsProbabilityMeasure (parityBits (V := V)) := by
    rw [hpb]
    exact (Measure.isProbabilityMeasure_map_iff hPm.aemeasurable).2 inferInstance
  refine ⟨hprob, fun n => ?_⟩
  have hsm : Measurable (shiftBits (V := V) n) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k => ?_
    exact (measurable_pi_apply _).comp (measurable_pi_apply i)
  refine ⟨hsm, ?_⟩
  set F : (V → Bool) → (V → Bool) := fun h i => xor (h i) (decide (Odd (n i))) with hF
  have hFm : Measurable F := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_of_finite fun b : Bool => xor b (decide (Odd (n i)))).comp
      (measurable_pi_apply i)
  have hcomm : shiftBits n ∘ P = P ∘ F := by
    funext h i k
    have e : decide (Odd (n i + k)) = xor (decide (Odd (n i))) (decide (Odd k)) := by
      by_cases h1 : Odd (n i) <;> by_cases h2 : Odd k <;>
        simp [h1, h2, Int.odd_add, ← Int.not_odd_iff_even]
    simp only [Function.comp_apply, shiftBits, hP, hF, e, Bool.xor_assoc]
  have hFmap : Measure.map F (Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure)
      = Measure.infinitePi fun _ : V => (coin (1 / 2)).toMeasure := by
    have h := Measure.infinitePi_map_pi (μ := fun _ : V => (coin (1 / 2)).toMeasure)
      (f := fun i b => xor b (decide (Odd (n i)))) (fun i => measurable_of_finite _)
    exact h.trans (congrArg _ (funext fun i => coin_flip _))
  rw [hpb, Measure.map_map hsm hPm, hcomm, ← Measure.map_map hPm hFm, hFmap]

end BitLaws

/-- `BitLawsStationary`. -/
theorem BitLawsStationary_holds (V : Type u) [Fintype V] [DecidableEq V] :
    BitLawsStationary (V := V) :=
  ⟨BitLaws.iid, BitLaws.parity⟩

end ArwStacks
