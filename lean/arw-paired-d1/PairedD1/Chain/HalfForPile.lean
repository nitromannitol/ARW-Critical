/-
The sandpile form of the premise `EmptyHalf` of the common part: the bits of a sandpile model are
the parity bits, and a single bit is `false` with probability `1 / 2`.
-/
import PairedD1.Chain.StatLine
import PairedD1.Pile.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped ENNReal Classical

namespace ArwPaired

namespace PileHalfProof

/-- `piFin` is the law of the line read on `Fin n`. -/
lemma piFin_eq (lam : Model) (n : ℕ) (A : Set (Fin n → Bool))
    [IsFiniteMeasure ((lineZ n).stat (lam.all (Fin n)))] :
    piFin lam n A = ((lineZ n).stat (lam.all (Fin n))).real A := by
  set e : (seg 1 n → Bool) ≃ (Fin n → Bool) :=
    (Equiv.ofBijective _ (LineProof.segSite_bijective n)).symm.arrowCongr (Equiv.refl Bool) with he
  have hev : ∀ y, e y = fun i => y (segSite n i) := fun y => by
    funext i
    simp [he, Equiv.arrowCongr]
  have hA : A = ↑(Finset.univ.filter (· ∈ A)) := by
    ext x
    simp
  conv_rhs => rw [hA]
  rw [← sum_measureReal_singleton]
  unfold piFin lineStat
  refine Finset.sum_equiv e (fun y => ?_) fun y _ => ?_
  · simp [hev]
  · rw [hev]
    rfl

lemma zero_bit (lam : Model) (h : lam.bits = parityRow) :
    lam.bits.real {s | s 0 = false} = 1 / 2 := by
  have hm : Measurable fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)) :=
    measurable_of_countable _
  have hs : MeasurableSet {s : ℤ → Bool | s 0 = false} :=
    measurableSet_eq_fun (measurable_pi_apply (0 : ℤ)) measurable_const
  have hpre : (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) ⁻¹' {s | s 0 = false}
      = {false} := by
    ext b
    simp
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h' : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
    rw [h2]; exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
  have hc : (coin (1 / 2)).toMeasure {false} = 2⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false), coin,
      PMF.ofFintype_apply]
    simp only [Bool.cond_false, h', ENNReal.one_sub_inv_two]
  rw [h, measureReal_def, parityRow, Measure.map_apply hm hs, hpre, hc]
  simp

end PileHalfProof

open PileHalfProof in
theorem HalfForPile_holds : HalfForPile := by
  intro hM hE ρ lam hlam n
  have hbits : lam.bits = parityRow := hlam.1
  have hall : lam.all (Fin n) = parityBits := (hM.2.2 (Fin n) lam).2 hbits
  have : IsFiniteMeasure ((lineZ n).stat (lam.all (Fin n))) := by
    rw [hall]
    unfold Net.stat Net.lawF
    infer_instance
  rw [piFin_eq, zero_bit lam hbits, hall]
  exact hE n

end ArwPaired

#print axioms ArwPaired.HalfForPile_holds
