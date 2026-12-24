/-
The models of activated random walk and of the stochastic sandpile exist (`ModelsExist`), and on
finitely many sites their bit laws are `iidBits` and `parityBits`. The bit law of one site is
stationary by the two computations of `ArwStacks/BitLawsStationary.lean`; that the critical density
is at most `1` is the density theorem.
-/
import PairedD1.Common.Model
import ArwStacks.BitLawsStationary
import ArwDensity.DensityConjectureFinal

open MeasureTheory ArwStacks ArwDensity ArwHyper
open scoped ENNReal

namespace ArwPaired

private lemma coin_false_lt_one {s : ℝ} (hs : 0 < s) : coin s false < 1 := by
  change 1 - min (ENNReal.ofReal s) 1 < 1
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (lt_min (ENNReal.ofReal_pos.2 hs) zero_lt_one).ne'

private lemma walk_model (lam : ℝ) (hlam : 0 < lam) :
    ∃ M : Model, M.bits = walkRow lam ∧ M.rho = rhoC 1 lam := by
  have hprob : IsProbabilityMeasure (walkRow lam) := by
    unfold walkRow; infer_instance
  refine ⟨⟨walkRow lam, rhoC 1 lam, hprob, fun n => ?_, NNReal.coe_nonneg _, ?_, ?_⟩, rfl, rfl⟩
  · exact ⟨measurable_pi_iff.2 fun k => measurable_pi_apply _, BitLaws.shift_iid _ n⟩
  · exact_mod_cast (density_conjecture_holds 1 lam le_rfl hlam).2.1
  · have he : (walkRow lam).map (fun s => s 0) = (coin (lam / (1 + lam))).toMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure) 0
    have h : walkRow lam {s | s 0 = false} = coin (lam / (1 + lam)) false := by
      rw [← PMF.toMeasure_apply_singleton (coin (lam / (1 + lam))) false
          (measurableSet_singleton _), ← he,
        Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
      rfl
    rw [h]
    exact coin_false_lt_one (by positivity)

private lemma parity_measurable : Measurable fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)) :=
  measurable_of_countable _

private lemma parity_shift (n : ℤ) :
    MeasurePreserving (fun (s : ℤ → Bool) k => s (n + k)) parityRow parityRow := by
  have hsm : Measurable fun (s : ℤ → Bool) k => s (n + k) :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  refine ⟨hsm, ?_⟩
  have hf : Measurable fun b : Bool => xor b (decide (Odd n)) := measurable_of_finite _
  have hcomm : (fun (s : ℤ → Bool) k => s (n + k)) ∘
        (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)))
      = (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) ∘
        fun b => xor b (decide (Odd n)) := by
    funext h k
    have e : decide (Odd (n + k)) = xor (decide (Odd n)) (decide (Odd k)) := by
      by_cases h1 : Odd n <;> by_cases h2 : Odd k <;>
        simp [h1, h2, Int.odd_add, ← Int.not_odd_iff_even]
    simp only [Function.comp_apply, e, Bool.xor_assoc]
  unfold parityRow
  rw [Measure.map_map hsm parity_measurable, hcomm, ← Measure.map_map parity_measurable hf,
    BitLaws.coin_flip]

private lemma parity_model (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : (pileModels ρ).Nonempty := by
  have hprob : IsProbabilityMeasure parityRow :=
    (Measure.isProbabilityMeasure_map_iff parity_measurable.aemeasurable).2 inferInstance
  refine ⟨⟨parityRow, ρ, hprob, parity_shift, hρ.1, hρ.2, ?_⟩, rfl, rfl⟩
  have hs : MeasurableSet {s : ℤ → Bool | s 0 = false} := by
    have h0 : Measurable fun s : ℤ → Bool => s 0 := measurable_pi_apply 0
    exact h0 (measurableSet_singleton false)
  have h : parityRow {s | s 0 = false} = coin (1 / 2) false := by
    unfold parityRow
    rw [Measure.map_apply parity_measurable hs,
      ← PMF.toMeasure_apply_singleton (coin (1 / 2)) false (measurableSet_singleton _)]
    congr 1
    ext b
    simp
  rw [h]
  exact coin_false_lt_one (by norm_num)

theorem ModelsExist_holds : ModelsExist := by
  refine ⟨walk_model, parity_model, fun V _ M => ⟨fun lam _ h => ?_, fun h => ?_⟩⟩
  · unfold Model.all iidBits
    rw [h]
    rfl
  · unfold Model.all parityBits
    rw [h]
    exact (Measure.infinitePi_map_pi (μ := fun _ : V => (coin (1 / 2)).toMeasure)
      (f := fun _ (b : Bool) (k : ℤ) => xor b (decide (Odd k))) (fun _ => parity_measurable)).symm

end ArwPaired

#print axioms ArwPaired.ModelsExist_holds
