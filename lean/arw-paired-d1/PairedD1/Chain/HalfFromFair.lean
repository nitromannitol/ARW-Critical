/-
The sandpile form of l.706: having no particle in the right half is rare. The event decreases with
the pattern, so the fair bits bound it, and the right half has at least `n / 2` sites.
-/
import PairedD1.Common.CoinHalf
import PairedD1.Pile.Statements

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped ENNReal

namespace ArwPaired

namespace HalfProof

lemma half_card (n : ℕ) :
    n / 2 ≤ (Finset.univ.filter fun i : Fin n => n ≤ 2 * (i.1 + 1)).card := by
  have h : ∀ k ∈ Finset.range (n / 2), n - 1 - k < n := fun k hk => by
    have := Finset.mem_range.1 hk
    omega
  have := Finset.card_le_card_of_injOn (s := (Finset.range (n / 2)).attach)
    (t := Finset.univ.filter fun i : Fin n => n ≤ 2 * (i.1 + 1))
    (fun k => ⟨n - 1 - k.1, h k.1 k.2⟩) (fun k _ => by
      have := Finset.mem_range.1 k.2
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      omega) (fun a _ b _ hab => by
      have h1 := Finset.mem_range.1 a.2
      have h2 := Finset.mem_range.1 b.2
      have h3 := Fin.mk.inj hab
      exact Subtype.ext (by omega))
  simpa using this

end HalfProof

open HalfProof in
theorem HalfFromFair_holds : HalfFromFair := by
  intro hF n
  set A : Set (Fin n → Bool) := {x | ∀ i : Fin n, n ≤ 2 * (i.1 + 1) → x i = false} with hA
  set H := Finset.univ.filter fun i : Fin n => n ≤ 2 * (i.1 + 1) with hH
  have hlow : IsLowerSet A := by
    intro x y hle hx i hi
    have h : y i ≤ x i := hle i
    rw [hx i hi] at h
    exact le_bot_iff.1 h
  have hpi : A = Set.pi (↑H) fun _ => {false} := by
    ext x
    simp [hA, hH]
  have hval : (Measure.infinitePi fun _ : Fin n => (coin (1 / 2)).toMeasure) A
      = (2⁻¹ : ℝ≥0∞) ^ H.card := by
    rw [hpi, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    simp only [coin_apply_half, Finset.prod_const]
  refine (hF n A hlow).trans ?_
  rw [measureReal_def, hval, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ← one_div]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (half_card n)

end ArwPaired

#print axioms ArwPaired.HalfFromFair_holds
