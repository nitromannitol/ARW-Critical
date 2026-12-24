/-
Two facts about the instruction stacks: every list has infinitely many jumps, and the sum of the
signs of the jumps emitted from a site is the sum of the signs of the instructions used there.
-/
import ArwInterface.ConsPieces
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

/-- A sum over the first marked positions is a sum over all positions of a function which vanishes
at the unmarked ones. -/
private lemma sum_nth_eq_sum (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℤ)
    (hf : ∀ t, ¬p t → f t = 0) (c : ℕ) :
    ∑ k ∈ Finset.range (Nat.count p c), f (Nat.nth p k) = ∑ t ∈ Finset.range c, f t := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ (n := c), ← ih, Nat.count_succ]
    split_ifs with h
    · rw [Finset.sum_range_succ, Nat.nth_count h]
    · rw [hf c h, add_zero, add_zero]

theorem usedSigns_holds : UsedSigns := by
  intro n j ω
  have e : modelU n j ω = Nat.count (fun t => ω.2.2 (pt j) t ≠ none) ((final n ω).2.1 (pt j)) := by
    rw [Nat.count_eq_card_filter_range]
    rfl
  rw [e]
  refine sum_nth_eq_sum (fun t => ω.2.2 (pt j) t ≠ none) (fun t => signOf (ω.2.2 (pt j) t))
    (fun t ht => ?_) _
  have h : ω.2.2 (pt j) t = none := not_not.1 ht
  simp only [h, signOf]

theorem infiniteJumps_holds : InfiniteJumps := by
  intro lam hlam
  have := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  set ν : Measure (ℕ → Instr 1) := Measure.infinitePi fun _ : ℕ => instrLaw 1 lam with hν
  have hnone : instrLaw 1 lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
    unfold instrLaw
    simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := ({none} : Set (Instr 1))))]
  have hlt : instrLaw 1 lam {none} < 1 := by
    rw [hnone, ENNReal.ofReal_lt_one, div_lt_one (by linarith)]
    linarith
  have hmiss : ∀ n : ℕ, ν {w | ∀ t, n ≤ t → w t = none} = 0 := by
    intro n
    have hle : ∀ m : ℕ, ν {w | ∀ t, n ≤ t → w t = none} ≤ instrLaw 1 lam {none} ^ m := by
      intro m
      have hsub : {w : ℕ → Instr 1 | ∀ t, n ≤ t → w t = none}
          ⊆ Set.pi (Finset.Ico n (n + m)) fun _ => {none} :=
        fun w hw t ht => hw t (Finset.mem_Ico.1 ht).1
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [hν, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), Finset.prod_const,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
      zero_le
  have hone : ∀ᵐ w ∂ν, {t | w t ≠ none}.Infinite := by
    have h : ∀ᵐ w ∂ν, ∀ n : ℕ, ∃ t, n ≤ t ∧ w t ≠ none := by
      refine ae_all_iff.2 fun n => ?_
      rw [ae_iff]
      exact measure_mono_null (fun w hw t ht => by_contra fun e => hw ⟨t, ht, e⟩) (hmiss n)
    filter_upwards [h] with w hw
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨t, ht, e⟩ := hw (a + 1)
    exact ⟨t, e, ht⟩
  unfold insLaw
  exact ae_all_iff.2 fun y =>
    (measurePreserving_eval_infinitePi (fun _ : Site 1 => ν) y).quasiMeasurePreserving.ae hone

end ArwInterface
