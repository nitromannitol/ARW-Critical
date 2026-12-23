import ArwDensity.StackProb

/-!
Almost surely every site has infinitely many jumps to each neighbour in its stack.
-/

open MeasureTheory ArwMonotonicity Filter
open scoped NNReal ENNReal Topology

namespace ArwDensity

theorem jumpsOften_holds : JumpsOften := by
  intro d lam r hd hlam
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  have hsing : ∀ a : Instr d, MeasurableSet {a} := fun _ => trivial
  have hc : ∀ p : Fin d × Bool, instrLaw d lam {some p}ᶜ < 1 := by
    intro p
    have hpos : instrLaw d lam {some p} ≠ 0 := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
      have hle : ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) ≤ instrLaw d lam {some p} := by
        unfold instrLaw
        simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
        refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
          (Finset.mem_univ p)))
        simp [Measure.smul_apply, Measure.dirac_apply' _ (hsing _)]
      have : 0 < ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) :=
        ENNReal.ofReal_pos.2 (by positivity)
      exact (this.trans_le hle).ne'
    rw [prob_compl_eq_one_sub (hsing _)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos
  have hmiss : ∀ (p : Fin d × Bool) (n : ℕ), ν {w | ∀ j, n ≤ j → w j ≠ some p} = 0 := by
    intro p n
    have hle : ∀ m : ℕ, ν {w | ∀ j, n ≤ j → w j ≠ some p} ≤ instrLaw d lam {some p}ᶜ ^ m := by
      intro m
      have hbox : ν (Set.pi ((Finset.range m).image (n + ·) : Set ℕ) fun _ => {some p}ᶜ) =
          instrLaw d lam {some p}ᶜ ^ m := by
        rw [hν, Measure.infinitePi_pi _ (fun _ _ => (hsing _).compl), Finset.prod_const,
          Finset.card_image_of_injective _ (add_right_injective n), Finset.card_range]
      rw [← hbox]
      refine measure_mono fun w hw => ?_
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
      exact hw _ (Nat.le_add_right n i)
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (hc p)) hle)
      zero_le
  have hae : ∀ x : Site d, ∀ p : Fin d × Bool, ∀ n : ℕ,
      ∀ᵐ ω ∂stackMeasure d lam r, ∃ j, n ≤ j ∧ ω.2 x j = some p := by
    intro x p n
    have hm : MeasurableSet {w : ℕ → Instr d | ∃ j, n ≤ j ∧ w j = some p} := by
      have : {w : ℕ → Instr d | ∃ j, n ≤ j ∧ w j = some p}
          = ⋃ j, ⋃ _ : n ≤ j, (fun w : ℕ → Instr d => w j) ⁻¹' {some p} := by
        ext w
        simp
      rw [this]
      exact .iUnion fun j => .iUnion fun _ => measurable_pi_apply j (hsing _)
    have h1 : ∀ᵐ w ∂ν, ∃ j, n ≤ j ∧ w j = some p := by
      rw [ae_iff]
      refine measure_mono_null (fun w hw j hj e => hw ⟨j, hj, e⟩) (hmiss p n)
    have hmp : MeasurePreserving (fun ω : Stacks d => ω.2 x) (stackMeasure d lam r) ν := by
      unfold stackMeasure
      exact (measurePreserving_eval_infinitePi (fun _ : Site d => ν) x).comp
        measurePreserving_snd
    have h2 := h1
    rw [← hmp.map_eq] at h2
    exact (ae_map_iff hmp.measurable.aemeasurable hm).1 h2
  have hall : ∀ᵐ ω ∂stackMeasure d lam r, ∀ x : Site d, ∀ p : Fin d × Bool, ∀ n : ℕ,
      ∃ j, n ≤ j ∧ ω.2 x j = some p :=
    ae_all_iff.2 fun x => ae_all_iff.2 fun p => ae_all_iff.2 fun n => hae x p n
  filter_upwards [hall] with ω hω x p M
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hkj, hj⟩ := hω x p k
    refine ⟨j + 1, Nat.succ_le_of_lt (lt_of_le_of_lt hk ?_)⟩
    unfold jumpsTo
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))) |>.2 ⟨j, ?_, ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self j), p, hj, rfl⟩
    · exact fun h => absurd (Finset.mem_range.1 (Finset.mem_filter.1 h).1) (by omega)

end ArwDensity
