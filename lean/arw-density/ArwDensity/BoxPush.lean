import ArwDensity.MoveLawSpec
import ArwDensity.StackProb

/-!
The numbers of particles and the instructions on a finite box of `ℤ^d` are the Poisson input and
the instructions of the finite network `grid`.
-/

open MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped NNReal ENNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

lemma nbr_injective (x : Site d) : Function.Injective (nbr x) := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  have hk := congrFun h k
  by_cases hkk : k = k'
  · subst hkk
    simp only [nbr, Function.update_self] at hk
    cases b <;> cases b' <;> simp at hk ⊢
  · simp only [nbr, Function.update_self, Function.update_of_ne hkk] at hk
    cases b <;> simp at hk

lemma adj_nbr (x : Site d) (p : Fin d × Bool) : Adj x (nbr x p) := by
  obtain ⟨k, b⟩ := p
  unfold Adj
  rw [Finset.sum_eq_single k]
  · simp only [nbr, Function.update_self]
    cases b <;> simp
  · intro j _ hj
    simp [nbr, Function.update_of_ne hj]
  · simp

lemma sum_nbr_eq (x y : Site d) (c : ℝ) :
    (∑ p, if nbr x p = y then c else 0) = if Adj x y then c else 0 := by
  by_cases h : Adj x y
  · obtain ⟨p, hp⟩ := exists_nbr_of_adj h
    rw [ite_eq_left h, Finset.sum_eq_single p]
    · rw [ite_eq_left hp.symm]
    · intro q _ hq
      exact ite_eq_right fun e => hq (nbr_injective x (e.trans hp))
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun e => h (by rw [← e]; exact adj_nbr x p)

lemma instrLaw_real (hd : 1 ≤ d) (hlam : 0 < lam) (A : Set (Instr d)) [DecidablePred (· ∈ A)] :
    (instrLaw d lam).real A =
      (if none ∈ A then lam / (1 + lam) else 0)
        + ∑ p, if some p ∈ A then 1 / ((1 + lam) * (2 * d)) else 0 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (0 : ℝ) ≤ lam / (1 + lam) := by positivity
  have h2 : (0 : ℝ) ≤ 1 / ((1 + lam) * (2 * d)) := by positivity
  have hA : MeasurableSet A := trivial
  have e : instrLaw d lam A =
      ENNReal.ofReal (if none ∈ A then lam / (1 + lam) else 0)
        + ∑ p, ENNReal.ofReal (if some p ∈ A then 1 / ((1 + lam) * (2 * d)) else 0) := by
    unfold instrLaw
    simp only [Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
      Measure.dirac_apply' _ hA, smul_eq_mul]
    congr 1
    · by_cases h : none ∈ A <;> simp [h]
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : some p ∈ A <;> simp [h]
  have n1 : (0 : ℝ) ≤ if none ∈ A then lam / (1 + lam) else 0 := by split_ifs <;> linarith
  have n2 : ∀ p, (0 : ℝ) ≤ if some p ∈ A then 1 / ((1 + lam) * (2 * d)) else 0 := fun p => by
    split_ifs <;> linarith
  rw [measureReal_def, e, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => n2 p),
    ← ENNReal.ofReal_add n1 (Finset.sum_nonneg fun p _ => n2 p),
    ENNReal.toReal_ofReal (add_nonneg n1 (Finset.sum_nonneg fun p _ => n2 p))]

/-- Two probability measures on a finite set which agree on all points but one are equal. -/
lemma ext_of_singleton_ne {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a : α) (h : ∀ b, b ≠ a → μ.real {b} = ν.real {b}) : μ = ν := by
  have key : ∀ (κ : Measure α) [IsProbabilityMeasure κ],
      κ.real {a} = 1 - ∑ b ∈ Finset.univ.erase a, κ.real {b} := by
    intro κ _
    have hs : ∑ b, κ.real {b} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hs
    linarith
  refine Measure.ext_of_singleton fun b => ?_
  have hb : μ.real {b} = ν.real {b} := by
    by_cases hba : b = a
    · subst hba
      rw [key μ, key ν]
      congr 1
      exact Finset.sum_congr rfl fun c hc => h c (Finset.ne_of_mem_erase hc)
    · exact h b hba
  exact (measureReal_eq_measureReal_iff).1 hb

lemma instrLaw_map_moveOf (hd : 1 ≤ d) (hlam : 0 < lam) (V : Finset (Site d)) (v : V) :
    (instrLaw d lam).map (moveOf V v) = moveLaw (grid d lam V) v := by
  have hN : Admissible (grid d lam V) := gridAdmissible d hd lam hlam V
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := isProbabilityMeasure_moveLaw hN v
  have hm : Measurable (moveOf V v) := measurable_from_top
  have := (Measure.isProbabilityMeasure_map_iff (μ := instrLaw d lam) hm.aemeasurable).2 inferInstance
  refine ext_of_singleton_ne _ _ (some none) fun m hm' => ?_
  classical
  rw [map_measureReal_apply hm (measurableSet_singleton m), moveLaw_real hN,
    instrLaw_real hd hlam]
  have hs : sleepProb (grid d lam V) v = lam / (1 + lam) := rfl
  rcases m with _ | _ | j
  · have h1 : ∀ p, moveOf V v (some p) ≠ none := fun p => by
      simp only [moveOf]
      split_ifs <;> simp
    have h0 : moveOf V v none = none := rfl
    simp [h0, h1, hs]
  · exact absurd rfl hm'
  · have h0 : moveOf V v none ≠ some (some j) := by simp [moveOf]
    have h1 : ∀ p, moveOf V v (some p) = some (some j) ↔ nbr (v : Site d) p = (j : Site d) := by
      intro p
      simp only [moveOf]
      split_ifs with h
      · simp [Subtype.ext_iff]
      · simp only [Option.some.injEq, reduceCtorEq, false_iff]
        exact fun e => h (e ▸ j.2)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h0, ite_false, h1, zero_add]
    rw [sum_nbr_eq, hs]
    have hP : (grid d lam V).P v j =
        if Adj (v : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0 := rfl
    rw [hP]
    have : (1 + lam) ≠ 0 := by positivity
    split_ifs
    · field_simp
      ring
    · simp

theorem boxPush_holds : BoxPush := by
  intro d lam r hd hlam V
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set f : (Site d → ℕ) → (V → ℕ) := fun a v => a v with hf
  set g : (Site d → ℕ → Instr d) → MStacks V := fun b v k => moveOf V v (b v k) with hg
  have hmf : Measurable f := by fun_prop
  have hmo : ∀ v : V, Measurable (moveOf V v) := fun v => measurable_from_top
  have hmg : Measurable g := by
    rw [hg]
    refine Measurable.of_eval fun v => Measurable.of_eval fun k => ?_
    exact (hmo v).comp ((measurable_pi_apply k).comp (measurable_pi_apply (v : Site d)))
  have hF : (fun ω : Stacks d => ((fun v : V => ω.1 v), boxMoves V ω)) = Prod.map f g := rfl
  rw [hF]
  refine ⟨hmf.prodMap hmg, ?_⟩
  unfold stackMeasure
  rw [← Measure.map_prod_map _ _ hmf hmg]
  congr 1
  · exact Measure.infinitePi_map_restrict (fun _ : Site d => poissonMeasure r) (I := V)
  · set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
    set h : (V → ℕ → Instr d) → MStacks V := fun b v k => moveOf V v (b v k) with hh
    have hmh : Measurable h := by
      rw [hh]
      refine Measurable.of_eval fun v => Measurable.of_eval fun k => ?_
      exact (hmo v).comp ((measurable_pi_apply k).comp (measurable_pi_apply v))
    have hcomp : g = h ∘ Finset.restrict V := rfl
    rw [hcomp, ← Measure.map_map hmh (Finset.measurable_restrict V),
      Measure.infinitePi_map_restrict (fun _ : Site d => ν) (I := V),
      ← Measure.infinitePi_eq_pi]
    have hmk : ∀ v : V, Measurable fun (w : ℕ → Instr d) (k : ℕ) => moveOf V v (w k) :=
      fun v => Measurable.of_eval fun k => (hmo v).comp (measurable_pi_apply k)
    rw [hh, Measure.infinitePi_map_pi (fun _ : V => ν)
      (f := fun (v : V) (w : ℕ → Instr d) (k : ℕ) => moveOf V v (w k)) hmk]
    unfold moveMeasure
    congr 1
    funext v
    rw [hν, Measure.infinitePi_map_pi (fun _ : ℕ => instrLaw d lam)
      (f := fun _ : ℕ => moveOf V v) (fun _ => hmo v), instrLaw_map_moveOf hd hlam]

end ArwDensity
