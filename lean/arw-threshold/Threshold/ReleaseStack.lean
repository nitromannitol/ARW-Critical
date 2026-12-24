import Threshold.ReleaseCut
import ArwDensity.BoxPush
import ArwDensity.FirstStep

/-!
The probabilities of the letters on one unused stack.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace ReleaseStackAux

variable {d : ℕ} {q : Fin d × Bool}

/-- A sleeper sends the particle back: at the first jump, or right after it. -/
lemma releaseBack_none (a : ℕ → Instr d) :
    releaseBack q none a ↔ ∃ n, (∀ i < n, a i = none) ∧
      (a n = some q ∨ ∃ r, r ≠ q ∧ a n = some r ∧ a (n + 1) = some q) := by
  simp [releaseBack]

lemma measurableSet_releaseBack :
    MeasurableSet {a : ℕ → Instr d | releaseBack q none a} := by
  have h : ∀ (n : ℕ) (A : Set (Instr d)), MeasurableSet {a : ℕ → Instr d | a n ∈ A} :=
    fun n A => measurable_pi_apply (X := fun _ : ℕ => Instr d) n (show MeasurableSet A from trivial)
  have e : {a : ℕ → Instr d | releaseBack q none a}
      = ⋃ n, (⋂ i ∈ Finset.range n, {a | a i ∈ ({none} : Set (Instr d))})
        ∩ ({a | a n ∈ ({some q} : Set (Instr d))}
          ∪ ({a | a n ∈ {x : Instr d | ∃ r, r ≠ q ∧ x = some r}}
            ∩ {a | a (n + 1) ∈ ({some q} : Set (Instr d))})) := by
    ext a
    simp only [Set.mem_ofPred_eq, releaseBack_none, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Finset.mem_range, Set.mem_union, Set.mem_singleton_iff]
    refine exists_congr fun n => and_congr_right fun _ => or_congr_right ?_
    exact ⟨fun ⟨r, hr, h, h'⟩ => ⟨⟨r, hr, h⟩, h'⟩, fun ⟨⟨r, hr, h⟩, h'⟩ => ⟨r, hr, h, h'⟩⟩
  rw [e]
  exact .iUnion fun n => (MeasurableSet.biInter (Finset.countable_toSet _) fun i _ => h i _).inter
    ((h n _).union ((h n _).inter (h (n + 1) _)))

/-- The first letter either goes back, or is followed by one which does, or is a sleep and the
rest of the stack is read in the same way. -/
lemma preimage_consSeq :
    (fun x : Instr d × (ℕ → Instr d) => consSeq x.1 x.2) ⁻¹' {a | releaseBack q none a}
      = ({none} : Set (Instr d)) ×ˢ {a | releaseBack q none a}
        ∪ (({some q} : Set (Instr d)) ×ˢ Set.univ
          ∪ {x : Instr d | ∃ r, r ≠ q ∧ x = some r} ×ˢ {w | w 0 = some q}) := by
  ext ⟨x, w⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_univ, and_true, releaseBack_none]
  constructor
  · rintro ⟨_ | n, hs, h⟩
    · rcases h with h | ⟨r, hr, h, h'⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨⟨r, hr, h⟩, h'⟩)
    · exact Or.inl ⟨hs 0 n.succ_pos, n, fun i hi => hs (i + 1) (Nat.succ_lt_succ hi), h⟩
  · rintro (⟨hx, n, hs, h⟩ | h | ⟨⟨r, hr, h⟩, h'⟩)
    · refine ⟨n + 1, fun i hi => ?_, h⟩
      cases i with
      | zero => exact hx
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
    · exact ⟨0, fun i hi => absurd hi i.not_lt_zero, Or.inl h⟩
    · exact ⟨0, fun i hi => absurd hi i.not_lt_zero, Or.inr ⟨r, hr, h, h'⟩⟩

end ReleaseStackAux

open ReleaseStackAux in
theorem ReleaseStack_holds : ReleaseStack := by
  intro d lam hd hlam q
  classical
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : uOf lam = 1 / (1 + lam) := by
    unfold uOf sOf
    field_simp
    ring
  have hs : sOf lam = 1 - uOf lam := by
    unfold uOf
    ring
  have hnone : (instrLaw d lam).real {none} = sOf lam := by
    rw [instrLaw_real hd hlam]
    simp [sOf]
  have hq : (instrLaw d lam).real {some q} = uOf lam / (2 * d) := by
    rw [instrLaw_real hd hlam, hu]
    simp only [Set.mem_singleton_iff, reduceCtorEq, ite_false, zero_add, Option.some.injEq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [div_div]
  have hI : ∀ A : Set (Instr d), MeasurableSet A := fun _ => trivial
  have hother : (instrLaw d lam).real {x : Instr d | ∃ r, r ≠ q ∧ x = some r}
      = 1 - (sOf lam + uOf lam / (2 * d)) := by
    have e : {x : Instr d | ∃ r, r ≠ q ∧ x = some r} = ({none} ∪ {some q})ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, not_or]
      cases x with
      | none => simp
      | some r =>
        simp only [Option.some.injEq, reduceCtorEq, not_false_eq_true, true_and]
        exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨r, h, rfl⟩⟩
    rw [e, probReal_compl_eq_one_sub (hI _),
      measureReal_union (by simp) (hI _), hnone, hq]
  have hfirst : ∀ A : Set (Instr d),
      (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | a 0 ∈ A}
        = (instrLaw d lam).real A := fun A =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => instrLaw d lam) 0).measureReal_preimage
      (show MeasurableSet A from trivial).nullMeasurableSet
  have h0 : ∀ y : Instr d,
      (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | a 0 = y}
        = (instrLaw d lam).real {y} := fun y => hfirst {y}
  refine ⟨measurableSet_releaseBack, (h0 _).trans hnone, (h0 _).trans hq, ?_⟩
  have hself : (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | releaseBack q none a}
      = ((instrLaw d lam).prod (Measure.infinitePi fun _ : ℕ => instrLaw d lam)).real
        ((fun x => consSeq x.1 x.2) ⁻¹' {a | releaseBack q none a}) := by
    rw [← map_measureReal_apply measurable_consSeq measurableSet_releaseBack, map_consSeq]
  have hw : MeasurableSet {w : ℕ → Instr d | w 0 = some q} :=
    measurable_pi_apply (X := fun _ : ℕ => Instr d) 0
      (show MeasurableSet ({some q} : Set (Instr d)) from trivial)
  rw [preimage_consSeq,
    measureReal_union _ (.union (.prod (hI _) .univ) (.prod (hI _) hw)),
    measureReal_union _ (.prod (hI _) hw), measureReal_prod_prod, measureReal_prod_prod,
    measureReal_prod_prod, probReal_univ, hnone, hq, hother, h0, hq, hs] at hself
  · have hu0 : uOf lam ≠ 0 := by
      rw [hu]
      positivity
    refine mul_left_cancel₀ hu0 ?_
    linear_combination hself
  · have h : Disjoint ({some q} : Set (Instr d)) {x | ∃ r, r ≠ q ∧ x = some r} :=
      Set.disjoint_singleton_left.2 fun ⟨_, hr, e⟩ => hr (Option.some_injective _ e).symm
    exact Set.disjoint_prod.2 (Or.inl h)
  · refine Set.disjoint_union_right.2 ⟨Set.disjoint_prod.2 (Or.inl (by simp)), ?_⟩
    exact Set.disjoint_prod.2 (Or.inl (by simp))

end ArwThreshold
