import ArwDensity.OdoExchange

/-
The probability, over independent instructions, that at least `K` of them are used at `x` is
`reachX`. Induction on `K`: as a function of the state the probability is harmonic off `x`, and
on the states which are stable off `x` it is given by one use of `x`.
-/

open MeasureTheory ArwMonotonicity

namespace ArwDensity

lemma modo_eq_zero {V : Type} [DecidableEq V] (s : MStacks V) (η : Conf V) (x : V)
    (h : ∀ i, actives (η i) = 0) : modo s η x = 0 := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
  cases l with
  | nil => simp
  | cons a l =>
    rw [mlegal_cons] at hl
    have := hl.1
    rw [h a] at this
    exact absurd this (lt_irrefl 0)

theorem reachStep_holds : ReachStep := by
  intro hex hom hml hfs V _ _ N hN x K
  have hprob : IsProbabilityMeasure (moveMeasure N) := by
    have : ∀ i, IsProbabilityMeasure (moveLaw N i) := fun i => (hml V N hN i).1
    unfold moveMeasure
    infer_instance
  have hmeas : ∀ (k : ℕ) (η : Conf V), MeasurableSet {s : MStacks V | (k : ℕ∞) ≤ modo s η x} :=
    fun k η => hom V x η (MeasurableSet.of_discrete (s := Set.Ici (k : ℕ∞)))
  induction K with
  | zero =>
    intro η
    simp only [Nat.cast_zero, zero_le, Set.ofPred_true, probReal_univ, reachX]
  | succ K ih =>
    intro η
    -- one use of an active site `z`
    have step : ∀ (k k' : ℕ) (z : V) (η : Conf V), 0 < actives (η z) →
        k' + (if x = z then 1 else 0) = k →
        (moveMeasure N).real {s | (k : ℕ∞) ≤ modo s η x} =
          topple N z (fun ζ => (moveMeasure N).real {s | (k' : ℕ∞) ≤ modo s ζ x}) η := by
      intro k k' z η hz hk
      have e : {s : MStacks V | (k : ℕ∞) ≤ modo s η x} =
          {s | shiftAt z s ∈ (fun m => {s' : MStacks V | (k' : ℕ∞) ≤ modo s' (move z m η) x})
            (s z 0)} := by
        ext s
        change (k : ℕ∞) ≤ modo s η x ↔ (k' : ℕ∞) ≤ modo (shiftAt z s) (move z (s z 0) η) x
        rw [hex V s η z x hz, ← hk]
        push_cast
        split
        · exact ENat.add_le_add_iff_right ENat.one_ne_top
        · rw [add_zero, add_zero]
      rw [e]
      exact (hfs V N hN z (fun m => {s' : MStacks V | (k' : ℕ∞) ≤ modo s' (move z m η) x})
        (fun m => hmeas k' _)).trans ((hml V N hN z).2
          (fun ζ => (moveMeasure N).real {s | (k' : ℕ∞) ≤ modo s ζ x}) η).symm
    have key : (fun ζ => (moveMeasure N).real {s | ((K + 1 : ℕ) : ℕ∞) ≤ modo s ζ x}) =
        stab N (Finset.univ.erase x)
          (fun ζ => if 0 < actives (ζ x) then topple N x (reachX N x (Finset.univ.erase x) K) ζ
            else 0) := by
      refine eq_stab_of_harmonic hN ?_ ?_
      · intro ζ z hzW hz
        have hzx : x ≠ z := (Finset.ne_of_mem_erase hzW).symm
        exact (step (K + 1) (K + 1) z ζ hz (by rw [ite_eq_right hzx, add_zero])).symm
      · intro ζ hst
        by_cases hx : 0 < actives (ζ x)
        · rw [ite_eq_left hx, step (K + 1) K x ζ hx (by rw [ite_eq_left rfl]), funext ih]
        · rw [ite_eq_right hx]
          have h0 : ∀ i, actives (ζ i) = 0 := by
            intro i
            by_cases hi : i = x
            · subst hi; omega
            · exact hst i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
          have e : {s : MStacks V | ((K + 1 : ℕ) : ℕ∞) ≤ modo s ζ x} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun s hs => ?_
            change ((K + 1 : ℕ) : ℕ∞) ≤ modo s ζ x at hs
            rw [modo_eq_zero s ζ x h0, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hs
            omega
          rw [e, measureReal_empty]
    exact congrFun key η

end ArwDensity
