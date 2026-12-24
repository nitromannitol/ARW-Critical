/-
`EntryIndepPiece`: under the law of the woven lists, one entry is independent of every event which
does not depend on it.

The proof follows `instr_indep` of arw-point-source, `ArwPoint/CapIndep.lean`, with the law of the
entry in place of the law of an instruction; the proof that the law of a direction is a probability
is copied from `ArwPoint/ArrowPush.lean`, where it is private (commit ad3ed2e).
-/
import SandpilePoint.Pieces
import ArwPoint.CapIndep

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint ArwHighDim
open scoped Topology NNReal ENNReal Classical

namespace SandpilePoint

/-- The law of a direction is a probability. -/
private lemma entry_arrowLaw_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

/-- The law of every entry of a woven list is a probability. -/
private lemma entry_stepLaw_prob (d : ℕ) [NeZero d] (i : ℕ) :
    IsProbabilityMeasure (stepLaw d i) := by
  have := entry_arrowLaw_prob d
  unfold stepLaw
  split_ifs
  · infer_instance
  · infer_instance

/-- An entry is independent of the events which do not depend on it. -/
theorem EntryIndepPiece_holds : EntryIndepPiece := by
  intro d _ y j A hA hinv S
  have := entry_stepLaw_prob d
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun i : ℕ => stepLaw d i with hν
  set μ := wovenMeasure d with hμ
  have hμ' : μ = Measure.infinitePi fun _ : Site d => ν := rfl
  have : IsProbabilityMeasure μ := by rw [hμ']; infer_instance
  set T : (Site d → ℕ → Instr d) × Instr d → (Site d → ℕ → Instr d) :=
    fun p => Function.update p.1 y (Function.update (p.1 y) j p.2) with hT
  have hTm : Measurable T := by
    have h0 : Measurable fun q : (ℕ → Instr d) × Instr d => Function.update q.1 j q.2 :=
      measurable_update'
    have h2 : Measurable fun p : (Site d → ℕ → Instr d) × Instr d => (p.1 y, p.2) :=
      ((measurable_pi_apply y).comp measurable_fst).prodMk measurable_snd
    have h1 : Measurable fun p : (Site d → ℕ → Instr d) × Instr d =>
        Function.update (p.1 y) j p.2 := h0.comp h2
    exact measurable_update'.comp (measurable_fst.prodMk h1)
  have hTpre : T ⁻¹' (A ∩ {i | i y j ∈ S}) = A ×ˢ S := by
    ext ⟨i, a⟩
    have hag : ∀ x k, ¬ (x = y ∧ k = j) → T (i, a) x k = i x k := by
      intro x k hxk
      by_cases hx : x = y
      · subst hx
        have hk : k ≠ j := fun hk => hxk ⟨rfl, hk⟩
        simp [hT, hk]
      · simp [hT, hx]
    have hv : T (i, a) y j = a := by simp [hT]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, hv]
    exact and_congr_left' ⟨hinv _ _ hag, hinv _ _ fun x k h => (hag x k h).symm⟩
  -- Resampling the entry keeps the law of the lists.
  have hmap : (μ.prod (stepLaw d j)).map T = μ := by
    refine Measure.eq_infinitePi (fun _ : Site d => ν) fun s t ht => ?_
    have hpi : MeasurableSet (Set.pi (s : Set (Site d)) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => ht i
    rw [Measure.map_apply hTm hpi, Measure.prod_apply_symm (hTm hpi)]
    set B : Instr d → Set (ℕ → Instr d) := fun a => {w | Function.update w j a ∈ t y} with hB
    by_cases hy : y ∈ s
    · have hsec : ∀ a, (fun i => (i, a)) ⁻¹' (T ⁻¹' Set.pi (s : Set (Site d)) t)
          = Set.pi (s : Set (Site d)) (Function.update t y (B a)) := by
        intro a
        ext i
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
        refine forall₂_congr fun x _ => ?_
        by_cases hx : x = y
        · subst hx
          simp [hT, hB]
        · simp [hT, hx]
      have hBm : ∀ a, MeasurableSet (B a) := fun a =>
        (measurable_update' (a := j)).comp (measurable_id.prodMk measurable_const) (ht y)
      have hval : ∀ a, μ ((fun i => (i, a)) ⁻¹' (T ⁻¹' Set.pi (s : Set (Site d)) t))
          = ν (B a) * ∏ x ∈ s.erase y, ν (t x) := by
        intro a
        rw [hsec a, hμ', Measure.infinitePi_pi]
        · rw [← Finset.mul_prod_erase s _ hy, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun x hx => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        · intro x _
          by_cases hx : x = y
          · subst hx
            simpa using hBm a
          · simpa [hx] using ht x
      have hinner : ∫⁻ a, ν (B a) ∂stepLaw d j = ν (t y) := by
        have h1 := map_update_infinitePi (fun i : ℕ => stepLaw d i) j
        have hm : Measurable fun p : (ℕ → Instr d) × Instr d => Function.update p.1 j p.2 :=
          measurable_update'
        have h2 := congrArg (fun m : Measure (ℕ → Instr d) => m (t y)) h1
        simp only [Measure.map_apply hm (ht y)] at h2
        rw [Measure.prod_apply_symm (hm (ht y))] at h2
        exact h2
      simp only [hval]
      rw [lintegral_mul_const _ (Measurable.of_discrete), hinner,
        Finset.mul_prod_erase s (fun x => ν (t x)) hy]
    · have hsec : ∀ a, (fun i => (i, a)) ⁻¹' (T ⁻¹' Set.pi (s : Set (Site d)) t)
          = Set.pi (s : Set (Site d)) t := by
        intro a
        ext i
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
        refine forall₂_congr fun x hx => ?_
        have hxy : x ≠ y := fun h => hy (h ▸ hx)
        simp [hT, hxy]
      simp only [hsec, lintegral_const, measure_univ, mul_one]
      rw [hμ', Measure.infinitePi_pi _ fun x _ => ht x]
  calc μ (A ∩ {i | i y j ∈ S})
      = (μ.prod (stepLaw d j)).map T (A ∩ {i | i y j ∈ S}) := by rw [hmap]
    _ = μ A * stepLaw d j S := by
        have hS : MeasurableSet {i : Site d → ℕ → Instr d | i y j ∈ S} :=
          (measurable_pi_apply j).comp (measurable_pi_apply y) (MeasurableSet.of_discrete (s := S))
        rw [Measure.map_apply hTm (hA.inter hS), hTpre, Measure.prod_prod]

end SandpilePoint
