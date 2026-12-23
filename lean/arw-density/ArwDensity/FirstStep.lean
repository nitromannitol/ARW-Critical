import ArwDensity.MoveLawSpec

/-!
The next instruction at a site is independent of what remains of the stacks, and what remains has
the same law.
-/

open MeasureTheory ArwMonotonicity
open scoped NNReal ENNReal

namespace ArwDensity

/-- Put the letter `a` in front of the sequence `w`. -/
def consSeq {α : Type*} (a : α) (w : ℕ → α) : ℕ → α
  | 0 => a
  | k + 1 => w k

lemma measurable_consSeq {α : Type*} [MeasurableSpace α] :
    Measurable fun q : α × (ℕ → α) => consSeq q.1 q.2 := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

/-- A first letter followed by an i.i.d. sequence is an i.i.d. sequence. -/
lemma map_consSeq {α : Type*} [MeasurableSpace α] (p : Measure α) [IsProbabilityMeasure p] :
    (p.prod (Measure.infinitePi fun _ : ℕ => p)).map (fun q => consSeq q.1 q.2) =
      Measure.infinitePi fun _ : ℕ => p := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range (n + 1) :=
    ⟨s.sup id, fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  set u : ℕ → Set α := fun i => if i ∈ s then t i else Set.univ with hu
  have hum : ∀ i, MeasurableSet (u i) := fun i => by
    simp only [hu]
    split_ifs
    exacts [ht i, .univ]
  have hbox : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (n + 1) : Set ℕ) u := by
    ext w
    simp only [Set.mem_pi, Finset.mem_coe, hu]
    constructor
    · intro h i _
      split_ifs with hi
      exacts [h i hi, trivial]
    · intro h i hi
      have := h i (hn hi)
      rwa [ite_eq_left hi] at this
  have hpre : (fun q : α × (ℕ → α) => consSeq q.1 q.2) ⁻¹' Set.pi (Finset.range (n + 1) : Set ℕ) u
      = u 0 ×ˢ Set.pi (Finset.range n : Set ℕ) (fun k => u (k + 1)) := by
    ext ⟨a, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
    constructor
    · intro h
      exact ⟨h 0 (Nat.succ_pos n), fun k hk => h (k + 1) (by omega)⟩
    · rintro ⟨h0, h1⟩ (_ | k) hk
      exacts [h0, h1 k (by omega)]
  have hprod : ∏ i ∈ s, p (t i) = ∏ i ∈ Finset.range (n + 1), p (u i) := by
    rw [← Finset.prod_subset hn (f := fun i => p (u i))]
    · exact Finset.prod_congr rfl fun i hi => by simp [hu, hi]
    · intro i _ hi
      simp [hu, hi]
  rw [hbox, hprod, Measure.map_apply measurable_consSeq
    (.pi (Finset.countable_toSet _) fun i _ => hum i), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun k _ => hum (k + 1)), Finset.prod_range_succ', mul_comm]

section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Put the instruction `m` in front of the stack at `z`. -/
def pushAt (z : V) (q : Move V × MStacks V) : MStacks V :=
  Function.update q.2 z (consSeq q.1 (q.2 z))

set_option linter.unusedSectionVars false in
lemma measurable_pushAt (z : V) : Measurable (pushAt z) := by
  refine Measurable.of_eval fun v => ?_
  by_cases hv : v = z
  · subst hv
    simp only [pushAt, Function.update_self]
    exact measurable_consSeq.comp
      (measurable_fst.prodMk ((measurable_pi_apply v).comp measurable_snd))
  · simp only [pushAt, Function.update_of_ne hv]
    exact (measurable_pi_apply v).comp measurable_snd

set_option linter.unusedSectionVars false in
lemma pushAt_apply_zero (z : V) (q : Move V × MStacks V) : pushAt z q z 0 = q.1 := by
  simp [pushAt, consSeq]

set_option linter.unusedSectionVars false in
lemma shiftAt_pushAt (z : V) (q : Move V × MStacks V) : shiftAt z (pushAt z q) = q.2 := by
  funext v
  by_cases hv : v = z
  · subst hv
    funext k
    simp [shiftAt, pushAt, consSeq]
  · simp [shiftAt, pushAt, Function.update_of_ne hv]

set_option linter.unusedSectionVars false in
lemma measurable_shiftAt (z : V) : Measurable (shiftAt z : MStacks V → MStacks V) := by
  refine Measurable.of_eval fun v => ?_
  by_cases hv : v = z
  · subst hv
    simp only [shiftAt, Function.update_self]
    exact Measurable.of_eval fun k =>
      (measurable_pi_apply (k + 1)).comp (measurable_pi_apply v)
  · simp only [shiftAt, Function.update_of_ne hv]
    exact measurable_pi_apply v

variable {N : Data V}

/-- A new instruction in front of the stack at `z` does not change the law of the stacks. -/
lemma map_pushAt (hN : Admissible N) (z : V) :
    ((moveLaw N z).prod (moveMeasure N)).map (pushAt z) = moveMeasure N := by
  have := fun i => isProbabilityMeasure_moveLaw hN i
  set ν : V → Measure (ℕ → Move V) := fun v => Measure.infinitePi fun _ : ℕ => moveLaw N v with hν
  have hμ : moveMeasure N = Measure.pi ν := by
    unfold moveMeasure
    rw [Measure.infinitePi_eq_pi]
  rw [hμ]
  refine (Measure.pi_eq fun t ht => ?_).symm
  set C : Set (Move V × (ℕ → Move V)) := (fun q => consSeq q.1 q.2) ⁻¹' t z with hC
  have hCm : MeasurableSet C := measurable_consSeq (ht z)
  set B : Move V → Set (MStacks V) :=
    fun m => Set.univ.pi (Function.update t z (Prod.mk m ⁻¹' C)) with hB
  have hBm : ∀ m, MeasurableSet (B m) := fun m => by
    refine .univ_pi fun v => ?_
    by_cases hv : v = z
    · subst hv
      rw [Function.update_self]
      exact measurable_prodMk_left hCm
    · rw [Function.update_of_ne hv]
      exact ht v
  have hsec : ∀ m : Move V, Prod.mk m ⁻¹' (pushAt z ⁻¹' Set.univ.pi t) = B m := by
    intro m
    ext u
    simp only [hB, Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun v => ?_
    by_cases hv : v = z
    · subst hv
      simp [pushAt, hC, Function.update_self]
    · simp [pushAt, Function.update_of_ne hv]
  have hBmeas : ∀ m, Measure.pi ν (B m) =
      ν z (Prod.mk m ⁻¹' C) * ∏ v ∈ Finset.univ.erase z, ν v (t v) := by
    intro m
    rw [hB]
    simp only
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun v hv => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  have hCval : ∫⁻ m, ν z (Prod.mk m ⁻¹' C) ∂moveLaw N z = ν z (t z) := by
    rw [← Measure.prod_apply hCm, hC]
    conv_rhs => rw [hν]
    simp only
    conv_rhs => rw [← map_consSeq (moveLaw N z)]
    rw [Measure.map_apply measurable_consSeq (ht z)]
  rw [Measure.map_apply (measurable_pushAt z) (.univ_pi ht),
    Measure.prod_apply (measurable_pushAt z (.univ_pi ht))]
  simp only [hsec, hBmeas]
  rw [lintegral_mul_const _ (measurable_from_top), hCval,
    Finset.mul_prod_erase _ (fun v => ν v (t v)) (Finset.mem_univ z)]

end

theorem firstStep_holds : FirstStep := by
  intro V _ _ N hN z F hF
  have := fun i => isProbabilityMeasure_moveLaw hN i
  have : IsProbabilityMeasure (moveMeasure N) := by
    unfold moveMeasure
    infer_instance
  set E : Set (MStacks V) := {s | shiftAt z s ∈ F (s z 0)} with hE
  set A : Move V → Set (MStacks V) := fun m => {s | s z 0 = m} ∩ shiftAt z ⁻¹' F m with hA
  have h0 : Measurable fun s : MStacks V => s z 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply z)
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    (h0 (measurableSet_singleton m)).inter (measurable_shiftAt z (hF m))
  have hEA : E = ⋃ m, A m := by
    ext s
    simp only [hE, hA, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  have hdis : Pairwise (Function.onFun Disjoint A) := fun a b hab => by
    refine Set.disjoint_left.2 fun s hsa hsb => hab ?_
    exact hsa.1.symm.trans hsb.1
  have hAval : ∀ m, (moveMeasure N).real (A m) =
      (moveLaw N z).real {m} * (moveMeasure N).real (F m) := by
    intro m
    have hpre : pushAt z ⁻¹' A m = ({m} : Set (Move V)) ×ˢ F m := by
      ext q
      simp [hA, pushAt_apply_zero, shiftAt_pushAt]
    conv_lhs => rw [← map_pushAt hN z]
    rw [map_measureReal_apply (measurable_pushAt z) (hAm m), hpre, measureReal_prod_prod]
  rw [hEA, measureReal_def, measure_iUnion hdis hAm, tsum_fintype,
    ENNReal.toReal_sum fun m _ => measure_ne_top _ _]
  exact Finset.sum_congr rfl fun m _ => hAval m

end ArwDensity
