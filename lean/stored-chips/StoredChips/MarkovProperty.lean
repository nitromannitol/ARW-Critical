import StoredChips.Claims.MarkovProperty
import StoredChips.TwoSidedChain

/-!
The Markov property of the two-sided chain at an index `a`.

For a cylinder event of the past, which also fixes the present letter, both the two-sided chain and
the forward chain give the future cylinders a product of entries of the matrix, so the law of the
future on that event is the forward chain from the present letter. The cylinders are a π-system
generating the events, first for the future and then for the past.
-/

open MeasureTheory ProbabilityTheory Finset Preorder

namespace HeightStacks

open StoredChips (Rule)

/-! ### Cylinders of sequences of letters -/

/-- The sequences which agree with `v` at the indices `0, ..., n`. -/
def initialCylinder {X : Type*} (n : ℕ) (v : ℕ → X) : Set (ℕ → X) := {x | ∀ j ≤ n, x j = v j}

/-- Two finite measures on sequences of letters from a finite set with the same total mass and the
same masses of the cylinders are equal. -/
theorem ext_of_initialCylinder {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {μ ν : Measure (ℕ → X)} [IsFiniteMeasure μ]
    (h : ∀ n v, μ (initialCylinder n v) = ν (initialCylinder n v))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  have hm : ∀ (n : ℕ) (v : ℕ → X), MeasurableSet (initialCylinder n v) := by
    intro n v
    simp only [initialCylinder, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_singleton (v j)).preimage (measurable_pi_apply j)
  refine ext_of_generate_finite {A | ∃ n v, A = initialCylinder (X := X) n v}
    (le_antisymm ?_ ?_) ?_ (fun A ⟨n, v, e⟩ => e ▸ h n v) huniv
  · refine iSup_le fun j => Measurable.comap_le ?_
    let _ : MeasurableSpace (ℕ → X) :=
      MeasurableSpace.generateFrom {A | ∃ n v, A = initialCylinder (X := X) n v}
    refine measurable_to_countable' fun y => ?_
    have e : (fun x : ℕ → X => x j) ⁻¹' {y}
        = ⋃ (u : Fin (j + 1) → X) (_ : u (Fin.last j) = y),
          initialCylinder j fun k => u ⟨min k j, by omega⟩ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, initialCylinder,
        Set.mem_ofPred_eq]
      constructor
      · intro hx
        exact ⟨fun k => x k, hx, fun k hk => by simp [Nat.min_eq_left hk]⟩
      · rintro ⟨u, hu, hx⟩
        rw [hx j le_rfl, ← hu]
        exact congrArg u (Fin.ext (by simp))
    rw [e]
    exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨_, _, rfl⟩
  · exact MeasurableSpace.generateFrom_le fun A ⟨n, v, e⟩ => e ▸ hm n v
  · rintro _ ⟨n, v, rfl⟩ _ ⟨m, w, rfl⟩ ⟨x, hx, hx'⟩
    refine ⟨max n m, x, Set.ext fun y => ⟨fun ⟨hy, hy'⟩ j hj => ?_, fun hy => ⟨?_, ?_⟩⟩⟩
    · rcases le_max_iff.1 hj with hj | hj
      · rw [hy j hj, hx j hj]
      · rw [hy' j hj, hx' j hj]
    · exact fun j hj => (hy j (le_max_of_le_left hj)).trans (hx j hj)
    · exact fun j hj => (hy j (le_max_of_le_right hj)).trans (hx' j hj)

/-! ### The cylinders of the forward chain and of the two-sided chain -/

variable {R : Rule}

/-- The forward chain from `h` on the cylinder of `v`. -/
theorem chainLaw_initialCylinder (h : Fin (R.B + 1)) (n : ℕ) (v : ℕ → Fin (R.B + 1)) :
    chainLaw R h (initialCylinder n v)
      = (if v 0 = h then 1 else 0) * ∏ j ∈ range n, R.K (v j) (v (j + 1)) := by
  induction n with
  | zero =>
    have h0 : (chainLaw R h).map (frestrictLe 0)
        = (Measure.dirac h).map (MeasurableEquiv.piUnique fun _ : Iic 0 => Fin (R.B + 1)).symm := by
      rw [chainLaw, Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have e : initialCylinder 0 v
        = frestrictLe (π := fun _ : ℕ => Fin (R.B + 1)) 0 ⁻¹' {fun _ => v 0} := by
      ext x
      simp only [initialCylinder, Set.mem_ofPred_eq, nonpos_iff_eq_zero, forall_eq,
        Set.mem_preimage, Set.mem_singleton_iff, funext_iff, frestrictLe_apply]
      refine ⟨fun hx i => ?_, fun hx => hx ⟨0, mem_Iic.2 le_rfl⟩⟩
      rw [Nat.le_zero.1 (mem_Iic.1 i.2)]
      exact hx
    rw [e, ← Measure.map_apply (measurable_frestrictLe 0) (measurableSet_singleton _), h0]
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (measurableSet_singleton _)]
    have e' : (MeasurableEquiv.piUnique fun _ : Iic 0 => Fin (R.B + 1)).symm ⁻¹' {fun _ => v 0}
        = {v 0} := by
      ext y
      refine ⟨fun hy => congrFun hy ⟨0, mem_Iic.2 le_rfl⟩, fun hy => funext fun i => ?_⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [Unique.eq_default i]
      exact (MeasurableEquiv.piUnique fun _ : Iic 0 => Fin (R.B + 1)).apply_symm_apply (v 0)
    rw [e', Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.indicator_apply, eq_comm]
  | succ n ih =>
    let w : Iic n → Fin (R.B + 1) := fun i => v i
    have hw : initialCylinder n v
        = frestrictLe (π := fun _ : ℕ => Fin (R.B + 1)) n ⁻¹' {w} := by
      ext x
      simp only [initialCylinder, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        funext_iff, frestrictLe_apply, w]
      exact ⟨fun hx i => hx i (mem_Iic.1 i.2), fun hx j hj => hx ⟨j, mem_Iic.2 hj⟩⟩
    have e : initialCylinder (n + 1) v
        = (fun x : ℕ → Fin (R.B + 1) => (frestrictLe (π := fun _ : ℕ => Fin (R.B + 1)) n x, x (n + 1))) ⁻¹'
          ({w} ×ˢ {v (n + 1)}) := by
      rw [Set.mk_preimage_prod, ← hw]
      ext x
      simp only [initialCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      refine ⟨fun hx => ⟨fun j hj => hx j (hj.trans n.le_succ), hx _ le_rfl⟩, fun hx j hj => ?_⟩
      rcases Nat.le_succ_iff.1 hj with hj | rfl
      exacts [hx.1 j hj, hx.2]
    unfold chainLaw at ih ⊢
    rw [e, ← Measure.map_apply (by fun_prop)
        ((measurableSet_singleton _).prod (measurableSet_singleton _)),
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      ← hw, ih, prod_range_succ, mul_comm, mul_assoc]
    refine congrArg _ (congrArg _ ?_)
    exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem IsSiteLaw.window_range {mu : PMF (Fin (R.B + 1))} {κ : Measure (Seq (Fin (R.B + 1)))}
    (h : IsSiteLaw R mu κ) (b : ℤ) (N : ℕ) (w : ℕ → Fin (R.B + 1)) :
    κ {s | ∀ i ≤ N, s (b + (i : ℕ)) = w i} = mu (w 0) * ∏ i ∈ range N, R.K (w i) (w (i + 1)) := by
  have e : {s : Seq (Fin (R.B + 1)) | ∀ i ≤ N, s (b + (i : ℕ)) = w i}
      = {s | ∀ i : Fin (N + 1), s (b + (i : ℕ)) = w i} :=
    Set.ext fun s => ⟨fun hs i => hs i (Nat.lt_succ_iff.1 i.isLt),
      fun hs i hi => hs ⟨i, Nat.lt_succ_of_le hi⟩⟩
  rw [e, h.window b N fun i => w i, ← Fin.prod_univ_eq_prod_range]
  rfl

/-! ### The Markov property at an index -/

/-- Proof of `P3a2`. -/
theorem P3a2_holds : P3a2 := by
  intro R a P F hP hF
  obtain ⟨mu, h⟩ := ((P3a1_holds.1 R).1 : ∃ mu, IsSiteLaw R mu (siteLaw R))
  have := h.prob
  set κ := siteLaw R with hκ
  let past : Seq (Fin (R.B + 1)) → ℕ → Fin (R.B + 1) := fun s n => s (a - n)
  let future : Seq (Fin (R.B + 1)) → ℕ → Fin (R.B + 1) := fun s n => s (a + n)
  have hpast : Measurable past :=
    Measurable.of_eval fun n => (measurable_pi_apply _).comp measurable_seq_val
  have hfuture : Measurable future :=
    Measurable.of_eval fun n => (measurable_pi_apply _).comp measurable_seq_val
  have ha : Measurable fun s : Seq (Fin (R.B + 1)) => s a :=
    (measurable_pi_apply a).comp measurable_seq_val
  have hcyl : ∀ (m : ℕ) (g : ℕ → Fin (R.B + 1)) (F : Set (ℕ → Fin (R.B + 1))), MeasurableSet F →
      κ (future ⁻¹' F ∩ past ⁻¹' initialCylinder m g)
        = chainLaw R (g 0) F * κ (past ⁻¹' initialCylinder m g) := by
    intro m g F hF
    have hprob : IsProbabilityMeasure (chainLaw R (g 0)) := by
      unfold chainLaw; infer_instance
    set E := past ⁻¹' initialCylinder m g with hE
    have key : (κ.restrict E).map future = κ E • chainLaw R (g 0) := by
      refine ext_of_initialCylinder (fun n v => ?_) ?_
      swap
      · rw [Measure.map_apply hfuture .univ, Set.preimage_univ, Measure.restrict_apply_univ,
          Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      have hmv : MeasurableSet (initialCylinder n v) := by
        simp only [initialCylinder, Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (measurableSet_singleton (v j)).preimage (measurable_pi_apply j)
      rw [Measure.map_apply hfuture hmv, Measure.restrict_apply (hfuture hmv), Measure.smul_apply,
        smul_eq_mul, chainLaw_initialCylinder]
      split_ifs with h0
      swap
      · rw [zero_mul, mul_zero]
        refine measure_mono_null (fun s hs => h0 ?_) measure_empty
        have h1 := hs.1 0 (Nat.zero_le _)
        have h2 := hs.2 0 (Nat.zero_le _)
        simp only [future, past, Nat.cast_zero, add_zero, sub_zero] at h1 h2
        rw [← h1, h2]
      let w : ℕ → Fin (R.B + 1) := fun i => if i ≤ m then g (m - i) else v (i - m)
      have hw1 : ∀ i ≤ m, w i = g (m - i) := fun i hi => ite_eq_left hi
      have hw2 : ∀ j, w (m + j) = v j := by
        intro j
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [hw1 _ (by omega), h0]; simp
        · simp only [w]; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      have hset : future ⁻¹' initialCylinder n v ∩ E
          = {s | ∀ i ≤ m + n, s (a - m + (i : ℕ)) = w i} := by
        ext s
        constructor
        · rintro ⟨hf, hp⟩ i hi
          rcases le_total i m with him | him
          · rw [hw1 i him, ← hp (m - i) (by omega)]
            exact congrArg s (by omega)
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le him
            rw [hw2, ← hf j (by omega)]
            exact congrArg s (by omega)
        · intro hs
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · rw [← hw2, ← hs (m + j) (by omega)]
            exact congrArg s (by omega)
          · have := hs (m - j) (by omega)
            rw [hw1 _ (by omega), Nat.sub_sub_self hj] at this
            rw [← this]
            exact congrArg s (by omega)
      have hpset : E = {s | ∀ i ≤ m, s (a - m + (i : ℕ)) = w i} := by
        ext s
        constructor
        · intro hp i hi
          rw [hw1 i hi, ← hp (m - i) (by omega)]
          exact congrArg s (by omega)
        · intro hs j hj
          have := hs (m - j) (by omega)
          rw [hw1 _ (by omega), Nat.sub_sub_self hj] at this
          rw [← this]
          exact congrArg s (by omega)
      rw [hset, hpset, h.window_range, h.window_range, one_mul, prod_range_add, ← mul_assoc]
      refine congrArg _ (prod_congr rfl fun j _ => ?_)
      rw [hw2, Nat.add_assoc, hw2]
    have := congrArg (fun ν : Measure (ℕ → Fin (R.B + 1)) => ν F) key
    simp only [Measure.map_apply hfuture hF, Measure.restrict_apply (hfuture hF),
      Measure.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hchain : Measurable fun s : Seq (Fin (R.B + 1)) => chainLaw R (s a) F :=
    (measurable_of_finite fun x => chainLaw R x F).comp ha
  have hbound : ∀ s : Seq (Fin (R.B + 1)), chainLaw R (s a) F ≤ 1 := by
    intro s
    have : IsProbabilityMeasure (chainLaw R (s a)) := by unfold chainLaw; infer_instance
    exact prob_le_one
  have : IsFiniteMeasure (κ.withDensity fun s => chainLaw R (s a) F) :=
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono hbound).trans (by rw [lintegral_one, measure_univ])))
  have hlaw : (κ.restrict (future ⁻¹' F)).map past
      = (κ.withDensity fun s => chainLaw R (s a) F).map past := by
    have hcylm : ∀ (m : ℕ) (g : ℕ → Fin (R.B + 1)), MeasurableSet (initialCylinder m g) := by
      intro m g
      simp only [initialCylinder, Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (measurableSet_singleton (g j)).preimage (measurable_pi_apply j)
    have heq : ∀ (m : ℕ) (g : ℕ → Fin (R.B + 1)),
        (κ.restrict (future ⁻¹' F)).map past (initialCylinder m g)
          = (κ.withDensity fun s => chainLaw R (s a) F).map past (initialCylinder m g) := by
      intro m g
      rw [Measure.map_apply hpast (hcylm m g), Measure.restrict_apply (hpast (hcylm m g)),
        Measure.map_apply hpast (hcylm m g), withDensity_apply _ (hpast (hcylm m g)),
        Set.inter_comm, hcyl m g F hF, ← setLIntegral_const]
      refine setLIntegral_congr_fun (hpast (hcylm m g)) fun s hs => ?_
      have h1 := hs 0 (Nat.zero_le _)
      simp only [past, Nat.cast_zero, sub_zero] at h1
      simp only [h1]
    refine ext_of_initialCylinder heq ?_
    have hsum : ∀ ν : Measure (ℕ → Fin (R.B + 1)),
        ν Set.univ = ∑ x : Fin (R.B + 1), ν (initialCylinder 0 fun _ => x) := by
      intro ν
      have e : ∀ x : Fin (R.B + 1), initialCylinder 0 (fun _ => x)
          = (fun y : ℕ → Fin (R.B + 1) => y 0) ⁻¹' {x} := by
        intro x
        ext y
        simp [initialCylinder]
      simp only [e]
      have hs := sum_measure_preimage_singleton (μ := ν) (f := fun y : ℕ → Fin (R.B + 1) => y 0)
        Finset.univ fun x _ => (measurableSet_singleton x).preimage (measurable_pi_apply 0)
      rw [coe_univ, Set.preimage_univ] at hs
      exact hs.symm
    rw [hsum, hsum ((κ.withDensity _).map past)]
    exact sum_congr rfl fun x _ => heq 0 _
  have := congrArg (fun ν : Measure (ℕ → Fin (R.B + 1)) => ν P) hlaw
  simp only [Measure.map_apply hpast hP, Measure.restrict_apply (hpast hP),
    withDensity_apply _ (hpast hP)] at this
  exact this

end HeightStacks

#print axioms HeightStacks.P3a2_holds
