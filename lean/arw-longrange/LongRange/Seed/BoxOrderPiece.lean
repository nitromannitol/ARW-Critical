/-
The law of the coarse field (l.162-167). Last part: the observations of different boxes are
independent, each with the law of one box trial. The theorem `BoxOrderPiece_holds` is at the end.
-/
import LongRange.Seed.BoxOrderStep
import LongRange.WalkMassPiece
import LongRange.StepLaw

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange.StageB

namespace BoxOrder

variable {d : ℕ} {k : ℕ} {α c : ℝ}

section
variable (lam r : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  [IsProbabilityMeasure (stepLaw d α)]
  (f : Site d → Bool × (ℕ → Site d) → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (m : Site d → ℝ≥0∞)
  (hm : ∀ j, ∀ e ∈ central d (boxSide d k α),
    ∫⁻ ζ, f j (obsBox d k α c j e ζ) ∂sourceLaw d lam α r = m j)

include hlam hr hf hm

/-- **The observations of finitely many boxes are independent.** -/
lemma seen_int (hf1 : ∀ j y, f j y ≤ 1) (hm1 : ∀ j, m j ≤ 1) (F : Finset (Site d)) :
    ∫⁻ ζ, (∏ j ∈ F, f j (seenBox d k α c j ζ)) ∂sourceLaw d lam α r = ∏ j ∈ F, m j := by
  classical
  have := prob_source (α := α) lam r hlam hr (d := d)
  set μ := sourceLaw d lam α r with hμ
  set Φ : ℕ → Source d → ℝ≥0∞ := fun n ζ => ∏ j ∈ F,
    if j ∈ popped d k α c ζ n then f j (seenBox d k α c j ζ) else m j with hΦ
  set Ψ : Source d → ℝ≥0∞ := fun ζ => ∏ j ∈ F,
    if ∃ n, j ∈ popped d k α c ζ n then f j (seenBox d k α c j ζ) else m j with hΨ
  have hex : ∀ j, MeasurableSet {ζ : Source d | ∃ n, j ∈ popped d k α c ζ n} := fun j => by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun n => meas_popped j n
  have hΦn : ∀ n, ∫⁻ ζ, Φ n ζ ∂μ = ∏ j ∈ F, m j := by
    intro n
    induction n with
    | zero => simp [hΦ, popped]
    | succ n ih => exact (step_int lam r hlam hr f hf m hm F n).trans ih
  have hΨi : ∫⁻ ζ, Ψ ζ ∂μ = ∏ j ∈ F, m j := by
    have hlim : Tendsto (fun n => ∫⁻ ζ, Φ n ζ ∂μ) atTop (𝓝 (∫⁻ ζ, Ψ ζ ∂μ)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
        (fun n => ae_of_all _ fun ζ => ?_) (by simp) (ae_of_all _ fun ζ => ?_)
      · exact Finset.measurable_prod _ fun j _ =>
          Measurable.ite (meas_popped j n) ((hf j).comp (meas_seen j)) measurable_const
      · exact Finset.prod_le_one fun j _ => by
          split_ifs
          exacts [hf1 _ _, hm1 _]
      · refine tendsto_const_nhds.congr' ?_
        have hev : ∀ᶠ n in atTop, ∀ j ∈ F,
            (j ∈ popped d k α c ζ n ↔ ∃ n, j ∈ popped d k α c ζ n) := by
          rw [eventually_all_finset]
          intro j _
          by_cases hj : ∃ n, j ∈ popped d k α c ζ n
          · obtain ⟨n₀, h0⟩ := hj
            filter_upwards [eventually_ge_atTop n₀] with n hn
            exact iff_of_true (popped_mono ζ hn h0) ⟨n₀, h0⟩
          · exact Eventually.of_forall fun n => iff_of_false (fun h => hj ⟨n, h⟩) hj
        filter_upwards [hev] with n hn
        exact Finset.prod_congr rfl fun j hj => by simp only [hn j hj]
    rw [show (fun n => ∫⁻ ζ, Φ n ζ ∂μ) = fun _ => ∏ j ∈ F, m j from funext hΦn] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  rw [← hΨi]
  set B : Finset (Site d) → Set (Source d) :=
    fun S => {ζ | ∀ j ∈ F, (∃ n, j ∈ popped d k α c ζ n) ↔ j ∈ S} with hB
  have hBm : ∀ S, MeasurableSet (B S) := fun S => by
    have : B S = ⋂ j ∈ F, {ζ | (∃ n, j ∈ popped d k α c ζ n) ↔ j ∈ S} := by
      ext ζ
      simp [hB]
    rw [this]
    refine MeasurableSet.biInter (Set.to_countable _) fun j _ => ?_
    by_cases hj : j ∈ S
    · simpa only [hj, iff_true] using hex j
    · simp only [hj, iff_false]
      exact (hex j).compl
  have split : ∀ g : Source d → ℝ≥0∞, ∫⁻ ζ, g ζ ∂μ = ∑ S ∈ F.powerset, ∫⁻ ζ in B S, g ζ ∂μ := by
    intro g
    have hU : (⋃ S ∈ F.powerset, B S) = Set.univ := Set.eq_univ_of_forall fun ζ =>
      Set.mem_biUnion (x := F.filter fun j => ∃ n, j ∈ popped d k α c ζ n)
        (Finset.mem_powerset.2 (Finset.filter_subset _ _))
        (fun j hj => by simp [Finset.mem_filter, hj])
    rw [← lintegral_biUnion_finset _ (fun S _ => hBm S), hU, Measure.restrict_univ]
    intro S hS S' hS' hne
    refine Set.disjoint_left.2 fun ζ h h' => hne ?_
    ext j
    by_cases hj : j ∈ F
    · exact (h j hj).symm.trans (h' j hj)
    · exact iff_of_false (fun h => hj (Finset.mem_powerset.1 hS h))
        (fun h => hj (Finset.mem_powerset.1 hS' h))
  rw [split, split Ψ]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSF := Finset.mem_powerset.1 hS
  set H : Source d → ℝ≥0∞ := fun ζ => ∏ j ∈ S, f j (seenBox d k α c j ζ) with hH
  have hHm : Measurable H := Finset.measurable_prod _ fun j _ => (hf j).comp (meas_seen j)
  set T := F \ S with hT
  have off : ∀ ζ ζ', (∀ j, j ∉ (T : Set (Site d)) → SameBox d k α j ζ ζ') →
      (B S).indicator H ζ = (B S).indicator H ζ' := by
    refine indicator_off _ _ _ fun ζ ζ' hs hζ => ?_
    have hsame : ∀ n, ∀ j ∈ popped d k α c ζ n, SameBox d k α j ζ ζ' := fun n j hj =>
      hs j fun h => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 h)
        exact h2 ((hζ j h1).1 ⟨n, hj⟩)
    have hsm := fun n => queue_same ζ ζ' n (hsame n)
    refine ⟨fun j hj => ?_, Finset.prod_congr rfl fun j hj => ?_⟩
    · simp only [(hsm _).1]
      exact hζ j hj
    · obtain ⟨n, hn⟩ := (hζ j (hSF hj)).2 hj
      rw [seen_off n j ζ ζ' (hsame n j hn) (hsm n).2 hn]
  have hsplit : ∀ (g : Site d → ℝ≥0∞), ∏ j ∈ F, g j = (∏ j ∈ S, g j) * ∏ j ∈ T, g j :=
    fun g => by rw [mul_comm, hT, Finset.prod_sdiff hSF]
  have e0 : ∫⁻ ζ in B S, Ψ ζ ∂μ = ∫⁻ ζ, (B S).indicator H ζ * ∏ j ∈ T, m j ∂μ := by
    rw [← lintegral_indicator (hBm _)]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ B S
    swap
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, zero_mul]
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
    simp only [hΨ, hH]
    rw [hsplit]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => ite_eq_left ((hζ j (hSF hj)).2 hj)
    · refine Finset.prod_congr rfl fun j hj => ite_eq_right fun h => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
      exact h2 ((hζ j h1).1 h)
  have e1 : ∫⁻ ζ in B S, (∏ j ∈ F, f j (seenBox d k α c j ζ)) ∂μ
      = ∫⁻ ζ, (B S).indicator H ζ * ∏ j ∈ T, f j (obsBox d k α c j 0 ζ) ∂μ := by
    rw [← lintegral_indicator (hBm _)]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ B S
    swap
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, zero_mul]
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, hsplit]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hj
    rw [seenBox, entrance_never ζ j fun n h => h2 ((hζ j h1).1 ⟨n, h⟩)]
  have hG : Measurable fun ζ : Source d => ∏ j ∈ T, f j (obsBox d k α c j 0 ζ) :=
    Finset.measurable_prod _ fun j _ => (hf j).comp (meas_obsBox j 0)
  rw [e0, e1, indep lam r hlam hr (T : Set (Site d)) _ _ (hHm.indicator (hBm _)) hG off
    (fun ζ ζ' hs => Finset.prod_congr rfl fun j hj => by
      rw [obsBox_same j 0 (zero_cent _) ζ ζ' (hs j hj)]),
    prod_int lam r hlam hr f hf m hm, lintegral_mul_const _ (hHm.indicator (hBm _))]

end

end BoxOrder

open BoxOrder in
/-- **The open boxes and coarse steps are independent, with the laws of `coarseLaw`.** -/
theorem BoxOrderPiece_holds : BoxOrderPiece := by
  intro hread d hd
  obtain ⟨c₀, hc₀, h⟩ := hread d hd
  refine ⟨c₀, hc₀, fun c hc lam hlam k hk => ?_⟩
  obtain ⟨α₀, hα₀, h'⟩ := h c hc lam hlam k hk
  refine ⟨min α₀ (1 / 4), lt_min hα₀ (by norm_num), fun α hα r hr => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_right _ _)⟩
  obtain ⟨_, _, _, _, _, walk⟩ := WalkMassPiece_holds d hd
  have hst := walk α hα4
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun y => (hst.2.2.1 y).1) hst.2.2.2
  have := prob_source (α := α) lam r hlam hr (d := d)
  set μ := sourceLaw d lam α r with hμ
  have hlaw := h' α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ r hr
  set a := openProb d k lam α r c with ha
  set ν : Measure (Bool × (ℕ → Site d)) :=
    (coin a).prod (Measure.infinitePi fun _ : ℕ => stepLaw d α) with hν
  have hobs : ∀ j e, e ∈ central d (boxSide d k α) → μ.map (obsBox d k α c j e) = ν :=
    fun j e he => hlaw j e he
  have : IsProbabilityMeasure ν := by
    rw [← hobs 0 0 (zero_cent _)]
    exact (Measure.isProbabilityMeasure_map_iff (meas_obsBox 0 0).aemeasurable).2 inferInstance
  have hX : Measurable fun (ζ : Source d) (j : Site d) => seenBox d k α c j ζ :=
    measurable_pi_iff.2 fun j => meas_seen j
  have hprod : μ.map (fun ζ j => seenBox d k α c j ζ) = Measure.infinitePi fun _ : Site d => ν := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hind : ∀ j, ∀ e ∈ central d (boxSide d k α),
        ∫⁻ ζ, (t j).indicator 1 (obsBox d k α c j e ζ) ∂μ = ν (t j) := by
      intro j e he
      rw [← lintegral_map (measurable_one.indicator (ht j)) (meas_obsBox j e), hobs j e he,
        lintegral_indicator_one (ht j)]
    rw [Measure.map_apply hX (MeasurableSet.pi (Set.to_countable _) fun j _ => ht j),
      ← seen_int lam r hlam hr (fun j => (t j).indicator 1)
        (fun j => measurable_one.indicator (ht j)) (fun j => ν (t j)) hind
        (fun j y => Set.indicator_le_self' (fun _ _ => zero_le) y) (fun _ => prob_le_one) s,
      ← lintegral_indicator_one (hX (MeasurableSet.pi (Set.to_countable _) fun j _ => ht j))]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ∀ j ∈ s, seenBox d k α c j ζ ∈ t j
    · rw [Set.indicator_of_mem (show ζ ∈ (fun ζ j => seenBox d k α c j ζ) ⁻¹' Set.pi s t from hζ),
        Finset.prod_eq_one fun j hj => by rw [Set.indicator_of_mem (hζ j hj), Pi.one_apply],
        Pi.one_apply]
    · rw [Set.indicator_of_notMem
        (show ζ ∉ (fun ζ j => seenBox d k α c j ζ) ⁻¹' Set.pi s t from hζ)]
      obtain ⟨j, hj⟩ := not_forall.1 hζ
      obtain ⟨hjs, hjt⟩ := Classical.not_imp.1 hj
      exact (Finset.prod_eq_zero hjs (Set.indicator_of_notMem hjt _)).symm
  have : IsProbabilityMeasure (coin a) := by
    have h1 : ν.map Prod.fst = coin a := by rw [hν, Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h1]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  set unzip : (Site d → Bool × (ℕ → Site d)) → Coarse d :=
    fun y => (fun i => (y i).1, fun i => (y i).2) with hunzip
  have hu : Measurable unzip :=
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
  have hout : coarseOut d k α c = unzip ∘ fun ζ j => seenBox d k α c j ζ := rfl
  change μ.map (coarseOut d k α c) = coarseLaw d α a
  rw [hout, ← Measure.map_map hu hX, hprod, hν,
    ← Short.MarkLaws.infinitePi_zip (fun _ : Site d => coin a)
      (fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α),
    Measure.map_map hu]
  · exact Measure.map_id
  · exact measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

end ArwLongrange.StageB

#print axioms ArwLongrange.StageB.BoxOrderPiece_holds
