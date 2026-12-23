import ArwDensity.DensityConjectureFinal
import ArwDensity.Driven

/-!
Activated random walk: the density conjecture for the stationary laws of the driven-dissipative chain,
and fixation read on the odometer of `ℤ^d`.

Model and hypotheses as in `DensityConjectureFinal.lean`: symmetric nearest-neighbour walk, every
`d ≥ 1` and every finite sleep rate `lam > 0`.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal ENNReal

namespace ArwDensity

/-- `reachProb` read on the instruction stacks: the probability that at least `K` instructions are used
at the origin when the box is stabilized. -/
private lemma reachProb_eq_stack (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) (n K : ℕ) :
    reachProb d lam r n K =
      (stackMeasure d lam r).real {ω | (K : ℕ∞) ≤ odoV d (box d n) ω 0} := by
  have hR : ReachStack :=
    reachStep_holds odoExchange_holds odoMeas_holds moveLawSpec_holds firstStep_holds
  have hN : Admissible (grid d lam (box d n)) := gridAdmissible d hd lam hlam _
  have : ∀ i, IsProbabilityMeasure (moveLaw (grid d lam (box d n)) i) :=
    fun i => (moveLawSpec_holds _ _ hN i).1
  have : IsProbabilityMeasure (moveMeasure (grid d lam (box d n))) := by
    unfold moveMeasure
    infer_instance
  have : IsProbabilityMeasure (input (V := box d n) r) := by
    unfold input
    infer_instance
  set S : Set ((box d n → ℕ) × MStacks (box d n)) :=
    {p | (K : ℕ∞) ≤ modo p.2 (fun v => some (p.1 v)) (origin d n)} with hSdef
  have hS : MeasurableSet S := by
    have hf : Measurable fun p : (box d n → ℕ) × MStacks (box d n) =>
        modo p.2 (fun v => some (p.1 v)) (origin d n) :=
      measurable_from_prod_countable_right fun h =>
        odoMeas_holds _ (origin d n) fun v => some (h v)
    exact hf (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞)))
  obtain ⟨hg, hmap⟩ := boxPush_holds d lam r hd hlam (box d n)
  calc reachProb d lam r n K
      = ∫ h, (moveMeasure (grid d lam (box d n))).real (Prod.mk h ⁻¹' S) ∂input r :=
        integral_congr_ae (ae_of_all _ fun h => (hR _ _ hN (origin d n) K _).symm)
    _ = ((input r).prod (moveMeasure (grid d lam (box d n)))).real S := by
        rw [measureReal_def, Measure.prod_apply hS, ← integral_toReal
          (measurable_measure_prodMk_left hS).aemeasurable
          (ae_of_all _ fun h => measure_lt_top _ _)]
        rfl
    _ = (stackMeasure d lam r).real {ω | (K : ℕ∞) ≤ odoV d (box d n) ω 0} := by
        rw [← hmap, map_measureReal_apply hg hS]
        congr 1
        ext ω
        have e := boxOdo_holds d (box d n) ω (origin d n)
        change (K : ℕ∞) ≤ modo (boxMoves (box d n) ω) (fun v => some (ω.1 v)) (origin d n) ↔
          (K : ℕ∞) ≤ odoV d (box d n) ω (origin d n : Site d)
        rw [e]

private lemma measurable_odometer (d : ℕ) (x : Site d) :
    Measurable fun ω : Stacks d => odometer d ω x := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ω : Stacks d | odometer d ω x ≤ a} := by
    intro a
    simp only [odometer, iSup_le_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun V =>
      odoVMeas_holds d V x (MeasurableSet.of_discrete (s := Set.Iic a))
  refine measurable_to_countable' fun c => ?_
  have e : (fun ω : Stacks d => odometer d ω x) ⁻¹' {c} =
      {ω | odometer d ω x ≤ c} \ ⋃ (b : ℕ∞) (_ : b < c), {ω | odometer d ω x ≤ b} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun h => ⟨h.le, fun b hb => h ▸ hb⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
  rw [e]
  exact (hle c).diff (MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => hle b)

private lemma odoV_mono (d : ℕ) {V W : Finset (Site d)} (h : V ⊆ W) (ω : Stacks d) (x : Site d) :
    odoV d V ω x ≤ odoV d W ω x :=
  iSup₂_le fun l hl =>
    le_iSup₂_of_le (f := fun l (_ : Legal d W ω l) => (l.count x : ℕ∞)) l
      (fun k hk => ⟨h (hl k hk).1, (hl k hk).2⟩) le_rfl

/-- At least `k + 1` instructions are used at the origin of `ℤ^d` exactly if this happens in some box. -/
private lemma le_odometer_eq_iUnion (d k : ℕ) :
    {ω : Stacks d | ((k + 1 : ℕ) : ℕ∞) ≤ odometer d ω 0} =
      ⋃ n, {ω | ((k + 1 : ℕ) : ℕ∞) ≤ odoV d (box d n) ω 0} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    have hk : (k : ℕ∞) < ⨆ V : Finset (Site d), odoV d V ω 0 :=
      (ENat.add_one_le_iff (ENat.natCast_ne_top k)).1 (by exact_mod_cast h)
    obtain ⟨V, hV⟩ := lt_iSup_iff.1 hk
    obtain ⟨n, hn⟩ := exists_subset_box V
    refine ⟨n, le_trans ?_ (odoV_mono d hn ω 0)⟩
    exact_mod_cast (ENat.add_one_le_iff (ENat.natCast_ne_top k)).2 hV
  · rintro ⟨n, hn⟩
    exact hn.trans (le_iSup (fun V => odoV d V ω 0) (box d n))

/-- Take any stationary laws of the driven chain on the cubes of widths `w ≥ 1`. Their mean
densities converge to `rhoC`. Such a family exists: by `driven_stationary`, `wired` is one, and it is
the only one. The condition `1 ≤ w` is needed, since on the empty cube no probability law is
stationary. -/
theorem density_of_stationary (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (p : (w : ℕ) → (cube d w → Bool) → ℝ)
    (hp : ∀ w, 1 ≤ w → (∀ x, 0 ≤ p w x) ∧ ∑ x, p w x = 1 ∧ driven d lam (cube d w) (p w) = p w) :
    Tendsto (fun w => meanCount (p w) / ((cube d w).card : ℝ)) atTop (𝓝 (rhoC d lam : ℝ)) := by
  refine (density_conjecture_holds d lam hd hlam).2.2.1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hne : (cube d w).Nonempty :=
    ⟨fun _ => 0, Fintype.mem_piFinset.2 fun _ => Finset.mem_Ico.2 ⟨le_rfl, by exact_mod_cast hw⟩⟩
  obtain ⟨h0, h1, h2⟩ := hp w hw
  rw [(driven_stationary d lam hd hlam _ hne).2 (p w) h0 h1 h2]
  rfl

/-- A Poisson mean is fixating, in the sense of `Fixates`, exactly if the number of instructions used
at the origin when `ℤ^d` is stabilized is finite almost surely. That number, `odometer`, is the
supremum, over finite sets of sites, of the number of instructions used at the site in legal
sequences. -/
theorem fixates_iff_odometer_lt_top (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0) :
    Fixates d lam r ↔ ∀ᵐ ω ∂stackMeasure d lam r, odometer d ω 0 < ⊤ := by
  have := stackProb_holds d lam r hd hlam
  set μ := stackMeasure d lam r with hμ
  have hbridge : ∀ n K : ℕ, reachProb d lam r n K = μ.real {ω | (K : ℕ∞) ≤ odoV d (box d n) ω 0} :=
    fun n K => reachProb_eq_stack d lam hd hlam r n K
  have hnull : (∀ᵐ ω ∂μ, odometer d ω 0 < ⊤) ↔ μ.real {ω | odometer d ω 0 = ⊤} = 0 := by
    rw [measureReal_eq_zero_iff, ae_iff]
    simp only [not_lt, top_le_iff]
  rw [hnull]
  constructor
  · intro h
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) measureReal_nonneg
    obtain ⟨K, hK⟩ := h ε hε
    have hsub : {ω : Stacks d | odometer d ω 0 = ⊤} ⊆
        {ω | ((K + 1 : ℕ) : ℕ∞) ≤ odometer d ω 0} := fun ω (hω : odometer d ω 0 = ⊤) => by
      change ((K + 1 : ℕ) : ℕ∞) ≤ odometer d ω 0
      rw [hω]
      exact le_top
    refine (measureReal_mono hsub).trans ?_
    rw [le_odometer_eq_iUnion]
    have hmono : Monotone fun n => {ω : Stacks d | ((K + 1 : ℕ) : ℕ∞) ≤ odoV d (box d n) ω 0} := by
      intro a b hab ω hω
      refine le_trans hω (odoV_mono d ?_ ω 0)
      exact Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht) fun n => ?_
    refine le_trans (measureReal_mono fun ω hω => ?_) ((hbridge n K).symm.le.trans (hK n).le)
    exact le_trans (show (K : ℕ∞) ≤ ((K + 1 : ℕ) : ℕ∞) by exact_mod_cast K.le_succ) hω
  · intro h ε hε
    set E : ℕ → Set (Stacks d) := fun K => {ω | (K : ℕ∞) ≤ odometer d ω 0} with hE
    have hEm : ∀ K, MeasurableSet (E K) := fun K =>
      measurable_odometer d 0 (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞)))
    have hanti : Antitone E := fun a b hab ω (hω : (b : ℕ∞) ≤ odometer d ω 0) =>
      show (a : ℕ∞) ≤ odometer d ω 0 from le_trans (by exact_mod_cast hab) hω
    have hInter : ⋂ K, E K = {ω | odometer d ω 0 = ⊤} := by
      ext ω
      simp only [hE, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h => ENat.eq_top_iff_forall_ge.2 h, fun h K => h ▸ le_top⟩
    have ht := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (hEm K).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
    rw [hInter] at ht
    have ht' : Tendsto (fun K => μ.real (E K)) atTop (𝓝 (μ.real {ω | odometer d ω 0 = ⊤})) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
    rw [h] at ht'
    obtain ⟨K, hK⟩ := (ht'.eventually_lt_const hε).exists
    refine ⟨K, fun n => ?_⟩
    rw [hbridge n K]
    exact (measureReal_mono fun ω hω =>
      le_trans hω (le_iSup (fun V => odoV d V ω 0) (box d n))).trans_lt hK

/-- Above `rhoC`, infinitely many instructions are used at the origin almost surely. -/
theorem odometer_eq_top_of_rhoC_lt (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) (r : ℝ≥0)
    (hr : rhoC d lam < r) : ∀ᵐ ω ∂stackMeasure d lam r, odometer d ω 0 = ⊤ := by
  have := stackProb_holds d lam r hd hlam
  have hbdd : BddAbove {r | Fixates d lam r} :=
    ⟨1, fun r' hr' => (lossOfFixates_holds d lam hd hlam r' hr').1⟩
  have hnot : ¬ Fixates d lam r := fun h => absurd (le_csSup hbdd h) (not_le.mpr hr)
  rw [fixates_iff_odometer_lt_top d lam hd hlam r] at hnot
  set μ := stackMeasure d lam r with hμ
  set A : Set (Stacks d) := {ω | ∃ x, odometer d ω x = ⊤} with hA
  have hAm : MeasurableSet A := by
    rw [hA, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun x => measurable_odometer d x (measurableSet_singleton ⊤)
  have hAinv : ∀ z : Site d, shiftStacks z ⁻¹' A = A := by
    intro z
    ext ω
    simp only [hA, Set.mem_preimage, Set.mem_ofPred_eq, odoShift_holds d z ω]
    exact ⟨fun ⟨x, h⟩ => ⟨x + z, h⟩, fun ⟨x, h⟩ => ⟨x - z, by rwa [sub_add_cancel]⟩⟩
  have hA1 : μ A = 1 := by
    rcases zeroOne_holds d lam r hd hlam A hAm hAinv with h | h
    · rw [← hμ] at h
      refine absurd ?_ hnot
      rw [ae_iff]
      refine measure_mono_null (fun ω hω => ?_) h
      exact ⟨0, top_le_iff.1 (not_lt.1 hω)⟩
    · exact h
  have hmem : ∀ᵐ ω ∂μ, ω ∈ A := (mem_ae_iff_prob_eq_one hAm).2 hA1
  filter_upwards [hmem, jumpsOften_holds d lam r hd hlam] with ω hω hj
  have huniv : {y : Site d | odometer d ω y = ⊤} = Set.univ :=
    nbrGen_holds d _ hω fun y hy p =>
      propagateStep_holds conservation_holds d ω y p (hj y p) hy
  have h0 : (0 : Site d) ∈ {y : Site d | odometer d ω y = ⊤} := huniv ▸ Set.mem_univ _
  exact h0

end ArwDensity
