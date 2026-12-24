/-
Line 305: the mean range is the supremum over finite sets of the mean number of visited sites with
killing outside the set. A legal list uses finitely many sites, so the visited sets increase to the
visited set; then monotone convergence over the finite sets.
-/
import LongRange.StageBModelPieces
import LongRange.MarkLaws
import LongRange.StepLaw

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

theorem ExhaustPiece_holds : ExhaustPiece := by
  intro hR hC hE hM hMeas hB hW d lam α r hd hlam hα hr β
  have hst := ((hW d hd).2)
  obtain ⟨_, _, _, _, hstep⟩ := hst
  have hst := hstep α hα
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun y => (hst.2.2.1 y).1) hst.2.2.2
  have : IsProbabilityMeasure (instrLawP d lam α) := by
    have hs : Measurable (some : Site d → Step d) := .of_discrete
    have : IsProbabilityMeasure ((stepLaw d α).map some) :=
      (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
    refine ⟨?_⟩
    have h0 := Short.MarkLaws.sOf_nonneg hlam
    have h1 := Short.MarkLaws.sOf_lt_one hlam
    simp only [instrLawP, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
      mul_one]
    rw [← ENNReal.ofReal_add h0 (by unfold uOf; linarith)]
    simp [uOf]
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (coin (1 : ℝ)) := Short.MarkLaws.coin_prob zero_le_one le_rfl
  have : IsProbabilityMeasure (law d lam α r) := by
    unfold law
    infer_instance
  have : IsProbabilityMeasure (keepLaw (Site d) 1) := by
    unfold keepLaw
    infer_instance
  -- the visited sets with and without killing
  set h : Env d → ℕ∞ := fun ω =>
    (visitedSites (fun _ => 1) (ofSteps ω.2) (initConf (⇑β) ω.1)).encard with hh
  set g : Finset (Site d) → Env d → ℕ∞ := fun Λ ω =>
    (visitedSites (inside (↑Λ) fun _ => 1) (ofSteps ω.2) (initConf (⇑β) ω.1) ∩ ↑Λ).encard with hg
  have hmeas : ∀ (θ : Site d → ℕ∞) (A : Set (Site d)), Measurable fun ω : Env d =>
      (visitedSites θ (ofSteps ω.2) (initConf (⇑β) ω.1) ∩ A).encard := by
    intro θ A
    refine (hMeas.1 (Site d) (Env d) (fun ω => ofSteps ω.2) (fun ω => initConf (⇑β) ω.1)
      (fun x j m => ?_) (fun x o => ?_) θ).2 A
    · exact (show Measurable fun ω : Env d => ω.2 x j by fun_prop)
        (.of_discrete (s := {q : Step d | q.map (fun y => some (x + y)) = m}))
    · exact (show Measurable fun ω : Env d => ω.1 x by fun_prop)
        (.of_discrete (s := {b | (if β x = 0 then (if b then none else some 0)
          else some (β x + if b then 1 else 0)) = o}))
  have hgm : ∀ Λ, Measurable fun ω => (g Λ ω : ℝ≥0∞) := fun Λ =>
    (Measurable.of_discrete (f := ((↑) : ℕ∞ → ℝ≥0∞))).comp (hmeas _ _)
  have mono : ∀ (θ θ' : Site d → ℕ∞), (∀ x, 1 ≤ θ' x) → (∀ x, θ' x ≤ θ x) → ∀ ω : Env d,
      visitedSites θ (ofSteps ω.2) (initConf (⇑β) ω.1)
        ⊆ visitedSites θ' (ofSteps ω.2) (initConf (⇑β) ω.1) := fun θ θ' h1 h2 ω =>
    ((hM hR hC hE (Site d)).1 θ θ' _ _ _ _ h1 h2 (fun _ _ => Or.inl rfl) (fun _ => le_rfl)).2
  have one_le : ∀ (W : Set (Site d)) x, (1 : ℕ∞) ≤ inside W (fun _ => 1) x := by
    intro W x
    unfold inside
    split
    · exact le_rfl
    · exact le_top
  have gmono : ∀ Λ Λ' : Finset (Site d), Λ ⊆ Λ' → ∀ ω, g Λ ω ≤ g Λ' ω := by
    intro Λ Λ' hΛ ω
    refine Set.encard_le_encard (Set.inter_subset_inter ?_ (Finset.coe_subset.2 hΛ))
    exact mono _ _ (one_le _) ((hM hR hC hE (Site d)).2.2 _ _ _ (Finset.coe_subset.2 hΛ)) ω
  have gle : ∀ Λ ω, g Λ ω ≤ h ω := by
    intro Λ ω
    refine Set.encard_le_encard (Set.inter_subset_left.trans ?_)
    refine mono _ _ (fun _ => le_rfl) (fun x => ?_) ω
    exact one_le _ x
  have big : ∀ ω (n : ℕ), (n : ℕ∞) ≤ h ω → ∃ Λ, (n : ℕ∞) ≤ g Λ ω := by
    intro ω n hn
    obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq hn
    have htf : t.Finite := Set.finite_of_encard_eq_coe htc
    choose! l hl using fun x (hx : x ∈ t) => ht hx
    set Λ := htf.toFinset ∪ htf.toFinset.biUnion fun x => (l x).toFinset with hΛ
    refine ⟨Λ, htc ▸ Set.encard_le_encard fun x hx => ⟨⟨l x, ?_, (hl x hx).2⟩, ?_⟩⟩
    · intro k hk
      have : (l x)[k] ∈ (↑Λ : Set (Site d)) := by
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, htf.mem_toFinset.2 hx, ?_⟩)
        exact List.mem_toFinset.2 (List.getElem_mem hk)
      rw [inside, ite_eq_left this]
      exact (hl x hx).1 k hk
    · exact Finset.mem_union_left _ (htf.mem_toFinset.2 hx)
  have sup : ∀ ω, (h ω : ℝ≥0∞) = ⨆ Λ, (g Λ ω : ℝ≥0∞) := by
    intro ω
    refine le_antisymm ?_ (iSup_le fun Λ => ENat.toENNReal_le.2 (gle Λ ω))
    cases hn : h ω with
    | top =>
      rw [ENat.toENNReal_top, ← ENNReal.iSup_natCast]
      refine iSup_le fun n => ?_
      obtain ⟨Λ, hΛ⟩ := big ω n (hn ▸ le_top)
      exact le_iSup_of_le Λ (by simpa using ENat.toENNReal_le.2 hΛ)
    | coe n =>
      obtain ⟨Λ, hΛ⟩ := big ω n hn.ge
      exact le_iSup_of_le Λ (ENat.toENNReal_le.2 hΛ)
  -- all marks are kept
  have kept : ∀ᵐ m ∂keepLaw (Site d) 1, ∀ (x : Site d) (j : ℕ), m x j = true := by
    refine ae_all_iff.2 fun x => ae_all_iff.2 fun j => ?_
    have hmp : MeasurePreserving (fun m : Site d → ℕ → Bool => m x j) (keepLaw (Site d) 1)
        (coin 1) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => coin 1) j).comp
        (measurePreserving_eval_infinitePi
          (fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin 1) x)
    refine hmp.quasiMeasurePreserving.ae (p := fun b => b = true) ?_
    rw [ae_iff]
    simp [coin]
  have boxed : ∀ Λ, ∫⁻ ω, ((boxVisited Λ β ω).encard : ℝ≥0∞) ∂keptLaw d lam α r 1
      = ∫⁻ ω, (g Λ ω : ℝ≥0∞) ∂law d lam α r := by
    intro Λ
    have hae : ∀ᵐ ω ∂keptLaw d lam α r 1,
        ((boxVisited Λ β ω).encard : ℝ≥0∞) = (g Λ ω.1 : ℝ≥0∞) := by
      have := (Measure.quasiMeasurePreserving_snd (μ := law d lam α r)
        (ν := keepLaw (Site d) 1)).ae kept
      filter_upwards [this] with ω hω
      have : keptMoves ω = ofSteps ω.1.2 := by
        funext x j
        simp [keptMoves, thin, hω x j]
      unfold boxVisited
      rw [this]
    rw [lintegral_congr_ae hae, keptLaw, ← lintegral_map (hgm Λ) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hdir : Directed (· ≤ ·) fun (Λ : Finset (Site d)) (ω : Env d) => (g Λ ω : ℝ≥0∞) := by
    intro Λ Λ'
    exact ⟨Λ ∪ Λ', fun ω => ENat.toENNReal_le.2 (gmono _ _ Finset.subset_union_left ω),
      fun ω => ENat.toENNReal_le.2 (gmono _ _ Finset.subset_union_right ω)⟩
  simp only [boxed]
  rw [← lintegral_iSup_directed (fun Λ => (hgm Λ).aemeasurable) hdir]
  refine lintegral_congr fun ω => ?_
  have hrange : ArwLongrange.range (addInit β ω.1) ω.2 = h ω := (hB d _ _).2.2.2
  rw [hrange]
  exact sup ω

end ArwLongrange
