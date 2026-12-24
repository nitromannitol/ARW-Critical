/-
The walks of the particles on the instructions of the model, one after the other: they all end, and
the visits of each particle have the law of the visits of one walk on fresh coins.

The coins which are left after some particles have walked are again independent and fair, because
the numbers of coins used are determined by the coins which were used.
-/
import ArwInterface.InsCoins
import ArwInterface.VisitMoments

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

/-- **Fresh coins.** Let `T c` be numbers of coins used at the sites, determined by the coins
used. Then the coins which are left are independent and fair. -/
lemma measurePreserving_shiftCoin_of (T : (ℕ × ℕ → Bool) → ℕ → ℕ) (G : Set (ℕ × ℕ → Bool))
    (S : Set (ℕ → ℕ)) (hS : S.Countable) (hG : ∀ᵐ c ∂coinLaw, c ∈ G) (hTS : ∀ c ∈ G, T c ∈ S)
    (hfin : ∀ τ ∈ S, {p : ℕ × ℕ | p.2 < τ p.1}.Finite)
    (hdet : ∀ c ∈ G, ∀ c' : ℕ × ℕ → Bool, (∀ p : ℕ × ℕ, p.2 < T c p.1 → c' p = c p) →
      c' ∈ G ∧ T c' = T c) :
    ∃ g, MeasurePreserving g coinLaw coinLaw ∧ g =ᵐ[coinLaw] fun c => shiftCoin (T c) c := by
  classical
  set E : (ℕ → ℕ) → Set (ℕ × ℕ → Bool) := fun τ => {c | c ∈ G ∧ T c = τ} with hE
  -- each event `E τ` depends on the coins below `τ` only
  have cyl : ∀ τ ∈ S, ∃ F : Finset (ℕ × ℕ), (∀ p, p ∈ F ↔ p.2 < τ p.1) ∧
      ∃ R : Set (F → Bool), E τ = (fun c (p : F) => c p) ⁻¹' R := by
    intro τ hτ
    refine ⟨(hfin τ hτ).toFinset, fun p => by simp, ?_⟩
    refine ⟨(fun c (p : (hfin τ hτ).toFinset) => c p) '' E τ, ?_⟩
    refine Set.Subset.antisymm (fun c hc => ⟨c, hc, rfl⟩) ?_
    rintro c ⟨c0, ⟨hc0, hT0⟩, he⟩
    have hag : ∀ p : ℕ × ℕ, p.2 < T c0 p.1 → c p = c0 p := by
      intro p hp
      rw [hT0] at hp
      exact (congrFun he ⟨p, by simpa using hp⟩).symm
    obtain ⟨h1, h2⟩ := hdet c0 hc0 c hag
    exact ⟨h1, h2.trans hT0⟩
  have hEm : ∀ τ ∈ S, MeasurableSet (E τ) := by
    intro τ hτ
    obtain ⟨F, _, R, hR⟩ := cyl τ hτ
    rw [hR]
    exact (Measurable.of_eval fun p => measurable_pi_apply _) (MeasurableSet.of_discrete)
  -- on `E τ` the coins which are left are fresh
  have fresh : ∀ τ ∈ S, ∀ A : Set (ℕ × ℕ → Bool), MeasurableSet A →
      coinLaw (E τ ∩ shiftCoin τ ⁻¹' A) = coinLaw (E τ) * coinLaw A := by
    intro τ hτ A hA
    obtain ⟨F, hF, R, hR⟩ := cyl τ hτ
    set f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.2 + τ p.1) with hf
    have hfi : Function.Injective f := by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [hf, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact Prod.ext rfl (Nat.add_right_cancel h)
    have indep : iIndepFun (fun (p : ℕ × ℕ) (c : ℕ × ℕ → Bool) => c p) coinLaw := by
      unfold coinLaw
      exact iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => (PMF.uniformOfFintype Bool).toMeasure)
        (X := fun _ b => b) fun _ => measurable_id
    have rect : ∀ (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ → Set Bool),
        coinLaw (E τ ∩ shiftCoin τ ⁻¹' Set.pi s t) = coinLaw (E τ) * coinLaw (Set.pi s t) := by
      intro s t
      have hd : Disjoint F (s.image f) := by
        refine Finset.disjoint_left.2 fun q hq hq' => ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hq'
        have := (hF _).1 hq
        simp only [hf] at this
        omega
      set B : Set (s.image f → Bool) :=
        {y | ∀ (p : ℕ × ℕ) (hp : p ∈ s), y ⟨f p, Finset.mem_image_of_mem f hp⟩ ∈ t p} with hB
      have hpre : shiftCoin τ ⁻¹' Set.pi s t
          = (fun c (q : s.image f) => c q) ⁻¹' B := by
        ext c
        simp [hB, Set.mem_pi, shiftCoin, hf]
      have hlaw : coinLaw (shiftCoin τ ⁻¹' Set.pi s t) = coinLaw (Set.pi s t) := by
        have hm : MeasurableSet (Set.pi (s : Set (ℕ × ℕ)) t) :=
          MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSet.of_discrete
        rw [← Measure.map_apply (measurable_shiftCoin τ) hm]
        exact congrArg (fun μ => μ (Set.pi (s : Set (ℕ × ℕ)) t)) (coinLaw_map_reindex f hfi)
      have h := (indep.indepFun_finset F (s.image f) hd
        fun p => measurable_pi_apply p).measure_inter_preimage_eq_mul R B
          MeasurableSet.of_discrete MeasurableSet.of_discrete
      rw [← hR, ← hpre, hlaw] at h
      exact h
    rcases eq_or_ne (coinLaw (E τ)) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact measure_mono_null Set.inter_subset_left h0
    have key : (coinLaw (E τ))⁻¹ • (coinLaw.restrict (E τ)).map (shiftCoin τ) = coinLaw := by
      refine Measure.eq_infinitePi _ fun s t ht => ?_
      have hm : MeasurableSet (Set.pi (s : Set (ℕ × ℕ)) t) :=
        MeasurableSet.pi s.countable_toSet fun i _ => ht i
      rw [Measure.smul_apply, Measure.map_apply (measurable_shiftCoin τ) hm,
        Measure.restrict_apply (measurable_shiftCoin τ hm), Set.inter_comm, rect s t,
        smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul,
        coinLaw, Measure.infinitePi_pi _ fun i _ => ht i]
    have h := congrArg (fun μ : Measure (ℕ × ℕ → Bool) => coinLaw (E τ) * μ A) key
    simp only [Measure.smul_apply, smul_eq_mul] at h
    rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul,
      Measure.map_apply (measurable_shiftCoin τ) hA,
      Measure.restrict_apply (measurable_shiftCoin τ hA), Set.inter_comm] at h
    exact h
  -- put the events together
  have hpre : ∀ A : Set (ℕ × ℕ → Bool),
      (fun c => shiftCoin (T c) c) ⁻¹' A =ᵐ[coinLaw] ⋃ τ ∈ S, (E τ ∩ shiftCoin τ ⁻¹' A) := by
    intro A
    filter_upwards [hG] with c hc
    change (c ∈ (fun c => shiftCoin (T c) c) ⁻¹' A) = (c ∈ ⋃ τ ∈ S, (E τ ∩ shiftCoin τ ⁻¹' A))
    refine propext ⟨fun h => Set.mem_biUnion (hTS c hc) ⟨⟨hc, rfl⟩, h⟩, fun h => ?_⟩
    obtain ⟨τ, _, ⟨_, hT⟩, h⟩ := Set.mem_iUnion₂.1 h
    rw [Set.mem_preimage, hT]
    exact h
  have hUm : ∀ A : Set (ℕ × ℕ → Bool), MeasurableSet A →
      MeasurableSet (⋃ τ ∈ S, (E τ ∩ shiftCoin τ ⁻¹' A)) := fun A hA =>
    MeasurableSet.biUnion hS fun τ hτ => (hEm τ hτ).inter (measurable_shiftCoin τ hA)
  have hnull : NullMeasurable (fun c => shiftCoin (T c) c) coinLaw := fun A hA =>
    (hUm A hA).nullMeasurableSet.congr (hpre A).symm
  have hae : AEMeasurable (fun c => shiftCoin (T c) c) coinLaw := hnull.aemeasurable
  have hdisj : S.PairwiseDisjoint E := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun c ha hb => hab ?_
    exact ha.2.symm.trans hb.2
  have htot : coinLaw (⋃ τ ∈ S, E τ) = 1 := by
    have h : (⋃ τ ∈ S, E τ) =ᵐ[coinLaw] (Set.univ : Set (ℕ × ℕ → Bool)) := by
      filter_upwards [hG] with c hc
      change (c ∈ ⋃ τ ∈ S, E τ) = (c ∈ Set.univ)
      exact propext ⟨fun _ => trivial, fun _ => Set.mem_biUnion (hTS c hc) ⟨hc, rfl⟩⟩
    rw [measure_congr h, measure_univ]
  have hmap : coinLaw.map (fun c => shiftCoin (T c) c) = coinLaw := by
    ext A hA
    rw [Measure.map_apply_of_aemeasurable hae hA, measure_congr (hpre A),
      measure_biUnion hS (hdisj.mono fun τ => Set.inter_subset_left)
        fun τ hτ => (hEm τ hτ).inter (measurable_shiftCoin τ hA)]
    rw [tsum_congr fun τ : S => fresh τ τ.2 A hA, ENNReal.tsum_mul_right,
      ← measure_biUnion hS hdisj hEm, htot, one_mul]
  refine ⟨hae.mk _, ⟨hae.measurable_mk, ?_⟩, hae.ae_eq_mk.symm⟩
  rw [Measure.map_congr hae.ae_eq_mk.symm]
  exact hmap

/-- The coins left after the walks of `l`, if these end almost surely. -/
lemma measurePreserving_after (n : ℕ) (l : List ℕ)
    (h : ∀ᵐ c ∂coinLaw, AllWalksEnd n (coinSig c) l) :
    ∃ g, MeasurePreserving g coinLaw coinLaw
      ∧ g =ᵐ[coinLaw] fun c => shiftCoin (usedAfter n (coinSig c) l) c := by
  set S : Set (ℕ → ℕ) := {τ | ∀ j ∉ Finset.Icc 1 n, τ j = 0} with hSdef
  have hS : S.Countable := by
    refine Set.MapsTo.countable_of_injOn (f := fun (τ : ℕ → ℕ) (j : Finset.Icc 1 n) => τ j)
      (Set.mapsTo_univ _ _) ?_ Set.countable_univ
    intro a ha b hb hab
    funext j
    by_cases hj : j ∈ Finset.Icc 1 n
    · exact congrFun hab ⟨j, hj⟩
    · rw [ha j hj, hb j hj]
  refine measurePreserving_shiftCoin_of (fun c => usedAfter n (coinSig c) l)
    {c | AllWalksEnd n (coinSig c) l} S hS h
    (fun c _ j hj => usedAfter_outside n (coinSig c) l hj) ?_ ?_
  · intro τ hτ
    refine Set.Finite.subset ((Finset.Icc 1 n) ×ˢ
      Finset.range ((Finset.Icc 1 n).sup τ)).finite_toSet fun p (hp : p.2 < τ p.1) => ?_
    have h1 : p.1 ∈ Finset.Icc 1 n := by
      by_contra hc
      rw [hτ p.1 hc] at hp
      omega
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨h1, hp.trans_le (Finset.le_sup h1)⟩
  · intro c hc c' hag
    refine usedAfter_congr n (coinSig c) (coinSig c') l hc fun j k hk => ?_
    simp only [coinSig, hag (j, k) hk]

/-- On fair coins all walks of the list end. -/
theorem ae_allWalksEnd (n : ℕ) (l : List ℕ) : ∀ᵐ c ∂coinLaw, AllWalksEnd n (coinSig c) l := by
  induction l using List.reverseRecOn with
  | nil => exact ae_of_all _ fun c r hr => absurd hr (by simp)
  | append_singleton l x ih =>
    obtain ⟨g, hg, hge⟩ := measurePreserving_after n l ih
    filter_upwards [ih, hg.quasiMeasurePreserving.ae (ae_walkEnds n x), hge] with c h1 h2 h3
    refine (allWalksEnd_concat n (coinSig c) l x).2 ⟨h1, ?_⟩
    rw [walkEnds_shift, shiftSig_coinSig]
    rwa [h3] at h2

/-- The visits of one particle of the list are the visits of a single walk on the coins which are
left to it. -/
lemma visits_coin (n : ℕ) (l : List ℕ) (r j : ℕ) (h : r < l.length) (c : ℕ × ℕ → Bool) :
    visits n (coinSig c) l r j
      = visits n (coinSig (shiftCoin (usedAfter n (coinSig c) (l.take r)) c)) [l[r]] 0 j := by
  rw [visits_eq_single n (coinSig c) l r j h, shiftSig_coinSig]

lemma measurePreserving_dirCoin {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving Ins.dirCoin (insLaw lam) coinLaw :=
  ⟨Ins.measurable_dirCoin, Ins.insLaw_map_dirCoin hlam⟩

lemma ae_sigOf {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ins ∂insLaw lam, sigOf ins = coinSig (Ins.dirCoin ins) := by
  filter_upwards [infiniteJumps_holds lam hlam] with ins h
  exact Ins.sigOf_eq_coinSig ins h

/-- **The law of the walks.** -/
theorem walkLaw_holds : WalkLaw := by
  intro lam hlam n ξ X
  have hd := measurePreserving_dirCoin hlam
  set l := startList ξ X with hl
  refine ⟨?_, fun r h j k => ?_⟩
  · filter_upwards [hd.quasiMeasurePreserving.ae (ae_allWalksEnd n l), ae_sigOf hlam] with ins h1 h2
    rwa [h2]
  obtain ⟨g, hg, hge⟩ := measurePreserving_after n (l.take r) (ae_allWalksEnd n (l.take r))
  set B : Set (ℕ × ℕ → Bool) := {c | visits n (coinSig c) [l[r]] 0 j = k} with hB
  have hBm : NullMeasurableSet B coinLaw :=
    (aemeasurable_visits n l[r] j).nullMeasurableSet_preimage (measurableSet_singleton k)
  set A : Set (ℕ × ℕ → Bool) := {c | visits n (coinSig c) l r j = k} with hA
  have hAB : A =ᵐ[coinLaw] g ⁻¹' B := by
    filter_upwards [hge] with c hc
    change (visits n (coinSig c) l r j = k) = (visits n (coinSig (g c)) [l[r]] 0 j = k)
    rw [hc, visits_coin n l r j h c]
  have hAm : NullMeasurableSet A coinLaw :=
    (hBm.preimage hg.quasiMeasurePreserving).congr hAB.symm
  have h1 : insLaw lam {ins | visits n (sigOf ins) l r j = k}
      = insLaw lam (Ins.dirCoin ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [ae_sigOf hlam] with ins h2
    change (visits n (sigOf ins) l r j = k) = (visits n (coinSig (Ins.dirCoin ins)) l r j = k)
    rw [h2]
  rw [h1, hd.measure_preimage hAm, measure_congr hAB, hg.measure_preimage hBm]

/-- The visits of one particle on the instructions of the model are measurable. -/
theorem aemeasurable_visits_ins {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (l : List ℕ) (r j : ℕ) :
    AEMeasurable (fun ins => visits n (sigOf ins) l r j) (insLaw lam) := by
  by_cases h : r < l.length
  · obtain ⟨g, hg, hge⟩ := measurePreserving_after n (l.take r) (ae_allWalksEnd n (l.take r))
    have hd := measurePreserving_dirCoin hlam
    have hv := (aemeasurable_visits n l[r] j).comp_quasiMeasurePreserving
      (hg.quasiMeasurePreserving.comp hd.quasiMeasurePreserving)
    refine hv.congr ?_
    filter_upwards [ae_sigOf hlam, hd.quasiMeasurePreserving.ae hge] with ins h2 h3
    simp only [Function.comp_apply, h2, h3, visits_coin n l r j h]
  · have h0 : ∀ σ : ℕ → ℕ → ℤ, visits n σ l r j = 0 := by
      intro σ
      unfold visits
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), Nat.sub_self]
    simp only [h0]
    exact aemeasurable_const

end ArwInterface
