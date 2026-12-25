import StoredChipsThreshold.LegalWithStoredParticles
import StoredChipsThreshold.FreshUnread

/-!
`StoredStabilizationFinite`: a stabilization in which every site stores `B` particles is almost
surely finite, it reads a stopping set of directions, and the others are fresh. Finiteness is
compared with a rule: `B` stored particles require no more jumps than any heights with values up to
`B'` when `B'` particles are added at every site. The independence is stated for every family of
counts that is determined by the directions below it.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-! ### The jumps are finite -/

/-- One rule, with the heights `0` and `1`. -/
noncomputable def coinRule : Rule where
  B := 1
  one_le := le_rfl
  K := fun _ => PMF.uniformOfFintype (Fin (1 + 1))
  jump := fun _ k _ => k.is_le.trans (Nat.le_add_left 1 _)
  irreducible := fun _ k => Relation.ReflTransGen.single
    ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype k))

/-- With `B'` more particles at every site, any heights up to `B'` require at least the jumps that
are made when every site stores its first `B` particles. -/
theorem jumps_store_le {B B' : ℕ} (V : Finset (Site d)) (s : Site d → ℕ) (e : DirSt d)
    (b : Site d → ℕ → Fin (B' + 1)) :
    jumps V s e (fun _ => store B) ≤ jumps V (fun x => s x + B') e b := by
  refine jumps_le V s e _ (le_trans (fun x => ?_) (required_jumps V _ e b).le)
  unfold required
  split_ifs
  · refine upto_le fun n hn => ?_
    have h : needed (store B) n ≤ needed (b x) (n + B') := by
      rw [needed_store]
      have := sub_le_needed (b x) (n + B')
      omega
    refine le_trans (by exact_mod_cast h) (le_upto (n := n + B') ?_)
    rw [Nat.cast_add, Nat.cast_add, add_right_comm]
    exact add_le_add hn le_rfl
  · exact le_rfl

theorem jumps_store_ne_top (hT : JumpCountEquation) [NeZero d] (V : Finset (Site d)) (B : ℕ)
    (s : Site d → ℕ) : ∀ᵐ e ∂dirLaw d, ∀ x, jumps V s e (fun _ => store B) x ≠ ⊤ := by
  have h := ((hT coinRule d).2.2.2.1 V (fun x => s x + coinRule.B) fun _ => 0).2.1
  have hc : ∀ g, IsProbabilityMeasure (chainLaw coinRule g) := fun g => by
    unfold chainLaw; infer_instance
  have hp : IsProbabilityMeasure (heightLaw coinRule d fun _ => 0) := by
    unfold heightLaw; infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := dirLaw d)
    (ν := heightLaw coinRule d fun _ => 0) h] with e he
  obtain ⟨b, hb⟩ := he.exists
  exact fun x => ne_top_of_le_ne_top (hb x) (jumps_store_le V s e b x)

/-! ### What is read is independent of the rest -/

theorem measurable_usedDirs [NeZero d] (v : Site d → ℕ) :
    Measurable fun e : DirSt d => usedDirs e v := by
  refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
  unfold usedDirs
  split_ifs
  exacts [(measurable_pi_apply k).comp (measurable_pi_apply x), measurable_const]

theorem measurable_after (v : Site d → ℕ) : Measurable fun e : DirSt d => after e v :=
  Measurable.of_eval fun x => Measurable.of_eval fun k =>
    (measurable_pi_apply (v x + k)).comp (measurable_pi_apply x)

/-- Let `U` be counts on a finite set which are almost surely finite and which, where they are
finite, are determined by the directions below them. Then these directions, together with the
counts, are independent of the directions above, and the latter have again the law `dirLaw`. -/
theorem fresh_of_stopping [NeZero d] (V : Finset (Site d)) (U : DirSt d → Site d → ℕ∞)
    (hU : ∀ x, Measurable fun e => U e x) (h0 : ∀ e, ∀ x ∉ V, U e x = 0)
    (hfin : ∀ᵐ e ∂dirLaw d, ∀ x, U e x ≠ ⊤)
    (hstop : ∀ e e' : DirSt d, (∀ x, U e x ≠ ⊤) →
      (∀ x k, k < (U e x).toNat → e' x k = e x k) → U e' = U e)
    {S : Set ((Site d → ℕ) × DirSt d)} {D : Set (DirSt d)} (hS : MeasurableSet S)
    (hD : MeasurableSet D) :
    dirLaw d {e | ((fun x => (U e x).toNat), usedDirs e fun x => (U e x).toNat) ∈ S ∧
        after e (fun x => (U e x).toNat) ∈ D}
      = dirLaw d {e | ((fun x => (U e x).toNat), usedDirs e fun x => (U e x).toNat) ∈ S}
        * dirLaw d D := by
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  let u : DirSt d → Site d → ℕ := fun e x => (U e x).toNat
  let v : (V → ℕ) → Site d → ℕ := fun w => extend w 0
  let T : (V → ℕ) → Set (DirSt d) := fun w =>
    {e | ∀ x, U e x = (v w x : ℕ∞)} ∩ Prod.mk (v w) ⁻¹' S
  have hT : ∀ w, MeasurableSet (T w) := fun w => by
    refine MeasurableSet.inter ?_ (measurable_prodMk_left hS)
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x =>
      hU x (MeasurableSet.of_discrete (s := {c : ℕ∞ | c = (v w x : ℕ∞)}))
  -- directions that agree below `v w` give the counts `v w` together
  have hagree : ∀ (e e' : DirSt d) (w : V → ℕ), (∀ x k, k < v w x → e' x k = e x k) →
      (∀ x, U e x = (v w x : ℕ∞)) → ∀ x, U e' x = (v w x : ℕ∞) := by
    intro e e' w ha h x
    rw [hstop e e' (fun y => by rw [h y]; exact ENat.natCast_ne_top _)
      (fun y k hk => ha y k (by rwa [h y, ENat.toNat_natCast] at hk)), h x]
  have key : ∀ D : Set (DirSt d), MeasurableSet D →
      dirLaw d {e | (u e, usedDirs e (u e)) ∈ S ∧ after e (u e) ∈ D}
        = (∑' w, dirLaw d ((fun e => usedDirs e (v w)) ⁻¹' T w)) * dirLaw d D := by
    intro D hD
    let P : (V → ℕ) → Set (DirSt d) := fun w =>
      (fun e => (usedDirs e (v w), after e (v w))) ⁻¹' (T w ×ˢ D)
    have hpair : ∀ w, Measurable fun e : DirSt d => (usedDirs e (v w), after e (v w)) := fun w =>
      (measurable_usedDirs (v w)).prodMk (measurable_after (v w))
    have hP : ∀ w, MeasurableSet (P w) := fun w => hpair w ((hT w).prod hD)
    have hlaw : ∀ w, dirLaw d (P w)
        = dirLaw d ((fun e => usedDirs e (v w)) ⁻¹' T w) * dirLaw d D := by
      intro w
      have h := DFunLike.congr_fun (directionsCut_holds d (v w)) (T w ×ˢ D)
      rwa [Measure.map_apply (hpair w) ((hT w).prod hD), Measure.prod_prod,
        Measure.map_apply (measurable_usedDirs (v w)) (hT w)] at h
    have hmem : ∀ w e, e ∈ P w ↔ ((∀ x, U (usedDirs e (v w)) x = (v w x : ℕ∞)) ∧
        (v w, usedDirs e (v w)) ∈ S) ∧ after e (v w) ∈ D := fun _ _ => Iff.rfl
    have hval : ∀ w e, e ∈ P w → v w = u e := by
      intro w e h
      have h4 := hagree (usedDirs e (v w)) e w (fun x k hk => (ite_eq_left hk).symm)
        ((hmem w e).1 h).1.1
      funext x
      change v w x = (U e x).toNat
      rw [h4 x, ENat.toNat_natCast]
    have hdis : Pairwise (Function.onFun Disjoint P) := by
      refine fun w w' hne => Set.disjoint_left.2 fun e h h' => hne (funext fun x => ?_)
      have h5 : v w x = v w' x := congrFun ((hval w e h).trans (hval w' e h').symm) x
      simpa [v, extend] using h5
    have hset : dirLaw d {e | (u e, usedDirs e (u e)) ∈ S ∧ after e (u e) ∈ D}
        = dirLaw d (⋃ w, P w) := by
      refine measure_congr
        (Filter.eventuallyEqSet_iff.2 (hfin.mono fun e he => ⟨fun h => ?_, fun h => ?_⟩))
      · obtain ⟨w, hw⟩ : ∃ w, v w = u e := by
          refine ⟨fun x => u e x, funext fun x => ?_⟩
          by_cases hx : x ∈ V
          · simp [v, extend, hx]
          · simp [v, u, extend, hx, h0 e x hx]
        have h6 : ∀ x, U e x = (v w x : ℕ∞) := fun x => by
          rw [hw]
          exact (ENat.natCast_toNat (he x)).symm
        refine Set.mem_iUnion.2 ⟨w, (hmem w e).2 ⟨⟨hagree e _ w (fun x k hk => ite_eq_left hk) h6,
          ?_⟩, ?_⟩⟩
        · rw [hw]
          exact h.1
        · rw [hw]
          exact h.2
      · obtain ⟨w, hw⟩ := Set.mem_iUnion.1 h
        have h7 := (hmem w e).1 hw
        rw [hval w e hw] at h7
        exact ⟨h7.1.2, h7.2⟩
    rw [hset, measure_iUnion hdis hP, ← ENNReal.tsum_mul_right]
    exact tsum_congr hlaw
  have h1 := key D hD
  have h2 := key Set.univ .univ
  simp only [Set.mem_univ, and_true, measure_univ, mul_one] at h2
  rw [← h2] at h1
  exact h1

/-! ### The claim -/

theorem measurable_jumps_store (V : Finset (Site d)) (s : Site d → ℕ) (B : ℕ) (x : Site d) :
    Measurable fun e : DirSt d => jumps V s e (fun _ => store B) x := by
  have h1 : Measurable fun e : DirSt d =>
      ((s, e, fun _ => store B) : (Site d → ℕ) × DirSt d × (Site d → ℕ → Fin (B + 1))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have h2 := (measurable_jumps (B := B) V x).comp h1
  exact h2

theorem jumps_store_stop [NeZero d] (V : Finset (Site d)) (B : ℕ) (s : Site d → ℕ)
    (e e' : DirSt d) (h : ∀ x, jumps V s e (fun _ => store B) x ≠ ⊤)
    (ha : ∀ x k, k < madeJumps V s (e, fun _ => store B) x → e' x k = e x k) :
    jumps V s e' (fun _ => store B) = jumps V s e fun _ => store B :=
  (readsOnlyUsed_holds d B V s e e' (fun _ => store B) (fun _ => store B) h ha fun _ _ _ => rfl).1

theorem storedStabilizationFinite_holds : JumpCountEquation → StoredStabilizationFinite := by
  intro hT d _ V B s
  have hfin := jumps_store_ne_top hT V B s
  refine ⟨hfin, jumps_store_stop V B s, fun S D hS hD => ?_⟩
  have h := fresh_of_stopping V (fun e => jumps V s e fun _ => store B)
    (measurable_jumps_store V s B) (fun e x hx => jumps_of_notMem V s e _ hx) hfin
    (jumps_store_stop V B s) hS hD
  exact h

end HeightStacks.Threshold
