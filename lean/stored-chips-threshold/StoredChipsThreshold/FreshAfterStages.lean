import StoredChipsThreshold.StageHeightsIndependent

/-!
`FreshAfterStages`: given what both stages read and the heights `b_x(l_x) = y_x`, the directions
not yet used are fresh and the later heights are independent chains from `y`. The two stages
together read a stopping set of directions, so what follows is independent of them; for given
directions the chains are cut at the fixed times `l_x`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)

namespace HeightStacks.Threshold

variable {d : ℕ}

/-- The deliveries read only the used directions. -/
theorem deliver_usedDirs [NeZero d] (V : Finset (Site d)) (e : DirSt d) (u : Site d → ℕ)
    (x : Site d) : deliver V (usedDirs e u) u x = deliver V e u x := by
  refine Finset.sum_congr rfl fun y _ => ?_
  refine congrArg Finset.card (Finset.filter_congr fun k hk => ?_)
  have h : usedDirs e u y k = e y k := ite_eq_left (Finset.mem_range.1 hk)
  rw [h]

/-- If both stages are finite and `e'` agrees with `e` on the directions which they use, then the
stages are the same for `e'`. -/
theorem both_stop [NeZero d] (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) (e e' : DirSt d)
    (h1 : ∀ x, jumps V (fun y => h y / 2) e (fun _ => store B) x ≠ ⊤)
    (h2 : ∀ x, secondVisits B V h e x ≠ ⊤)
    (ha : ∀ x k, k < bothJ B V h e x → e' x k = e x k) :
    jumps V (fun y => h y / 2) e' (fun _ => store B)
        = jumps V (fun y => h y / 2) e (fun _ => store B) ∧
      firstJ B V h e' = firstJ B V h e ∧ secondVisits B V h e' = secondVisits B V h e := by
  have h3 := jumps_store_stop V B (fun y => h y / 2) e e' h1 fun x k hk =>
    ha x k (lt_of_lt_of_le hk (Nat.le_add_right _ _))
  have h4 : firstJ B V h e' = firstJ B V h e :=
    funext fun x => congrArg ENat.toNat (congrFun h3 x)
  refine ⟨h3, h4, ?_⟩
  have h5 := jumps_store_stop V 0 (fun y => (h y + 1) / 2) (after e (firstJ B V h e))
    (after e' (firstJ B V h e)) h2 fun x k hk =>
      ha x (firstJ B V h e x + k) (Nat.add_lt_add_left hk _)
  unfold secondVisits walkVisits
  rw [h4]
  exact h5

/-- What both stages read: the jumps of the first, the jumps of both, the used directions. -/
noncomputable def bothRead [NeZero d] (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ)
    (e : DirSt d) : (Site d → ℕ) × (Site d → ℕ) × DirSt d :=
  (firstJ B V h e, bothJ B V h e, usedDirs e (bothJ B V h e))

theorem measurable_bothRead [NeZero d] (B : ℕ) (V : Finset (Site d)) (h : Site d → ℕ) :
    Measurable fun e : DirSt d => bothRead B V h e := by
  have h1 : Measurable fun e : DirSt d => usedDirs e (bothJ B V h e) := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun k => ?_
    unfold usedDirs
    have h2 := ((measurable_pi_apply x).comp (measurable_bothJ B V h))
      (MeasurableSet.of_discrete (s := {n : ℕ | k < n}))
    have h3 : MeasurableSet {e : DirSt d | k < bothJ B V h e x} := h2
    exact Measurable.ite h3 ((measurable_pi_apply k).comp (measurable_pi_apply x))
      measurable_const
  exact (measurable_firstJ B V h).prodMk ((measurable_bothJ B V h).prodMk h1)

/-- The directions that both stages leave are independent of what the stages read, and fresh. -/
theorem fresh_after_both [NeZero d] (hA : StoredStabilizationFinite) (B : ℕ) (V : Finset (Site d))
    (h : Site d → ℕ)
    {S : Set ((Site d → ℕ) × (Site d → ℕ) × DirSt d)} {D : Set (DirSt d)}
    (hS : MeasurableSet S) (hD : MeasurableSet D) :
    dirLaw d {e | bothRead B V h e ∈ S ∧ after e (bothJ B V h e) ∈ D}
      = dirLaw d {e | bothRead B V h e ∈ S} * dirLaw d D := by
  let U : DirSt d → Site d → ℕ∞ := fun e x =>
    jumps V (fun y => h y / 2) e (fun _ => store B) x + secondVisits B V h e x
  have hfin : ∀ᵐ e ∂dirLaw d, (∀ x, jumps V (fun y => h y / 2) e (fun _ => store B) x ≠ ⊤) ∧
      ∀ x, secondVisits B V h e x ≠ ⊤ :=
    (hA d V B fun y => h y / 2).1.and (secondStageVisits_holds hA d V B h).1
  have hu : ∀ e, (∀ x, jumps V (fun y => h y / 2) e (fun _ => store B) x ≠ ⊤) →
      (∀ x, secondVisits B V h e x ≠ ⊤) → (fun x => (U e x).toNat) = bothJ B V h e :=
    fun e h1 h2 => funext fun x => ENat.toNat_add (h1 x) (h2 x)
  have hUm : ∀ x, Measurable fun e => U e x := fun x => by
    have h1 := (measurable_of_countable fun p : ℕ∞ × ℕ∞ => p.1 + p.2).comp
      ((measurable_jumps_store V (fun y => h y / 2) B x).prodMk (measurable_secondVisits B V h x))
    exact h1
  have hU0 : ∀ e, ∀ x ∉ V, U e x = 0 := fun e x hx => by
    have h1 : secondVisits B V h e x = 0 := jumps_of_notMem V _ _ _ hx
    change jumps V (fun y => h y / 2) e (fun _ => store B) x + secondVisits B V h e x = 0
    rw [h1, jumps_of_notMem V _ _ _ hx, add_zero]
  have hstop : ∀ e e' : DirSt d, (∀ x, U e x ≠ ⊤) →
      (∀ x k, k < (U e x).toNat → e' x k = e x k) → U e' = U e := by
    intro e e' hU ha
    have h1 : ∀ x, jumps V (fun y => h y / 2) e (fun _ => store B) x ≠ ⊤ := fun x =>
      ne_top_of_le_ne_top (hU x) le_self_add
    have h2 : ∀ x, secondVisits B V h e x ≠ ⊤ := fun x =>
      ne_top_of_le_ne_top (hU x) le_add_self
    have h3 := both_stop B V h e e' h1 h2 fun x k hk =>
      ha x k (hk.trans_eq (congrFun (hu e h1 h2) x).symm)
    funext x
    exact congrArg₂ (· + ·) (congrFun h3.1 x) (congrFun h3.2.2 x)
  let S' : Set ((Site d → ℕ) × DirSt d) := {p | (firstJ B V h p.2, p.1, p.2) ∈ S}
  have hS' : MeasurableSet S' := by
    have h1 : Measurable fun p : (Site d → ℕ) × DirSt d => (firstJ B V h p.2, p.1, p.2) :=
      ((measurable_firstJ B V h).comp measurable_snd).prodMk
        (measurable_fst.prodMk measurable_snd)
    have h2 := h1 hS
    exact h2
  have hset : ∀ T : Set (DirSt d),
      dirLaw d {e | bothRead B V h e ∈ S ∧ after e (bothJ B V h e) ∈ T}
        = dirLaw d {e | ((fun x => (U e x).toNat), usedDirs e fun x => (U e x).toNat) ∈ S' ∧
            after e (fun x => (U e x).toNat) ∈ T} := by
    intro T
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (hfin.mono fun e he => ?_))
    have e2 := (both_stop B V h e (usedDirs e (bothJ B V h e)) he.1 he.2
      fun x k hk => ite_eq_left hk).2.1
    have e3 : ((firstJ B V h (usedDirs e fun x => (U e x).toNat), (fun x => (U e x).toNat),
          usedDirs e fun x => (U e x).toNat) ∈ S ∧ after e (fun x => (U e x).toNat) ∈ T)
        = ((firstJ B V h e, bothJ B V h e, usedDirs e (bothJ B V h e)) ∈ S ∧
          after e (bothJ B V h e) ∈ T) := by
      rw [hu e he.1 he.2, e2]
    exact (iff_of_eq e3).symm
  have h1 := fresh_of_stopping V U hUm hU0
    (hfin.mono fun e he x => WithTop.add_ne_top.2 ⟨he.1 x, he.2 x⟩) hstop hS' hD
  have h2 := hset Set.univ
  simp only [Set.mem_univ, and_true] at h2
  rw [hset D, h2]
  exact h1

/-- The same for the integral of a function of what the stages read. -/
theorem lintegral_after_both [NeZero d] (hA : StoredStabilizationFinite) (B : ℕ)
    (V : Finset (Site d))
    (h : Site d → ℕ) {G : (Site d → ℕ) × (Site d → ℕ) × DirSt d → ℝ≥0∞} (hG : Measurable G)
    {D : Set (DirSt d)} (hD : MeasurableSet D) :
    ∫⁻ e in {e | after e (bothJ B V h e) ∈ D}, G (bothRead B V h e) ∂dirLaw d
      = dirLaw d D * ∫⁻ e, G (bothRead B V h e) ∂dirLaw d := by
  have hX := measurable_bothRead B V h
  have hμ : ((dirLaw d).restrict {e | after e (bothJ B V h e) ∈ D}).map
        (fun e => bothRead B V h e)
      = dirLaw d D • (dirLaw d).map fun e => bothRead B V h e := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hX hS, Measure.restrict_apply (hX hS), Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hX hS, mul_comm]
    exact fresh_after_both hA B V h hS hD
  refine (lintegral_map hG hX).symm.trans ?_
  rw [hμ, lintegral_smul_measure, lintegral_map hG hX, smul_eq_mul]

theorem freshAfterStages_holds : StoredStabilizationFinite → FreshAfterStages := by
  intro hA R d _ V h S y D H hS hD hH E
  have hp : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hq : ∀ x0, IsProbabilityMeasure (heightLaw R d x0) := fun x0 => by
    unfold heightLaw; infer_instance
  have hJ := measurable_bothJ R.B V h
  have hX := measurable_bothRead R.B V h
  let a : (Site d → ℕ) × (Site d → ℕ) × DirSt d → Site d → ℕ := fun p x =>
    h x + deliver V p.2.2 p.2.1 x
  have ha : ∀ e, ∀ x ∈ V, a (bothRead R.B V h e) x = bothA R.B V h e x := fun e x hx =>
    (congrArg (h x + ·) (deliver_usedDirs V e (bothJ R.B V h e) x)).trans (ite_eq_left hx).symm
  let G : (Site d → ℕ) × (Site d → ℕ) × DirSt d → ℝ≥0∞ :=
    S.indicator fun p => ∏ x ∈ V, kPow R (a p x) 0 (y x)
  have hG : Measurable G := by
    refine (Finset.measurable_prod _ fun x _ => ?_).indicator hS
    have h1 := (measurable_of_countable fun n : ℕ => kPow R n 0 (y x)).comp
      ((measurable_deliver V (f := fun p : (Site d → ℕ) × (Site d → ℕ) × DirSt d => p.2.2)
        (u := fun p => p.2.1) measurable_snd.snd measurable_snd.fst x).const_add (h x))
    exact h1
  have key : ∀ (D : Set (DirSt d)) (H : Set (HtSt R d)), MeasurableSet D → MeasurableSet H →
      stackLaw R d (fun _ => 0) (E ∩ {ω | after ω.1 (bothJ R.B V h ω.1) ∈ D ∧
          after ω.2 (bothA R.B V h ω.1) ∈ H})
        = dirLaw d D * (∫⁻ e, G (bothRead R.B V h e) ∂dirLaw d)
          * heightLaw R d (fun x => if x ∈ V then y x else 0) H := by
    intro D H hD hH
    have hfst : Measurable (Prod.fst : DirSt d × HtSt R d → DirSt d) := measurable_fst
    have hsnd : Measurable (Prod.snd : DirSt d × HtSt R d → HtSt R d) := measurable_snd
    have hAm : Measurable fun ω : DirSt d × HtSt R d => bothA R.B V h ω.1 :=
      (measurable_bothA R.B V h).comp hfst
    have hE : MeasurableSet E := by
      have h1 := (hX.comp hfst) hS
      have h2 := h1.inter (measurableSet_heights V hsnd hAm y)
      exact h2
    have hD' : MeasurableSet {e : DirSt d | after e (bothJ R.B V h e) ∈ D} := by
      have h1 := (measurable_after_comp (f := fun e : DirSt d => e) measurable_id hJ) hD
      exact h1
    have hm : MeasurableSet (E ∩ {ω | after ω.1 (bothJ R.B V h ω.1) ∈ D ∧
        after ω.2 (bothA R.B V h ω.1) ∈ H}) := by
      have h1 := (measurable_after_comp hsnd hAm) hH
      have h2 := hfst hD'
      have h3 := hE.inter (h2.inter h1)
      exact h3
    have hGX : Measurable fun e => G (bothRead R.B V h e) := hG.comp hX
    have hpt : ∀ e, heightLaw R d (fun _ => 0) (Prod.mk e ⁻¹' (E ∩
          {ω | after ω.1 (bothJ R.B V h ω.1) ∈ D ∧ after ω.2 (bothA R.B V h ω.1) ∈ H}))
        = {e | after e (bothJ R.B V h e) ∈ D}.indicator (fun e => G (bothRead R.B V h e)) e
          * heightLaw R d (fun x => if x ∈ V then y x else 0) H := by
      intro e
      by_cases he : after e (bothJ R.B V h e) ∈ D
      swap
      · rw [Set.indicator_of_notMem (show e ∉ {e | after e (bothJ R.B V h e) ∈ D} from he),
          zero_mul]
        exact measure_mono_null (fun b hb => he hb.2.1) measure_empty
      rw [Set.indicator_of_mem (show e ∈ {e | after e (bothJ R.B V h e) ∈ D} from he)]
      by_cases hs : bothRead R.B V h e ∈ S
      swap
      · have h0 : G (bothRead R.B V h e) = 0 := Set.indicator_of_notMem hs _
        rw [h0, zero_mul]
        exact measure_mono_null (fun b hb => hs hb.1.1) measure_empty
      have h1 : G (bothRead R.B V h e) = ∏ x ∈ V, kPow R (bothA R.B V h e x) 0 (y x) :=
        (Set.indicator_of_mem hs _).trans
          (Finset.prod_congr rfl fun x hx => by rw [ha e x hx])
      rw [h1]
      refine Eq.trans (congrArg _ (Set.ext fun b => ?_)) (heightLaw_cut R (fun _ => 0) V
        (bothA R.B V h e) (fun x hx => ite_eq_right hx) y hH)
      exact ⟨fun hb => ⟨hb.1.2, hb.2.2⟩, fun hb => ⟨⟨hs, hb.1⟩, he, hb.2⟩⟩
    unfold stackLaw
    rw [Measure.prod_apply hm, lintegral_congr hpt,
      lintegral_mul_const _ (hGX.indicator hD'), lintegral_indicator hD',
      lintegral_after_both hA R.B V h hG hD]
  have h1 := key D H hD hH
  have h2 := key Set.univ Set.univ .univ .univ
  have h3 : E ∩ {ω | after ω.1 (bothJ R.B V h ω.1) ∈ (Set.univ : Set (DirSt d)) ∧
      after ω.2 (bothA R.B V h ω.1) ∈ (Set.univ : Set (HtSt R d))} = E :=
    Set.inter_eq_left.2 fun _ _ => ⟨trivial, trivial⟩
  rw [h3, measure_univ, measure_univ, one_mul, mul_one] at h2
  refine h1.trans ?_
  rw [h2, mul_comm (dirLaw d D), mul_assoc]

end HeightStacks.Threshold
