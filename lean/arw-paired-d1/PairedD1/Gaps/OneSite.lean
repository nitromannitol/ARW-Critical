import PairedD1.Gaps.WalkGapCoupling

/-!
# L.1078 to 1091: the copies at one site

The given stacks are the arrows `a` and the parity row with phase `h`. A copy takes the gaps of `a`
in its window, fresh gaps elsewhere, and the phase from the phases.
-/

namespace ArwPaired

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper ArwHyper.Paths LeastAE
open scoped Topology ENNReal NNReal

private local instance OneSitePiece_ms : MeasurableSpace (List Bool) := ⊤

private local instance OneSitePiece_dms : DiscreteMeasurableSpace (List Bool) := ⟨fun _ => trivial⟩

private def par (z : ℤ) : Bool := decide (Odd z)

private lemma par_add (a b : ℤ) : par (a + b) = xor (par a) (par b) := by
  unfold par
  by_cases ha : Odd a <;> by_cases hb : Odd b <;>
    simp [Int.odd_add, ← Int.not_odd_iff_even, ha, hb]

private lemma zip_preserving {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun q : (∀ i, α i) × (∀ i, β i) => fun i => (q.1 i, q.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  have hm : Measurable fun q : (∀ i, α i) × (∀ i, β i) => fun i => (q.1 i, q.2 i) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hm' : Measurable fun w : (∀ i, α i × β i) => ((fun i => (w i).1), fun i => (w i).2) :=
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
  have h : MeasurePreserving (fun w : (∀ i, α i × β i) => ((fun i => (w i).1), fun i => (w i).2))
      (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
    refine ⟨hm', (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
      isPiSystem_pi (Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn)
      (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_).symm⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hsm : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ _)
    have htm : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ _)
    rw [Measure.map_apply hm' ((MeasurableSet.univ_pi hsm).prod (MeasurableSet.univ_pi htm))]
    have : (fun w : (∀ i, α i × β i) => ((fun i => (w i).1), fun i => (w i).2)) ⁻¹'
        (Set.univ.pi s ×ˢ Set.univ.pi t) = Set.univ.pi fun i => s i ×ˢ t i := by
      ext w; simp [Set.mem_pi, forall_and]
    rw [this]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm hm']
  exact Measure.map_id

/-- The arrows with the gaps `D`; a gap `0` is read as `1`. -/
private noncomputable def gapArrows (D : ℤ → ℕ) : ℤ → Bool :=
  (GapCouplingPiece_dec fun m => List.replicate (max 1 (D m)) false).1

/-- The parity row with the phase `h`. -/
private def parityOf (h : Bool) : ℤ → Bool := fun k => xor h (par k)

private lemma measurable_gapArrows : Measurable gapArrows :=
  measurable_fst.comp (GapCouplingPiece_meas_dec.comp (measurable_pi_iff.2 fun m =>
    (measurable_from_top (f := fun d : ℕ => List.replicate (max 1 d) false)).comp
      (measurable_pi_apply m)))

private lemma start_congr {g g' : ℤ → List Bool} (h : ∀ m, (g m).length = (g' m).length) (m : ℤ) :
    GapCouplingPiece_start g m = GapCouplingPiece_start g' m := by
  unfold GapCouplingPiece_start
  simp only [h]

private lemma dec_fst_congr {g g' : ℤ → List Bool} (h : ∀ m, (g m).length = (g' m).length) :
    (GapCouplingPiece_dec g).1 = (GapCouplingPiece_dec g').1 := by
  unfold GapCouplingPiece_dec
  have e' : ∀ m, GapCouplingPiece_start g m = GapCouplingPiece_start g' m := start_congr h
  have e : GapCouplingPiece_start g = GapCouplingPiece_start g' := funext e'
  funext k
  rw [e]

/-! ### Good arrows -/

section Good

variable {a : ℤ → Bool} (he : GapCouplingPiece_Good (a, a))

include he

private lemma gapLen_pos (m : ℤ) : 1 ≤ gapLen a m := by
  have h : leftIdx a m < leftIdx a (m + 1) :=
    GapCouplingPiece_strictMono he (show m < m + 1 by omega)
  unfold gapLen
  omega

private lemma replicate_length (d m : ℤ) :
    (List.replicate (max 1 (gapLen a (d + m))) false).length
      = (GapCouplingPiece_enc (a, a) (d + m)).length := by
  rw [List.length_replicate, max_eq_right (gapLen_pos he _)]
  exact (List.length_ofFn ..).symm

/-- The arrows seen from the `d`-th left jump are read off the gaps seen from `d`. -/
private lemma gapArrows_shift (d : ℤ) :
    gapArrows (fun m => gapLen a (d + m)) = fun k => a (leftIdx a d + k) := by
  unfold gapArrows
  rw [dec_fst_congr (replicate_length he d), (GapCouplingPiece_dec_shift he d).2]

private lemma gapArrows_gapLen : gapArrows (gapLen a) = a := by
  have h := gapArrows_shift he 0
  have h0 : leftIdx a 0 = 0 := GapCouplingPiece_zero he
  simpa only [zero_add, h0] using h

private lemma leftIdx_shift (d m : ℤ) :
    leftIdx (fun k => a (leftIdx a d + k)) m = leftIdx a (d + m) - leftIdx a d := by
  have hd := GapCouplingPiece_spec he d
  have hm := GapCouplingPiece_spec he (d + m)
  have e : leftIdx a d + (leftIdx a (d + m) - leftIdx a d) = leftIdx a (d + m) := by ring
  refine GapCouplingPiece_leftIdx_eq (e := fun k => a (leftIdx a d + k)) ?_ ?_
  · simp only [e]
    exact hm.1
  · have h := Compare.count_shift a {false} (-(leftIdx a d)) (leftIdx a (d + m) - leftIdx a d)
    have f : (fun l => a (l - -(leftIdx a d))) = fun k => a (leftIdx a d + k) := by
      funext l; rw [sub_neg_eq_add, add_comm]
    rw [f, neg_neg, sub_neg_eq_add, sub_add_cancel, hm.2, hd.2] at h
    rw [h]
    ring

/-- A copy which keeps the gaps of the window and has the right phase agrees with the given stacks
in the window. -/
private lemma siteAgrees_of (d : ℤ) (r : ℕ) (f : ℤ → ℕ) (h : Bool) :
    SiteAgrees (a, parityOf h) d r
      (gapArrows (fun m => if |m| ≤ (r : ℤ) then gapLen a (d + m) else f m),
        parityOf (xor h (par (leftIdx a d)))) := by
  intro k h1 h2
  change leftIdx (fun k => a (leftIdx a d + k)) (-(r : ℤ)) ≤ k at h1
  change k < leftIdx (fun k => a (leftIdx a d + k)) ((r : ℤ) + 1) at h2
  set g : ℤ → List Bool := fun m =>
    List.replicate (max 1 (if |m| ≤ (r : ℤ) then gapLen a (d + m) else f m)) false with hg
  set g' : ℤ → List Bool := fun m => List.replicate (max 1 (gapLen a (d + m))) false with hg'
  have hne : ∀ n : ℕ, List.replicate (max 1 n) false ≠ [] := by
    intro n hn
    have := congrArg List.length hn
    simp at this
  have hst : ∀ m, GapCouplingPiece_start g' m = leftIdx (fun k => a (leftIdx a d + k)) m := by
    intro m
    rw [leftIdx_shift he, start_congr (replicate_length he d) m]
    exact (GapCouplingPiece_dec_shift he d).1 m
  have hw := (GapCouplingPiece_window g g' (fun m => hne _) (fun m => hne _) r
    (fun m hm hm' => by simp only [hg, hg', ite_eq_left (abs_le.2 ⟨hm, hm'⟩)]) k
    (by rw [hst]; exact h1) (by rw [hst]; exact h2)).1
  have h' : (GapCouplingPiece_dec g').1 k = a (leftIdx a d + k) :=
    congrFun (gapArrows_shift he d) k
  refine ⟨hw.trans h', ?_⟩
  change xor (xor h (par (leftIdx a d))) (par k) = xor h (par (leftIdx a d + k))
  rw [par_add, Bool.xor_assoc]

end Good

/-! ### Laws -/

private lemma sumElim_law (ν : Measure ℕ) [IsProbabilityMeasure ν] (ι κ : Type*) :
    MeasurePreserving (fun p : (ι → ℕ) × (κ → ℕ) => Sum.elim p.1 p.2)
      ((Measure.infinitePi fun _ : ι => ν).prod (Measure.infinitePi fun _ : κ => ν))
      (Measure.infinitePi fun _ : ι ⊕ κ => ν) := by
  have hm : Measurable fun p : (ι → ℕ) × (κ → ℕ) => Sum.elim p.1 p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have : (fun p : (ι → ℕ) × (κ → ℕ) => Sum.elim p.1 p.2) ⁻¹' (Set.pi s t)
      = (Set.pi s.toLeft fun i => t (.inl i)) ×ˢ (Set.pi s.toRight fun i => t (.inr i)) := by
    ext p
    simp [Set.mem_pi, Sum.forall]
  rw [this, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht _,
    Measure.infinitePi_pi _ fun i _ => ht _, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

/-- Disjoint windows from the given gaps and fresh gaps elsewhere are independent copies. -/
private lemma splice_law (ν : Measure ℕ) [IsProbabilityMeasure ν] {K : ℕ} (r : Fin K → ℕ)
    (δ : Fin K → ℤ) (hsep : ∀ j j', j ≠ j' → (r j : ℤ) + r j' < |δ j - δ j'|) :
    MeasurePreserving
      (fun p : (ℤ → ℕ) × (Fin K × ℤ → ℕ) => fun (j : Fin K) (m : ℤ) =>
        if |m| ≤ (r j : ℤ) then p.1 (δ j + m) else p.2 (j, m))
      ((Measure.infinitePi fun _ : ℤ => ν).prod (Measure.infinitePi fun _ : Fin K × ℤ => ν))
      (Measure.pi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => ν) := by
  set f : Fin K × ℤ → ℤ ⊕ (Fin K × ℤ) := fun q =>
    if |q.2| ≤ (r q.1 : ℤ) then .inl (δ q.1 + q.2) else .inr q with hf
  have hinj : Function.Injective f := by
    rintro ⟨j, m⟩ ⟨j', m'⟩ h
    simp only [hf] at h
    by_cases h1 : |m| ≤ (r j : ℤ) <;> by_cases h2 : |m'| ≤ (r j' : ℤ)
    · rw [ite_eq_left h1, ite_eq_left h2] at h
      have e : δ j + m = δ j' + m' := Sum.inl.inj h
      have hj : j = j' := by
        by_contra hne
        have := hsep j j' hne
        rw [abs_le] at h1 h2
        have : |δ j - δ j'| ≤ (r j : ℤ) + r j' := abs_le.2 ⟨by omega, by omega⟩
        omega
      subst hj
      rw [show m = m' by omega]
    · rw [ite_eq_left h1, ite_eq_right h2] at h; cases h
    · rw [ite_eq_right h1, ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      exact Sum.inr.inj h
  have h2 : MeasurePreserving (fun (ω : ℤ ⊕ (Fin K × ℤ) → ℕ) q => ω (f q))
      (Measure.infinitePi fun _ => ν) (Measure.infinitePi fun _ => ν) :=
    ⟨measurable_pi_iff.2 fun q => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => ν) hinj⟩
  have h3 : MeasurePreserving (MeasurableEquiv.curry (Fin K) ℤ ℕ)
      (Measure.infinitePi fun _ : Fin K × ℤ => ν)
      (Measure.pi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => ν) := by
    refine ⟨(MeasurableEquiv.curry (Fin K) ℤ ℕ).measurable, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : Fin K) (_ : ℤ) => ν)
  have h := h3.comp (h2.comp (sumElim_law ν ℤ (Fin K × ℤ)))
  have e : (MeasurableEquiv.curry (Fin K) ℤ ℕ) ∘
        (fun (ω : ℤ ⊕ (Fin K × ℤ) → ℕ) q => ω (f q)) ∘
        (fun p : (ℤ → ℕ) × (Fin K × ℤ → ℕ) => Sum.elim p.1 p.2)
      = fun p : (ℤ → ℕ) × (Fin K × ℤ → ℕ) => fun (j : Fin K) (m : ℤ) =>
        if |m| ≤ (r j : ℤ) then p.1 (δ j + m) else p.2 (j, m) := by
    funext p j m
    change Sum.elim p.1 p.2 (f (j, m)) = _
    simp only [hf]
    split_ifs <;> rfl
  rwa [e] at h

/-! ### The proof -/

theorem OneSitePiece_holds : OneSitePiece := by
  rintro ⟨hall, hint, hpos⟩ hP K r b
  have hmg : ∀ m, Measurable fun a : ℤ → Bool => gapLen a m := fun m =>
    (measurable_of_countable Int.toNat).comp
      ((GapCouplingPiece_meas_leftIdx (m + 1)).sub (GapCouplingPiece_meas_leftIdx m))
  have hG : Measurable fun (a : ℤ → Bool) (m : ℤ) => gapLen a m := measurable_pi_iff.2 hmg
  have hpar : Measurable parityOf := measurable_of_finite _
  have : IsProbabilityMeasure arrowLaw := by unfold arrowLaw; infer_instance
  have : IsProbabilityMeasure gapLaw :=
    (Measure.isProbabilityMeasure_map_iff (hmg 0).aemeasurable).2 inferInstance
  have hrow : parityRow = (coin (1 / 2)).toMeasure.map parityOf := rfl
  have : IsProbabilityMeasure parityRow := by
    rw [hrow]
    exact (Measure.isProbabilityMeasure_map_iff hpar.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure pileSite := by unfold pileSite; infer_instance
  obtain ⟨U, _, υ, _, hphase⟩ := hP gapLaw hint K r b
  choose H hHm hHlaw hHerr using hphase
  have hgood : ∀ᵐ a ∂arrowLaw, GapCouplingPiece_Good (a, a) := by
    have h : arrowLaw = pinSite := rfl
    rw [h]
    filter_upwards [P1_Pinned.ae_site] with a ha
    exact ha
  set Pg : Measure (ℤ → ℕ) := Measure.infinitePi fun _ : ℤ => gapLaw with hPg
  set Pf : Measure (Fin K × ℤ → ℕ) := Measure.infinitePi fun _ : Fin K × ℤ => gapLaw with hPf
  have hgaps : MeasurePreserving (fun (a : ℤ → Bool) (m : ℤ) => gapLen a m) arrowLaw Pg := ⟨hG, hall⟩
  have harr : MeasurePreserving gapArrows Pg arrowLaw := by
    refine ⟨measurable_gapArrows, ?_⟩
    rw [← hgaps.map_eq, Measure.map_map measurable_gapArrows hG]
    have h : (gapArrows ∘ fun (a : ℤ → Bool) (m : ℤ) => gapLen a m) =ᵐ[arrowLaw] id := by
      filter_upwards [hgood] with a ha
      exact gapArrows_gapLen ha
    rw [Measure.map_congr h, Measure.map_id]
  set given : ((ℤ → Bool) × Bool × U) × (Fin K × ℤ → ℕ) × (Fin K → SiteStacks) → SiteStacks :=
    fun y => (y.1.1, parityOf y.1.2.1) with hgiven
  set copy : (Fin K → ℤ) → ((ℤ → Bool) × Bool × U) × (Fin K × ℤ → ℕ) × (Fin K → SiteStacks)
      → Fin K → SiteStacks := fun δ y =>
    open Classical in
    if h : Separated r δ b then fun j =>
      (gapArrows (fun m => if |m| ≤ (r j : ℤ) then gapLen y.1.1 (δ j + m) else y.2.1 (j, m)),
        parityOf (H δ h (fun m => gapLen y.1.1 m) y.1.2.1 y.1.2.2 j))
    else y.2.2 with hcopy
  set ρ : Measure (((ℤ → Bool) × Bool × U) × (Fin K × ℤ → ℕ) × (Fin K → SiteStacks)) :=
    (arrowLaw.prod ((coin (1 / 2)).toMeasure.prod υ)).prod
      (Pf.prod (Measure.pi fun _ : Fin K => pileSite)) with hρ
  refine ⟨_, inferInstance, ρ, given, copy, inferInstance, ?_, fun δ => ?_, fun δ hsep => ?_⟩
  · have hp : MeasurePreserving parityOf (coin (1 / 2)).toMeasure parityRow := ⟨hpar, hrow.symm⟩
    exact ((MeasurePreserving.id arrowLaw).prod
      (hp.comp (measurePreserving_fst (ν := υ)))).comp measurePreserving_fst
  · rw [Measure.infinitePi_eq_pi]
    by_cases hsep : Separated r δ b
    swap
    · have e : copy δ = fun y => y.2.2 := by
        funext y; simp only [hcopy, dite_eq_right hsep]
      rw [e]
      exact measurePreserving_snd.comp measurePreserving_snd
    set used : (ℤ → ℕ) → (usedGaps r δ → ℕ) := fun D t => D t with hused
    have hmused : Measurable used := measurable_pi_iff.2 fun t => measurable_pi_apply _
    set L : Measure (usedGaps r δ → ℕ) := Pg.map used with hL
    have : IsProbabilityMeasure L :=
      (Measure.isProbabilityMeasure_map_iff hmused.aemeasurable).2 inferInstance
    set πK : Measure (Fin K → Bool) := Measure.pi fun _ : Fin K => (coin (1 / 2)).toMeasure with hπK
    -- the used gaps and the phases
    have h0 := hgaps.prod (MeasurePreserving.id ((coin (1 / 2)).toMeasure.prod υ))
    have hΦ : MeasurePreserving
        (fun p : (ℤ → ℕ) × Bool × U => (used p.1, H δ hsep p.1 p.2.1 p.2.2))
        (Pg.prod ((coin (1 / 2)).toMeasure.prod υ)) (L.prod πK) := by
      refine ⟨(hmused.comp measurable_fst).prodMk (hHm δ hsep), ?_⟩
      rw [hπK, ← Measure.infinitePi_eq_pi]
      exact hHlaw δ hsep
    have h1 := ((hΦ.comp h0).prod (MeasurePreserving.id Pf)).comp
      ((MeasurePreserving.id (arrowLaw.prod ((coin (1 / 2)).toMeasure.prod υ))).prod
        (measurePreserving_fst (μ := Pf) (ν := Measure.pi fun _ : Fin K => pileSite)))
    -- reorder
    have h2 := ((measurePreserving_prodAssoc L Pf πK).symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id L).prod (Measure.measurePreserving_swap (μ := πK) (ν := Pf))).comp
        (measurePreserving_prodAssoc L πK Pf))
    -- splice
    set splice : (usedGaps r δ → ℕ) × (Fin K × ℤ → ℕ) → Fin K → ℤ → ℕ := fun q j m =>
      if h : |m| ≤ (r j : ℤ) then q.1 ⟨δ j + m, j, by rwa [add_sub_cancel_left]⟩
      else q.2 (j, m) with hsplice
    have hms : Measurable splice := by
      refine measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun m => ?_
      by_cases h : |m| ≤ (r j : ℤ)
      · simp only [hsplice, dite_eq_left h]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [hsplice, dite_eq_right h]
        exact (measurable_pi_apply _).comp measurable_snd
    have h3 : MeasurePreserving splice (L.prod Pf) (Measure.pi fun _ : Fin K => Pg) := by
      refine ⟨hms, ?_⟩
      have hsep' : ∀ j j', j ≠ j' → (r j : ℤ) + r j' < |δ j - δ j'| := fun j j' h => by
        have := hsep j j' h; omega
      have e1 : L.prod Pf = (Pg.prod Pf).map (Prod.map used id) := by
        rw [← Measure.map_prod_map _ _ hmused measurable_id, Measure.map_id]
      have e2 : splice ∘ Prod.map used id = fun p : (ℤ → ℕ) × (Fin K × ℤ → ℕ) =>
          fun (j : Fin K) (m : ℤ) => if |m| ≤ (r j : ℤ) then p.1 (δ j + m) else p.2 (j, m) := by
        funext p j m
        simp only [hsplice, Function.comp, Prod.map, hused, id, dite_eq_ite]
      rw [e1, Measure.map_map hms (hmused.prodMap measurable_id), e2]
      exact (splice_law gapLaw r δ hsep').map_eq
    have h4 := (zip_preserving (fun _ : Fin K => Pg) (fun _ : Fin K => (coin (1 / 2)).toMeasure)).comp
      (h3.prod (MeasurePreserving.id πK))
    have hp : MeasurePreserving parityOf (coin (1 / 2)).toMeasure parityRow := ⟨hpar, hrow.symm⟩
    have : IsProbabilityMeasure arrowLaw := by
      rw [← harr.map_eq]
      exact (Measure.isProbabilityMeasure_map_iff harr.measurable.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure parityRow := by
      rw [← hp.map_eq]
      exact (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure pileSite := by unfold pileSite; infer_instance
    have h5 : MeasurePreserving
        (fun (w : Fin K → (ℤ → ℕ) × Bool) j => (gapArrows (w j).1, parityOf (w j).2))
        (Measure.pi fun _ : Fin K => Pg.prod (coin (1 / 2)).toMeasure)
        (Measure.pi fun _ : Fin K => pileSite) := by
      exact measurePreserving_pi (fun _ : Fin K => Pg.prod (coin (1 / 2)).toMeasure)
        (fun _ : Fin K => pileSite)
        (f := fun _ (w : (ℤ → ℕ) × Bool) => (gapArrows w.1, parityOf w.2)) fun _ => harr.prod hp
    have h := h5.comp (h4.comp (h2.comp h1))
    have e : copy δ = fun y j =>
        (gapArrows (splice (used (fun m => gapLen y.1.1 m), y.2.1) j),
          parityOf (H δ hsep (fun m => gapLen y.1.1 m) y.1.2.1 y.1.2.2 j)) := by
      funext y j
      simp only [hcopy, dite_eq_left hsep, hsplice, hused, dite_eq_ite]
    rw [e]
    exact h
  · have hae : ∀ᵐ y ∂ρ, GapCouplingPiece_Good (y.1.1, y.1.1) ∧
        ∀ m, leftIdx y.1.1 m = gapPos (gapLen y.1.1) m :=
      ((measurePreserving_fst (μ := arrowLaw) (ν := (coin (1 / 2)).toMeasure.prod υ)).comp
        (measurePreserving_fst (μ := arrowLaw.prod ((coin (1 / 2)).toMeasure.prod υ))
          (ν := Pf.prod (Measure.pi fun _ : Fin K => pileSite)))).quasiMeasurePreserving.ae
        (hgood.and hpos)
    set ψ : ((ℤ → Bool) × Bool × U) × (Fin K × ℤ → ℕ) × (Fin K → SiteStacks)
        → (ℤ → ℕ) × Bool × U := fun y => (fun m => gapLen y.1.1 m, y.1.2) with hψ
    have hψm : MeasurePreserving ψ ρ (Pg.prod ((coin (1 / 2)).toMeasure.prod υ)) :=
      (hgaps.prod (MeasurePreserving.id ((coin (1 / 2)).toMeasure.prod υ))).comp
        measurePreserving_fst
    set E : Set ((ℤ → ℕ) × Bool × U) := {p | ∃ j,
      H δ hsep p.1 p.2.1 p.2.2 j ≠ xor p.2.1 (decide (Odd (gapPos p.1 (δ j))))} with hE
    set N : Set (((ℤ → Bool) × Bool × U) × (Fin K × ℤ → ℕ) × (Fin K → SiteStacks)) :=
      {y | ¬ (GapCouplingPiece_Good (y.1.1, y.1.1) ∧
        ∀ m, leftIdx y.1.1 m = gapPos (gapLen y.1.1) m)} with hN
    have hN0 : ρ N = 0 := ae_iff.1 hae
    have hsub : {y | ¬ ∀ j, SiteAgrees (given y) (δ j) (r j) (copy δ y j)} ⊆ N ∪ ψ ⁻¹' E := by
      intro y hy
      by_contra hc
      rw [Set.mem_union, not_or] at hc
      obtain ⟨hc1, hc2⟩ := hc
      have hg := not_not.1 hc1
      apply hy
      intro j
      have hH : H δ hsep (fun m => gapLen y.1.1 m) y.1.2.1 y.1.2.2 j
          = xor y.1.2.1 (par (leftIdx y.1.1 (δ j))) := by
        by_contra hne
        refine hc2 ⟨j, ?_⟩
        change H δ hsep (fun m => gapLen y.1.1 m) y.1.2.1 y.1.2.2 j
          ≠ xor y.1.2.1 (par (gapPos (gapLen y.1.1) (δ j)))
        rwa [← hg.2]
      have h := siteAgrees_of hg.1 (δ j) (r j) (fun m => y.2.1 (j, m)) y.1.2.1
      rw [← hH] at h
      simpa only [hgiven, hcopy, dite_eq_left hsep] using h
    calc _ ≤ ρ (N ∪ ψ ⁻¹' E) := measure_mono hsub
      _ ≤ ρ N + ρ (ψ ⁻¹' E) := measure_union_le _ _
      _ ≤ 0 + (Pg.prod ((coin (1 / 2)).toMeasure.prod υ)) E := by
        refine add_le_add hN0.le ?_
        rw [← hψm.map_eq]
        exact Measure.le_map_apply hψm.measurable.aemeasurable _
      _ ≤ K * (3 : ℝ≥0∞)⁻¹ ^ b := by
        rw [zero_add]
        exact hHerr δ hsep

end ArwPaired
