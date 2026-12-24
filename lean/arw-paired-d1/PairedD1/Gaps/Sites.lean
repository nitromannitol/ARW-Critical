import PairedD1.Gaps.Statements

/-
Lines 1076 and 1080 of the text: the sites one after the other. The centres at the site `i + 1` are
fixed by the sites `1, ..., i`, and the space of that site is independent of them, so the coupling of
one site is applied there with fixed centres. The copies are independent environments because each
site has the right law whatever the centres are.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped Topology ENNReal NNReal

namespace ArwPaired

/-- Drawing one coordinate afresh keeps a product law. -/
lemma SitesPiece_resample {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (s0 : ℤ) :
    MeasurePreserving (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2)
      ((Measure.infinitePi fun _ : ℤ => μ).prod μ) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun p : (ℤ → X) × X => Function.update p.1 s0 p.2 := by
    refine measurable_pi_iff.2 fun s => ?_
    by_cases h : s = s0
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply s).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun s _ => ht s)]
  by_cases h : s0 ∈ S
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = ((S.erase s0 : Finset ℤ) : Set ℤ).pi t ×ˢ t s0 := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · intro H
        refine ⟨fun s hs => ?_, ?_⟩
        · have := H s hs.1
          rwa [Function.update_of_ne hs.2] at this
        · have := H s0 h
          rwa [Function.update_self] at this
      · intro H s hs
        by_cases hss : s = s0
        · subst hss
          rw [Function.update_self]
          exact H.2
        · rw [Function.update_of_ne hss]
          exact H.1 s ⟨hs, hss⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s,
      Finset.prod_erase_mul S (fun s => μ (t s)) h]
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = (S : Set ℤ).pi t ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, and_true,
        Finset.mem_coe]
      refine forall₂_congr fun s hs => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hs h)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s, measure_univ, mul_one]

/-- Coordinates transformed one by one, each in a way fixed by the coordinates below it, by maps
which carry `μ` to `ν`: the images are independent with the law `ν`. -/
lemma SitesPiece_adapted {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure V) [IsProbabilityMeasure ν]
    (Ψ : ℤ → (ℤ → X) → X → V)
    (hΨ : ∀ x, Measurable fun p : (ℤ → X) × X => Ψ x p.1 p.2)
    (hmp : ∀ x w, MeasurePreserving (Ψ x w) μ ν)
    (hpre : ∀ x (w w' : ℤ → X), (∀ t < x, w t = w' t) → Ψ x w = Ψ x w') :
    MeasurePreserving (fun (w : ℤ → X) x => Ψ x w (w x)) (Measure.infinitePi fun _ : ℤ => μ)
      (Measure.infinitePi fun _ : ℤ => ν) := by
  have hone : ∀ x, Measurable fun w : ℤ → X => Ψ x w (w x) := fun x =>
    (hΨ x).comp (measurable_id.prodMk (measurable_pi_apply x))
  have hm : Measurable fun (w : ℤ → X) x => Ψ x w (w x) := measurable_pi_iff.2 hone
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun s _ => ht s)]
  have key : ∀ S : Finset ℤ, (Measure.infinitePi fun _ : ℤ => μ)
      {w | ∀ x ∈ S, Ψ x w (w x) ∈ t x} = ∏ x ∈ S, ν (t x) := by
    intro S
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a s hlt ih =>
      have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
      set P := Measure.infinitePi fun _ : ℤ => μ with hP
      set E : Set (ℤ → X) := {w | ∀ x ∈ s, Ψ x w (w x) ∈ t x} with hE
      have hEm : MeasurableSet E := by
        have e : E = ⋂ x ∈ s, (fun w : ℤ → X => Ψ x w (w x)) ⁻¹' t x := by
          ext w
          simp [hE]
        rw [e]
        exact s.measurableSet_biInter fun x _ => hone x (ht x)
      have hF : MeasurableSet {w : ℤ → X | ∀ x ∈ insert a s, Ψ x w (w x) ∈ t x} := by
        have e : {w : ℤ → X | ∀ x ∈ insert a s, Ψ x w (w x) ∈ t x}
            = ⋂ x ∈ insert a s, (fun w : ℤ → X => Ψ x w (w x)) ⁻¹' t x := by
          ext w
          simp
        rw [e]
        exact (insert a s).measurableSet_biInter fun x _ => hone x (ht x)
      have hR := SitesPiece_resample μ a
      set G : Set ((ℤ → X) × X) := {p | p.1 ∈ E ∧ Ψ a p.1 p.2 ∈ t a} with hG
      have hGm : MeasurableSet G := (measurable_fst hEm).inter (hΨ a (ht a))
      have hpreG : (fun p : (ℤ → X) × X => Function.update p.1 a p.2) ⁻¹'
          {w : ℤ → X | ∀ x ∈ insert a s, Ψ x w (w x) ∈ t x} = G := by
        ext ⟨w, y⟩
        have h1 : Ψ a (Function.update w a y) = Ψ a w :=
          hpre a _ _ fun u hu => Function.update_of_ne (ne_of_lt hu) _ _
        have h2 : ∀ x ∈ s, Ψ x (Function.update w a y) (Function.update w a y x)
            = Ψ x w (w x) := by
          intro x hx
          have h3 : Ψ x (Function.update w a y) = Ψ x w :=
            hpre x _ _ fun u hu =>
              Function.update_of_ne (ne_of_lt (lt_trans hu (hlt x hx))) _ _
          rw [h3, Function.update_of_ne (ne_of_lt (hlt x hx))]
        simp only [hG, hE, Set.mem_preimage, Set.mem_ofPred_eq, Finset.forall_mem_insert,
          Function.update_self, h1]
        rw [and_comm]
        exact and_congr_left' (forall₂_congr fun x hx => by rw [h2 x hx])
      rw [← hR.measure_preimage hF.nullMeasurableSet, hpreG, Measure.prod_apply hGm]
      have hsec : ∀ w : ℤ → X, μ (Prod.mk w ⁻¹' G)
          = E.indicator (fun _ => ν (t a)) w := by
        intro w
        by_cases hw : w ∈ E
        · have e : Prod.mk w ⁻¹' G = Ψ a w ⁻¹' t a := by
            ext y
            simp [hG, hw]
          rw [e, Set.indicator_of_mem hw]
          exact (hmp a w).measure_preimage (ht a).nullMeasurableSet
        · have e : Prod.mk w ⁻¹' G = ∅ := by
            ext y
            simp [hG, hw]
          rw [e, Set.indicator_of_notMem hw, measure_empty]
      rw [lintegral_congr hsec, lintegral_indicator_const hEm, ih, Finset.prod_insert ha]
  have e : (fun (w : ℤ → X) x => Ψ x w (w x)) ⁻¹' ((S : Set ℤ).pi t)
      = {w | ∀ x ∈ S, Ψ x w (w x) ∈ t x} := by
    ext w
    simp [Set.mem_pi]
  rw [e, key S]

/-- The environment with the given stacks at every site. -/
def SitesPiece_env (a : ℤ → SiteStacks) : LineEnv :=
  (fun x => (a x).1, fun x => (a x).2)

lemma SitesPiece_meas_env : Measurable SitesPiece_env :=
  Measurable.prodMk (measurable_pi_iff.2 fun x => measurable_fst.comp (measurable_pi_apply x))
    (measurable_pi_iff.2 fun x => measurable_snd.comp (measurable_pi_apply x))

lemma SitesPiece_env_law (lam : Model) (hbits : lam.bits = parityRow) :
    (Measure.infinitePi fun _ : ℤ => pileSite).map SitesPiece_env = lawLeft lam := by
  have : IsProbabilityMeasure parityRow := hbits ▸ lam.prob
  have : IsProbabilityMeasure arrowLaw := by unfold arrowLaw; infer_instance
  have : IsProbabilityMeasure pileSite := by unfold pileSite; infer_instance
  have hz : Measurable fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : SiteStacks) :=
    measurable_pi_iff.2 fun x => Measurable.prodMk
      ((measurable_pi_apply x).comp measurable_fst) ((measurable_pi_apply x).comp measurable_snd)
  have hlaw : lawLeft lam = (Measure.infinitePi fun _ : ℤ => arrowLaw).prod
      (Measure.infinitePi fun _ : ℤ => parityRow) := by
    unfold lawLeft Model.all arrowLaw
    rw [hbits]
  have h : (lawLeft lam).map (fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : SiteStacks))
      = Measure.infinitePi fun _ : ℤ => pileSite := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hz (MeasurableSet.pi s.countable_toSet fun x _ => ht x), hlaw]
    have r1 : Measurable fun (a : ℤ → ℤ → Bool) (x : s) => a x :=
      measurable_pi_iff.2 fun x => measurable_pi_apply _
    have hrest : MeasurePreserving
        (Prod.map (fun (a : ℤ → ℤ → Bool) (x : s) => a x) (fun (a : ℤ → ℤ → Bool) (x : s) => a x))
        ((Measure.infinitePi fun _ : ℤ => arrowLaw).prod
          (Measure.infinitePi fun _ : ℤ => parityRow))
        ((Measure.pi fun _ : s => arrowLaw).prod (Measure.pi fun _ : s => parityRow)) := by
      refine MeasurePreserving.prod ⟨r1, ?_⟩ ⟨r1, ?_⟩
      · exact Measure.infinitePi_map_restrict (μ := fun _ : ℤ => arrowLaw) (I := s)
      · exact Measure.infinitePi_map_restrict (μ := fun _ : ℤ => parityRow) (I := s)
    have hfin := (measurePreserving_arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) s
      (fun _ => arrowLaw) (fun _ => parityRow)).symm
    have hcomp := hfin.comp hrest
    have hbox : MeasurableSet (Set.univ.pi fun x : s => t x) :=
      MeasurableSet.univ_pi fun x => ht _
    have e : (fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : SiteStacks)) ⁻¹' ((s : Set ℤ).pi t)
        = ((MeasurableEquiv.arrowProdEquivProdArrow (ℤ → Bool) (ℤ → Bool) s).symm ∘
            Prod.map (fun (a : ℤ → ℤ → Bool) (x : s) => a x)
              (fun (a : ℤ → ℤ → Bool) (x : s) => a x)) ⁻¹' (Set.univ.pi fun x : s => t x) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
        Subtype.forall]
      rfl
    rw [e, hcomp.measure_preimage hbox.nullMeasurableSet, Measure.pi_pi]
    exact Finset.prod_coe_sort s fun x => pileSite (t x)
  rw [← h, Measure.map_map SitesPiece_meas_env hz]
  have e : (SitesPiece_env ∘ fun (ω : LineEnv) (x : ℤ) => ((ω.1 x, ω.2 x) : SiteStacks)) = id := rfl
  rw [e, Measure.map_id]

/-- An event at the site `s` whose description uses only the sites before `s` has probability at
most `c` if it has for every fixed past. -/
lemma SitesPiece_fresh {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (s : ℤ) (B : Set ((ℤ → Y) × Y)) (hB : MeasurableSet B) (c : ℝ≥0∞)
    (hpre : ∀ w w' : ℤ → Y, (∀ t < s, w t = w' t) → Prod.mk w ⁻¹' B = Prod.mk w' ⁻¹' B)
    (hc : ∀ w, ρ (Prod.mk w ⁻¹' B) ≤ c) :
    (Measure.infinitePi fun _ : ℤ => ρ) {w | (w, w s) ∈ B} ≤ c := by
  have hG : MeasurableSet {w : ℤ → Y | (w, w s) ∈ B} :=
    (measurable_id.prodMk (measurable_pi_apply s)) hB
  have hpreG : (fun p : (ℤ → Y) × Y => Function.update p.1 s p.2) ⁻¹' {w | (w, w s) ∈ B} = B := by
    ext ⟨w, y⟩
    have h := hpre (Function.update w s y) w fun t ht => Function.update_of_ne (ne_of_lt ht) _ _
    have h' := Set.ext_iff.1 h y
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Function.update_self] using h'
  rw [← (SitesPiece_resample ρ s).measure_preimage hG.nullMeasurableSet, hpreG,
    Measure.prod_apply hB]
  refine (lintegral_mono hc).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 800000 in
theorem SitesPiece_holds : SitesPiece := by
  intro hone ρ₀ lam hlam n K δ hδm hδa r b
  classical
  have hbits : lam.bits = parityRow := hlam.1
  have : IsProbabilityMeasure parityRow := hbits ▸ lam.prob
  have : IsProbabilityMeasure arrowLaw := by unfold arrowLaw; infer_instance
  have : IsProbabilityMeasure pileSite := by unfold pileSite; infer_instance
  obtain ⟨Y, mY, ρ, given, copy, hρ, hgiven, hcopy, herr⟩ := hone K r b
  set μ := Measure.infinitePi fun _ : ℤ => ρ with hμ
  set ν : Measure (Fin K → SiteStacks) := Measure.infinitePi fun _ : Fin K => pileSite with hν
  set ω₀ : (ℤ → Y) → LineEnv := fun w => SitesPiece_env fun x => given (w x) with hω₀
  set Ψ : ℤ → (ℤ → Y) → Y → Fin K → SiteStacks := fun x w y =>
    copy (fun j => δ j (x - 1).toNat (ω₀ w)) y with hΨ
  set W : Fin K → (ℤ → Y) → LineEnv := fun j w => SitesPiece_env fun x => Ψ x w (w x) j with hW
  have hω₀m : Measurable ω₀ := SitesPiece_meas_env.comp
    (measurable_pi_iff.2 fun x => hgiven.measurable.comp (measurable_pi_apply x))
  have hDm : ∀ i : ℕ, Measurable fun w => fun j => δ j i (ω₀ w) := fun i =>
    measurable_pi_iff.2 fun j => (hδm j i).comp hω₀m
  have hcm : Measurable fun q : (Fin K → ℤ) × Y => copy q.1 q.2 :=
    measurable_from_prod_countable_right fun d => (hcopy d).measurable
  have hΨm : ∀ x, Measurable fun p : (ℤ → Y) × Y => Ψ x p.1 p.2 := fun x =>
    hcm.comp (((hDm (x - 1).toNat).comp measurable_fst).prodMk measurable_snd)
  have hΨmp : ∀ x w, MeasurePreserving (Ψ x w) ρ ν := fun x w => hcopy _
  -- the centres at the site `x` use only the sites before `x`
  have hDpre : ∀ (i : ℕ) (w w' : ℤ → Y), (∀ t < (i : ℤ) + 1, w t = w' t) →
      (fun j => δ j i (ω₀ w)) = fun j => δ j i (ω₀ w') := by
    intro i w w' h
    funext j
    refine hδa j i _ _ fun z _ hz' => ?_
    have h1 : w z = w' z := h z (by omega)
    simp only [hω₀, SitesPiece_env, h1, and_self]
  have hΨpre : ∀ x (w w' : ℤ → Y), (∀ t < x, w t = w' t) → Ψ x w = Ψ x w' := by
    intro x w w' h
    have e : (fun j => δ j (x - 1).toNat (ω₀ w)) = fun j => δ j (x - 1).toNat (ω₀ w') := by
      funext j
      refine hδa j _ _ _ fun z hz hz' => ?_
      have h1 : w z = w' z := h z (by omega)
      simp only [hω₀, SitesPiece_env, h1, and_self]
    simp only [hΨ, e]
  have hall : MeasurePreserving (fun w x => Ψ x w (w x)) μ
      (Measure.infinitePi fun _ : ℤ => ν) :=
    SitesPiece_adapted ρ ν Ψ hΨm hΨmp hΨpre
  have hWm : ∀ j, Measurable (W j) := fun j => SitesPiece_meas_env.comp
    (measurable_pi_iff.2 fun x =>
      (measurable_pi_apply j).comp ((measurable_pi_apply x).comp hall.measurable))
  -- the copies are independent environments
  have hjoint : μ.map (fun w j => W j w) = Measure.infinitePi fun _ : Fin K => lawLeft lam := by
    have m2 := (MeasurableEquiv.curry ℤ (Fin K) SiteStacks).symm.measurable
    have m3 : Measurable fun (g : ℤ × Fin K → SiteStacks) (p : Fin K × ℤ) => g p.swap :=
      measurable_pi_iff.2 fun p => measurable_pi_apply _
    have m4 := (MeasurableEquiv.curry (Fin K) ℤ SiteStacks).measurable
    have m5 : Measurable fun (g : Fin K → ℤ → SiteStacks) j => SitesPiece_env (g j) :=
      measurable_pi_iff.2 fun j => SitesPiece_meas_env.comp (measurable_pi_apply j)
    have h2 : (Measure.infinitePi fun _ : ℤ => ν).map
          (MeasurableEquiv.curry ℤ (Fin K) SiteStacks).symm
        = Measure.infinitePi fun _ : ℤ × Fin K => pileSite :=
      Measure.infinitePi_map_curry_symm (fun (_ : ℤ) (_ : Fin K) => pileSite)
    have h3 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ × Fin K => pileSite)
      (f := (Prod.swap : Fin K × ℤ → ℤ × Fin K)) Prod.swap_injective
    have h4 : (Measure.infinitePi fun _ : Fin K × ℤ => pileSite).map
          (MeasurableEquiv.curry (Fin K) ℤ SiteStacks)
        = Measure.infinitePi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => pileSite :=
      Measure.infinitePi_map_curry (fun (_ : Fin K) (_ : ℤ) => pileSite)
    have h5 : (Measure.infinitePi fun _ : Fin K => Measure.infinitePi fun _ : ℤ => pileSite).map
          (fun g j => SitesPiece_env (g j))
        = Measure.infinitePi fun _ : Fin K => lawLeft lam := by
      have := Measure.infinitePi_map_pi
        (μ := fun _ : Fin K => Measure.infinitePi fun _ : ℤ => pileSite)
        (f := fun _ => SitesPiece_env) (fun _ => SitesPiece_meas_env)
      rw [this]
      exact congrArg _ (funext fun _ => SitesPiece_env_law lam hbits)
    have e : (fun w j => W j w)
        = (fun (g : Fin K → ℤ → SiteStacks) j => SitesPiece_env (g j)) ∘
          (MeasurableEquiv.curry (Fin K) ℤ SiteStacks) ∘
          (fun (g : ℤ × Fin K → SiteStacks) (p : Fin K × ℤ) => g p.swap) ∘
          (MeasurableEquiv.curry ℤ (Fin K) SiteStacks).symm ∘
          (fun w x => Ψ x w (w x)) := rfl
    have m1 := hall.measurable
    rw [e, ← Measure.map_map m5 (m4.comp (m3.comp (m2.comp m1))),
      ← Measure.map_map m4 (m3.comp (m2.comp m1)), ← Measure.map_map m3 (m2.comp m1),
      ← Measure.map_map m2 m1, hall.map_eq, h2, h3, h4, h5]
  have hmarg : ∀ j, μ.map (W j) = lawLeft lam := by
    intro j
    have hj : Measurable fun w j => W j w := measurable_pi_iff.2 hWm
    have e : W j = (fun g : Fin K → LineEnv => g j) ∘ fun w j => W j w := rfl
    have : IsProbabilityMeasure (lawLeft lam) := by
      rw [← SitesPiece_env_law lam hbits]
      exact (Measure.isProbabilityMeasure_map_iff SitesPiece_meas_env.aemeasurable).2
        inferInstance
    rw [e, ← Measure.map_map (measurable_pi_apply j) hj, hjoint]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin K => lawLeft lam) j).map_eq
  have hω₀law : μ.map ω₀ = lawLeft lam := by
    have hg : Measurable fun (w : ℤ → Y) x => given (w x) :=
      measurable_pi_iff.2 fun x => hgiven.measurable.comp (measurable_pi_apply x)
    have e : ω₀ = SitesPiece_env ∘ fun w x => given (w x) := rfl
    rw [e, ← Measure.map_map SitesPiece_meas_env hg]
    have h1 := Measure.infinitePi_map_pi (μ := fun _ : ℤ => ρ) (f := fun _ => given)
      (fun _ => hgiven.measurable)
    rw [h1]
    have h2 : (fun _ : ℤ => ρ.map given) = fun _ : ℤ => pileSite :=
      funext fun _ => hgiven.map_eq
    rw [h2]
    exact SitesPiece_env_law lam hbits
  refine ⟨_, inferInstance, μ, ω₀, W, inferInstance, hω₀m, hWm, hω₀law, hmarg, ?_, ?_⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hWm, hjoint]
    exact congrArg _ (funext fun j => (hmarg j).symm)
  -- the error, site by site
  set Bad : (Fin K → ℤ) → Set Y := fun d =>
    {y | Separated r d b ∧ ¬ ∀ j, SiteAgrees (given y) (d j) (r j) (copy d y j)} with hBad
  have hbad : ∀ d, ρ (Bad d) ≤ K * (3 : ℝ≥0∞)⁻¹ ^ b := by
    intro d
    by_cases hd : Separated r d b
    · exact (measure_mono fun y hy => hy.2).trans (herr d hd)
    · have e : Bad d = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hd hy.1
      rw [e, measure_empty]
      exact zero_le
  set B : ℕ → Set ((ℤ → Y) × Y) := fun i =>
    {p | p.2 ∈ toMeasurable ρ (Bad fun j => δ j i (ω₀ p.1))} with hB
  have hBm : ∀ i, MeasurableSet (B i) := by
    intro i
    have e : B i = ⋃ d : Fin K → ℤ,
        ((fun w => fun j => δ j i (ω₀ w)) ⁻¹' {d}) ×ˢ toMeasurable ρ (Bad d) := by
      ext p
      simp only [hB, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_preimage,
        Set.mem_singleton_iff, exists_eq_left']
    rw [e]
    exact MeasurableSet.iUnion fun d =>
      (hDm i (measurableSet_singleton d)).prod (measurableSet_toMeasurable _ _)
  have hsite : ∀ i : ℕ, μ {w | (w, w ((i : ℤ) + 1)) ∈ B i} ≤ K * (3 : ℝ≥0∞)⁻¹ ^ b := by
    intro i
    refine SitesPiece_fresh ρ _ (B i) (hBm i) _ (fun w w' h => ?_) (fun w => ?_)
    · ext y
      simp only [hB, Set.mem_preimage, Set.mem_ofPred_eq, hDpre i w w' h]
    · change ρ (toMeasurable ρ (Bad fun j => δ j i (ω₀ w))) ≤ _
      rw [measure_toMeasurable]
      exact hbad _
  have hsub : {w | ∃ i < n, Separated r (fun j => δ j i (ω₀ w)) b ∧
        ¬ ∀ j, WindowAgrees (ω₀ w) (i + 1) (δ j i (ω₀ w)) (r j) (W j w)}
      ⊆ ⋃ i ∈ Finset.range n, {w | (w, w ((i : ℤ) + 1)) ∈ B i} := by
    rintro w ⟨i, hin, hsep, hno⟩
    refine Set.mem_biUnion (Finset.mem_range.2 hin) (subset_toMeasurable ρ _ ⟨hsep, fun h => ?_⟩)
    refine hno fun j => ?_
    have hidx : ((i : ℤ) + 1 - 1).toNat = i := by omega
    have hcp : Ψ ((i : ℤ) + 1) w (w ((i : ℤ) + 1))
        = copy (fun j => δ j i (ω₀ w)) (w ((i : ℤ) + 1)) := by
      simp only [hΨ, hidx]
    have h' := h j
    rw [← hcp] at h'
    exact h'
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => hsite i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end ArwPaired

#print axioms ArwPaired.SitesPiece_holds
