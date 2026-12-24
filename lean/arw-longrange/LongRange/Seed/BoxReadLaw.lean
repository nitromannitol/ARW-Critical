import LongRange.Seed.BoxReadMark
import LongRange.MarkLaws
import LongRange.LevelOne
import LongRange.Model.GapLawPiece
import LongRange.Model.LawOrder

/-!
The fields of a box trial have the same law when they are read from the sources and when they are
read from one independent family over places; the marks over tree addresses have the box law.
-/

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxRead

open ArwLongrange.Short.MarkLaws (infinitePi_zip infinitePi_unzip)

variable {d : ℕ}

/-! ## Products -/

/-- Two disjoint blocks of an independent identically distributed family are independent. -/
lemma two_blocks {X α β ι : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {f : α → ι} {g : β → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ a b, f a ≠ g b) :
    MeasurePreserving (fun ξ : ι → X => (fun a => ξ (f a), fun b => ξ (g b)))
      (Measure.infinitePi fun _ => ν)
      ((Measure.infinitePi fun _ => ν).prod (Measure.infinitePi fun _ => ν)) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 := LawOrder.map_comp_injective ν (e := Sum.elim f g) (hf.sumElim hg hfg)
  have h2 := Short.LevelOne.infinitePi_sum (α := α) (β := β) (X := fun _ => X) fun _ => ν
  have e : (fun ξ : ι → X => (fun a => ξ (f a), fun b => ξ (g b)))
      = (MeasurableEquiv.sumPiEquivProdPi fun _ : α ⊕ β => X)
        ∘ fun (ξ : ι → X) v => ξ (Sum.elim f g v) := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), h1, ← h2,
    Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  rw [MeasurableEquiv.self_comp_symm, Measure.map_id]

lemma three_blocks {X α β γ ι : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {f : α → ι} {g : β → ι} {h : γ → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hh : Function.Injective h) (hfg : ∀ a b, f a ≠ g b)
    (hfh : ∀ a c, f a ≠ h c) (hgh : ∀ b c, g b ≠ h c) :
    MeasurePreserving
      (fun ξ : ι → X => (fun a => ξ (f a), (fun b => ξ (g b), fun c => ξ (h c))))
      (Measure.infinitePi fun _ => ν)
      ((Measure.infinitePi fun _ => ν).prod
        ((Measure.infinitePi fun _ => ν).prod (Measure.infinitePi fun _ => ν))) := by
  have h1 := two_blocks ν hf (hg.sumElim hh hgh) fun a v => by
    cases v
    exacts [hfg _ _, hfh _ _]
  have h2 := two_blocks ν (Sum.inl_injective (α := β) (β := γ)) Sum.inr_injective
    fun _ _ => Sum.inl_ne_inr
  exact ((MeasurePreserving.id _).prod h2).comp h1

lemma coordwise {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X)
    [IsProbabilityMeasure ν] (μ : Measure Y) {g : X → Y} (hg : Measurable g) (h : ν.map g = μ) :
    MeasurePreserving (fun (ξ : ι → X) i => g (ξ i)) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => μ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.infinitePi_map_pi _ fun _ => hg, h]

lemma columns {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X)
    [IsProbabilityMeasure ν] (μ : Measure Y) [IsProbabilityMeasure μ] {g : X → Y}
    (hg : Measurable g) (h : ν.map g = μ) :
    MeasurePreserving (fun (ξ : ι × ℕ → X) i n => g (ξ (i, n))) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => Measure.infinitePi fun _ => μ) := by
  have h2 : MeasurePreserving (MeasurableEquiv.curry ι ℕ Y)
      (Measure.infinitePi fun _ => μ)
      (Measure.infinitePi fun _ => Measure.infinitePi fun _ => μ) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry fun _ _ => μ⟩
  exact h2.comp (coordwise ν μ hg h)

lemma map_prod_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (a : Measure A)
    (b : Measure B) [IsProbabilityMeasure b] : (a.prod b).map Prod.fst = a := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma map_prod_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (a : Measure A)
    (b : Measure B) [IsProbabilityMeasure a] [SFinite b] : (a.prod b).map Prod.snd = b := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-! ## The fields from the places -/

theorem fieldsOf_law (d k : ℕ) (lam α r c : ℝ) [IsProbabilityMeasure (coin r)]
    [IsProbabilityMeasure (coin (sOf lam))] [IsProbabilityMeasure (stepLaw d α)]
    [IsProbabilityMeasure (kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)))] :
    (Measure.infinitePi fun _ : Place d => readLaw d k lam α r c).map
      (fun ξ => ((fieldsOf ξ).1, (fieldsOf ξ).2.1, fun x n => tidy ((fieldsOf ξ).2.2 x n)))
      = (Measure.infinitePi fun _ : Site d => coin r).prod
          ((Measure.infinitePi fun _ : Site d =>
              Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
            (Measure.infinitePi fun _ : Site d =>
              Measure.infinitePi fun _ : ℕ => markLaw d k α c)) := by
  have hν : IsProbabilityMeasure (readLaw d k lam α r c) := by unfold readLaw; infer_instance
  have hμ : IsProbabilityMeasure (markLaw d k α c) := by unfold markLaw; infer_instance
  have h1 := three_blocks (readLaw d k lam α r c)
    (f := fun x : Site d => ((x, 0, 0) : Place d)) (g := fun p : Site d × ℕ => ((p.1, p.2, 1) : Place d))
    (h := fun p : Site d × ℕ => ((p.1, p.2, 2) : Place d))
    (fun a b e => (Prod.mk.inj e).1)
    (fun a b e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext e1 (Prod.mk.inj e2).1)
    (fun a b e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext e1 (Prod.mk.inj e2).1)
    (fun _ _ e => absurd (Prod.mk.inj (Prod.mk.inj e).2).2 (by decide))
    (fun _ _ e => absurd (Prod.mk.inj (Prod.mk.inj e).2).2 (by decide))
    (fun _ _ e => absurd (Prod.mk.inj (Prod.mk.inj e).2).2 (by decide))
  have hA : (readLaw d k lam α r c).map (fun v => v.1) = coin r := map_prod_fst _ _
  have hB : (readLaw d k lam α r c).map (fun v => v.2.1) = coin (sOf lam) := by
    have e : (fun v : ReadVal d => v.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map measurable_fst measurable_snd, readLaw, map_prod_snd, map_prod_fst]
  have hK : (readLaw d k lam α r c).map (fun v => tidy v.2.2) = markLaw d k α c := by
    have e : (fun v : ReadVal d => tidy v.2.2) = tidy ∘ Prod.snd ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map (measurable_of_countable _) (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd, readLaw, map_prod_snd, map_prod_snd]
    rfl
  have h2 := (coordwise (ι := Site d) _ (coin r) measurable_fst hA).prod
    ((columns (ι := Site d) _ (coin (sOf lam)) (measurable_fst.comp measurable_snd) hB).prod
      (columns (ι := Site d) _ (markLaw d k α c)
        ((measurable_of_countable tidy).comp (measurable_snd.comp measurable_snd)) hK))
  exact (h2.comp h1).map_eq

theorem fieldStep_tidy (x₀ : Site d) (A : Site d → Bool) (B : Site d → ℕ → Bool)
    (K : Site d → ℕ → TrialMark d) :
    fieldStep x₀ A B (fun x n => tidy (K x n)) = fieldStep x₀ A B K := by
  funext σ
  obtain ⟨⟨done, q⟩, l⟩ := σ
  rcases q with _ | ⟨⟨w, x⟩, rest⟩
  · rfl
  have h : ∀ (L : List ℕ) (first : ℕ),
      (L.map fun t => (w ++ [Fin.ofNat 2 t], tidy (K x (first + t))))
        = (L.map fun t => (w ++ [Fin.ofNat 2 t], K x (first + t))).map
            fun p => (p.1, tidy p.2) := by
    intro L first
    rw [List.map_map]
    rfl
  simp only [fieldStep, h, List.filter_map, List.map_map]
  refine Prod.ext rfl (congrArg (l ++ ·) (List.map_congr_left fun p hp => ?_))
  have h1 := of_decide_eq_true (List.mem_filter.1 hp).2
  simp only [Function.comp_apply, tidy] at h1 ⊢
  rw [ite_eq_left h1]

/-! ## The marks over tree addresses -/

theorem boxMarks_law (d k : ℕ) (lam α r c : ℝ) [IsProbabilityMeasure (coin r)]
    [IsProbabilityMeasure (coin (sOf lam))] [IsProbabilityMeasure (stepLaw d α)]
    [IsProbabilityMeasure (kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)))] :
    (Measure.infinitePi fun _ : Spot => readLaw d k lam α r c).map
      (fun η => (boxMarksOf η, jumpsOf η))
      = (boxLaw d lam α r (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α))).prod
          (Measure.infinitePi fun _ : List (Fin 2) => stepLaw d α) := by
  set κ := kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)) with hκ
  have hν : IsProbabilityMeasure (readLaw d k lam α r c) := by unfold readLaw; infer_instance
  have h1 := three_blocks (readLaw d k lam α r c)
    (f := fun w : List (Fin 2) => ((w, 0) : Spot)) (g := fun w : List (Fin 2) => ((w, 1) : Spot))
    (h := fun w : List (Fin 2) => ((w, 2) : Spot))
    (fun a b e => (Prod.mk.inj e).1) (fun a b e => (Prod.mk.inj e).1)
    (fun a b e => (Prod.mk.inj e).1)
    (fun _ _ e => absurd (Prod.mk.inj e).2 (by decide))
    (fun _ _ e => absurd (Prod.mk.inj e).2 (by decide))
    (fun _ _ e => absurd (Prod.mk.inj e).2 (by decide))
  have hA : (readLaw d k lam α r c).map (fun v => v.1) = coin r := map_prod_fst _ _
  have hB : (readLaw d k lam α r c).map (fun v => v.2.1) = coin (sOf lam) := by
    have e : (fun v : ReadVal d => v.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map measurable_fst measurable_snd, readLaw, map_prod_snd, map_prod_fst]
  have hK : (readLaw d k lam α r c).map (fun v => v.2.2) = κ.prod (stepLaw d α) := by
    have e : (fun v : ReadVal d => v.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map measurable_snd measurable_snd, readLaw, map_prod_snd, map_prod_snd]
  have h2 := (coordwise (ι := List (Fin 2)) _ (coin r) measurable_fst hA).prod
    ((coordwise (ι := List (Fin 2)) _ (coin (sOf lam))
        (measurable_fst.comp measurable_snd) hB).prod
      (coordwise (ι := List (Fin 2)) _ (κ.prod (stepLaw d α))
        (measurable_snd.comp measurable_snd) hK))
  have z1 : MeasurePreserving
      (fun p : (List (Fin 2) → Bool) × (List (Fin 2) → (Fin 3 × Site d) × Site d) =>
        fun w => (p.1 w, p.2 w))
      ((Measure.infinitePi fun _ => coin (sOf lam)).prod
        (Measure.infinitePi fun _ => κ.prod (stepLaw d α)))
      (Measure.infinitePi fun _ => (coin (sOf lam)).prod (κ.prod (stepLaw d α))) :=
    ⟨by fun_prop, infinitePi_zip _ _⟩
  have z2 : MeasurePreserving
      (fun p : (List (Fin 2) → Bool) × (List (Fin 2) → Bool × (Fin 3 × Site d) × Site d) =>
        fun w => (p.1 w, p.2 w))
      ((Measure.infinitePi fun _ => coin r).prod
        (Measure.infinitePi fun _ => (coin (sOf lam)).prod (κ.prod (stepLaw d α))))
      (Measure.infinitePi fun _ =>
        (coin r).prod ((coin (sOf lam)).prod (κ.prod (stepLaw d α)))) :=
    ⟨by fun_prop, infinitePi_zip _ _⟩
  have ha : MeasurePreserving
      (fun p : Bool × Bool × (Fin 3 × Site d) × Site d => ((p.1, p.2.1, p.2.2.1), p.2.2.2))
      ((coin r).prod ((coin (sOf lam)).prod (κ.prod (stepLaw d α))))
      (((coin r).prod ((coin (sOf lam)).prod κ)).prod (stepLaw d α)) := by
    have a1 := (measurePreserving_prodAssoc (coin (sOf lam)) κ (stepLaw d α)).symm
      MeasurableEquiv.prodAssoc
    have a2 := (measurePreserving_prodAssoc (coin r) ((coin (sOf lam)).prod κ)
      (stepLaw d α)).symm MeasurableEquiv.prodAssoc
    exact a2.comp ((MeasurePreserving.id (coin r)).prod a1)
  have z3 := coordwise (ι := List (Fin 2)) _ _ ha.measurable ha.map_eq
  have z4 : MeasurePreserving
      (fun f : List (Fin 2) → (Bool × Bool × Fin 3 × Site d) × Site d =>
        (fun w => (f w).1, fun w => (f w).2))
      (Measure.infinitePi fun _ =>
        ((coin r).prod ((coin (sOf lam)).prod κ)).prod (stepLaw d α))
      ((Measure.infinitePi fun _ => (coin r).prod ((coin (sOf lam)).prod κ)).prod
        (Measure.infinitePi fun _ => stepLaw d α)) :=
    ⟨by fun_prop, infinitePi_unzip _ _⟩
  exact (z4.comp (z3.comp (z2.comp (((MeasurePreserving.id _).prod z1).comp
    (h2.comp h1))))).map_eq

/-! ## The fields from the sources -/

/-- The gap representation of one stack, without the retention marks. -/
lemma gap_dirBit (hG : GapLawPiece) (lam α : ℝ) (hlam : 0 < lam)
    [IsProbabilityMeasure (stepLaw d α)] :
    MeasurePreserving (fun a : ℕ → Step d => (gapDir a, gapBit a))
      (Measure.infinitePi fun _ : ℕ => instrLawP d lam α)
      ((Measure.infinitePi fun _ : ℕ => stepLaw d α).prod
        (Measure.infinitePi fun _ : ℕ => coin (sOf lam))) := by
  have hsing : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
  have : IsProbabilityMeasure (instrLawP d lam α) := Gap.prob_sleep (P := stepLaw d α) hlam
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := Gap.prob_coin h0
  have := Gap.prob_coin (Gap.sOf_mem hlam)
  have hdir : Measurable fun a : ℕ → Step d => gapDir a := by
    refine measurable_pi_iff.2 fun j => ?_
    have h := Gap.measurable_at (β := Step d) (f := fun a => Gap.jumpAt a j)
      (Gap.measurable_jumpAt j)
    exact (measurable_of_countable fun o : Step d => o.getD 0).comp h
  have hbit : Measurable fun a : ℕ → Step d => gapBit a := by
    refine measurable_pi_iff.2 fun j => ?_
    have hn : Measurable fun o : Step d => o.isNone := measurable_of_countable _
    unfold gapBit
    by_cases hj : j = 0
    · simp only [ite_eq_left hj]
      exact hn.comp (measurable_pi_apply 0)
    · simp only [ite_eq_right hj]
      exact hn.comp (Gap.measurable_at (β := Step d) (f := fun a => Gap.jumpAt a (j - 1) + 1)
        ((measurable_of_countable (· + 1)).comp (Gap.measurable_jumpAt (j - 1))))
  refine ⟨hdir.prodMk hbit, ?_⟩
  have h := (@hG (Site d) _ _ _ _ (instMeasurableSpaceStep d) hsing (stepLaw d α) _ lam 0 hlam
    h0).2.1
  have h' := congrArg (fun m => m.map (Prod.map (id : (ℕ → Site d) → ℕ → Site d)
    (Prod.fst : (ℕ → Bool) × (ℕ → Bool) → ℕ → Bool))) h
  have hkeep : Measurable fun q : (ℕ → Step d) × (ℕ → Bool) => gapKeep q.1 q.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    have hf : Measurable fun q : (ℕ → Step d) × (ℕ → Bool) => (q.2, Gap.jumpAt q.1 j) :=
      measurable_snd.prodMk ((Gap.measurable_jumpAt j).comp measurable_fst)
    have he : Measurable fun p : (ℕ → Bool) × ℕ => p.1 p.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    exact he.comp hf
  have hread : Measurable fun q : (ℕ → Step d) × (ℕ → Bool) =>
      (gapDir q.1, gapBit q.1, gapKeep q.1 q.2) :=
    (hdir.comp measurable_fst).prodMk ((hbit.comp measurable_fst).prodMk hkeep)
  rw [Measure.map_map (measurable_id.prodMap measurable_fst) hread] at h'
  have e : (Prod.map (id : (ℕ → Site d) → ℕ → Site d)
        (Prod.fst : (ℕ → Bool) × (ℕ → Bool) → ℕ → Bool))
      ∘ (fun q : (ℕ → Step d) × (ℕ → Bool) => (gapDir q.1, gapBit q.1, gapKeep q.1 q.2))
      = (fun a => (gapDir a, gapBit a)) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (hdir.prodMk hbit) measurable_fst, ← Measure.map_prod_map _ _
    measurable_id measurable_fst, Measure.map_id, map_prod_fst] at h'
  have e2 : sleepLaw (stepLaw d α) lam = instrLawP d lam α := rfl
  rw [e2, map_prod_fst] at h'
  exact h'

attribute [local irreducible] oneMark

/-- One site: the bits and the marks of its jumps. -/
lemma site_marks (hG : GapLawPiece) (d k : ℕ) (lam α c : ℝ) (hlam : 0 < lam) (hc : 0 < c)
    [IsProbabilityMeasure (stepLaw d α)] [IsProbabilityMeasure (markLaw d k α c)] (o : Site d)
    (h1 : (stepLaw d α).real (shortSteps d k α) + c * (boxSide d k α : ℝ) ^ (-α) ≤ 1)
    (h2 : (stepLaw d α).restrict (shortSteps d k α)
        + ENNReal.ofReal (c * (boxSide d k α : ℝ) ^ (-α)) • longLaw d α (boxSide d k α) o
      ≤ stepLaw d α) :
    MeasurePreserving
      (fun p : (ℕ → Step d) × (ℕ → ℝ) =>
        (gapBit p.1, fun j => oneMark d k α c o (gapDir p.1 j) (p.2 j)))
      ((Measure.infinitePi fun _ : ℕ => instrLawP d lam α).prod
        (Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1)))
      ((Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
        (Measure.infinitePi fun _ : ℕ => markLaw d k α c)) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have := Gap.prob_coin (Gap.sOf_mem hlam)
  have : IsProbabilityMeasure (instrLawP d lam α) := by
    have : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
    exact Gap.prob_sleep (P := stepLaw d α) hlam
  set P := Measure.infinitePi fun _ : ℕ => stepLaw d α with hP
  set S := Measure.infinitePi fun _ : ℕ => coin (sOf lam) with hS
  set U := Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1) with hU
  have m1 := (gap_dirBit (d := d) hG lam α hlam).prod (MeasurePreserving.id U)
  have m2 : MeasurePreserving
      (fun p : ((ℕ → Site d) × (ℕ → Bool)) × (ℕ → ℝ) => (p.1.2, (p.1.1, p.2)))
      ((P.prod S).prod U) (S.prod (P.prod U)) :=
    (measurePreserving_prodAssoc S P U).comp
      ((Measure.measurePreserving_swap (μ := P) (ν := S)).prod (MeasurePreserving.id U))
  have m3 : MeasurePreserving
      (fun p : (ℕ → Site d) × (ℕ → ℝ) => fun j => oneMark d k α c o (p.1 j) (p.2 j))
      (P.prod U) (Measure.infinitePi fun _ : ℕ => markLaw d k α c) := by
    have a1 : MeasurePreserving (fun p : (ℕ → Site d) × (ℕ → ℝ) => fun j => (p.1 j, p.2 j))
        (P.prod U) (Measure.infinitePi fun _ : ℕ =>
          (stepLaw d α).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
      ⟨by fun_prop, infinitePi_zip _ _⟩
    have a2 : MeasurePreserving
        (fun (ξ : ℕ → Site d × ℝ) j => oneMark d k α c o (ξ j).1 (ξ j).2)
        (Measure.infinitePi fun _ : ℕ =>
          (stepLaw d α).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (Measure.infinitePi fun _ : ℕ => markLaw d k α c) :=
      coordwise ((stepLaw d α).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) (markLaw d k α c)
        (measurable_oneMark d k α c o) (oneMark_law d k α c hc o h1 h2)
    exact a2.comp a1
  exact ((MeasurePreserving.id S).prod m3).comp (m2.comp m1)

theorem srcFields_law (hG : GapLawPiece) (d k : ℕ) (hd : 1 ≤ d) (lam α r c : ℝ) (hlam : 0 < lam)
    (hα : 0 < α) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hc : 0 < c) (i : Site d)
    (hS : ∀ a : Site d, (∀ t, 2 * |a t| ≤ (boxSide d k α : ℤ)) →
      (stepLaw d α).real (shortSteps d k α) + c * (boxSide d k α : ℝ) ^ (-α) ≤ 1 ∧
        (stepLaw d α).restrict (shortSteps d k α)
          + ENNReal.ofReal (c * (boxSide d k α : ℝ) ^ (-α)) • longLaw d α (boxSide d k α) a
          ≤ stepLaw d α) :
    (sourceLaw d lam α r).map (srcFields d k α c i)
      = ((Measure.infinitePi fun _ : Site d => coin r).prod
          ((Measure.infinitePi fun _ : Site d =>
              Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
            (Measure.infinitePi fun _ : Site d =>
              Measure.infinitePi fun _ : ℕ => markLaw d k α c))).prod
        (Measure.infinitePi fun _ : ℕ => stepLaw d α) := by
  have := stepLaw_prob hd hα
  have := Gap.prob_coin hr
  have := Gap.prob_coin (Gap.sOf_mem hlam)
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure (instrLawP d lam α) := by
    have : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
    exact Gap.prob_sleep (P := stepLaw d α) hlam
  have h00 := hS 0 fun t => by simp
  have := kindLaw_prob α (c * (boxSide d k α : ℝ) ^ (-α)) (shortSteps d k α)
    (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h00.1
  have : IsProbabilityMeasure (markLaw d k α c) := by unfold markLaw; infer_instance
  have hoff : ∀ x : Site d, ∀ t, 2 * |offset d k α i x t| ≤ (boxSide d k α : ℤ) := by
    intro x t
    unfold offset
    split_ifs with h
    · exact h t
    · simp
  set A := Measure.infinitePi fun _ : Site d => coin r with hA
  set B := Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => instrLawP d lam α with hB
  set U := Measure.infinitePi fun _ : Site d =>
    Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1) with hU
  set Z := Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => stepLaw d α with hZ
  have m1 := (measurePreserving_prodAssoc (A.prod B) U Z).symm MeasurableEquiv.prodAssoc
  have m2 := (measurePreserving_prodAssoc A B U).prod (MeasurePreserving.id Z)
  have g1 : MeasurePreserving
      (fun p : (Site d → ℕ → Step d) × (Site d → ℕ → ℝ) => fun x => (p.1 x, p.2 x))
      (B.prod U) (Measure.infinitePi fun _ : Site d =>
        (Measure.infinitePi fun _ : ℕ => instrLawP d lam α).prod
          (Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    ⟨by fun_prop, infinitePi_zip _ _⟩
  have g2 := fun x => site_marks hG d k lam α c hlam hc (offset d k α i x)
    (hS _ (hoff x)).1 (hS _ (hoff x)).2
  have g3 : MeasurePreserving
      (fun (f : Site d → (ℕ → Step d) × (ℕ → ℝ)) x => (gapBit (f x).1,
        fun j => oneMark d k α c (offset d k α i x) (gapDir (f x).1 j) ((f x).2 j)))
      (Measure.infinitePi fun _ : Site d =>
        (Measure.infinitePi fun _ : ℕ => instrLawP d lam α).prod
          (Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1)))
      (Measure.infinitePi fun _ : Site d =>
        (Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
          (Measure.infinitePi fun _ : ℕ => markLaw d k α c)) :=
    ⟨measurable_pi_iff.2 fun x => (g2 x).measurable.comp (measurable_pi_apply x),
      (Measure.infinitePi_map_pi _ fun x => (g2 x).measurable).trans
        (congrArg _ (funext fun x => (g2 x).map_eq))⟩
  have g4 : MeasurePreserving
      (fun f : Site d → (ℕ → Bool) × (ℕ → TrialMark d) => (fun x => (f x).1, fun x => (f x).2))
      (Measure.infinitePi fun _ : Site d =>
        (Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
          (Measure.infinitePi fun _ : ℕ => markLaw d k α c))
      ((Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin (sOf lam)).prod
        (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => markLaw d k α c)) :=
    ⟨by fun_prop, infinitePi_unzip _ _⟩
  have s1 : MeasurePreserving (fun z : Site d → ℕ → Site d => z i) Z
      (Measure.infinitePi fun _ : ℕ => stepLaw d α) :=
    measurePreserving_eval_infinitePi _ i
  have m3 := ((MeasurePreserving.id A).prod (g4.comp (g3.comp g1))).prod s1
  exact (m3.comp (m2.comp m1)).map_eq

end ArwLongrange.StageB.BoxRead
