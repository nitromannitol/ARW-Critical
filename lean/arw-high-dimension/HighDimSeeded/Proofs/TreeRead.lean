/-
The trees read from independent marks of the slots are independent trees in which every jump is
retained: each component of each mark of a tree is read from its own component of one slot.
-/
import HighDimSeeded.UpperTrials

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

/-- Two independent families, paired index by index, form an independent family. -/
private lemma infinitePi_prod_zip {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p i => (p.1 i, p.2 i))
      = Measure.infinitePi fun i => (μ i).prod (ν i) := by
  refine IsProjectiveLimit.unique (fun s => ?_) (Measure.isProjectiveLimit_infinitePi _)
  have h : (s.restrict ∘ fun (p : (ι → α) × (ι → β)) i => (p.1 i, p.2 i))
      = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘ Prod.map s.restrict s.restrict :=
    rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop), h,
    ← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_restrict]
  exact ((measurePreserving_arrowProdEquivProdArrow α β s (fun i => μ i) (fun i => ν i)).symm
    _).map_eq

/-- Independent pairs can be read as an independent family indexed by `ι × Fin 2`. -/
private lemma infinitePi_pairs {ι α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] :
    (Measure.infinitePi fun _ : ι × Fin 2 => m).map (fun x i => (x (i, 0), x (i, 1)))
      = Measure.infinitePi fun _ : ι => m.prod m := by
  have h2 : (Measure.infinitePi fun _ : Fin 2 => m).map MeasurableEquiv.finTwoArrow
      = m.prod m := by
    rw [Measure.infinitePi_eq_pi]
    exact (measurePreserving_finTwoArrow m).map_eq
  have hc : (fun (x : ι × Fin 2 → α) i => (x (i, 0), x (i, 1)))
      = (fun (y : ι → Fin 2 → α) i => MeasurableEquiv.finTwoArrow (y i))
        ∘ MeasurableEquiv.curry ι (Fin 2) α := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _),
    Measure.infinitePi_map_curry (fun _ _ => m),
    Measure.infinitePi_map_pi _ (fun _ => MeasurableEquiv.finTwoArrow.measurable), h2]

/-- The slot and the component from which the step to the vertex `q` is read. -/
private def stepSlot {b : ℕ} (q : Fin b × ℕ) : Slot b × Fin 2 :=
  if q.2 = 0 then (.inr (.inl q.1), 0)
  else (.inl (q.1, parent q.2), if childNo q.2 = 0 then 0 else 1)

private lemma stepSlot_injective {b : ℕ} : Function.Injective (stepSlot (b := b)) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ h
  unfold stepSlot at h
  by_cases hv : v = 0 <;> by_cases hw : w = 0 <;>
    simp only [hv, hw, ite_true, ite_false, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq, false_and] at h ⊢
  · exact ⟨h.1, trivial⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, ?_⟩
    unfold parent childNo at *
    split_ifs at h3 with c1 c2 c2
    · omega
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · omega

theorem TreeReadStmt_holds : TreeReadStmt := by
  intro d b lam r
  let st : Measure (Site d) := stepLaw d
  let bt : Measure (Bool × Bool) := (coin01 (sOf lam)).prod (coin01 r)
  -- the marks of the slots come from independent steps and bits
  let P : Measure ((Slot b × Fin 2 → Site d) × (Slot b → Bool × Bool)) :=
    (Measure.infinitePi fun _ => st).prod (Measure.infinitePi fun _ => bt)
  let G : (Slot b × Fin 2 → Site d) × (Slot b → Bool × Bool) → Slot b → XMark d :=
    fun p s => (p.1 (s, 0), p.1 (s, 1), p.2 s)
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun s => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).prodMk
      (((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd))
  have hL : (Measure.infinitePi fun _ : Slot b => xMarkLaw d lam r) = P.map G := by
    have hpair : Measurable fun (x : Slot b × Fin 2 → Site d) i => (x (i, 0), x (i, 1)) :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hGc : G = (fun (x : Slot b → (Site d × Site d) × (Bool × Bool)) s =>
          MeasurableEquiv.prodAssoc (x s))
        ∘ (fun (p : (Slot b → Site d × Site d) × (Slot b → Bool × Bool)) s => (p.1 s, p.2 s))
        ∘ Prod.map (fun (x : Slot b × Fin 2 → Site d) i => (x (i, 0), x (i, 1))) id := rfl
    rw [hGc, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (hpair.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hpair measurable_id, infinitePi_pairs, Measure.map_id,
      infinitePi_prod_zip,
      Measure.infinitePi_map_pi _ (fun _ => MeasurableEquiv.prodAssoc.measurable)]
    congr 1
    funext _
    exact (measurePreserving_prodAssoc st st bt).map_eq.symm
  -- the trees read one step and one pair of bits for each vertex
  let R : (Slot b × Fin 2 → Site d) × (Slot b → Bool × Bool)
      → (Fin b × ℕ → Site d) × (Fin b × ℕ → Bool × Bool) :=
    Prod.map (fun x q => x (stepSlot q)) (fun y q => y (.inl q))
  let M : Site d × Bool × Bool → Mark d := fun m => (m.1, m.2.1, m.2.2, true)
  let T : (Fin b × ℕ → Site d) × (Fin b × ℕ → Bool × Bool) → Fin b × ℕ → Mark d :=
    fun p q => M (p.1 q, p.2 q)
  have hM : Measurable M := by
    exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk measurable_const))
  have h1 : Measurable fun (x : Slot b × Fin 2 → Site d) (q : Fin b × ℕ) => x (stepSlot q) :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have h2 : Measurable fun (y : Slot b → Bool × Bool) (q : Fin b × ℕ) => y (.inl q) :=
    measurable_pi_iff.2 fun q => measurable_pi_apply _
  have hzip : Measurable fun (p : (Fin b × ℕ → Site d) × (Fin b × ℕ → Bool × Bool))
      (q : Fin b × ℕ) => (p.1 q, p.2 q) :=
    measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp measurable_fst).prodMk
      ((measurable_pi_apply q).comp measurable_snd)
  have hT : Measurable T :=
    measurable_pi_iff.2 fun q => hM.comp ((measurable_pi_apply q).comp hzip)
  have htree : treeOf ∘ G = MeasurableEquiv.curry (Fin b) ℕ (Mark d) ∘ T ∘ R := by
    funext p i v
    have hs : (treeOf (G p) i v).1 = p.1 (stepSlot (i, v)) := by
      unfold treeOf stepSlot
      by_cases hv : v = 0
      · simp [hv, G]
      · by_cases hc : childNo v = 0 <;> simp [hv, hc, G]
    exact Prod.ext hs rfl
  have htm : Measurable (treeOf (d := d) (b := b)) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun v => ?_
    unfold treeOf
    refine Measurable.prodMk ?_ (by fun_prop)
    split_ifs <;> fun_prop
  have hR : P.map R = (Measure.infinitePi fun _ => st).prod (Measure.infinitePi fun _ => bt) := by
    rw [show P.map R = ((Measure.infinitePi fun _ => st).map fun x q => x (stepSlot q)).prod
        ((Measure.infinitePi fun _ => bt).map fun (y : Slot b → Bool × Bool)
            (q : Fin b × ℕ) => y (.inl q)) from
      (Measure.map_prod_map _ _ h1 h2).symm,
      Measure.map_infinitePi_infinitePi_of_inj stepSlot_injective,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Slot b => bt) Sum.inl_injective]
  have hmark : (st.prod bt).map M = markLaw d lam r 1 := by
    have hone : coin01 1 = Measure.dirac true := by simp [coin01, coin]
    have hb : bt.map (fun x => (x.1, x.2, true))
        = (coin01 (sOf lam)).prod ((coin01 r).prod (coin01 1)) := by
      have hin : (coin01 r).prod (coin01 1) = (coin01 r).map fun x => (x, true) := by
        rw [hone, Measure.prod_dirac]
      have hmap := Measure.map_prod_map (coin01 (sOf lam)) (coin01 r) (f := id)
        (g := fun x => (x, true)) measurable_id (by fun_prop)
      rw [Measure.map_id] at hmap
      rw [hin, hmap]
      rfl
    have hmap := Measure.map_prod_map st bt (f := id) (g := fun x => (x.1, x.2, true))
      measurable_id (by fun_prop)
    rw [Measure.map_id, hb] at hmap
    exact hmap.symm
  have hTlaw : ((Measure.infinitePi fun _ : Fin b × ℕ => st).prod
        (Measure.infinitePi fun _ => bt)).map T
      = Measure.infinitePi fun _ => markLaw d lam r 1 := by
    have hTc : T = (fun x q => M (x q)) ∘ fun p q => (p.1 q, p.2 q) := rfl
    rw [hTc, ← Measure.map_map (by fun_prop) hzip, infinitePi_prod_zip,
      Measure.infinitePi_map_pi _ (fun _ => hM), hmark]
  have hRm : Measurable R := h1.prodMap h2
  rw [hL, Measure.map_map htm hG, htree,
    ← Measure.map_map (MeasurableEquiv.measurable _) (hT.comp hRm),
    ← Measure.map_map hT hRm, hR, hTlaw,
    Measure.infinitePi_map_curry (fun (_ : Fin b) (_ : ℕ) => markLaw d lam r 1),
    Measure.infinitePi_eq_pi]
  rfl

end ArwHighDim.Seeded
