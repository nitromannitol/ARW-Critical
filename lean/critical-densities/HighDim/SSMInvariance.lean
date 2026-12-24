/-
The piece `InvarianceB` (l.329 of driven.tex): the cut probability of the sandpile on the edges `E`,
with weight `y`, does not change when the sites are embedded in a larger set.

A specification with non-zero weight on the larger set uses edges of the image of `E` only, so it
is the image of a unique specification on the smaller set, and the images have the same
coefficient.
-/
import HighDim.SSMPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

private def ssmInv_slot {V W : Type} (f : V ↪ W) (ℓ : ℕ) : Slot V ℓ ↪ Slot W ℓ :=
  f.prodMap ((Function.Embedding.refl (Fin (ℓ + 1))).prodMap f)

private lemma ssmInv_sverts {V W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W) {ℓ : ℕ}
    (T : Finset (Slot V ℓ)) : sverts (T.map (ssmInv_slot f ℓ)) = (sverts T).map f := by
  unfold sverts
  rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_union, Finset.image_image,
    Finset.image_image, Finset.image_image, Finset.image_image]
  rfl

private lemma ssmInv_nin {V W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W) {ℓ : ℕ}
    (T : Finset (Slot V ℓ)) (j : V) : nin (T.map (ssmInv_slot f ℓ)) (f j) = nin T j := by
  unfold nin
  rw [Finset.filter_map, Finset.card_map]
  refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
  exact f.injective.eq_iff

private lemma ssmInv_isSpec_map {V W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W) {ℓ : ℕ}
    {T : Finset (Slot V ℓ)} (h : IsSpec T) : IsSpec (T.map (ssmInv_slot f ℓ)) := by
  refine ⟨h.nonempty.map, by rw [Finset.card_map]; exact h.card_le, ?_, ?_⟩
  · intro a ha b hb h1 h2
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact congrArg _ (h.slot_inj a' ha' b' hb' (f.injective h1) h2)
  · intro u hu v hv
    rw [ssmInv_sverts] at hu hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
    refine Relation.ReflTransGen.lift f (fun p q hpq => ?_) _ _ (h.strong u' hu' v' hv')
    obtain ⟨a, ha, h1, h2⟩ := hpq
    exact ⟨ssmInv_slot f ℓ a, Finset.mem_map_of_mem _ ha, congrArg f h1, congrArg f h2⟩

private lemma ssmInv_isSpec_of_map {V W : Type} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    {ℓ : ℕ} {T : Finset (Slot V ℓ)} (h : IsSpec (T.map (ssmInv_slot f ℓ))) : IsSpec T := by
  refine ⟨Finset.map_nonempty.1 h.nonempty, ?_, ?_, ?_⟩
  · have := h.card_le
    rwa [Finset.card_map] at this
  · intro a ha b hb h1 h2
    exact (ssmInv_slot f ℓ).injective (h.slot_inj _ (Finset.mem_map_of_mem _ ha) _
      (Finset.mem_map_of_mem _ hb) (congrArg f h1) h2)
  · intro u hu v hv
    have : Nonempty V := ⟨u⟩
    have hinv : ∀ w, Function.invFun f (f w) = w := Function.leftInverse_invFun f.injective
    have hu' : f u ∈ sverts (T.map (ssmInv_slot f ℓ)) := by
      rw [ssmInv_sverts]
      exact Finset.mem_map_of_mem _ hu
    have hv' : f v ∈ sverts (T.map (ssmInv_slot f ℓ)) := by
      rw [ssmInv_sverts]
      exact Finset.mem_map_of_mem _ hv
    have hr := Relation.ReflTransGen.lift (p := fun p q => ∃ a ∈ T, a.1 = p ∧ a.2.2 = q)
      (Function.invFun f) (fun p q hpq => by
        obtain ⟨a, ha, h1, h2⟩ := hpq
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
        refine ⟨a', ha', ?_, ?_⟩
        · rw [← h1]
          exact (hinv a'.1).symm
        · rw [← h2]
          exact (hinv a'.2.2).symm) _ _ (h.strong _ hu' _ hv')
    simpa only [Function.onFun, hinv] using hr

private def ssmInv_spec {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) (ℓ : ℕ) : Spec V ℓ ↪ Spec W ℓ :=
  ⟨fun S => ⟨S.1.map (ssmInv_slot f ℓ), ssmInv_isSpec_map f S.2⟩, fun _ _ h =>
    Subtype.ext (Finset.map_injective _ (Subtype.ext_iff.1 h))⟩

private lemma ssmInv_slots {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) {ℓ : ℕ} (F : Finset (Spec V ℓ)) :
    slots (F.map (ssmInv_spec f ℓ)) = (slots F).map (ssmInv_slot f ℓ) := by
  ext a
  simp only [slots, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, ha⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    exact ⟨a', ⟨S, hS, ha'⟩, rfl⟩
  · rintro ⟨a', ⟨S, hS, ha'⟩, rfl⟩
    exact ⟨_, ⟨S, hS, rfl⟩, Finset.mem_map_of_mem _ ha'⟩

private lemma ssmInv_marginal {V W X : Type} [MeasurableSpace X] (β : Measure X)
    [IsProbabilityMeasure β] (f : V ↪ W) :
    (Measure.infinitePi fun _ : W => β).map (fun b i => b (f i))
      = Measure.infinitePi fun _ : V => β := by
  have hm : Measurable fun (b : W → X) (i : V) => b (f i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have hset : (fun (b : W → X) (i : V) => b (f i)) ⁻¹' Set.pi (s : Set V) t
      = Set.pi (s.map f : Set W) (Function.extend f t fun _ => Set.univ) := by
    ext b
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_map, Set.forall_mem_image,
      f.injective.extend_apply]
  rw [hset, Measure.infinitePi_pi, Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ => by rw [f.injective.extend_apply]
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hw
    rw [f.injective.extend_apply]
    exact ht i

private lemma ssmInv_measurable_rr {V : Type} (i : V) (m : ℕ) :
    Measurable fun b : Bits V => rr b i m := by
  have h : ∀ k : ℤ, Measurable fun b : Bits V => if b i k then (1 : ℤ) else 0 := fun k =>
    (Measurable.of_discrete (f := fun c : Bool => if c then (1 : ℤ) else 0)).comp
      ((measurable_pi_apply k).comp (measurable_pi_apply i))
  exact (measurable_const.add (h _)).sub (h _)

private lemma ssmInv_bitP (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) {ℓ : ℕ} (F : Finset (Spec V ℓ)) (t : ℝ) :
    bitP β (F.map (ssmInv_spec f ℓ)) t = bitP β F t := by
  set A : Set (Bits V) :=
    {b | ∀ S ∈ F, ∀ a ∈ S.1, (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)} with hA
  have hAm : MeasurableSet A := by
    have : A = ⋂ S ∈ F, ⋂ a ∈ S.1, {b | (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)} := by
      ext b
      simp only [hA, Set.mem_iInter]
      rfl
    rw [this]
    exact Finset.measurableSet_biInter _ fun S _ => Finset.measurableSet_biInter _ fun a _ =>
      measurableSet_lt measurable_const (ssmInv_measurable_rr _ _)
  have hB : {b : Bits W | ∀ S ∈ F.map (ssmInv_spec f ℓ), ∀ a ∈ S.1,
      (a.2.1.val : ℤ) < rr b a.1 (nin S.1 a.1)} = (fun b i => b (f i)) ⁻¹' A := by
    ext b
    have hn : ∀ (S : Spec V ℓ) (a : Slot V ℓ),
        rr b (f a.1) (nin (S.1.map (ssmInv_slot f ℓ)) (f a.1))
          = rr (fun i => b (f i)) a.1 (nin S.1 a.1) := by
      intro S a
      rw [ssmInv_nin]
      rfl
    constructor
    · intro h S hS a ha
      rw [← hn S a]
      exact h _ (Finset.mem_map_of_mem _ hS) _ (Finset.mem_map_of_mem _ ha)
    · intro h S hS a ha
      obtain ⟨S', hS', rfl⟩ := Finset.mem_map.1 hS
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      exact lt_of_lt_of_eq (h S' hS' a' ha') (hn S' a').symm
  have hm : Measurable fun (b : Bits W) (i : V) => b (f i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  unfold bitP
  rw [hB, ← hA, ← Measure.map_apply hm hAm]
  unfold bitsT
  rw [ssmInv_marginal (β t) f]

private lemma ssmInv_edgeWt (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) {ℓ : ℕ} (F : Finset (Spec V ℓ)) (E : Finset (V × V)) (t : ℝ) :
    edgeWt β t (E.map (f.prodMap f)) (F.map (ssmInv_spec f ℓ)) = edgeWt β t E F := by
  have hc : Consistent (F.map (ssmInv_spec f ℓ)) ↔ Consistent F := by
    unfold Consistent
    rw [ssmInv_slots]
    constructor
    · intro h a ha b hb h1 h2
      exact f.injective (h _ (Finset.mem_map_of_mem _ ha) _ (Finset.mem_map_of_mem _ hb)
        (congrArg f h1) h2)
    · intro h a ha b hb h1 h2
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
      exact congrArg f (h a' ha' b' hb' (f.injective h1) h2)
  have hu : usedEdges (F.map (ssmInv_spec f ℓ)) ⊆ E.map (f.prodMap f) ↔ usedEdges F ⊆ E := by
    have : usedEdges (F.map (ssmInv_spec f ℓ)) = (usedEdges F).map (f.prodMap f) := by
      unfold usedEdges
      rw [ssmInv_slots, Finset.map_eq_image, Finset.map_eq_image, Finset.image_image,
        Finset.image_image]
      rfl
    rw [this, Finset.map_subset_map]
  unfold edgeWt
  simp only [propext hc, propext hu, ssmInv_bitP]

/-- A consistent family on the larger set which uses edges of the image only is an image. -/
private lemma ssmInv_range {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (f : V ↪ W) {ℓ : ℕ} (G : Finset (Spec W ℓ)) (E : Finset (V × V))
    (h : usedEdges G ⊆ E.map (f.prodMap f)) :
    ∃ F : Finset (Spec V ℓ), F.map (ssmInv_spec f ℓ) = G := by
  refine ⟨Finset.univ.filter fun S => ssmInv_spec f ℓ S ∈ G, ?_⟩
  ext S
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S', hS', rfl⟩
    exact hS'
  · intro hS
    set T : Finset (Slot V ℓ) := Finset.univ.filter fun a => ssmInv_slot f ℓ a ∈ S.1 with hT
    have hTS : T.map (ssmInv_slot f ℓ) = S.1 := by
      ext a
      simp only [hT, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a', ha', rfl⟩
        exact ha'
      · intro ha
        have he : (a.1, a.2.2) ∈ usedEdges G := by
          unfold usedEdges slots
          exact Finset.mem_image.2 ⟨a, Finset.mem_biUnion.2 ⟨S, hS, ha⟩, rfl⟩
        obtain ⟨e, _, hee⟩ := Finset.mem_map.1 (h he)
        have ha' : ssmInv_slot f ℓ (e.1, a.2.1, e.2) = a :=
          Prod.ext (Prod.ext_iff.1 hee).1 (Prod.ext rfl (Prod.ext_iff.1 hee).2)
        exact ⟨(e.1, a.2.1, e.2), ha' ▸ ha, ha'⟩
    have hspec : IsSpec T := ssmInv_isSpec_of_map f (hTS.symm ▸ S.2)
    have hS' : ssmInv_spec f ℓ ⟨T, hspec⟩ = S := Subtype.ext hTS
    exact ⟨⟨T, hspec⟩, hS'.symm ▸ hS, hS'⟩

theorem InvarianceB_holds : InvarianceB := by
  intro β _ V W _ _ _ _ f ℓ E y t hsub
  have hval : ∀ i j, ind (E.map (f.prodMap f)) y (f i) (f j) = ind E y i j := by
    intro i j
    have : ((f i, f j) ∈ E.map (f.prodMap f)) ↔ (i, j) ∈ E :=
      Finset.mem_map' (f.prodMap f) (a := (i, j))
    simp only [ind, Matrix.of_apply, this]
  have hzero : ∀ w w', (w ∉ Set.range f ∨ w' ∉ Set.range f) →
      ind (E.map (f.prodMap f)) y w w' = 0 := by
    intro w w' h
    have : (w, w') ∉ E.map (f.prodMap f) := by
      intro hm
      obtain ⟨e, _, he⟩ := Finset.mem_map.1 hm
      rcases h with h | h
      · exact h ⟨e.1, (Prod.ext_iff.1 he).1⟩
      · exact h ⟨e.2, (Prod.ext_iff.1 he).2⟩
    simp only [ind, Matrix.of_apply, this, ↓reduceIte]
  have hsubW : Sub (ind (E.map (f.prodMap f)) y) := by
    constructor
    · intro w w'
      by_cases h : w ∈ Set.range f ∧ w' ∈ Set.range f
      · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
        rw [hval]
        exact hsub.1 i j
      · rw [hzero w w' (not_and_or.1 h)]
    · intro w
      by_cases h : w ∈ Set.range f
      · obtain ⟨i, rfl⟩ := h
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)), Finset.sum_map]
        · simp only [hval]
          exact hsub.2 i
        · intro w' _ hw'
          refine hzero _ _ (Or.inr fun ⟨j, hj⟩ => hw' ?_)
          exact hj ▸ Finset.mem_map_of_mem _ (Finset.mem_univ j)
      · rw [Finset.sum_eq_zero fun w' _ => hzero w w' (Or.inl h)]
        exact zero_le_one
  rw [cycle_Phic_poly β _ y t hsubW, cycle_Phic_poly β E y t hsub, Finset.powerset_univ,
    Finset.powerset_univ]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun F : Finset (Spec V ℓ) => F.map (ssmInv_spec f ℓ)))]
  · rw [Finset.sum_image fun a _ b _ h => Finset.map_injective _ h]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [cycleCo, cycleCo, ssmInv_edgeWt, ssmInv_slots, Finset.card_map, Finset.card_map]
  · intro G _ hG
    have : ¬ (Consistent G ∧ usedEdges G ⊆ E.map (f.prodMap f)) := by
      intro h
      obtain ⟨F, hF⟩ := ssmInv_range f G E h.2
      exact hG (Finset.mem_image.2 ⟨F, Finset.mem_univ _, hF⟩)
    simp only [cycleCo, edgeWt, this, ↓reduceIte, mul_zero, zero_mul]

end ArwHighDim
