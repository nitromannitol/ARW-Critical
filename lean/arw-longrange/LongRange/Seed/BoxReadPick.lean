import LongRange.Seed.BoxReadDefs
import LongRange.LevelOne
import LongRange.Model.LawOrder
import LongRange.Seed.OpenFlags

/-!
The box exploration which keeps the addresses of the long jumps: it agrees with `boxStep`, it is
measurable, and independent long jumps taken at the addresses it lists are still independent.
-/

open MeasureTheory ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxRead

variable {d : ℕ}

instance : Countable (Visit d) :=
  Function.Injective.countable (f := fun v : Visit d => (v.addr, v.pos, v.bit)) fun a b h => by
    cases a; cases b; simp_all

/-! ## Agreement with the box exploration -/

/-- No address is named twice, the queue is unprocessed, and every parent has been processed. -/
def Tree (s : Exploration d × List (List (Fin 2))) : Prop :=
  s.2.Nodup ∧ (s.1.2.map Prod.fst).Nodup ∧
    (∀ w ∈ s.1.2.map Prod.fst, w ∉ s.1.1.map Visit.addr) ∧
    ∀ a, (a ∈ s.1.2.map Prod.fst ∨ a ∈ s.2 ∨ a ∈ s.1.1.map Visit.addr) → a ≠ [] →
      a.dropLast ∈ s.1.1.map Visit.addr

/-- One step, the old bit being a function of the start bit of the head. -/
lemma boxStepL_form (done : List (Visit d)) (w : List (Fin 2)) (x : Site d)
    (rest : List (List (Fin 2) × Site d)) (l : List (List (Fin 2))) :
    ∃ old : Bool → Bool, ∀ ω : List (Fin 2) → BoxMark d,
      boxStepL ω ((done, (w, x) :: rest), l)
        = ((⟨w, x, (ω w).2.1⟩ :: done,
            rest ++ (((List.range (1 + (old (ω w).1).toNat - (ω w).2.1.toNat)).map
                fun i => w ++ [Fin.ofNat 2 i]).filter fun a => decide ((ω a).2.2.1 = 0)).map
              fun a => (a, x + (ω a).2.2.2)),
          l ++ ((List.range (1 + (old (ω w).1).toNat - (ω w).2.1.toNat)).map
                fun i => w ++ [Fin.ofNat 2 i]).filter fun a => decide ((ω a).2.2.1 = 1)) :=
  ⟨fun b => match done.find? fun v => decide (v.pos = x) with
      | some v => v.bit
      | none => if w = [] then false else b,
    fun _ => rfl⟩

lemma tree_step (ω : List (Fin 2) → BoxMark d) (s : Exploration d × List (List (Fin 2)))
    (h : Tree s) : Tree (boxStepL ω s) := by
  obtain ⟨⟨done, q⟩, l⟩ := s
  rcases q with _ | ⟨⟨w, x⟩, rest⟩
  · exact h
  obtain ⟨hl, hq, hfresh, hpar⟩ := h
  dsimp only at hl hq hfresh hpar
  rw [List.map_cons, List.nodup_cons] at hq
  have hw : w ∉ done.map Visit.addr := hfresh w (by simp)
  obtain ⟨f, hf⟩ := boxStepL_form done w x rest l
  rw [hf ω]
  generalize f (ω w).1 = old
  set children := (List.range (1 + old.toNat - (ω w).2.1.toNat)).map
    fun i => w ++ [Fin.ofNat 2 i] with hch
  have hnd : children.Nodup :=
    Open.children_nodup (w := w) (by have := Bool.toNat_le old; omega)
  have hkid : ∀ a ∈ children, a ≠ [] ∧ a.dropLast = w := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    simp
  have hnew : ∀ a ∈ children, a ∉ rest.map Prod.fst ∧ a ∉ l ∧ a ∉ done.map Visit.addr ∧ a ≠ w := by
    intro a ha
    obtain ⟨h0, h1⟩ := hkid a ha
    refine ⟨fun hc => hw ?_, fun hc => hw ?_, fun hc => hw ?_, fun hc => ?_⟩
    · rw [← h1]; exact hpar a (Or.inl (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hc)) h0
    · rw [← h1]; exact hpar a (Or.inr (Or.inl hc)) h0
    · rw [← h1]; exact hpar a (Or.inr (Or.inr hc)) h0
    · obtain ⟨i, -, hi⟩ := List.mem_map.1 ha
      have := congrArg List.length (hi.trans hc)
      simp at this
  have hfst : ∀ k : List (List (Fin 2)), (k.map fun a => (a, x + (ω a).2.2.2)).map Prod.fst = k := by
    intro k
    rw [List.map_map]
    exact List.map_id k
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hl.append (hnd.filter _) fun a ha hb => (hnew a (List.mem_of_mem_filter hb)).2.1 ha
  · dsimp only
    rw [List.map_append, hfst]
    exact hq.2.append (hnd.filter _) fun a ha hb => (hnew a (List.mem_of_mem_filter hb)).1 ha
  · intro a ha hd
    dsimp only at ha hd
    rw [List.map_append, hfst, List.mem_append] at ha
    rw [List.map_cons, List.mem_cons] at hd
    rcases ha with ha | ha
    · rcases hd with rfl | hd
      · exact hq.1 ha
      · exact hfresh a (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ha) hd
    · have hk := hnew a (List.mem_of_mem_filter ha)
      rcases hd with hd | hd
      · exact hk.2.2.2 hd
      · exact hk.2.2.1 hd
  · intro a ha h0
    dsimp only at ha ⊢
    rw [List.map_append, hfst, List.mem_append, List.mem_append, List.map_cons,
      List.mem_cons] at ha
    rw [List.map_cons]
    have old_par : (a ∈ ((w, x) :: rest).map Prod.fst ∨ a ∈ l ∨ a ∈ done.map Visit.addr) →
        a.dropLast ∈ w :: done.map Visit.addr :=
      fun h => List.mem_cons_of_mem _ (hpar a h h0)
    have kid_par : a ∈ children → a.dropLast ∈ w :: done.map Visit.addr :=
      fun h => by rw [(hkid a h).2]; exact List.mem_cons_self ..
    rcases ha with (ha | ha) | (ha | ha) | ha | ha
    · exact old_par (Or.inl (by rw [List.map_cons]; exact List.mem_cons_of_mem _ ha))
    · exact kid_par (List.mem_of_mem_filter ha)
    · exact old_par (Or.inr (Or.inl ha))
    · exact kid_par (List.mem_of_mem_filter ha)
    · exact old_par (Or.inl (by rw [ha, List.map_cons]; exact List.mem_cons_self ..))
    · exact old_par (Or.inr (Or.inr ha))

lemma boxStep_boxStepL (ω : List (Fin 2) → BoxMark d) (s : Exploration d × List (List (Fin 2))) :
    boxStep ω (s.1, s.2.length) = ((boxStepL ω s).1, (boxStepL ω s).2.length) := by
  obtain ⟨⟨done, q⟩, l⟩ := s
  rcases q with _ | ⟨⟨w, x⟩, rest⟩
  · rfl
  simp only [boxStep, boxStepL, List.length_append]
  rfl

theorem boxStepL_spec (ω : List (Fin 2) → BoxMark d) (n : ℕ) :
    let G := (boxStepL ω)^[n] (([], [([], (0 : Site d))]), [])
    (boxStep ω)^[n] (([], [([], 0)]), 0) = (G.1, G.2.length) ∧ G.2.Nodup := by
  have key : (boxStep ω)^[n] (([], [([], 0)]), 0)
        = (((boxStepL ω)^[n] (([], [([], (0 : Site d))]), [])).1,
            ((boxStepL ω)^[n] (([], [([], (0 : Site d))]), [])).2.length)
      ∧ Tree ((boxStepL ω)^[n] (([], [([], (0 : Site d))]), [])) := by
    induction n with
    | zero =>
      refine ⟨rfl, List.nodup_nil, List.nodup_singleton _, ?_, ?_⟩
      · simp
      · intro a ha h0
        simp at ha
        exact absurd ha h0
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨boxStep_boxStepL ω _, tree_step ω _ ih.2⟩
  exact ⟨key.1, key.2.1⟩

/-! ## Measurability -/

/-- One step reads the marks at three addresses at most. -/
lemma boxStepL_congr (ω ω' : List (Fin 2) → BoxMark d) (done : List (Visit d)) (w : List (Fin 2))
    (x : Site d) (rest : List (List (Fin 2) × Site d)) (l : List (List (Fin 2)))
    (h : ω w = ω' w) (h0 : ω (w ++ [0]) = ω' (w ++ [0])) (h1 : ω (w ++ [1]) = ω' (w ++ [1])) :
    boxStepL ω ((done, (w, x) :: rest), l) = boxStepL ω' ((done, (w, x) :: rest), l) := by
  have hc : ∀ n, ∀ a ∈ (List.range n).map fun i => w ++ [Fin.ofNat 2 i], ω a = ω' a := by
    intro n a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain hi | hi : Fin.ofNat 2 i = 0 ∨ Fin.ofNat 2 i = 1 := by omega
    · rw [hi]; exact h0
    · rw [hi]; exact h1
  obtain ⟨f, hf⟩ := boxStepL_form done w x rest l
  rw [hf ω, hf ω', h]
  generalize f (ω' w).1 = old
  have hk := hc (1 + old.toNat - (ω' w).2.1.toNat)
  refine Prod.ext (Prod.ext rfl (congrArg (rest ++ ·) ?_)) (congrArg (l ++ ·) ?_)
  · rw [List.filter_congr fun a ha => by rw [hk a ha]]
    exact List.map_congr_left fun a ha => by rw [hk a (List.mem_of_mem_filter ha)]
  · exact List.filter_congr fun a ha => by rw [hk a ha]

lemma measurableSet_boxStepL_one (τ σ : Exploration d × List (List (Fin 2))) :
    MeasurableSet {ω : List (Fin 2) → BoxMark d | boxStepL ω τ = σ} := by
  obtain ⟨⟨done, q⟩, l⟩ := τ
  rcases q with _ | ⟨⟨w, x⟩, rest⟩
  · exact MeasurableSet.const (((done, []), l) = σ)
  set t : (List (Fin 2) → BoxMark d) → BoxMark d × BoxMark d × BoxMark d :=
    fun ω => (ω w, ω (w ++ [0]), ω (w ++ [1])) with ht
  have hm : Measurable t := by fun_prop
  have : {ω | boxStepL ω ((done, (w, x) :: rest), l) = σ}
      = t ⁻¹' (t '' {ω | boxStepL ω ((done, (w, x) :: rest), l) = σ}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', h', he⟩
    simp only [ht, Prod.mk.injEq] at he
    exact (boxStepL_congr ω' ω done w x rest l he.1 he.2.1 he.2.2).symm.trans h'
  rw [this]
  exact hm (Set.to_countable _).measurableSet

theorem measurableSet_boxStepL (n : ℕ) (σ : Exploration d × List (List (Fin 2))) :
    MeasurableSet {ω : List (Fin 2) → BoxMark d |
      (boxStepL ω)^[n] (([], [([], (0 : Site d))]), []) = σ} := by
  induction n generalizing σ with
  | zero => exact MeasurableSet.const ((([], [([], (0 : Site d))]), []) = σ)
  | succ n ih =>
    have : {ω : List (Fin 2) → BoxMark d |
          (boxStepL ω)^[n + 1] (([], [([], (0 : Site d))]), []) = σ}
        = ⋃ τ, {ω | (boxStepL ω)^[n] (([], [([], (0 : Site d))]), []) = τ}
            ∩ {ω | boxStepL ω τ = σ} := by
      ext ω
      simp [Function.iterate_succ_apply']
    rw [this]
    exact MeasurableSet.iUnion fun τ => (ih τ).inter (measurableSet_boxStepL_one τ σ)

theorem measurableSet_boxOpen (d k : ℕ) (α : ℝ) : MeasurableSet (boxOpen d k α) := by
  have : boxOpen d k α
      = ⋃ σ ∈ {σ : Exploration d × List (List (Fin 2)) |
            seedL d k α ≤ σ.1.1.length ∧ seedEmit d k α ≤ σ.2.length},
          {ω | (boxStepL ω)^[seedL d k α] (([], [([], (0 : Site d))]), []) = σ} := by
    ext ω
    have h := (boxStepL_spec ω (seedL d k α)).1
    simp only [boxOpen, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, exists_eq_right', h]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ => measurableSet_boxStepL _ σ

/-! ## Independent values taken at listed addresses -/

theorem pick_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (P : Measure X) [IsProbabilityMeasure P]
    (good : Ω → Bool) (hg : Measurable good) (L : Ω → List (List (Fin 2)))
    (hL : ∀ l, MeasurableSet {ω | L ω = l}) (hn : ∀ ω, (L ω).Nodup) (m : ℕ)
    (hm : ∀ ω, good ω = true → m ≤ (L ω).length) :
    ((ν.prod (Measure.infinitePi fun _ : List (Fin 2) => P)).prod
        (Measure.infinitePi fun _ : ℕ => P)).map
      (fun q => (good q.1.1, fun n =>
        if good q.1.1 = true ∧ n < m then q.1.2 ((L q.1.1).getD n []) else q.2 n))
      = (ν.map good).prod (Measure.infinitePi fun _ : ℕ => P) := by
  set A := Measure.infinitePi fun _ : List (Fin 2) => P with hA
  set B := Measure.infinitePi fun _ : ℕ => P with hB
  set Ψ : Ω × ((List (Fin 2) → X) × (ℕ → X)) → Bool × (ℕ → X) := fun p =>
    (good p.1, fun n => if good p.1 = true ∧ n < m then p.2.1 ((L p.1).getD n []) else p.2.2 n)
    with hΨ
  have hJ : ∀ n, Measurable fun p : Ω × ((List (Fin 2) → X) × (ℕ → X)) =>
      p.2.1 ((L p.1).getD n []) := by
    intro n s hs
    have : (fun p : Ω × ((List (Fin 2) → X) × (ℕ → X)) => p.2.1 ((L p.1).getD n [])) ⁻¹' s
        = ⋃ l, (Prod.fst ⁻¹' (⋃ l' ∈ {l' : List (List (Fin 2)) | l'.getD n [] = l},
              {ω | L ω = l'})) ∩ {p | p.2.1 l ∈ s} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        exists_prop, exists_eq_right']
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨l, h1, h2⟩ => h1 ▸ h2⟩
    rw [this]
    refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ ?_
    · exact measurable_fst (MeasurableSet.biUnion (Set.to_countable _) fun l' _ => hL l')
    · exact ((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)) hs
  have hΨm : Measurable Ψ := by
    refine (hg.comp measurable_fst).prodMk (Measurable.of_eval fun n => ?_)
    refine Measurable.ite ?_ (hJ n) ((measurable_pi_apply n).comp
      (measurable_snd.comp measurable_snd))
    exact ((hg.comp measurable_fst) (measurableSet_singleton true)).inter (MeasurableSet.const _)
  have hassoc := measurePreserving_prodAssoc ν A B
  have hcomp : (fun q : (Ω × (List (Fin 2) → X)) × (ℕ → X) => (good q.1.1, fun n =>
        if good q.1.1 = true ∧ n < m then q.1.2 ((L q.1.1).getD n []) else q.2 n))
      = Ψ ∘ MeasurableEquiv.prodAssoc := rfl
  rw [hcomp, ← Measure.map_map hΨm MeasurableEquiv.prodAssoc.measurable, hassoc.map_eq]
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply hΨm (hs.prod ht), Measure.map_apply hg hs,
    Measure.prod_apply (hΨm (hs.prod ht))]
  have hsec : ∀ ω, (A.prod B) (Prod.mk ω ⁻¹' (Ψ ⁻¹' s ×ˢ t))
      = (good ⁻¹' s).indicator (fun _ => B t) ω := by
    intro ω
    set e : ℕ → List (Fin 2) ⊕ ℕ := fun n =>
      if good ω = true ∧ n < m then .inl ((L ω).getD n []) else .inr n with he
    have einj : Function.Injective e := by
      intro a b hab
      simp only [he] at hab
      split_ifs at hab with ha hb hb
      · have h1 : a < (L ω).length := lt_of_lt_of_le ha.2 (hm ω ha.1)
        have h2 : b < (L ω).length := lt_of_lt_of_le hb.2 (hm ω hb.1)
        rw [Sum.inl.injEq, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hab
        exact (hn ω).getElem_inj_iff.1 hab
      · exact Sum.inr.inj hab
    set R : (List (Fin 2) → X) × (ℕ → X) → ℕ → X := fun p n => Sum.elim p.1 p.2 (e n) with hR
    have hRm : Measurable R := by
      refine Measurable.of_eval fun n => ?_
      simp only [hR]
      cases e n with
      | inl l => exact (measurable_pi_apply l).comp measurable_fst
      | inr j => exact (measurable_pi_apply j).comp measurable_snd
    have hlaw : (A.prod B).map R = B := by
      have hsum := Short.LevelOne.infinitePi_sum (X := fun _ : List (Fin 2) ⊕ ℕ => X) fun _ => P
      have h1 : R = (fun f n => f (e n)) ∘
          (MeasurableEquiv.sumPiEquivProdPi fun _ : List (Fin 2) ⊕ ℕ => X).symm := by
        funext p n
        simp only [hR, Function.comp_apply]
        cases e n <;> rfl
      rw [h1, ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hA, hB, hsum]
      exact ArwLongrange.LawOrder.map_comp_injective P einj
    have hΨR : ∀ p, Ψ (ω, p) = (good ω, R p) := by
      intro p
      refine Prod.ext rfl (funext fun n => ?_)
      simp only [hΨ, hR, he]
      split_ifs <;> rfl
    by_cases h : good ω ∈ s
    · have : Prod.mk ω ⁻¹' (Ψ ⁻¹' s ×ˢ t) = R ⁻¹' t := by
        ext p
        simp [hΨR, h]
      rw [this, ← Measure.map_apply hRm ht, hlaw,
        Set.indicator_of_mem (show ω ∈ good ⁻¹' s from h)]
    · have : Prod.mk ω ⁻¹' (Ψ ⁻¹' s ×ˢ t) = ∅ := by
        ext p
        simp [hΨR, h]
      rw [this, measure_empty, Set.indicator_of_notMem (show ω ∉ good ⁻¹' s from h)]
  rw [lintegral_congr hsec, lintegral_indicator_const (hg hs), mul_comm]

end ArwLongrange.StageB.BoxRead
