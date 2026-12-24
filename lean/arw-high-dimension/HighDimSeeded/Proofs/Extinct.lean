/-
A branching tree which reaches the weight `M` dies with probability at most that of the
independent extinction of `M / B` subtrees.  The bound is proved for a finite forest of
independent trees, by induction on the number of generations before the weight is reached:
either the roots already carry the weight `M`, or every tree splits at its root.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.Shared.GWTree

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

namespace GWExtinct

open GWTree

/-- The trees of type `t` with an empty generation. -/
def dies {S : Type} (t : S) : Set (ℕ → S → Off S) :=
  {ξ | ∃ n, genSum t ξ (fun _ => 1) n = 0}

theorem measurable_genSum {S : Type} [Finite S] (t : S) (f : S → ℝ) (n : ℕ) :
    Measurable fun ξ : ℕ → S → Off S => genSum t ξ f n :=
  Finset.measurable_sum _ fun k _ => measurable_gwType_comp t k fun o => o.elim 0 f

theorem measurableSet_dies {S : Type} [Finite S] (t : S) : MeasurableSet (dies t) := by
  have h : dies t = ⋃ n, {ξ : ℕ → S → Off S | genSum t ξ (fun _ => 1) n = 0} := by
    ext ξ
    simp [dies]
  rw [h]
  exact .iUnion fun n => measurable_genSum t _ n (measurableSet_singleton 0)

theorem genSum_zero {S : Type} (t : S) (ξ : ℕ → S → Off S) (f : S → ℝ) :
    genSum t ξ f 0 = f t := by
  have h : genSet 0 = {0} := rfl
  simp [genSum, h, gwType_zero]

/-- A generation of the tree is made of one generation of each of the two subtrees of the root. -/
theorem genSum_succ {S : Type} (t : S) (ξ : ℕ → S → Off S) (f : S → ℝ) (n : ℕ) :
    genSum t ξ f (n + 1) =
      (ξ 0 t).1.elim 0 (fun s => genSum s (fun i => ξ (subIx 0 i)) f n) +
        (ξ 0 t).2.elim 0 (fun s => genSum s (fun i => ξ (subIx 1 i)) f n) := by
  have hdis : Disjoint ((genSet n).image (subIx 0)) ((genSet n).image (subIx 1)) := by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro k ⟨a, _, rfl⟩ ⟨b, _, h⟩
    exact subIx_ne a b h.symm
  have hsub : ∀ w, w < 2 → (∑ j ∈ genSet n, (gwType t ξ (subIx w j)).elim 0 f) =
      (childOf w (ξ 0 t)).elim 0 (fun s => genSum s (fun i => ξ (subIx w i)) f n) := by
    intro w hw
    simp only [gwType_subIx t ξ w hw]
    cases childOf w (ξ 0 t) with
    | none => simp
    | some s => rfl
  have h : genSum t ξ f (n + 1) =
      (∑ j ∈ genSet n, (gwType t ξ (subIx 0 j)).elim 0 f) +
        ∑ j ∈ genSet n, (gwType t ξ (subIx 1 j)).elim 0 f := by
    unfold genSum
    rw [genSet_succ, Finset.sum_union hdis,
      Finset.sum_image (subIx_inj 0 (by omega)).injOn,
      Finset.sum_image (subIx_inj 1 (by omega)).injOn]
  rw [h, hsub 0 (by omega), hsub 1 (by omega)]
  rfl

theorem genSum_one_nonneg {S : Type} (t : S) (ξ : ℕ → S → Off S) (n : ℕ) :
    0 ≤ genSum t ξ (fun _ => 1) n :=
  Finset.sum_nonneg fun k _ => by cases gwType t ξ k <;> simp

/-- A tree which dies has two subtrees which die. -/
theorem dies_child {S : Type} (t : S) (ξ : ℕ → S → Off S) (h : ξ ∈ dies t) :
    (∀ s, (ξ 0 t).1 = some s → (fun i => ξ (subIx 0 i)) ∈ dies s) ∧
      ∀ s, (ξ 0 t).2 = some s → (fun i => ξ (subIx 1 i)) ∈ dies s := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
    rw [genSum_zero] at hn
    exact absurd hn one_ne_zero
  | succ n =>
    rw [genSum_succ] at hn
    have key : ∀ (o : Option S) (η : ℕ → S → Off S),
        0 ≤ o.elim 0 (fun s => genSum s η (fun _ => 1) n) := by
      rintro (_ | s) η
      · simp
      · exact genSum_one_nonneg s η n
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (key _ _) (key _ _)).1 hn
    constructor
    · intro s hs
      rw [hs] at h1
      exact ⟨n, h1⟩
    · intro s hs
      rw [hs] at h2
      exact ⟨n, h2⟩

/-- The weight of the generation `n` of a forest. -/
noncomputable def weight {S ι : Type} [Fintype ι] (W : S → ℝ) (T : ι → Option S)
    (ξ : ι → ℕ → S → Off S) (n : ℕ) : ℝ :=
  ∑ i, (T i).elim 0 fun t => genSum t (ξ i) W n

/-- The forests which reach the weight `M` before the generation `N` and of which every tree
dies. -/
def bad {S ι : Type} [Fintype ι] (W : S → ℝ) (M : ℝ) (T : ι → Option S) (N : ℕ) :
    Set (ι → ℕ → S → Off S) :=
  {ξ | (∃ j < N, M ≤ weight W T ξ j) ∧ ∀ i t, T i = some t → ξ i ∈ dies t}

theorem measurableSet_bad {S ι : Type} [Finite S] [Fintype ι] (W : S → ℝ) (M : ℝ)
    (T : ι → Option S) (N : ℕ) : MeasurableSet (bad W M T N) := by
  have hw : ∀ j, Measurable fun ξ : ι → ℕ → S → Off S => weight W T ξ j := by
    intro j
    refine Finset.measurable_sum _ fun i _ => ?_
    cases T i with
    | none => exact measurable_const
    | some t => exact (measurable_genSum t W j).comp (measurable_pi_apply i)
  have h : bad W M T N = (⋃ j ∈ Set.Iio N, {ξ | M ≤ weight W T ξ j}) ∩
      ⋂ i, ⋂ t, ⋂ (_ : T i = some t), (fun ξ => ξ i) ⁻¹' dies t := by
    ext ξ
    simp [bad]
  rw [h]
  refine MeasurableSet.inter (.biUnion (Set.to_countable _) fun j _ => ?_)
    (.iInter fun i => .iInter fun t => .iInter fun _ => ?_)
  · exact measurableSet_le measurable_const (hw j)
  · exact measurable_pi_apply i (measurableSet_dies t)

/-- The forest of the children: the tree `inl i` is the first child of the tree `i` and the tree
`inr i` the second one. -/
def childForest {S ι : Type} (T : ι → Option S) (a : ι → S → Off S) : ι ⊕ ι → Option S :=
  Sum.elim (fun i => (T i).bind fun t => (a i t).1) (fun i => (T i).bind fun t => (a i t).2)

/-- Gluing the roots and the children of a forest. -/
noncomputable def glueForest {S ι : Type}
    (p : (ι → S → Off S) × (ι ⊕ ι → ℕ → S → Off S)) : ι → ℕ → S → Off S :=
  fun i => glue (p.1 i, p.2 (Sum.inl i), p.2 (Sum.inr i))

/-- Independent roots and independent children glue into independent trees. -/
theorem measurePreserving_glueForest {S ι : Type} [Fintype ι] (μ : Measure (S → Off S))
    [IsProbabilityMeasure μ] :
    MeasurePreserving (glueForest (S := S) (ι := ι))
      ((Measure.pi fun _ : ι => μ).prod
        (Measure.pi fun _ : ι ⊕ ι => Measure.infinitePi fun _ : ℕ => μ))
      (Measure.pi fun _ : ι => Measure.infinitePi fun _ : ℕ => μ) := by
  set P : Measure (ℕ → S → Off S) := Measure.infinitePi fun _ : ℕ => μ with hP
  have h1 := (MeasurePreserving.id (Measure.pi fun _ : ι => μ)).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ ι => P))
  have h2 := (MeasurePreserving.id (Measure.pi fun _ : ι => μ)).prod
    (measurePreserving_arrowProdEquivProdArrow (ℕ → S → Off S) (ℕ → S → Off S) ι
      (fun _ => P) (fun _ => P)).symm
  have h3 := (measurePreserving_arrowProdEquivProdArrow (S → Off S)
    ((ℕ → S → Off S) × (ℕ → S → Off S)) ι (fun _ => μ) (fun _ => P.prod P)).symm
  have h4 : MeasurePreserving (glue (S := S)) (μ.prod (P.prod P)) P :=
    ⟨measurable_glue, map_glue μ⟩
  have h5 := measurePreserving_pi (fun _ : ι => μ.prod (P.prod P)) (fun _ : ι => P) fun _ => h4
  exact h5.comp (h3.comp (h2.comp h1))

theorem weight_glueForest {S ι : Type} [Fintype ι] (W : S → ℝ) (T : ι → Option S)
    (p : (ι → S → Off S) × (ι ⊕ ι → ℕ → S → Off S)) (n : ℕ) :
    weight W T (glueForest p) (n + 1) = weight W (childForest T p.1) p.2 n := by
  unfold weight
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [childForest, Sum.elim_inl, Sum.elim_inr]
  cases T i with
  | none => simp
  | some t =>
    simp only [Option.elim_some, Option.bind_some, glueForest, genSum_succ, glue_zero, glue_left,
      glue_right]

/-- A forest whose roots are too light and which is bad has a bad forest of children. -/
theorem bad_glueForest {S ι : Type} [Fintype ι] (W : S → ℝ) (M : ℝ) (T : ι → Option S) (N : ℕ)
    (p : (ι → S → Off S) × (ι ⊕ ι → ℕ → S → Off S)) (h0 : ¬M ≤ ∑ i, (T i).elim 0 W)
    (h : glueForest p ∈ bad W M T (N + 1)) : p.2 ∈ bad W M (childForest T p.1) N := by
  obtain ⟨⟨j, hj, hM⟩, hd⟩ := h
  refine ⟨?_, ?_⟩
  · cases j with
    | zero =>
      refine absurd (hM.trans_eq ?_) h0
      refine Finset.sum_congr rfl fun i _ => ?_
      cases T i with
      | none => rfl
      | some t => exact genSum_zero t _ W
    | succ j => exact ⟨j, by omega, hM.trans_eq (weight_glueForest W T p j)⟩
  · have key : ∀ i t, T i = some t →
        (∀ s, (p.1 i t).1 = some s → p.2 (Sum.inl i) ∈ dies s) ∧
          ∀ s, (p.1 i t).2 = some s → p.2 (Sum.inr i) ∈ dies s := by
      intro i t ht
      have := dies_child t _ (hd i t ht)
      simpa only [glueForest, glue_zero, glue_left, glue_right] using this
    rintro (i | i) s hs
    · simp only [childForest, Sum.elim_inl] at hs
      obtain ⟨t, ht, hs'⟩ := Option.bind_eq_some_iff.1 hs
      exact (key i t ht).1 s hs'
    · simp only [childForest, Sum.elim_inr] at hs
      obtain ⟨t, ht, hs'⟩ := Option.bind_eq_some_iff.1 hs
      exact (key i t ht).2 s hs'

/-- The bound for a finite forest of independent trees. -/
theorem measure_bad_le {S : Type} [Finite S] (μ : Measure (S → Off S)) [IsProbabilityMeasure μ]
    (W : S → ℝ) (B M : ℝ) (r : ℝ≥0∞) (hB : 0 < B) (hr : r ≤ 1) (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hd : ∀ t, 0 < W t → (Measure.infinitePi fun _ : ℕ => μ) (dies t) ≤ r)
    (N : ℕ) (ι : Type) [Fintype ι] (T : ι → Option S) :
    (Measure.pi fun _ : ι => Measure.infinitePi fun _ : ℕ => μ) (bad W M T N)
      ≤ r ^ ⌈M / B⌉₊ := by
  classical
  set P : Measure (ℕ → S → Off S) := Measure.infinitePi fun _ : ℕ => μ with hP
  induction N generalizing ι with
  | zero =>
    have h : bad W M T 0 = ∅ := by
      ext ξ
      simp [bad]
    simp [h]
  | succ N ih =>
    by_cases h0 : M ≤ ∑ i, (T i).elim 0 W
    · set D : ι → Set (ℕ → S → Off S) := fun i => {η | ∀ t, T i = some t → η ∈ dies t} with hD
      set heavy : Finset ι := Finset.univ.filter fun i => 0 < (T i).elim 0 W with hheavy
      have hsub : bad W M T (N + 1) ⊆ Set.univ.pi D := fun ξ hξ i _ => hξ.2 i
      have hle : ∀ i, P (D i) ≤ if i ∈ heavy then r else 1 := by
        intro i
        split_ifs with hi
        · rw [hheavy, Finset.mem_filter] at hi
          cases hT : T i with
          | none =>
            rw [hT] at hi
            exact absurd hi.2 (lt_irrefl 0)
          | some t =>
            rw [hT] at hi
            refine le_trans (measure_mono ?_) (hd t hi.2)
            exact fun η hη => hη t hT
        · exact prob_le_one
      have hcard : ⌈M / B⌉₊ ≤ heavy.card := by
        rw [Nat.ceil_le, div_le_iff₀ hB]
        refine h0.trans ?_
        have h1 : ∀ i, (T i).elim 0 W ≤ if i ∈ heavy then B else 0 := by
          intro i
          split_ifs with hi
          · cases T i with
            | none => exact hB.le
            | some t => exact (hW t).2
          · rw [hheavy, Finset.mem_filter] at hi
            exact not_lt.1 fun h => hi ⟨Finset.mem_univ i, h⟩
        refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      calc (Measure.pi fun _ : ι => P) (bad W M T (N + 1))
          ≤ (Measure.pi fun _ : ι => P) (Set.univ.pi D) := measure_mono hsub
        _ = ∏ i, P (D i) := Measure.pi_pi _ _
        _ ≤ ∏ i, if i ∈ heavy then r else 1 := Finset.prod_le_prod fun i _ => hle i
        _ = r ^ heavy.card := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        _ ≤ r ^ ⌈M / B⌉₊ := pow_le_pow_of_le_one zero_le hr hcard
    · have hmp := measurePreserving_glueForest (ι := ι) μ
      rw [← hP] at hmp
      rw [← hmp.measure_preimage (measurableSet_bad W M T (N + 1)).nullMeasurableSet,
        Measure.prod_apply (hmp.measurable (measurableSet_bad W M T (N + 1)))]
      refine (lintegral_mono fun a => ?_).trans_eq
        (show ∫⁻ _ : ι → S → Off S, r ^ ⌈M / B⌉₊ ∂(Measure.pi fun _ : ι => μ) = _ by
          rw [lintegral_const, measure_univ, mul_one])
      refine (measure_mono fun η hη => ?_).trans (ih (ι ⊕ ι) (childForest T a))
      exact bad_glueForest W M T N (a, η) h0 hη

end GWExtinct

open GWTree GWExtinct

theorem ExtinctStmt_holds : ExtinctStmt := by
  intro S _ _ off W t₀ B M q hoff hB _hq0 hq1 hW hsurv
  have : ∀ s, IsProbabilityMeasure (offOne off s) := isProb_offOne hoff
  set μ : Measure (S → Off S) := Measure.pi (offOne off) with hμ
  set P : Measure (ℕ → S → Off S) := Measure.infinitePi fun _ : ℕ => μ with hP
  have hlaw : gwLaw off = P := rfl
  rw [hlaw] at hsurv ⊢
  have hr : ENNReal.ofReal (1 - q) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    linarith
  have hd : ∀ t, 0 < W t → P (dies t) ≤ ENNReal.ofReal (1 - q) := by
    intro t ht
    have h : {ξ : ℕ → S → Off S | ∀ n, 0 < genSum t ξ (fun _ => 1) n} = (dies t)ᶜ := by
      ext ξ
      simp only [dies, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists]
      exact forall_congr' fun n => (genSum_one_nonneg t ξ n).lt_iff_ne'
    have h1 := hsurv t ht
    rw [h, probReal_compl_eq_one_sub (measurableSet_dies t)] at h1
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set T : Unit → Option S := fun _ => some t₀ with hT
  have hN : ∀ N, (Measure.pi fun _ : Unit => P) (bad W M T N)
      ≤ ENNReal.ofReal (1 - q) ^ ⌈M / B⌉₊ := fun N =>
    measure_bad_le μ W B M _ hB hr hW hd N Unit T
  have hmono : Monotone (bad W M T) := fun a b hab ξ hξ => by
    obtain ⟨⟨j, hj, hM⟩, h⟩ := hξ
    exact ⟨⟨j, lt_of_lt_of_le hj hab, hM⟩, h⟩
  have hU : (Measure.pi fun _ : Unit => P) (⋃ N, bad W M T N)
      ≤ ENNReal.ofReal (1 - q) ^ ⌈M / B⌉₊ := by
    rw [hmono.measure_iUnion]
    exact iSup_le hN
  have hpre : (fun ξ : Unit → ℕ → S → Off S => ξ ()) ⁻¹'
      {ξ | (∃ j, M ≤ genSum t₀ ξ W j) ∧ ∃ n, genSum t₀ ξ (fun _ => 1) n = 0}
        ⊆ ⋃ N, bad W M T N := by
    rintro ξ ⟨⟨j, hj⟩, hdie⟩
    refine Set.mem_iUnion.2 ⟨j + 1, ⟨j, Nat.lt_succ_self j, ?_⟩, fun i t ht => ?_⟩
    · simpa [weight, hT] using hj
    · obtain rfl : t₀ = t := Option.some.inj ht
      exact hdie
  have hm : MeasurableSet
      {ξ : ℕ → S → Off S |
        (∃ j, M ≤ genSum t₀ ξ W j) ∧ ∃ n, genSum t₀ ξ (fun _ => 1) n = 0} := by
    refine MeasurableSet.inter ?_ (measurableSet_dies t₀)
    have h := MeasurableSet.iUnion fun j : ℕ =>
      measurableSet_le (measurable_const (a := M)) (measurable_genSum t₀ W j)
    rwa [← Set.ofPred_exists] at h
  have hev := measurePreserving_eval (fun _ : Unit => P) ()
  have hfin : P {ξ | (∃ j, M ≤ genSum t₀ ξ W j) ∧ ∃ n, genSum t₀ ξ (fun _ => 1) n = 0}
      ≤ ENNReal.ofReal (1 - q) ^ ⌈M / B⌉₊ := by
    rw [← hev.measure_preimage hm.nullMeasurableSet]
    exact (measure_mono hpre).trans hU
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.2 hq1)] at h

end ArwHighDim.Seeded

#print axioms ArwHighDim.Seeded.ExtinctStmt_holds
