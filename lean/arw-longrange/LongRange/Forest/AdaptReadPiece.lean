/- Reading independent variables of one law at places chosen from the earlier values. -/
import LongRange.StageBFarCut
import LongRange.PotentialPiece

open MeasureTheory
open scoped ENNReal

namespace ArwLongrange
namespace Forest
namespace AdaptRead

variable {ι κ V : Type} [Inhabited V] (f : (n : ℕ) → (Fin n → V) → Option (ι × κ)) (c : κ → V)

/-- No place and no address is named twice. -/
def Once : Prop := ∀ (v : ℕ → V) (n n' : ℕ) (q q' : ι × κ), n ≠ n' →
  f n (fun j => v j.val) = some q → f n' (fun j => v j.val) = some q' → q.1 ≠ q'.1 ∧ q.2 ≠ q'.2

theorem readVal_eq (ξ : ι → V) (n : ℕ) :
    readVal f ξ n = (f n fun i => readVal f ξ i.val).elim default fun q => ξ q.1 := by
  rw [readVal]

open Classical in
/-- The values still allowed at the address `k` after the steps in `P` of the sequence `v`. -/
noncomputable def allowed (v : ℕ → V) (P : ℕ → Prop) (k : κ) : Set V :=
  if ∃ m, P m ∧ ∃ i, f m (fun j => v j.val) = some (i, k) then
    if ∀ m, P m → ∀ i, f m (fun j => v j.val) = some (i, k) → v m = c k then Set.univ else ∅
  else {c k}

/-- The values of a list, as a sequence. -/
def seq (s : List V) (n : ℕ) : V := s.getD n default

/-- The place and address named after the values `s`. -/
def named (s : List V) : Option (ι × κ) := f s.length fun j => seq s j.val

/-- The coordinate read after the values `s`: a filler one at a step which names nothing. -/
def coord (s : List V) : ι ⊕ ℕ := (named f s).elim (Sum.inr s.length) fun q => Sum.inl q.1

theorem named_congr (s t : List V) (m : ℕ) (h : ∀ j < m, seq s j = seq t j) :
    f m (fun j => seq s j.val) = f m (fun j => seq t j.val) :=
  congrArg (f m) (funext fun j => h j.val j.isLt)

theorem seq_append (s : List V) (y : V) {j : ℕ} (hj : j < s.length) :
    seq (s ++ [y]) j = seq s j := by
  simp [seq, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem seq_append_last (s : List V) (y : V) : seq (s ++ [y]) s.length = y := by
  simp [seq, List.getD_eq_getElem?_getD]

theorem coord_take (s : List V) {m : ℕ} (hm : m < s.length) :
    coord f (s.take m) = (f m fun j => seq s j.val).elim (Sum.inr m) fun q => Sum.inl q.1 := by
  have hl : (s.take m).length = m := by simp; omega
  have h : named f (s.take m) = f m fun j => seq s j.val := by
    unfold named
    rw [hl]
    exact named_congr f _ _ m fun j hj => by
      simp [seq, List.getD_eq_getElem?_getD, hj]
  simp only [coord, h, hl]

theorem coord_notMem (hf : Once f) (s : List V) {m : ℕ} (hm : m < s.length) :
    coord f (s.take m) ≠ coord f s := by
  rw [coord_take f s hm, coord]
  cases h : named f s with
  | none =>
    cases f m fun j => seq s j.val with
    | none => simpa using hm.ne
    | some q => simp
  | some q =>
    cases h' : f m fun j => seq s j.val with
    | none => simp
    | some q' => simpa using (hf (seq s) m s.length q' q hm.ne h' h).1

open Classical in
theorem coords_append (s : List V) (y : V) :
    (Finset.range (s ++ [y]).length).image (fun m => coord f ((s ++ [y]).take m))
      = insert (coord f s) ((Finset.range s.length).image fun m => coord f (s.take m)) := by
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.image_insert]
  congr 1
  · rw [List.take_left' rfl]
  · refine Finset.image_congr fun m hm => ?_
    simp only [List.take_append_of_le_length (Finset.mem_range.1 hm).le]

/-- A new value changes the allowed set only at the address named. -/
theorem allowed_append_of_ne (s : List V) (y : V) (k : κ) (hk : ∀ i, named f s ≠ some (i, k)) :
    allowed f c (seq (s ++ [y])) (· < (s ++ [y]).length) k
      = allowed f c (seq s) (· < s.length) k := by
  have h1 : ∀ m ≤ s.length, (f m fun j => seq (s ++ [y]) j.val) = f m fun j => seq s j.val :=
    fun m hm => named_congr f _ _ m fun j hj => seq_append s y (hj.trans_le hm)
  have h2 : ∀ m i, (m < (s ++ [y]).length ∧ (f m fun j => seq (s ++ [y]) j.val) = some (i, k))
      ↔ (m < s.length ∧ (f m fun j => seq s j.val) = some (i, k)) := by
    intro m i
    rw [List.length_append, List.length_singleton]
    constructor
    · rintro ⟨hm, h⟩
      rw [h1 m (by omega)] at h
      refine ⟨lt_of_le_of_ne (by omega) fun e => ?_, h⟩
      subst e
      exact hk i h
    · rintro ⟨hm, h⟩
      exact ⟨by omega, by rw [h1 m hm.le]; exact h⟩
  have e1 : (∃ m, m < (s ++ [y]).length ∧ ∃ i, (f m fun j => seq (s ++ [y]) j.val) = some (i, k))
      = (∃ m, m < s.length ∧ ∃ i, (f m fun j => seq s j.val) = some (i, k)) :=
    propext <| exists_congr fun m => by
      rw [← exists_and_left, ← exists_and_left]
      exact exists_congr fun i => h2 m i
  have e2 : (∀ m, m < (s ++ [y]).length → ∀ i, (f m fun j => seq (s ++ [y]) j.val) = some (i, k)
        → seq (s ++ [y]) m = c k)
      = (∀ m, m < s.length → ∀ i, (f m fun j => seq s j.val) = some (i, k) → seq s m = c k) := by
    refine propext ⟨fun h m hm i hi => ?_, fun h m hm i hi => ?_⟩
    · have := (h2 m i).2 ⟨hm, hi⟩
      rw [← seq_append s y hm]
      exact h m this.1 i this.2
    · have := (h2 m i).1 ⟨hm, hi⟩
      rw [seq_append s y this.1]
      exact h m this.1 i this.2
  have key : ∀ (P Q R S : Prop) (iP : Decidable P) (iQ : Decidable Q) (iR : Decidable R)
      (iS : Decidable S), P = R → Q = S →
      @ite (Set V) P iP (@ite (Set V) Q iQ Set.univ ∅) {c k}
        = @ite (Set V) R iR (@ite (Set V) S iS Set.univ ∅) {c k} := by
    intro P Q R S iP iQ iR iS h1 h2
    subst h1 h2
    rw [Subsingleton.elim iP iR, Subsingleton.elim iQ iS]
  unfold allowed
  exact key _ _ _ _ _ _ _ _ e1 e2

theorem allowed_named (hf : Once f) (s : List V) {i : ι} {k : κ} (h : named f s = some (i, k)) :
    allowed f c (seq s) (· < s.length) k = {c k} := by
  refine ite_eq_right ?_
  rintro ⟨m, hm, i', hi⟩
  exact (hf (seq s) m s.length _ _ hm.ne hi h).2 rfl

open Classical in
theorem allowed_append_named (hf : Once f) (s : List V) (y : V) {i : ι} {k : κ}
    (h : named f s = some (i, k)) :
    allowed f c (seq (s ++ [y])) (· < (s ++ [y]).length) k
      = if y = c k then Set.univ else ∅ := by
  have hlen : s.length < (s ++ [y]).length := by simp
  have h' : (f s.length fun j => seq (s ++ [y]) j.val) = some (i, k) := by
    rw [← h]
    exact named_congr f _ _ _ fun j hj => seq_append s y hj
  unfold allowed
  rw [ite_eq_left ⟨s.length, hlen, i, h'⟩]
  have e : (∀ m, m < (s ++ [y]).length → ∀ i', (f m fun j => seq (s ++ [y]) j.val) = some (i', k)
      → seq (s ++ [y]) m = c k) = (y = c k) := by
    refine propext ⟨fun g => ?_, fun g m _ i' hi => ?_⟩
    · rw [← g _ hlen i h', seq_append_last]
    · have : m = s.length := by
        by_contra hne
        exact (hf _ m s.length _ _ hne hi h').2 rfl
      rw [this, seq_append_last, g]
  simp only [e]

/-- The mean of the potential does not increase at a read. -/
theorem step_mean [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    (μ : Measure V) [IsProbabilityMeasure μ] (hf : Once f) (K : Finset κ) (s : List V) :
    ∫⁻ x, ∏ k ∈ K, μ (allowed f c
        (seq (s ++ [if (named f s).isSome then x else default]))
        (· < (s ++ [if (named f s).isSome then x else default]).length) k) ∂μ
      ≤ ∏ k ∈ K, μ (allowed f c (seq s) (· < s.length) k) := by
  classical
  cases h : named f s with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    rw [lintegral_const, measure_univ, mul_one]
    refine (Finset.prod_congr rfl fun k _ => ?_).le
    rw [allowed_append_of_ne f c s _ k fun i => by simp [h]]
  | some q =>
    obtain ⟨i, k₀⟩ := q
    simp only [Option.isSome_some, ite_true]
    have hne : ∀ (x : V), ∀ k ≠ k₀, allowed f c (seq (s ++ [x])) (· < (s ++ [x]).length) k
        = allowed f c (seq s) (· < s.length) k := fun x k hk =>
      allowed_append_of_ne f c s x k fun i' e => by
        rw [h] at e
        exact hk (Prod.mk.inj (Option.some.inj e)).2.symm
    by_cases hk : k₀ ∈ K
    · have e : ∀ x : V, ∏ k ∈ K, μ (allowed f c (seq (s ++ [x])) (· < (s ++ [x]).length) k)
          = ({c k₀} : Set V).indicator 1 x
            * ∏ k ∈ K.erase k₀, μ (allowed f c (seq s) (· < s.length) k) := by
        intro x
        rw [← Finset.mul_prod_erase K _ hk, allowed_append_named f c hf s x h]
        congr 1
        · by_cases hx : x = c k₀ <;> simp [hx]
        · exact Finset.prod_congr rfl fun k hk' => by rw [hne x k (Finset.ne_of_mem_erase hk')]
      simp only [e]
      rw [lintegral_mul_const _ (measurable_of_countable _),
        lintegral_indicator_one (measurableSet_singleton _),
        ← Finset.mul_prod_erase K _ hk, allowed_named f c hf s h]
    · have e : ∀ x : V, ∏ k ∈ K, μ (allowed f c (seq (s ++ [x])) (· < (s ++ [x]).length) k)
          = ∏ k ∈ K, μ (allowed f c (seq s) (· < s.length) k) := fun x =>
        Finset.prod_congr rfl fun k hk' => by rw [hne x k fun e => hk (e ▸ hk')]
      simp only [e]
      rw [lintegral_const, measure_univ, mul_one]

/-- After enough steps the allowed sets do not change any more. -/
theorem allowed_eventually (hf : Once f) (w : ℕ → V) (k : κ) :
    ∀ᶠ T in Filter.atTop, allowed f c (seq ((List.range T).map w))
        (· < ((List.range T).map w).length) k = allowed f c w (fun _ => True) k := by
  classical
  have hs : ∀ T j, j < T → seq ((List.range T).map w) j = w j := fun T j hj => by
    simp [seq, List.getD_eq_getElem?_getD, hj]
  have hn : ∀ T m, m ≤ T →
      (f m fun j => seq ((List.range T).map w) j.val) = f m fun j => w j.val :=
    fun T m hm => congrArg (f m) (funext fun j => hs T j.val (j.isLt.trans_le hm))
  have key : ∀ T, (∀ m i, (f m fun j => w j.val) = some (i, k) → m < T) →
      allowed f c (seq ((List.range T).map w)) (· < ((List.range T).map w).length) k
        = allowed f c w (fun _ => True) k := by
    intro T hT
    unfold allowed
    simp only [List.length_map, List.length_range, true_and, true_implies]
    refine if_congr (exists_congr fun m => ⟨?_, ?_⟩) (if_congr ⟨?_, ?_⟩ rfl rfl) rfl
    · rintro ⟨hm, i, hi⟩
      exact ⟨i, hn T m hm.le ▸ hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨hT m i hi, i, (hn T m (hT m i hi).le).symm ▸ hi⟩
    · intro g m i hi
      have hm := hT m i hi
      rw [← hs T m hm]
      exact g m hm i ((hn T m hm.le).symm ▸ hi)
    · intro g m hm i hi
      rw [hs T m hm]
      exact g m i (hn T m hm.le ▸ hi)
  by_cases h : ∃ m i, (f m fun j => w j.val) = some (i, k)
  · obtain ⟨m₀, i₀, h₀⟩ := h
    filter_upwards [Filter.eventually_gt_atTop m₀] with T hT
    refine key T fun m i hi => ?_
    have : m = m₀ := by
      by_contra hne
      exact (hf w m m₀ _ _ hne hi h₀).2 rfl
    omega
  · exact Filter.Eventually.of_forall fun T => key T fun m i hi => (h ⟨m, i, hi⟩).elim

theorem readOut_of_named (hf : Once f) (ξ : ι → V) (η : κ → V) {n : ℕ} {i : ι} {k : κ}
    (h : (f n fun j => readVal f ξ j.val) = some (i, k)) :
    readOut f (ξ, η) k = readVal f ξ n := by
  have h0 : ∃ n i, (f n fun j => readVal f ξ j.val) = some (i, k) := ⟨n, i, h⟩
  have h1 := h0.choose_spec.choose_spec
  have hn : h0.choose = n := by
    by_contra hne
    exact (hf (readVal f ξ) _ n _ _ hne h1 h).2 rfl
  have hi : h0.choose_spec.choose = i := by
    have e : (f h0.choose fun j => readVal f ξ j.val) = some (i, k) := by rw [hn]; exact h
    exact (Prod.mk.inj (Option.some.inj (h1.symm.trans e))).1
  rw [readVal_eq f ξ n, h]
  unfold readOut
  rw [dite_eq_left h0, hi]
  rfl

/-- For given values at the places, the event fixes the spare values as the allowed sets say. -/
theorem section_eq (hf : Once f) (ξ : ι → V) (K : Finset κ) :
    {η : κ → V | ∀ k ∈ K, readOut f (ξ, η) k = c k}
      = Set.pi K (allowed f c (readVal f ξ) fun _ => True) := by
  classical
  ext η
  refine forall₂_congr fun k _ => ?_
  unfold allowed
  simp only [true_and, true_implies]
  by_cases h : ∃ m i, (f m fun j => readVal f ξ j.val) = some (i, k)
  · obtain ⟨m, i, hm⟩ := h
    rw [ite_eq_left ⟨m, i, hm⟩, readOut_of_named f hf ξ η hm]
    split_ifs with g
    · exact iff_of_true (g m i hm) trivial
    · refine iff_of_false (fun e => g fun m' i' hm' => ?_) id
      have : m' = m := by
        by_contra hne
        exact (hf _ m' m _ _ hne hm' hm).2 rfl
      rw [this, e]
  · rw [ite_eq_right h, Set.mem_singleton_iff]
    unfold readOut
    rw [dite_eq_right h]

variable [Countable ι] [Countable κ] [Countable V] [MeasurableSpace V]
  [MeasurableSingletonClass V]

theorem measurable_readVal (n : ℕ) : Measurable fun ξ : ι → V => readVal f ξ n := by
  have _ := ‹Countable ι›
  have _ := ‹Countable κ›
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hv : Measurable fun (ξ : ι → V) (j : Fin n) => readVal f ξ j.val :=
      Measurable.of_eval fun j => ih j.val j.isLt
    refine measurable_to_countable' fun a => ?_
    have : (fun ξ : ι → V => readVal f ξ n) ⁻¹' {a}
        = ⋃ u : Fin n → V, (fun (ξ : ι → V) (j : Fin n) => readVal f ξ j.val) ⁻¹' {u}
          ∩ {ξ | (f n u).elim default (fun q => ξ q.1) = a} := by
      ext ξ
      simp [readVal_eq f ξ n]
    rw [this]
    refine MeasurableSet.iUnion fun u => (hv (measurableSet_singleton u)).inter ?_
    cases f n u with
    | none => exact MeasurableSet.const (default = a)
    | some q => exact (measurableSet_singleton a).preimage (measurable_pi_apply q.1)

theorem measurable_readOut (hf : Once f) : Measurable (readOut f) := by
  refine Measurable.of_eval fun k => measurable_to_countable' fun a => ?_
  have hN : ∀ n i, MeasurableSet
      {z : (ι → V) × (κ → V) | (f n fun j => readVal f z.1 j.val) = some (i, k)} := fun n i =>
    ((Measurable.of_eval fun j : Fin n => measurable_readVal f j.val).comp measurable_fst)
      (Set.to_countable {u | f n u = some (i, k)}).measurableSet
  have : (fun z => readOut f z k) ⁻¹' {a}
      = (⋃ n, ⋃ i, {z : (ι → V) × (κ → V) | (f n fun j => readVal f z.1 j.val) = some (i, k)}
            ∩ {z | z.1 i = a})
        ∪ ((⋂ n, ⋂ i,
            {z : (ι → V) × (κ → V) | (f n fun j => readVal f z.1 j.val) = some (i, k)}ᶜ)
            ∩ {z | z.2 k = a}) := by
    ext ⟨ξ, η⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    by_cases h : ∃ n i, (f n fun j => readVal f ξ j.val) = some (i, k)
    · obtain ⟨n, i, hn⟩ := h
      have e : readOut f (ξ, η) k = ξ i := by
        rw [readOut_of_named f hf ξ η hn, readVal_eq f ξ n, hn]; rfl
      constructor
      · exact fun ha => Or.inl ⟨n, i, hn, e.symm.trans ha⟩
      · rintro (⟨n', i', hn', ha⟩ | ⟨g, _⟩)
        · rw [readOut_of_named f hf ξ η hn', readVal_eq f ξ n', hn']; exact ha
        · exact (g n i hn).elim
    · have e : readOut f (ξ, η) k = η k := by
        unfold readOut; rw [dite_eq_right h]
      rw [e]
      constructor
      · exact fun ha => Or.inr ⟨fun n i g => h ⟨n, i, g⟩, ha⟩
      · rintro (⟨n, i, g, _⟩ | ⟨_, ha⟩)
        · exact (h ⟨n, i, g⟩).elim
        · exact ha
  rw [this]
  refine MeasurableSet.union (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i =>
    (hN n i).inter ?_) ((MeasurableSet.iInter fun n => MeasurableSet.iInter fun i =>
      (hN n i).compl).inter ?_)
  · exact (measurableSet_singleton a).preimage ((measurable_pi_apply i).comp measurable_fst)
  · exact (measurableSet_singleton a).preimage ((measurable_pi_apply k).comp measurable_snd)

/-- The bound on a cylinder. -/
theorem cylinder_le (μ : Measure V) [IsProbabilityMeasure μ] (hf : Once f) (K : Finset κ) :
    ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ))
        {z | ∀ k ∈ K, readOut f z k = c k} ≤ ∏ k ∈ K, μ {c k} := by
  classical
  let Φ : List V → ℝ≥0∞ := fun s => ∏ k ∈ K, μ (allowed f c (seq s) (· < s.length) k)
  let G : (ι → V) → ℝ≥0∞ := fun ξ => ∏ k ∈ K, μ (allowed f c (readVal f ξ) (fun _ => True) k)
  let next : List V → Option (ι ⊕ ℕ) := fun s => some (coord f s)
  let g : List V → ι ⊕ ℕ → V → List V := fun s _ x =>
    s ++ [if (named f s).isSome then x else default]
  have hE : MeasurableSet {z : (ι → V) × (κ → V) | ∀ k ∈ K, readOut f z k = c k} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.biInter K.countable_toSet fun k _ =>
      ((measurable_pi_apply k).comp (measurable_readOut f hf)) (measurableSet_singleton (c k))
  have h1 : ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ))
      {z | ∀ k ∈ K, readOut f z k = c k} = ∫⁻ ξ, G ξ ∂Measure.infinitePi fun _ : ι => μ := by
    rw [Measure.prod_apply hE]
    refine lintegral_congr fun ξ => ?_
    change (Measure.infinitePi fun _ : κ => μ) {η | ∀ k ∈ K, readOut f (ξ, η) k = c k} = G ξ
    rw [section_eq f c hf ξ K, Measure.infinitePi_pi _ fun k _ =>
      (Set.to_countable _).measurableSet]
  have hproj : Measurable fun (ω : ι ⊕ ℕ → V) (i : ι) => ω (Sum.inl i) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h2 : (Measure.infinitePi fun _ : ι => μ)
      = (Measure.infinitePi fun _ : ι ⊕ ℕ => μ).map fun ω i => ω (Sum.inl i) := by
    symm
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hproj (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have : (fun (ω : ι ⊕ ℕ → V) (i : ι) => ω (Sum.inl i)) ⁻¹' Set.pi s t
        = Set.pi (↑(s.map (Function.Embedding.inl : ι ↪ ι ⊕ ℕ)) : Set (ι ⊕ ℕ))
          (Sum.elim t fun _ : ℕ => Set.univ) := by
      ext ω
      simp
    rw [this, Measure.infinitePi_pi _ fun _ _ => (Set.to_countable _).measurableSet,
      Finset.prod_map]
    rfl
  let st : ℕ → (ι ⊕ ℕ → V) → List V := fun T ω =>
    (List.range T).map (readVal f fun i => ω (Sum.inl i))
  have hst : ∀ T ω, (fun s => (next s).elim s fun i => g s i (ω i))^[T] [] = st T ω := by
    intro T ω
    induction T with
    | zero => rfl
    | succ T ih =>
      rw [Function.iterate_succ_apply', ih]
      change st T ω ++ [_] = st (T + 1) ω
      have hsucc : st (T + 1) ω = st T ω ++ [readVal f (fun i => ω (Sum.inl i)) T] := by
        simp [st, List.range_succ]
      rw [hsucc]
      congr 2
      have hn : named f (st T ω) = f T fun j => readVal f (fun i => ω (Sum.inl i)) j.val := by
        have hl : (st T ω).length = T := by simp [st]
        unfold named
        rw [hl]
        exact congrArg (f T) (funext fun j => by
          simp [st, seq, List.getD_eq_getElem?_getD, j.isLt])
      rw [readVal_eq, coord, hn]
      cases f T fun j => readVal f (fun i => ω (Sum.inl i)) j.val <;> simp
  have hmeas : ∀ T, Measurable fun ω => Φ (st T ω) := by
    intro T
    have e : (fun ω => Φ (st T ω)) = (fun u : Fin T → V => Φ (List.ofFn u))
        ∘ fun (ω : ι ⊕ ℕ → V) (j : Fin T) => readVal f (fun i => ω (Sum.inl i)) j.val := by
      funext ω
      refine congrArg Φ (List.ext_getElem (by simp [st]) fun j _ _ => ?_)
      simp [st]
    rw [e]
    exact (measurable_of_countable _).comp
      (Measurable.of_eval fun j => (measurable_readVal f j.val).comp hproj)
  have hpot : ∀ T, ∫⁻ ω, Φ (st T ω) ∂Measure.infinitePi (fun _ : ι ⊕ ℕ => μ) ≤ Φ [] := by
    intro T
    simp only [← hst]
    refine Short.PotentialPiece_holds (ι ⊕ ℕ) (List V) (fun _ => V) (fun _ => μ) next g
      (fun s => (Finset.range s.length).image fun m => coord f (s.take m)) Φ ?_ [] T
    intro s i hi
    obtain rfl : coord f s = i := Option.some.inj hi
    refine ⟨fun h => ?_, fun x => (coords_append f s _).symm.subset,
      fun t => (Set.to_countable _).measurableSet, step_mean f c μ hf K s⟩
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 h
    exact coord_notMem f hf s (Finset.mem_range.1 hm) e
  have h0 : Φ [] = ∏ k ∈ K, μ {c k} := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [allowed]
  have hlim : ∀ ω : ι ⊕ ℕ → V,
      G (fun i => ω (Sum.inl i)) ≤ Filter.liminf (fun T => Φ (st T ω)) Filter.atTop := by
    intro ω
    refine Filter.le_liminf_of_le (h := ?_)
    have : ∀ᶠ T in Filter.atTop, ∀ k ∈ K, allowed f c (seq (st T ω)) (· < (st T ω).length) k
        = allowed f c (readVal f fun i => ω (Sum.inl i)) (fun _ => True) k :=
      (Filter.eventually_all_finset K).2 fun k _ => allowed_eventually f c hf _ k
    filter_upwards [this] with T hT
    exact (Finset.prod_congr rfl fun k hk => by rw [hT k hk]).le
  rw [h1, h2, ← h0]
  refine (lintegral_map_le _ hproj.aemeasurable).trans ?_
  calc ∫⁻ ω, G (fun i => ω (Sum.inl i)) ∂Measure.infinitePi (fun _ : ι ⊕ ℕ => μ)
      ≤ ∫⁻ ω, Filter.liminf (fun T => Φ (st T ω)) Filter.atTop
          ∂Measure.infinitePi (fun _ : ι ⊕ ℕ => μ) := lintegral_mono hlim
    _ ≤ Filter.liminf (fun T => ∫⁻ ω, Φ (st T ω) ∂Measure.infinitePi (fun _ : ι ⊕ ℕ => μ))
          Filter.atTop := lintegral_liminf_le hmeas
    _ ≤ Φ [] := Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hpot)

end AdaptRead

open AdaptRead in
theorem AdaptReadPiece_holds : AdaptReadPiece := by
  classical
  intro ι κ V _ _ _ _ _ _ μ _ f hf
  have hm := measurable_readOut f hf
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hr : Measurable fun (y : κ → V) (k : s) => y k :=
    Measurable.of_eval fun k => measurable_pi_apply _
  set ν := (Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : κ => μ)
  set ρ := (ν.map (readOut f)).map fun (y : κ → V) (k : s) => y k with hρ
  have : IsProbabilityMeasure (ν.map (readOut f)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have h1 : ∀ d : s → V, ρ {d} ≤ Measure.pi (fun _ : s => μ) {d} := by
    intro d
    let c : κ → V := fun k => if h : k ∈ s then d ⟨k, h⟩ else default
    have hc : ∀ k : s, c k = d k := fun k => by simp [c, k.2]
    rw [hρ, Measure.map_apply hr (measurableSet_singleton _), Measure.map_apply hm
      (hr (measurableSet_singleton _)), Measure.pi_singleton]
    have e : readOut f ⁻¹' ((fun (y : κ → V) (k : s) => y k) ⁻¹' {d})
        = {z | ∀ k ∈ s, readOut f z k = c k} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      exact ⟨fun h k hk => (h ⟨k, hk⟩).trans (hc ⟨k, hk⟩).symm,
        fun h k => (h k k.2).trans (hc k)⟩
    rw [e]
    refine (cylinder_le f c μ hf s).trans_eq ?_
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun k _ => by rw [hc]
  have h2 : ρ ≤ Measure.pi fun _ : s => μ := by
    refine Measure.le_iff.2 fun A _ => ?_
    have hA : A.Countable := A.to_countable
    have hd : A.PairwiseDisjoint fun x => ({x} : Set (s → V)) :=
      fun x _ y _ h => Set.disjoint_singleton.2 h
    rw [← Set.biUnion_of_singleton A, measure_biUnion hA hd fun _ _ => measurableSet_singleton _,
      measure_biUnion hA hd fun _ _ => measurableSet_singleton _]
    exact ENNReal.tsum_le_tsum fun d => h1 d
  have h3 : Measure.pi (fun _ : s => μ) = ρ := (Measure.eq_of_le_of_isProbabilityMeasure h2).symm
  have e : Set.pi (s : Set κ) t = (fun (y : κ → V) (k : s) => y k) ⁻¹'
      Set.pi Set.univ fun k : s => t k := by
    ext y
    simp
  rw [e, ← Measure.map_apply hr (MeasurableSet.univ_pi fun k => ht k), ← hρ, ← h3,
    Measure.pi_pi]
  exact Finset.prod_coe_sort s fun k => μ (t k)

end Forest
end ArwLongrange
