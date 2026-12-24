/-
`GapLawPiece` (line 93 of the text): the stacks, read jump by jump, are independent directions, bits
and marks. Adapted from the proof of `GapLawStmt_holds` on the seeded walk in high dimension
(nearest-neighbour steps there; here any step law on a countable group).
-/
import LongRange.StageBModelPieces

set_option autoImplicit false

open MeasureTheory
open ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange

namespace Gap

section General

/-- A law on sequences with the product law on every initial box is the product law. -/
lemma eq_infinitePi_of_range {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ] (ν : Measure (ℕ → β))
    (h : ∀ (N : ℕ) (t : ℕ → Set β), (∀ i, MeasurableSet (t i)) →
      ν (Set.pi (Finset.range N : Set ℕ) t) = ∏ i ∈ Finset.range N, μ (t i)) :
    ν = Measure.infinitePi fun _ : ℕ => μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range N :=
    ⟨s.sup id + 1, fun i hi =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  set t' : ℕ → Set β := fun i => if i ∈ s then t i else Set.univ with ht'
  have hm : ∀ i, MeasurableSet (t' i) := fun i => by
    simp only [ht']; split
    · exact ht i
    · exact MeasurableSet.univ
  have hset : Set.pi (s : Set ℕ) t = Set.pi (Finset.range N : Set ℕ) t' := by
    ext x
    simp only [Set.mem_pi, SetLike.mem_coe, ht']
    constructor
    · intro hx i _
      split
      · rename_i hi; exact hx _ hi
      · exact Set.mem_univ _
    · intro hx i hi
      simpa [hi] using hx i (hN hi)
  rw [hset, h N t' hm, ← Finset.prod_subset hN (fun i _ hi => by simp [ht', hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [ht', hi]

/-- Two independent product families are one product family of pairs. -/
lemma zip_infinitePi {κ : Type*} {X Y : κ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun z i => (z.1 i, z.2 i))
      = Measure.infinitePi fun i => (μ i).prod (ν i) := by
  classical
  set P := Measure.infinitePi fun i => (μ i).prod (ν i) with hP
  set un : (∀ i, X i × Y i) → (∀ i, X i) × (∀ i, Y i) :=
    fun w => (fun i => (w i).1, fun i => (w i).2) with hun
  have hunm : Measurable un := by fun_prop
  have key : (Measure.infinitePi μ).prod (Measure.infinitePi ν) = P.map un := by
    refine Measure.prod_eq_generateFrom
      (C := squareCylinders fun i => {s : Set (X i) | MeasurableSet s})
      (D := squareCylinders fun i => {s : Set (Y i) | MeasurableSet s})
      generateFrom_squareCylinders generateFrom_squareCylinders
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => MeasurableSet.univ))
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => MeasurableSet.univ))
      ⟨fun _ => Set.univ, fun _ => ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ,
        by simp⟩, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩
      ⟨fun _ => Set.univ, fun _ => ⟨∅, fun _ => Set.univ, fun _ _ => MeasurableSet.univ,
        by simp⟩, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩ ?_
    rintro _ ⟨s, a, ha, rfl⟩ _ ⟨t, b, hb, rfl⟩
    have ha' : ∀ i, MeasurableSet (a i) := fun i => ha i (Set.mem_univ i)
    have hb' : ∀ i, MeasurableSet (b i) := fun i => hb i (Set.mem_univ i)
    set a' : ∀ i, Set (X i) := fun i => if i ∈ s then a i else Set.univ with haa
    set b' : ∀ i, Set (Y i) := fun i => if i ∈ t then b i else Set.univ with hbb
    have ham : ∀ i, MeasurableSet (a' i) := fun i => by
      simp only [haa]; split
      · exact ha' i
      · exact MeasurableSet.univ
    have hbm : ∀ i, MeasurableSet (b' i) := fun i => by
      simp only [hbb]; split
      · exact hb' i
      · exact MeasurableSet.univ
    have hset : un ⁻¹' ((s : Set κ).pi a ×ˢ (t : Set κ).pi b)
        = Set.pi ((s ∪ t : Finset κ) : Set κ) (fun i => a' i ×ˢ b' i) := by
      ext w
      simp only [hun, Set.mem_preimage, Set.mem_prod, Set.mem_pi, SetLike.mem_coe,
        Finset.mem_union, haa, hbb]
      constructor
      · rintro ⟨h1, h2⟩ i _
        constructor
        · split
          · rename_i hi; exact h1 i hi
          · exact Set.mem_univ _
        · split
          · rename_i hi; exact h2 i hi
          · exact Set.mem_univ _
      · intro h
        constructor
        · intro i hi
          simpa [hi] using (h i (Or.inl hi)).1
        · intro i hi
          simpa [hi] using (h i (Or.inr hi)).2
    rw [Measure.map_apply hunm ((MeasurableSet.pi s.countable_toSet fun i _ => ha' i).prod
        (MeasurableSet.pi t.countable_toSet fun i _ => hb' i)), hset, hP,
      Measure.infinitePi_pi _ (fun i _ => (ham i).prod (hbm i)),
      Measure.infinitePi_pi _ (fun i _ => ha' i), Measure.infinitePi_pi _ (fun i _ => hb' i)]
    simp only [Measure.prod_prod]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_subset (Finset.subset_union_left (s₁ := s) (s₂ := t))
        (fun i _ hi => by simp [haa, hi])]
      exact Finset.prod_congr rfl fun i hi => by simp [haa, hi]
    · rw [← Finset.prod_subset (Finset.subset_union_right (s₁ := s) (s₂ := t))
        (fun i _ hi => by simp [hbb, hi])]
      exact Finset.prod_congr rfl fun i hi => by simp [hbb, hi]
  rw [key, Measure.map_map (by fun_prop) hunm]
  have : (fun (z : (∀ i, X i) × (∀ i, Y i)) i => (z.1 i, z.2 i)) ∘ un = id := rfl
  rw [this, Measure.map_id]

variable {β : Type*} [MeasurableSpace β] (ρ : Measure β) [IsProbabilityMeasure ρ]

/-- Head and tail of an i.i.d. sequence are independent. -/
lemma cons_infinitePi :
    (ρ.prod (Measure.infinitePi fun _ : ℕ => ρ)).map
        (fun q (n : ℕ) => Nat.casesOn (motive := fun _ => β) n q.1 q.2)
      = Measure.infinitePi fun _ : ℕ => ρ := by
  have hm : Measurable fun (q : β × (ℕ → β)) (n : ℕ) =>
      Nat.casesOn (motive := fun _ => β) n q.1 q.2 := by
    refine measurable_pi_iff.2 fun n => ?_
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd
  refine eq_infinitePi_of_range ρ _ fun N t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.range N).countable_toSet fun i _ => ht i)]
  cases N with
  | zero => simp
  | succ N =>
    have hset : (fun (q : β × (ℕ → β)) (n : ℕ) => Nat.casesOn (motive := fun _ => β) n q.1 q.2)
          ⁻¹' Set.pi (Finset.range (N + 1) : Set ℕ) t
        = t 0 ×ˢ Set.pi (Finset.range N : Set ℕ) (fun i => t (i + 1)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_pi, SetLike.mem_coe, Finset.mem_range, Set.mem_prod]
      constructor
      · intro h
        exact ⟨h 0 (Nat.succ_pos N), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩
      · rintro ⟨h0, h1⟩ i hi
        cases i with
        | zero => exact h0
        | succ i => exact h1 i (Nat.lt_of_succ_lt_succ hi)
    rw [hset, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht _),
      Finset.prod_range_succ', mul_comm]

/-- The first `m` terms are independent of the sequence shifted by `m`. -/
lemma block (m : ℕ) (a : ℕ → Set β) (ha : ∀ i, MeasurableSet (a i)) (B : Set (ℕ → β))
    (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ => ρ) {z | (∀ i < m, z i ∈ a i) ∧ (fun i => z (i + m)) ∈ B}
      = (∏ i ∈ Finset.range m, ρ (a i)) * (Measure.infinitePi fun _ : ℕ => ρ) B := by
  have hmeas : ∀ (m : ℕ) (a : ℕ → Set β), (∀ i, MeasurableSet (a i)) →
      MeasurableSet {z : ℕ → β | (∀ i < m, z i ∈ a i) ∧ (fun i => z (i + m)) ∈ B} := by
    intro m a ha
    have h1 : MeasurableSet {z : ℕ → β | ∀ i < m, z i ∈ a i} := by
      have : {z : ℕ → β | ∀ i < m, z i ∈ a i} = ⋂ i, ⋂ (_ : i < m), (fun z => z i) ⁻¹' a i := by
        ext; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (ha i).preimage (measurable_pi_apply i)
    exact h1.inter (hB.preimage (f := fun (z : ℕ → β) i => z (i + m))
      (measurable_pi_iff.2 fun i => measurable_pi_apply _))
  induction m generalizing a with
  | zero =>
    have : {z : ℕ → β | (∀ i < 0, z i ∈ a i) ∧ (fun i => z (i + 0)) ∈ B} = B := by
      ext z
      exact ⟨fun h => h.2, fun h => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩⟩
    rw [this, Finset.prod_range_zero, one_mul]
  | succ m ih =>
    have hc : Measurable fun (q : β × (ℕ → β)) (n : ℕ) =>
        Nat.casesOn (motive := fun _ => β) n q.1 q.2 := by
      refine measurable_pi_iff.2 fun n => ?_
      cases n with
      | zero => exact measurable_fst
      | succ n => exact (measurable_pi_apply n).comp measurable_snd
    have hset : (fun (q : β × (ℕ → β)) (n : ℕ) => Nat.casesOn (motive := fun _ => β) n q.1 q.2)
          ⁻¹' {z | (∀ i < m + 1, z i ∈ a i) ∧ (fun i => z (i + (m + 1))) ∈ B}
        = a 0 ×ˢ {z | (∀ i < m, z i ∈ a (i + 1)) ∧ (fun i => z (i + m)) ∈ B} := by
      ext q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨h 0 (Nat.succ_pos m), fun i hi => h (i + 1) (Nat.succ_lt_succ hi), h'⟩
      · rintro ⟨h0, h1, h'⟩
        refine ⟨fun i hi => ?_, h'⟩
        cases i with
        | zero => exact h0
        | succ i => exact h1 i (Nat.lt_of_succ_lt_succ hi)
    conv_lhs => rw [← cons_infinitePi ρ]
    rw [Measure.map_apply hc (hmeas (m + 1) a ha), hset, Measure.prod_prod,
      ih (fun i => a (i + 1)) (fun i => ha _), Finset.prod_range_succ', ← mul_assoc,
      mul_comm (ρ (a 0))]

end General

section Letters

variable {G : Type} [Zero G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace (Option G)] [MeasurableSingletonClass (Option G)]

/-- The position of the `n`-th jump. -/
noncomputable def jumpAt {α : Type*} (a : ℕ → Option α) (n : ℕ) : ℕ :=
  Nat.nth (fun i => a i ≠ none) n

lemma jumpAt_eq_iff {α : Type*} (I : ℕ → Option α) (n k : ℕ) :
    jumpAt I n = k ↔ (I k ≠ none ∧ Nat.count (fun i => I i ≠ none) k = n) ∨
      (k = 0 ∧ ∀ m, ¬(I m ≠ none ∧ Nat.count (fun i => I i ≠ none) m = n)) := by
  classical
  unfold jumpAt
  set p : ℕ → Prop := fun i => I i ≠ none with hp
  by_cases h : ∃ m, p m ∧ Nat.count p m = n
  · obtain ⟨m, hm, hc⟩ := h
    have h1 : Nat.nth p n = m := by rw [← hc]; exact Nat.nth_count hm
    constructor
    · intro hk
      rw [h1] at hk
      exact Or.inl (hk ▸ ⟨hm, hc⟩)
    · rintro (⟨hk, hkc⟩ | ⟨_, hall⟩)
      · rw [← hkc]; exact Nat.nth_count hk
      · exact absurd ⟨hm, hc⟩ (hall m)
  · have h0 : Nat.nth p n = 0 := by
      by_cases hf : (Set.ofPred p).Finite
      · refine Nat.nth_of_card_le hf ?_
        by_contra hlt
        push Not at hlt
        exact h ⟨_, Nat.nth_mem n fun _ => hlt, Nat.count_nth fun _ => hlt⟩
      · exact absurd ⟨_, Nat.nth_mem_of_infinite hf n, Nat.count_nth_of_infinite hf n⟩ h
    rw [h0]
    constructor
    · intro hk
      exact Or.inr ⟨hk.symm, fun m hm => h ⟨m, hm⟩⟩
    · rintro (⟨hk, hkc⟩ | ⟨hk, _⟩)
      · exact absurd ⟨k, hk, hkc⟩ h
      · exact hk.symm

omit [Zero G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G] in
lemma measurableSet_instr [Countable G] (k : ℕ) :
    MeasurableSet {I : ℕ → Option G | I k ≠ none} :=
  show MeasurableSet ((fun I : ℕ → Option G => I k) ⁻¹' {a : Option G | a ≠ none}) from
    measurable_pi_apply k MeasurableSet.of_discrete

omit [Zero G] [MeasurableSpace G] [MeasurableSingletonClass G] in
lemma measurable_jumpAt (n : ℕ) : Measurable fun I : ℕ → Option G => jumpAt I n := by
  classical
  refine measurable_to_countable' fun k => ?_
  have hp : ∀ k, MeasurableSet {I : ℕ → Option G | I k ≠ none} :=
    fun k => measurableSet_instr (G := G) k
  have hc : ∀ k, Measurable fun I : ℕ → Option G => Nat.count (fun i => I i ≠ none) k := by
    intro k
    simp only [Nat.count_eq_card_filter_range, Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hp i) measurable_const measurable_const
  have hA : ∀ m, MeasurableSet
      {I : ℕ → Option G | I m ≠ none ∧ Nat.count (fun i => I i ≠ none) m = n} :=
    fun m => (hp m).inter (hc m (measurableSet_singleton n))
  have : (fun I : ℕ → Option G => jumpAt I n) ⁻¹' {k}
      = {I | I k ≠ none ∧ Nat.count (fun i => I i ≠ none) k = n}
        ∪ ({_I | k = 0} ∩ ⋂ m, {I | I m ≠ none ∧ Nat.count (fun i => I i ≠ none) m = n}ᶜ) := by
    ext I
    simp only [Set.mem_preimage, Set.mem_singleton_iff, jumpAt_eq_iff, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [this]
  exact (hA k).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (hA m).compl))

/-- The triple read at the `n`-th jump. -/
noncomputable def out (z : ℕ → Option G × Bool) (n : ℕ) : G × Bool × Bool :=
  (gapDir (fun i => (z i).1) n, gapBit (fun i => (z i).1) n,
    gapKeep (fun i => (z i).1) (fun i => (z i).2) n)

/-- The stream after the first jump. -/
noncomputable def shift (z : ℕ → Option G × Bool) : ℕ → Option G × Bool :=
  fun i => z (i + (jumpAt (fun i => (z i).1) 0 + 1))

omit [Zero G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSingletonClass (Option G)] in
lemma measurable_fsts : Measurable fun (z : ℕ → Option G × Bool) i => (z i).1 :=
  measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)

lemma measurable_at {β : Type*} [MeasurableSpace β] {f : (ℕ → β) → ℕ} (hf : Measurable f) :
    Measurable fun z : ℕ → β => z (f z) := by
  have h : Measurable fun q : (ℕ → β) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact h.comp (measurable_id.prodMk hf)

omit [Zero G] [MeasurableSpace G] [MeasurableSingletonClass G] in
lemma measurable_jumpAt' (n : ℕ) :
    Measurable fun z : ℕ → Option G × Bool => jumpAt (fun i => (z i).1) n :=
  (measurable_jumpAt n).comp measurable_fsts

omit [MeasurableSingletonClass G] in
lemma measurable_out : Measurable fun (z : ℕ → Option G × Bool) (n : ℕ) => out z n := by
  refine measurable_pi_iff.2 fun n => ?_
  have hj : ∀ n, Measurable fun z : ℕ → Option G × Bool => jumpAt (fun i => (z i).1) n :=
    measurable_jumpAt'
  have hz : Measurable fun z : ℕ → Option G × Bool => z (jumpAt (fun i => (z i).1) n) :=
    measurable_at (hj n)
  have h1 : Measurable fun z : ℕ → Option G × Bool =>
      if n = 0 then 0 else jumpAt (fun i => (z i).1) (n - 1) + 1 := by
    split
    · exact measurable_const
    · exact (measurable_of_countable (fun k : ℕ => k + 1)).comp (hj _)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (measurable_snd.comp hz))
  · exact (Measurable.of_discrete (f := fun o : Option G => o.getD 0)).comp
      (measurable_fst.comp hz)
  · exact (Measurable.of_discrete (f := fun o : Option G => o.isNone)).comp
      (measurable_fst.comp (measurable_at h1))

omit [Zero G] [MeasurableSpace G] [MeasurableSingletonClass G] in
lemma measurable_shift : Measurable (shift : (ℕ → Option G × Bool) → ℕ → Option G × Bool) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact measurable_at (f := fun z : ℕ → Option G × Bool => i + (jumpAt (fun i => (z i).1) 0 + 1))
    ((measurable_of_countable (fun k : ℕ => i + (k + 1))).comp (measurable_jumpAt' 0))

omit [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace (Option G)]
  [MeasurableSingletonClass (Option G)] in
/-- With infinitely many jumps, the shifted stream reads the later jumps. -/
lemma out_succ (z : ℕ → Option G × Bool) (hz : {i | (z i).1 ≠ none}.Infinite) (n : ℕ) :
    out z (n + 1) = out (shift z) n := by
  classical
  set p : ℕ → Prop := fun i => (z i).1 ≠ none with hp
  set j := Nat.nth p 0 with hj
  have hj0 : jumpAt (fun i => (z i).1) 0 = j := rfl
  set q : ℕ → Prop := fun i => p (i + (j + 1)) with hq
  have hqi : (Set.ofPred q).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨b, hb, hab⟩ := hz.exists_gt (a + (j + 1))
    refine ⟨b - (j + 1), ?_, by omega⟩
    have e : b - (j + 1) + (j + 1) = b := by omega
    show p (b - (j + 1) + (j + 1))
    rw [e]; exact hb
  have key : ∀ n, Nat.nth p (n + 1) = Nat.nth q n + (j + 1) := by
    intro n
    have hm : q (Nat.nth q n) := Nat.nth_mem_of_infinite hqi n
    have hc : Nat.count q (Nat.nth q n) = n := Nat.count_nth_of_infinite hqi n
    have h1 : Nat.count p (j + 1) = 1 := by
      rw [Nat.count_succ, ite_eq_left (Nat.nth_mem_of_infinite hz 0), hj,
        Nat.count_nth_of_infinite hz 0]
    have h2 : Nat.count p (j + 1 + Nat.nth q n) = n + 1 := by
      rw [Nat.count_add, h1]
      have : Nat.count (fun k => p (j + 1 + k)) (Nat.nth q n) = Nat.count q (Nat.nth q n) := by
        congr 1
        funext k
        simp only [hq, add_comm (j + 1) k]
      rw [this, hc, add_comm]
    have h3 : p (j + 1 + Nat.nth q n) := by rw [add_comm]; exact hm
    rw [← h2, Nat.nth_count h3, add_comm]
  have hat : ∀ n, jumpAt (fun i => (shift z i).1) n + (j + 1) = jumpAt (fun i => (z i).1) (n + 1) :=
    fun n => (key n).symm
  have hzz : ∀ n, shift z (jumpAt (fun i => (shift z i).1) n)
      = z (jumpAt (fun i => (z i).1) (n + 1)) := by
    intro n
    show z (_ + (j + 1)) = _
    rw [hat n]
  unfold out
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg (fun w : Option G × Bool => w.1.getD 0) (hzz n)).symm
  · show (z (if n + 1 = 0 then 0 else jumpAt (fun i => (z i).1) (n + 1 - 1) + 1)).1.isNone
      = (shift z (if n = 0 then 0 else jumpAt (fun i => (shift z i).1) (n - 1) + 1)).1.isNone
    refine congrArg (fun w : Option G × Bool => w.1.isNone) ?_
    show _ = z (_ + (j + 1))
    refine congrArg z ?_
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    cases n with
    | zero =>
      simp only [ite_true]
      rw [hj0]; omega
    | succ n =>
      have h1 := hat n
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      omega
  · exact (congrArg (fun w : Option G × Bool => w.2) (hzz n)).symm

end Letters

section Law

variable {G : Type} [Zero G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace (Option G)] [MeasurableSingletonClass (Option G)]
variable (lam p : ℝ) (P : Measure G)

/-- One entry of the pair of stacks. -/
noncomputable def rho : Measure (Option G × Bool) := (sleepLaw P lam).prod (coin p)

/-- The law of one triple. -/
noncomputable def tau : Measure (G × Bool × Bool) := P.prod ((coin (sOf lam)).prod (coin p))

variable {lam p P}

lemma sOf_mem (hlam : 0 < lam) : sOf lam ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sOf
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

lemma prob_coin (hp : p ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (coin p) := by
  constructor
  rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp.1 (sub_nonneg.2 hp.2), add_sub_cancel, ENNReal.ofReal_one]

lemma ofReal_s_lt (hlam : 0 < lam) : ENNReal.ofReal (sOf lam) < 1 := by
  unfold sOf
  rw [ENNReal.ofReal_lt_one, div_lt_one (by positivity)]
  linarith

lemma ofReal_u (hlam : 0 < lam) :
    ENNReal.ofReal (uOf lam) = 1 - ENNReal.ofReal (sOf lam) := by
  unfold uOf
  rw [ENNReal.ofReal_sub _ (sOf_mem hlam).1, ENNReal.ofReal_one]

omit [Zero G] [MeasurableSingletonClass (Option G)] in
lemma prob_sleep [IsProbabilityMeasure P] (hlam : 0 < lam) :
    IsProbabilityMeasure (sleepLaw P lam) := by
  constructor
  have : IsProbabilityMeasure (P.map some) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  rw [sleepLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ofReal_u hlam]
  exact add_tsub_cancel_of_le (ofReal_s_lt hlam).le

/-- The measure of the entries which jump and give a triple in `T`. -/
lemma rho_jump [IsProbabilityMeasure P] (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool)
    (T : Set (G × Bool × Bool)) :
    rho lam p P {q | q.1 ≠ none ∧ (q.1.getD 0, b, q.2) ∈ T}
      = ENNReal.ofReal (uOf lam)
          * (P.prod (coin p)) ((fun w : G × Bool => (w.1, b, w.2)) ⁻¹' T) := by
  have := prob_coin hp
  set E : Set (Option G × Bool) := {q | q.1 ≠ none ∧ (q.1.getD 0, b, q.2) ∈ T} with hE
  have h0 : ((Measure.dirac (none : Option G)).prod (coin p)) E = 0 := by
    have h : Prod.mk (none : Option G) ⁻¹' E = ∅ := by
      ext k; simp [hE]
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left MeasurableSet.of_discrete, h,
      measure_empty]
  have h1 : ((P.map some).prod (coin p)) E
      = (P.prod (coin p)) ((fun w : G × Bool => (w.1, b, w.2)) ⁻¹' T) := by
    have h : (P.map some).prod (coin p) = (P.prod (coin p)).map (Prod.map some id) := by
      rw [← Measure.map_prod_map P (coin p) Measurable.of_discrete measurable_id, Measure.map_id]
    rw [h, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    congr 1
    ext w
    simp [hE]
  unfold rho sleepLaw
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply, h0, smul_zero, zero_add, h1, smul_eq_mul]

omit [Zero G] [MeasurableSpace (Option G)] [MeasurableSingletonClass (Option G)] in
/-- The law of one triple, split by the bit. -/
lemma tau_apply [IsProbabilityMeasure P] (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (T : Set (G × Bool × Bool)) :
    tau lam p P T
      = ENNReal.ofReal (sOf lam)
          * (P.prod (coin p)) ((fun w : G × Bool => (w.1, true, w.2)) ⁻¹' T)
        + ENNReal.ofReal (uOf lam)
          * (P.prod (coin p)) ((fun w : G × Bool => (w.1, false, w.2)) ⁻¹' T) := by
  have := prob_coin hp
  have hb : ∀ b : Bool, (P.prod ((Measure.dirac b).prod (coin p))) T
      = (P.prod (coin p)) ((fun w : G × Bool => (w.1, b, w.2)) ⁻¹' T) := by
    intro b
    have h : P.prod ((coin p).map (Prod.mk b))
        = (P.prod (coin p)).map (Prod.map id (Prod.mk b)) := by
      rw [← Measure.map_prod_map P (coin p) measurable_id measurable_prodMk_left, Measure.map_id]
    rw [Measure.dirac_prod, h, Measure.map_apply (measurable_id.prodMap measurable_prodMk_left)
      MeasurableSet.of_discrete]
    rfl
  have hc : coin (sOf lam) = ENNReal.ofReal (sOf lam) • Measure.dirac true
      + ENNReal.ofReal (uOf lam) • Measure.dirac false := rfl
  unfold tau
  rw [hc, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_add,
    Measure.prod_smul_right, Measure.prod_smul_right, Measure.add_apply, Measure.smul_apply,
    Measure.smul_apply, hb, hb, smul_eq_mul, smul_eq_mul]

/-- The weights of the first triple add up. -/
lemma tsum_first [IsProbabilityMeasure P] (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (T : Set (G × Bool × Bool)) :
    ∑' m : ℕ, ENNReal.ofReal (sOf lam) ^ m
        * rho lam p P {q | q.1 ≠ none ∧ (q.1.getD 0, decide (0 < m), q.2) ∈ T}
      = tau lam p P T := by
  set s : ℝ≥0∞ := ENNReal.ofReal (sOf lam) with hs
  set π := P.prod (coin p) with hπ
  have hsum : tau lam p P T = s * π ((fun w : G × Bool => (w.1, true, w.2)) ⁻¹' T)
      + ENNReal.ofReal (uOf lam) * π ((fun w : G × Bool => (w.1, false, w.2)) ⁻¹' T) :=
    tau_apply hp T
  have hu1 : ENNReal.ofReal (uOf lam) = 1 - s := ofReal_u hlam
  have hs0 : 1 - s ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le, not_le]; exact ofReal_s_lt hlam
  have hst : 1 - s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [hsum, tsum_eq_zero_add' ENNReal.summable, add_comm]
  congr 1
  · have : ∀ m : ℕ, s ^ (m + 1)
        * rho lam p P {q | q.1 ≠ none ∧ (q.1.getD 0, decide (0 < m + 1), q.2) ∈ T}
        = s ^ m * (s * ((1 - s) * π ((fun w : G × Bool => (w.1, true, w.2)) ⁻¹' T))) := by
      intro m
      have : decide (0 < m + 1) = true := by simp
      rw [this, rho_jump hp true T, hu1, pow_succ, mul_assoc]
    rw [tsum_congr this, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_left_comm,
      ← mul_assoc ((1 - s)⁻¹), ENNReal.inv_mul_cancel hs0 hst, one_mul]
  · rw [pow_zero, one_mul]
    exact rho_jump hp false T
end Law

section Renewal

variable {G : Type} [Zero G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace (Option G)] [MeasurableSingletonClass (Option G)]
variable {lam p : ℝ} {P : Measure G} [IsProbabilityMeasure P]

/-- The stream of one site. -/
noncomputable abbrev stream (lam p : ℝ) (P : Measure G) : Measure (ℕ → Option G × Bool) :=
  Measure.infinitePi fun _ : ℕ => rho lam p P

omit [Zero G] [MeasurableSingletonClass (Option G)] in
lemma prob_rho (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (rho lam p P) := by
  have := prob_sleep (P := P) hlam
  have := prob_coin hp
  unfold rho
  infer_instance

omit [Zero G] in
lemma rho_none (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    rho lam p P {q | q.1 = none} = ENNReal.ofReal (sOf lam) := by
  have := prob_coin hp
  have h : {q : Option G × Bool | q.1 = none} = {none} ×ˢ Set.univ := by
    ext q; simp
  have h0 : (some : G → Option G) ⁻¹' {none} = ∅ := by
    ext g; simp
  have := prob_sleep (P := P) hlam
  rw [rho, h, Measure.prod_prod, measure_univ, mul_one, sleepLaw, Measure.add_apply,
    Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, h0, measure_empty,
    smul_zero, add_zero, Measure.dirac_apply_of_mem (Set.mem_singleton (none : Option G)),
    smul_eq_mul, mul_one]

omit [Zero G] [MeasurableSpace G] [MeasurableSingletonClass G] in
lemma measurableSet_none : MeasurableSet {q : Option G × Bool | q.1 = none} :=
  MeasurableSet.of_discrete

omit [Zero G] in
/-- Almost every stream jumps infinitely often. -/
lemma ae_infinite (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ z ∂stream lam p P, {i | (z i).1 ≠ none}.Infinite := by
  have := prob_rho (p := p) (P := P) hlam hp
  have h0 : ∀ k, stream lam p P {z | ∀ i, (z (i + k)).1 = none} = 0 := by
    intro k
    set N : Set (ℕ → Option G × Bool) := {z | ∀ i, (z i).1 = none} with hN
    have hNm : MeasurableSet N := by
      have : N = ⋂ i, (fun z => z i) ⁻¹' {q : Option G × Bool | q.1 = none} := by
        ext; simp [hN]
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_none.preimage (measurable_pi_apply i)
    have hN0 : stream lam p P N = 0 := by
      have hle : ∀ n : ℕ, stream lam p P N ≤ ENNReal.ofReal (sOf lam) ^ n := by
        intro n
        have h := block (rho lam p P) n (fun _ => {q | q.1 = none}) (fun _ => measurableSet_none)
          Set.univ MeasurableSet.univ
        rw [measure_univ, mul_one, Finset.prod_const, Finset.card_range, rho_none hlam hp] at h
        rw [← h]
        exact measure_mono fun z hz => ⟨fun i _ => hz i, Set.mem_univ _⟩
      exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ofReal_s_lt hlam)) hle) zero_le
    have h := block (rho lam p P) k (fun _ => Set.univ) (fun _ => MeasurableSet.univ) N hNm
    have hN0' : (Measure.infinitePi fun _ : ℕ => rho lam p P) N = 0 := hN0
    rw [hN0', mul_zero] at h
    refine measure_mono_null (fun z hz => ?_) h
    exact ⟨fun _ _ => Set.mem_univ _, hz⟩
  have h1 : ∀ᵐ z ∂stream lam p P, ∀ k, ¬ ∀ i, (z (i + k)).1 = none := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simpa only [not_not] using h0 k
  filter_upwards [h1] with z hz
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  have := hz (a + 1)
  push Not at this
  obtain ⟨i, hi⟩ := this
  exact ⟨i + (a + 1), hi, by omega⟩

/-- The first triple is independent of the stream after the first jump. -/
lemma renew (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) (T : Set (G × Bool × Bool))
    (_hT : MeasurableSet T) (B : Set (ℕ → Option G × Bool)) (hB : MeasurableSet B) :
    stream lam p P {z | out z 0 ∈ T ∧ shift z ∈ B} = tau lam p P T * stream lam p P B := by
  classical
  have := prob_rho (p := p) (P := P) hlam hp
  set S1 : ℕ → Set (Option G × Bool) :=
    fun m => {q | q.1 ≠ none ∧ (q.1.getD 0, decide (0 < m), q.2) ∈ T} with hS1
  set a : ℕ → ℕ → Set (Option G × Bool) :=
    fun m i => if i < m then {q | q.1 = none} else S1 m with ha
  set F : ℕ → Set (ℕ → Option G × Bool) :=
    fun m => {z | (∀ i < m + 1, z i ∈ a m i) ∧ (fun i => z (i + (m + 1))) ∈ B} with hF
  have hS1m : ∀ m, MeasurableSet (S1 m) := fun m => MeasurableSet.of_discrete
  have ham : ∀ m i, MeasurableSet (a m i) := by
    intro m i
    simp only [ha]
    split
    · exact measurableSet_none
    · exact hS1m m
  have hFm : ∀ m, MeasurableSet (F m) := by
    intro m
    have h1 : MeasurableSet {z : ℕ → Option G × Bool | ∀ i < m + 1, z i ∈ a m i} := by
      have : {z : ℕ → Option G × Bool | ∀ i < m + 1, z i ∈ a m i}
          = ⋂ i, ⋂ (_ : i < m + 1), (fun z => z i) ⁻¹' a m i := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (ham m i).preimage (measurable_pi_apply i)
    exact h1.inter (hB.preimage (f := fun (z : ℕ → Option G × Bool) i => z (i + (m + 1)))
      (measurable_pi_iff.2 fun i => measurable_pi_apply _))
  have hFP : ∀ m, stream lam p P (F m)
      = ENNReal.ofReal (sOf lam) ^ m * rho lam p P (S1 m) * stream lam p P B := by
    intro m
    have h := block (rho lam p P) (m + 1) (a m) (ham m) B hB
    have h2 : ∏ i ∈ Finset.range (m + 1), rho lam p P (a m i)
        = ENNReal.ofReal (sOf lam) ^ m * rho lam p P (S1 m) := by
      rw [Finset.prod_range_succ]
      congr 1
      · rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (sOf lam)),
          Finset.prod_const, Finset.card_range]
        intro i hi
        simp only [ha, ite_eq_left (Finset.mem_range.1 hi), rho_none hlam hp]
      · simp only [ha, ite_eq_right (lt_irrefl m)]
    rw [h2] at h
    exact h
  -- on `F m` the first jump is at `m`
  have hfirst : ∀ m (z : ℕ → Option G × Bool), (∀ i < m, (z i).1 = none) → (z m).1 ≠ none →
      jumpAt (fun i => (z i).1) 0 = m := by
    intro m z h0 h1
    rw [jumpAt_eq_iff]
    refine Or.inl ⟨h1, ?_⟩
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi h
    exact h (h0 i (Finset.mem_range.1 hi))
  have hout : ∀ m (z : ℕ → Option G × Bool), (∀ i < m, (z i).1 = none) → (z m).1 ≠ none →
      out z 0 = ((z m).1.getD 0, decide (0 < m), (z m).2) := by
    intro m z h0 h1
    have h : jumpAt (fun i => (z i).1) 0 = m := hfirst m z h0 h1
    have hd : gapDir (fun i => (z i).1) 0 = (z m).1.getD 0 := by
      show (z (jumpAt (fun i => (z i).1) 0)).1.getD 0 = _
      rw [h]
    have hk : gapKeep (fun i => (z i).1) (fun i => (z i).2) 0 = (z m).2 := by
      show (z (jumpAt (fun i => (z i).1) 0)).2 = _
      rw [h]
    have hbit : gapBit (fun i => (z i).1) 0 = decide (0 < m) := by
      show (z 0).1.isNone = _
      cases m with
      | zero =>
        obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 h1
        rw [he]; rfl
      | succ m => rw [h0 0 (Nat.succ_pos m)]; rfl
    unfold out
    rw [hd, hbit, hk]
  have hsplit : ∀ m z, z ∈ F m ↔ ((∀ i < m, (z i).1 = none) ∧ z m ∈ S1 m)
      ∧ (fun i => z (i + (m + 1))) ∈ B := by
    intro m z
    simp only [hF, Set.mem_ofPred_eq]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega)
        simpa only [ha, ite_eq_left hi, Set.mem_ofPred_eq] using this
      · have := h m (by omega)
        simpa only [ha, ite_eq_right (lt_irrefl m)] using this
    · rintro ⟨h0, h1⟩ i hi
      by_cases hlt : i < m
      · simp only [ha, ite_eq_left hlt]; exact h0 i hlt
      · have : i = m := by omega
        subst this
        simp only [ha, ite_eq_right hlt]; exact h1
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun z hm hn => hmn ?_
    rw [hsplit] at hm hn
    rw [← hfirst m z hm.1.1 hm.1.2.1, hfirst n z hn.1.1 hn.1.2.1]
  have hae : ({z | out z 0 ∈ T ∧ shift z ∈ B} : Set (ℕ → Option G × Bool))
      =ᵐ[stream lam p P] (⋃ m, F m : Set (ℕ → Option G × Bool)) := by
    filter_upwards [ae_infinite (p := p) (P := P) hlam hp] with z hz
    refine propext ?_
    show (out z 0 ∈ T ∧ shift z ∈ B) ↔ z ∈ ⋃ m, F m
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      have hex : ∃ i, (z i).1 ≠ none := hz.nonempty
      have hm1 := Nat.find_spec hex
      have hm0 : ∀ i < Nat.find hex, (z i).1 = none := fun i hi =>
        not_not.1 (Nat.find_min hex hi)
      have hj := hfirst _ z hm0 hm1
      refine ⟨Nat.find hex, (hsplit _ z).2 ⟨⟨hm0, hm1, ?_⟩, ?_⟩⟩
      · rwa [hout _ z hm0 hm1] at h1
      · have : shift z = fun i => z (i + (Nat.find hex + 1)) := by
          funext i; simp only [shift, hj]
        rwa [this] at h2
    · rintro ⟨m, hm⟩
      rw [hsplit] at hm
      obtain ⟨⟨h0, h1, hT1⟩, h2⟩ := hm
      have hj := hfirst m z h0 h1
      refine ⟨by rw [hout m z h0 h1]; exact hT1, ?_⟩
      have : shift z = fun i => z (i + (m + 1)) := by
        funext i; simp only [shift, hj]
      rw [this]; exact h2
  rw [measure_congr hae, measure_iUnion hdisj hFm, tsum_congr hFP, ENNReal.tsum_mul_right,
    tsum_first hlam hp T]

/-- The law of the triples of one site. -/
lemma site_law (hlam : 0 < lam) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (stream lam p P).map (fun z n => out z n)
      = Measure.infinitePi fun _ : ℕ => tau lam p P := by
  have := prob_rho (p := p) (P := P) hlam hp
  have htau : IsProbabilityMeasure (tau lam p P) := by
    constructor
    rw [← tsum_first hlam hp Set.univ]
    have h := renew (p := p) (P := P) hlam hp Set.univ MeasurableSet.univ Set.univ
      MeasurableSet.univ
    rw [tsum_first hlam hp Set.univ]
    simpa using h.symm
  have hbox : ∀ (N : ℕ) (t : ℕ → Set (G × Bool × Bool)), (∀ i, MeasurableSet (t i)) →
      MeasurableSet {z : ℕ → Option G × Bool | ∀ n < N, out z n ∈ t n} := by
    intro N t ht
    have : {z : ℕ → Option G × Bool | ∀ n < N, out z n ∈ t n}
        = ⋂ n, ⋂ (_ : n < N), (fun z => out z n) ⁻¹' t n := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (ht n).preimage ((measurable_pi_apply n).comp measurable_out)
  have key : ∀ (N : ℕ) (t : ℕ → Set (G × Bool × Bool)), (∀ i, MeasurableSet (t i)) →
      stream lam p P {z | ∀ n < N, out z n ∈ t n} = ∏ n ∈ Finset.range N, tau lam p P (t n) := by
    intro N
    induction N with
    | zero => intro t _; simp
    | succ N ih =>
      intro t ht
      have hae : ({z | ∀ n < N + 1, out z n ∈ t n} : Set (ℕ → Option G × Bool))
          =ᵐ[stream lam p P] ({z | out z 0 ∈ t 0
            ∧ shift z ∈ {w | ∀ n < N, out w n ∈ t (n + 1)}} : Set (ℕ → Option G × Bool)) := by
        filter_upwards [ae_infinite (p := p) (P := P) hlam hp] with z hz
        refine propext ?_
        show (∀ n < N + 1, out z n ∈ t n)
          ↔ (out z 0 ∈ t 0 ∧ ∀ n < N, out (shift z) n ∈ t (n + 1))
        constructor
        · intro h
          refine ⟨h 0 (Nat.succ_pos N), fun n hn => ?_⟩
          rw [← out_succ z hz]
          exact h (n + 1) (Nat.succ_lt_succ hn)
        · rintro ⟨h0, h1⟩ n hn
          cases n with
          | zero => exact h0
          | succ n =>
            rw [out_succ z hz]
            exact h1 n (Nat.lt_of_succ_lt_succ hn)
      rw [measure_congr hae, renew hlam hp _ (ht 0) _ (hbox N _ fun i => ht _),
        ih _ (fun i => ht _), Finset.prod_range_succ', mul_comm]
  refine eq_infinitePi_of_range _ _ fun N t ht => ?_
  rw [Measure.map_apply measurable_out
    (MeasurableSet.pi (Finset.range N).countable_toSet fun i _ => ht i), ← key N t ht]
  congr 1
  ext z
  simp [Set.mem_pi]

/-- A sequence of pairs, as a pair of sequences. -/
def unz {α β : Type*} (w : ℕ → α × β) : (ℕ → α) × (ℕ → β) :=
  (fun i => (w i).1, fun i => (w i).2)

lemma measurable_unz {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (unz : (ℕ → α × β) → (ℕ → α) × (ℕ → β)) := by
  unfold unz; fun_prop

lemma unz_infinitePi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.infinitePi fun _ : ℕ => μ.prod ν).map unz
      = (Measure.infinitePi fun _ : ℕ => μ).prod (Measure.infinitePi fun _ : ℕ => ν) := by
  rw [← zip_infinitePi (fun _ : ℕ => μ) (fun _ : ℕ => ν),
    Measure.map_map measurable_unz (by fun_prop)]
  have : (unz ∘ fun (z : (ℕ → α) × (ℕ → β)) i => (z.1 i, z.2 i)) = id := rfl
  rw [this, Measure.map_id]

end Renewal

end Gap

open Gap in
theorem GapLawPiece_holds : GapLawPiece := by
  intro G _ _ _ _ _ _ P _ lam p hlam hp one read target
  have := prob_sleep (P := P) hlam
  have := prob_coin hp
  have := prob_coin (sOf_mem hlam)
  have := prob_rho (P := P) hlam hp
  have : IsProbabilityMeasure one := by dsimp only [one]; infer_instance
  set zip : (ℕ → Option G) × (ℕ → Bool) → ℕ → Option G × Bool := fun w i => (w.1 i, w.2 i)
    with hzip_def
  have hzm : Measurable zip := by rw [hzip_def]; fun_prop
  have hzip : one.map zip = stream lam p P :=
    zip_infinitePi (fun _ : ℕ => sleepLaw P lam) (fun _ : ℕ => coin p)
  have hread : read = Prod.map id unz ∘ unz ∘ (fun z n => out z n) ∘ zip := rfl
  have h23 : Measurable (Prod.map (id : (ℕ → G) → ℕ → G)
      (unz : (ℕ → Bool × Bool) → (ℕ → Bool) × (ℕ → Bool))) :=
    measurable_id.prodMap measurable_unz
  have hrm : Measurable read := by
    rw [hread]
    exact h23.comp (measurable_unz.comp (measurable_out.comp hzm))
  have hmain : one.map read = target := by
    rw [hread, ← Measure.map_map h23 (measurable_unz.comp (measurable_out.comp hzm)),
      ← Measure.map_map measurable_unz (measurable_out.comp hzm),
      ← Measure.map_map measurable_out hzm, hzip, site_law hlam hp]
    unfold tau
    rw [unz_infinitePi, ← Measure.map_prod_map _ _ measurable_id measurable_unz, Measure.map_id,
      unz_infinitePi]
  refine ⟨?_, hmain, fun V _ => ?_⟩
  · have h := ae_infinite (p := p) (P := P) hlam hp
    rw [← hzip] at h
    exact ae_of_ae_map hzm.aemeasurable h
  · rw [Measure.infinitePi_map_pi _ (fun _ => hrm)]
    simp only [hmain]

end ArwLongrange
