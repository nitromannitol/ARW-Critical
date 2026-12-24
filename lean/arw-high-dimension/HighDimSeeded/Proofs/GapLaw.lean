/-
The stacks, read jump by jump, are i.i.d. triples (sleep run present, direction, retention).
-/
import HighDimSeeded.TailPieces

set_option autoImplicit false

open MeasureTheory
open ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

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

section Site

variable {d : ℕ}

/-- Every set of instructions is measurable. -/
lemma msInstr (S : Set (Instr d)) : MeasurableSet S := trivial

/-- The direction of an instruction. -/
def dirOf : Instr d → Site d
  | some e => nbr (0 : Site d) e
  | none => 0

lemma jumpDir_eq (I : ℕ → Instr d) (n : ℕ) : jumpDir I n = dirOf (I (jumpAt I n)) := by
  unfold jumpDir dirOf
  cases I (jumpAt I n) <;> rfl

lemma jumpAt_eq_iff (I : ℕ → Instr d) (n k : ℕ) :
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

lemma measurableSet_instr (k : ℕ) : MeasurableSet {I : ℕ → Instr d | I k ≠ none} :=
  show MeasurableSet ((fun I : ℕ → Instr d => I k) ⁻¹' {a : Instr d | a ≠ none}) from
    measurable_pi_apply k (msInstr _)

lemma measurable_jumpAt (n : ℕ) : Measurable fun I : ℕ → Instr d => jumpAt I n := by
  classical
  refine measurable_to_countable' fun k => ?_
  have hp : ∀ k, MeasurableSet {I : ℕ → Instr d | I k ≠ none} :=
    fun k => measurableSet_instr k
  have hc : ∀ k, Measurable fun I : ℕ → Instr d => Nat.count (fun i => I i ≠ none) k := by
    intro k
    simp only [Nat.count_eq_card_filter_range, Finset.card_filter]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hp i) measurable_const measurable_const
  have hA : ∀ m, MeasurableSet
      {I : ℕ → Instr d | I m ≠ none ∧ Nat.count (fun i => I i ≠ none) m = n} :=
    fun m => (hp m).inter (hc m (measurableSet_singleton n))
  have : (fun I : ℕ → Instr d => jumpAt I n) ⁻¹' {k}
      = {I | I k ≠ none ∧ Nat.count (fun i => I i ≠ none) k = n}
        ∪ ({_I | k = 0} ∩ ⋂ m, {I | I m ≠ none ∧ Nat.count (fun i => I i ≠ none) m = n}ᶜ) := by
    ext I
    simp only [Set.mem_preimage, Set.mem_singleton_iff, jumpAt_eq_iff, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  rw [this]
  exact (hA k).union ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (hA m).compl))

/-- The triple read at the `n`-th jump. -/
noncomputable def out (z : ℕ → Instr d × Bool) (n : ℕ) : Bool × Site d × Bool :=
  (gapBit (fun i => (z i).1) n, jumpDir (fun i => (z i).1) n,
    (z (jumpAt (fun i => (z i).1) n)).2)

/-- The stream after the first jump. -/
noncomputable def shift (z : ℕ → Instr d × Bool) : ℕ → Instr d × Bool :=
  fun i => z (i + (jumpAt (fun i => (z i).1) 0 + 1))

lemma measurable_fsts : Measurable fun (z : ℕ → Instr d × Bool) i => (z i).1 :=
  measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)

lemma measurable_at {β : Type*} [MeasurableSpace β] {f : (ℕ → β) → ℕ} (hf : Measurable f) :
    Measurable fun z : ℕ → β => z (f z) := by
  have h : Measurable fun q : (ℕ → β) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact h.comp (measurable_id.prodMk hf)

lemma measurable_jumpAt' (n : ℕ) :
    Measurable fun z : ℕ → Instr d × Bool => jumpAt (fun i => (z i).1) n :=
  (measurable_jumpAt n).comp measurable_fsts

lemma measurable_dirOf : Measurable (dirOf : Instr d → Site d) := fun _ _ => msInstr _

lemma measurable_out : Measurable fun (z : ℕ → Instr d × Bool) (n : ℕ) => out z n := by
  refine measurable_pi_iff.2 fun n => ?_
  have hj : ∀ n, Measurable fun z : ℕ → Instr d × Bool => jumpAt (fun i => (z i).1) n :=
    measurable_jumpAt'
  have hz : Measurable fun z : ℕ → Instr d × Bool => z (jumpAt (fun i => (z i).1) n) :=
    measurable_at (hj n)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (measurable_snd.comp hz))
  · have : Measurable fun q : ℕ × ℕ => decide (q.1 < q.2) := measurable_of_countable _
    have h1 : Measurable fun z : ℕ → Instr d × Bool =>
        if n = 0 then 0 else jumpAt (fun i => (z i).1) (n - 1) + 1 := by
      split
      · exact measurable_const
      · exact (measurable_of_countable (fun k : ℕ => k + 1)).comp (hj _)
    exact this.comp (h1.prodMk (hj n))
  · simp only [jumpDir_eq]
    exact measurable_dirOf.comp (measurable_fst.comp hz)

lemma measurable_shift : Measurable (shift : (ℕ → Instr d × Bool) → ℕ → Instr d × Bool) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact measurable_at (f := fun z : ℕ → Instr d × Bool => i + (jumpAt (fun i => (z i).1) 0 + 1))
    ((measurable_of_countable (fun k : ℕ => i + (k + 1))).comp (measurable_jumpAt' 0))

/-- With infinitely many jumps, the shifted stream reads the later jumps. -/
lemma out_succ (z : ℕ → Instr d × Bool) (hz : {i | (z i).1 ≠ none}.Infinite) (n : ℕ) :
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
  · unfold gapBit
    rw [decide_eq_decide]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    cases n with
    | zero =>
      have := hat 0
      simp only [ite_true, zero_add] at this ⊢
      rw [hj0]; omega
    | succ n =>
      have h1 := hat n
      have h2 := hat (n + 1)
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      omega
  · simp only [jumpDir_eq]
    exact (congrArg (fun w : Instr d × Bool => dirOf w.1) (hzz n)).symm
  · exact (congrArg (fun w : Instr d × Bool => w.2) (hzz n)).symm

end Site

section Law

variable (d : ℕ) (lam p : ℝ)

/-- One entry of the pair of stacks. -/
noncomputable def rho : Measure (Instr d × Bool) := (instrLaw d lam).prod (coin01 p)

/-- The law of one triple. -/
noncomputable def tau : Measure (Bool × Site d × Bool) :=
  (coin01 (sOf lam)).prod ((stepLaw d).prod (coin01 p))

variable {d lam}

/-- The jump part of the instruction law. -/
noncomputable def jumps (d : ℕ) (lam : ℝ) : Measure (Instr d) :=
  ∑ e : Fin d × Bool, ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) • Measure.dirac (some e)

lemma instrLaw_eq : instrLaw d lam
    = ENNReal.ofReal (lam / (1 + lam)) • Measure.dirac none + jumps d lam := rfl

lemma jumps_map (hd : 0 < d) (hlam : 0 < lam) :
    (jumps d lam).map dirOf = ENNReal.ofReal (1 / (1 + lam)) • stepLaw d := by
  have h2d : (0 : ℝ) < 2 * d := by positivity
  have hc : ENNReal.ofReal (1 / ((1 + lam) * (2 * d)))
      = ENNReal.ofReal (1 / (1 + lam)) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    have hn : ((2 * d : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
      rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [hn, ← ENNReal.ofReal_inv_of_pos h2d, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  unfold jumps stepLaw
  rw [ite_eq_left hd, smul_smul, ← hc, Finset.smul_sum,
    ← Measure.mapₗ_apply_of_measurable measurable_dirOf, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, Measure.mapₗ_apply_of_measurable measurable_dirOf,
    Measure.map_dirac' measurable_dirOf]
  rfl

lemma ofReal_s_lt (hlam : 0 < lam) : ENNReal.ofReal (lam / (1 + lam)) < 1 := by
  rw [ENNReal.ofReal_lt_one, div_lt_one (by positivity)]
  linarith

lemma ofReal_u (hlam : 0 < lam) :
    ENNReal.ofReal (1 / (1 + lam)) = 1 - ENNReal.ofReal (lam / (1 + lam)) := by
  have h : (1 : ℝ) / (1 + lam) = 1 - lam / (1 + lam) := by
    field_simp
    ring
  rw [h, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

lemma prob_instr (hd : 0 < d) (hlam : 0 < lam) : IsProbabilityMeasure (instrLaw d lam) := by
  constructor
  have h1 : jumps d lam Set.univ = ENNReal.ofReal (1 / (1 + lam)) := by
    have : IsProbabilityMeasure (stepLaw d) := by
      constructor
      unfold stepLaw
      rw [ite_eq_left hd]
      simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul, mul_comm d 2]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : 2 * d ≠ 0))
        (ENNReal.natCast_ne_top _)
    have h := congrArg (fun μ : Measure (Site d) => μ Set.univ) (jumps_map hd hlam)
    rwa [Measure.map_apply measurable_dirOf MeasurableSet.univ, Set.preimage_univ,
      Measure.smul_apply, measure_univ (μ := stepLaw d), smul_eq_mul, mul_one] at h
  rw [instrLaw_eq, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one, h1,
    ofReal_u hlam]
  exact add_tsub_cancel_of_le (ofReal_s_lt hlam).le

variable {p}

/-- The measure of the entries which jump and give a triple in `T`. -/
lemma rho_jump (hd : 0 < d) (hlam : 0 < lam) (b : Bool) (T : Set (Bool × Site d × Bool))
    (hT : MeasurableSet T) :
    rho d lam p {q | q.1 ≠ none ∧ (b, dirOf q.1, q.2) ∈ T}
      = ENNReal.ofReal (1 / (1 + lam))
          * ((stepLaw d).prod (coin01 p)) (Prod.mk b ⁻¹' T) := by
  have : IsFiniteMeasure (jumps d lam) := by
    have := prob_instr (d := d) hd hlam
    exact isFiniteMeasure_of_le (instrLaw d lam)
      (by rw [instrLaw_eq]; exact Measure.le_add_left le_rfl)
  set E : Set (Instr d × Bool) := {q | q.1 ≠ none ∧ (b, dirOf q.1, q.2) ∈ T} with hE
  set F : Set (Site d × Bool) := Prod.mk b ⁻¹' T with hF
  have hg : Measurable (Prod.map (dirOf : Instr d → Site d) (id : Bool → Bool)) :=
    measurable_dirOf.prodMap measurable_id
  have hFm : MeasurableSet F := hT.preimage measurable_prodMk_left
  have hEF : E = {q | q.1 ≠ none} ∩ Prod.map dirOf id ⁻¹' F := rfl
  have hne : MeasurableSet {q : Instr d × Bool | q.1 ≠ none} :=
    measurable_fst (msInstr {a : Instr d | a ≠ none})
  have hEm : MeasurableSet E := hEF ▸ hne.inter (hFm.preimage hg)
  have h0 : ((Measure.dirac (none : Instr d)).prod (coin01 p)) E = 0 := by
    refine measure_mono_null
      (t := (({none} : Set (Instr d)) ×ˢ (Set.univ : Set Bool))ᶜ) ?_ ?_
    · intro q hq
      simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      exact hq.1
    · rw [prob_compl_eq_zero_iff
        ((msInstr {(none : Instr d)}).prod MeasurableSet.univ),
        Measure.prod_prod, measure_univ, mul_one, Measure.dirac_apply_of_mem (Set.mem_singleton
            (none : Instr d))]
  have h1 : ((jumps d lam).prod (coin01 p)) E
      = ((jumps d lam).prod (coin01 p)) (Prod.map dirOf id ⁻¹' F) := by
    refine measure_congr ?_
    have hz : ((jumps d lam).prod (coin01 p)) {q | q.1 ≠ none}ᶜ = 0 := by
      have : {q : Instr d × Bool | q.1 ≠ none}ᶜ = {none} ×ˢ Set.univ := by
        ext q; simp
      rw [this, Measure.prod_prod]
      have : jumps d lam {none} = 0 := by
        unfold jumps
        simp [Measure.dirac_apply' _ (msInstr {(none : Instr d)})]
      rw [this, zero_mul]
    rw [hEF]
    exact inter_ae_eq_right_of_ae_eq_univ (ae_eq_univ.2 hz)
  unfold rho
  rw [instrLaw_eq, Measure.add_prod, Measure.prod_smul_left, Measure.add_apply,
    Measure.smul_apply, h0, smul_zero, zero_add, h1, ← Measure.map_apply hg hFm,
    ← Measure.map_prod_map _ _ measurable_dirOf measurable_id, jumps_map hd hlam, Measure.map_id,
    Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul]

/-- The weights of the first triple add up. -/
lemma tsum_first (hd : 0 < d) (hlam : 0 < lam) (T : Set (Bool × Site d × Bool))
    (hT : MeasurableSet T) :
    ∑' m : ℕ, ENNReal.ofReal (lam / (1 + lam)) ^ m
        * rho d lam p {q | q.1 ≠ none ∧ (decide (0 < m), dirOf q.1, q.2) ∈ T}
      = tau d lam p T := by
  set s : ℝ≥0∞ := ENNReal.ofReal (lam / (1 + lam)) with hs
  set π := (stepLaw d).prod (coin01 p) with hπ
  have : IsProbabilityMeasure (stepLaw d) := by
    have h := congrArg (fun μ : Measure (Site d) => μ Set.univ) (jumps_map hd hlam)
    have hi := prob_instr (d := d) hd hlam
    constructor
    unfold stepLaw
    rw [ite_eq_left hd]
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, smul_eq_mul, mul_comm d 2]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : 2 * d ≠ 0))
      (ENNReal.natCast_ne_top _)
  have hsum : tau d lam p T = s * π (Prod.mk true ⁻¹' T)
      + ENNReal.ofReal (1 / (1 + lam)) * π (Prod.mk false ⁻¹' T) := by
    have hs1 : max (0 : ℝ) (min (sOf lam) 1) = lam / (1 + lam) := by
      unfold sOf
      rw [min_eq_left ((div_le_one (by positivity)).2 (by linarith)),
        max_eq_right (by positivity)]
    have hu : (1 : ℝ) - lam / (1 + lam) = 1 / (1 + lam) := by
      field_simp
      ring
    unfold tau coin01 coin
    rw [hs1, hu, Measure.prod_apply hT, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    rfl
  have hu1 : ENNReal.ofReal (1 / (1 + lam)) = 1 - s := ofReal_u hlam
  have hs0 : 1 - s ≠ 0 := by
    rw [ne_eq, tsub_eq_zero_iff_le, not_le]; exact ofReal_s_lt hlam
  have hst : 1 - s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [hsum, tsum_eq_zero_add' ENNReal.summable, add_comm]
  congr 1
  · have : ∀ m : ℕ, s ^ (m + 1)
        * rho d lam p {q | q.1 ≠ none ∧ (decide (0 < m + 1), dirOf q.1, q.2) ∈ T}
        = s ^ m * (s * ((1 - s) * π (Prod.mk true ⁻¹' T))) := by
      intro m
      have : decide (0 < m + 1) = true := by simp
      rw [this, rho_jump hd hlam true T hT, hu1, pow_succ, mul_assoc]
    rw [tsum_congr this, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_left_comm,
      ← mul_assoc ((1 - s)⁻¹), ENNReal.inv_mul_cancel hs0 hst, one_mul]
  · rw [pow_zero, one_mul]
    exact rho_jump hd hlam false T hT

end Law

section Renewal

variable {d : ℕ} {lam p : ℝ}

/-- The stream of one site. -/
noncomputable abbrev stream (d : ℕ) (lam p : ℝ) : Measure (ℕ → Instr d × Bool) :=
  Measure.infinitePi fun _ : ℕ => rho d lam p

lemma prob_rho (hd : 0 < d) (hlam : 0 < lam) : IsProbabilityMeasure (rho d lam p) := by
  have := prob_instr (d := d) hd hlam
  unfold rho
  infer_instance

lemma rho_none (_hd : 0 < d) (_hlam : 0 < lam) :
    rho d lam p {q | q.1 = none} = ENNReal.ofReal (lam / (1 + lam)) := by
  have h : {q : Instr d × Bool | q.1 = none} = {none} ×ˢ Set.univ := by
    ext q; simp
  rw [rho, h, Measure.prod_prod, measure_univ, mul_one, instrLaw_eq, Measure.add_apply]
  have h0 : jumps d lam {none} = 0 := by
    unfold jumps
    simp [Measure.dirac_apply' _ (msInstr {(none : Instr d)})]
  rw [h0, add_zero, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (none :
      Instr d)), smul_eq_mul, mul_one]

lemma measurableSet_none : MeasurableSet {q : Instr d × Bool | q.1 = none} :=
  measurable_fst (msInstr {a : Instr d | a = none})

/-- Almost every stream jumps infinitely often. -/
lemma ae_infinite (hd : 0 < d) (hlam : 0 < lam) :
    ∀ᵐ z ∂stream d lam p, {i | (z i).1 ≠ none}.Infinite := by
  have := prob_rho (p := p) hd hlam
  have h0 : ∀ k, stream d lam p {z | ∀ i, (z (i + k)).1 = none} = 0 := by
    intro k
    set N : Set (ℕ → Instr d × Bool) := {z | ∀ i, (z i).1 = none} with hN
    have hNm : MeasurableSet N := by
      have : N = ⋂ i, (fun z => z i) ⁻¹' {q : Instr d × Bool | q.1 = none} := by
        ext; simp [hN]
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_none.preimage (measurable_pi_apply i)
    have hN0 : stream d lam p N = 0 := by
      have hle : ∀ n : ℕ, stream d lam p N ≤ ENNReal.ofReal (lam / (1 + lam)) ^ n := by
        intro n
        have h := block (rho d lam p) n (fun _ => {q | q.1 = none}) (fun _ => measurableSet_none)
          Set.univ MeasurableSet.univ
        rw [measure_univ, mul_one, Finset.prod_const, Finset.card_range, rho_none hd hlam] at h
        rw [← h]
        exact measure_mono fun z hz => ⟨fun i _ => hz i, Set.mem_univ _⟩
      exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
        (ofReal_s_lt hlam)) hle) zero_le
    have h := block (rho d lam p) k (fun _ => Set.univ) (fun _ => MeasurableSet.univ) N hNm
    have hN0' : (Measure.infinitePi fun _ : ℕ => rho d lam p) N = 0 := hN0
    rw [hN0', mul_zero] at h
    refine measure_mono_null (fun z hz => ?_) h
    exact ⟨fun _ _ => Set.mem_univ _, hz⟩
  have h1 : ∀ᵐ z ∂stream d lam p, ∀ k, ¬ ∀ i, (z (i + k)).1 = none := by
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
lemma renew (hd : 0 < d) (hlam : 0 < lam) (T : Set (Bool × Site d × Bool)) (hT : MeasurableSet T)
    (B : Set (ℕ → Instr d × Bool)) (hB : MeasurableSet B) :
    stream d lam p {z | out z 0 ∈ T ∧ shift z ∈ B} = tau d lam p T * stream d lam p B := by
  classical
  have := prob_rho (p := p) hd hlam
  set S1 : ℕ → Set (Instr d × Bool) :=
    fun m => {q | q.1 ≠ none ∧ (decide (0 < m), dirOf q.1, q.2) ∈ T} with hS1
  set a : ℕ → ℕ → Set (Instr d × Bool) :=
    fun m i => if i < m then {q | q.1 = none} else S1 m with ha
  set F : ℕ → Set (ℕ → Instr d × Bool) :=
    fun m => {z | (∀ i < m + 1, z i ∈ a m i) ∧ (fun i => z (i + (m + 1))) ∈ B} with hF
  have hS1m : ∀ m, MeasurableSet (S1 m) := by
    intro m
    have h1 : MeasurableSet {q : Instr d × Bool | q.1 ≠ none} :=
      measurable_fst (msInstr {a : Instr d | a ≠ none})
    have h2 : Measurable fun q : Instr d × Bool => (decide (0 < m), dirOf q.1, q.2) :=
      measurable_const.prodMk ((measurable_dirOf.comp measurable_fst).prodMk measurable_snd)
    exact h1.inter (hT.preimage h2)
  have ham : ∀ m i, MeasurableSet (a m i) := by
    intro m i
    simp only [ha]
    split
    · exact measurableSet_none
    · exact hS1m m
  have hFm : ∀ m, MeasurableSet (F m) := by
    intro m
    have h1 : MeasurableSet {z : ℕ → Instr d × Bool | ∀ i < m + 1, z i ∈ a m i} := by
      have : {z : ℕ → Instr d × Bool | ∀ i < m + 1, z i ∈ a m i}
          = ⋂ i, ⋂ (_ : i < m + 1), (fun z => z i) ⁻¹' a m i := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        (ham m i).preimage (measurable_pi_apply i)
    exact h1.inter (hB.preimage (f := fun (z : ℕ → Instr d × Bool) i => z (i + (m + 1)))
      (measurable_pi_iff.2 fun i => measurable_pi_apply _))
  have hFP : ∀ m, stream d lam p (F m)
      = ENNReal.ofReal (lam / (1 + lam)) ^ m * rho d lam p (S1 m) * stream d lam p B := by
    intro m
    have h := block (rho d lam p) (m + 1) (a m) (ham m) B hB
    have h2 : ∏ i ∈ Finset.range (m + 1), rho d lam p (a m i)
        = ENNReal.ofReal (lam / (1 + lam)) ^ m * rho d lam p (S1 m) := by
      rw [Finset.prod_range_succ]
      congr 1
      · rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (lam / (1 + lam))),
          Finset.prod_const, Finset.card_range]
        intro i hi
        simp only [ha, ite_eq_left (Finset.mem_range.1 hi), rho_none hd hlam]
      · simp only [ha, ite_eq_right (lt_irrefl m)]
    rw [h2] at h
    exact h
  -- on `F m` the first jump is at `m`
  have hfirst : ∀ m (z : ℕ → Instr d × Bool), (∀ i < m, (z i).1 = none) → (z m).1 ≠ none →
      jumpAt (fun i => (z i).1) 0 = m := by
    intro m z h0 h1
    rw [jumpAt_eq_iff]
    refine Or.inl ⟨h1, ?_⟩
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi h
    exact h (h0 i (Finset.mem_range.1 hi))
  have hout : ∀ m (z : ℕ → Instr d × Bool), jumpAt (fun i => (z i).1) 0 = m →
      out z 0 = (decide (0 < m), dirOf (z m).1, (z m).2) := by
    intro m z h
    simp only [out, gapBit, jumpDir_eq, ite_true, h]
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
  have hae : ({z | out z 0 ∈ T ∧ shift z ∈ B} : Set (ℕ → Instr d × Bool))
      =ᵐ[stream d lam p] (⋃ m, F m : Set (ℕ → Instr d × Bool)) := by
    filter_upwards [ae_infinite (p := p) hd hlam] with z hz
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
      · rwa [hout _ z hj] at h1
      · have : shift z = fun i => z (i + (Nat.find hex + 1)) := by
          funext i; simp only [shift, hj]
        rwa [this] at h2
    · rintro ⟨m, hm⟩
      rw [hsplit] at hm
      obtain ⟨⟨h0, h1, hT1⟩, h2⟩ := hm
      have hj := hfirst m z h0 h1
      refine ⟨by rw [hout m z hj]; exact hT1, ?_⟩
      have : shift z = fun i => z (i + (m + 1)) := by
        funext i; simp only [shift, hj]
      rw [this]; exact h2
  rw [measure_congr hae, measure_iUnion hdisj hFm, tsum_congr hFP, ENNReal.tsum_mul_right,
    tsum_first hd hlam T hT]

/-- The law of the triples of one site. -/
theorem site_law (hd : 0 < d) (hlam : 0 < lam) :
    (stream d lam p).map (fun z n => out z n)
      = Measure.infinitePi fun _ : ℕ => tau d lam p := by
  have := prob_rho (p := p) hd hlam
  have htau : IsProbabilityMeasure (tau d lam p) := by
    constructor
    rw [← tsum_first hd hlam Set.univ MeasurableSet.univ]
    have h := renew (p := p) hd hlam Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
    rw [tsum_first hd hlam Set.univ MeasurableSet.univ]
    simpa using h.symm
  have hbox : ∀ (N : ℕ) (t : ℕ → Set (Bool × Site d × Bool)), (∀ i, MeasurableSet (t i)) →
      MeasurableSet {z : ℕ → Instr d × Bool | ∀ n < N, out z n ∈ t n} := by
    intro N t ht
    have : {z : ℕ → Instr d × Bool | ∀ n < N, out z n ∈ t n}
        = ⋂ n, ⋂ (_ : n < N), (fun z => out z n) ⁻¹' t n := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (ht n).preimage ((measurable_pi_apply n).comp measurable_out)
  have key : ∀ (N : ℕ) (t : ℕ → Set (Bool × Site d × Bool)), (∀ i, MeasurableSet (t i)) →
      stream d lam p {z | ∀ n < N, out z n ∈ t n} = ∏ n ∈ Finset.range N, tau d lam p (t n) := by
    intro N
    induction N with
    | zero => intro t _; simp
    | succ N ih =>
      intro t ht
      have hae : ({z | ∀ n < N + 1, out z n ∈ t n} : Set (ℕ → Instr d × Bool))
          =ᵐ[stream d lam p] ({z | out z 0 ∈ t 0
            ∧ shift z ∈ {w | ∀ n < N, out w n ∈ t (n + 1)}} : Set (ℕ → Instr d × Bool)) := by
        filter_upwards [ae_infinite (p := p) hd hlam] with z hz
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
      rw [measure_congr hae, renew hd hlam _ (ht 0) _ (hbox N _ fun i => ht _),
        ih _ (fun i => ht _), Finset.prod_range_succ', mul_comm]
  refine eq_infinitePi_of_range _ _ fun N t ht => ?_
  rw [Measure.map_apply measurable_out
    (MeasurableSet.pi (Finset.range N).countable_toSet fun i _ => ht i), ← key N t ht]
  congr 1
  ext z
  simp [Set.mem_pi]

end Renewal

end Gap

open Gap in
theorem GapLawStmt_holds : GapLawStmt := by
  intro d lam p hd hlam _
  have := prob_instr (d := d) hd hlam
  have := prob_rho (p := p) hd hlam
  have hzip := zip_infinitePi
    (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
    (fun _ : Site d => Measure.infinitePi fun _ : ℕ => coin01 p)
  have hzipn := zip_infinitePi (fun _ : ℕ => instrLaw d lam) (fun _ : ℕ => coin01 p)
  set f : (ℕ → Instr d) × (ℕ → Bool) → ℕ → Bool × Site d × Bool :=
    fun w n => out (fun i => (w.1 i, w.2 i)) n with hf
  have hzm : Measurable fun (w : (ℕ → Instr d) × (ℕ → Bool)) (i : ℕ) => (w.1 i, w.2 i) := by
    fun_prop
  have hfm : Measurable f := measurable_out.comp hzm
  have hsite : ((Measure.infinitePi fun _ : ℕ => instrLaw d lam).prod
      (Measure.infinitePi fun _ : ℕ => coin01 p)).map f
      = Measure.infinitePi fun _ : ℕ => tau d lam p := by
    have : f = (fun z n => out z n) ∘ fun w i => (w.1 i, w.2 i) := rfl
    rw [this, ← Measure.map_map measurable_out hzm, hzipn]
    exact site_law hd hlam
  have hz : Measurable fun (z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (x : Site d) =>
      (z.1 x, z.2 x) := by fun_prop
  have hF : Measurable fun (w : Site d → (ℕ → Instr d) × (ℕ → Bool)) x => f (w x) :=
    measurable_pi_iff.2 fun x => hfm.comp (measurable_pi_apply x)
  have hcomp : (fun (z : (Site d → ℕ → Instr d) × (Site d → ℕ → Bool)) (x : Site d) (n : ℕ) =>
        (gapBit (z.1 x) n, jumpDir (z.1 x) n, z.2 x (jumpAt (z.1 x) n)))
      = (fun w x => f (w x)) ∘ fun z x => (z.1 x, z.2 x) := rfl
  rw [hcomp, ← Measure.map_map hF hz, hzip, Measure.infinitePi_map_pi _ (fun _ => hfm)]
  simp only [hsite]
  rfl

end ArwHighDim.Seeded
