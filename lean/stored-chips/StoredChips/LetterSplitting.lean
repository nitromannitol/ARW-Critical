import StoredChips.Claims.StackReading

/-!
Splitting the letters at one site into the first `n` and the remaining ones,
and putting one more value in front of the sequence at one site, under a product law.

The maps `consSeq` and the two lemmas that they keep a product law are copied from the library
`arw-stacks`, file `ArwStacks/ChainLaw.lean`.
-/

open MeasureTheory
open scoped ENNReal

namespace HeightStacks

/-! ### One more letter in front -/

/-- Put `a` in front of a sequence. -/
def consSeq {α : Type*} (a : α) (x : ℕ → α) : ℕ → α := fun k => Nat.casesOn k a x

lemma measurable_consSeq {α : Type*} [MeasurableSpace α] :
    Measurable fun q : α × (ℕ → α) => consSeq q.1 q.2 := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

lemma consSeq_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : α × (ℕ → α) => consSeq q.1 q.2)
      (μ.prod (Measure.infinitePi fun _ : ℕ => μ)) (Measure.infinitePi fun _ : ℕ => μ) := by
  have hm : Measurable fun q : α × (ℕ → α) => consSeq q.1 q.2 := measurable_consSeq
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  set s' := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  have h1 : (fun q : α × (ℕ → α) => consSeq q.1 q.2) ⁻¹' Set.pi s t
      = (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi s' (fun k => t (k + 1)) := by
    ext ⟨a, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hs',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) hk⟩
      split_ifs with h0
      exacts [h 0 h0, Set.mem_univ a]
    · rintro ⟨h0, h2⟩ k hk
      cases k with
      | zero => rwa [ite_eq_left hk] at h0
      | succ k => exact h2 k hk
  have h2 : s.filter (¬ · = 0) = s'.image Nat.succ := by
    ext k
    cases k <;> simp [hs']
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => ht (k + 1)),
    ← Finset.prod_filter_mul_prod_filter_not s (· = 0), h2,
    Finset.prod_image Nat.succ_injective.injOn, Finset.filter_eq']
  split_ifs <;> simp

variable {V : Type*} [DecidableEq V]

/-- One more letter in front at the site `i`. -/
def consAt {α : Type*} (i : V) (a : α) (f : V → ℕ → α) : V → ℕ → α :=
  Function.update f i (consSeq a (f i))

/-- The sequences after the first `n` letters at the site `i`. -/
def dropAt {α : Type*} (i : V) (n : ℕ) (f : V → ℕ → α) : V → ℕ → α :=
  Function.update f i fun k => f i (k + n)

lemma measurable_consAt {α : Type*} [MeasurableSpace α] (i : V) (a : α) :
    Measurable (consAt (α := α) i a) := by
  refine Measurable.of_eval fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [consAt, Function.update_self]
    exact measurable_consSeq.comp (measurable_const.prodMk (measurable_pi_apply j))
  · simp only [consAt, Function.update_of_ne hj]
    exact measurable_pi_apply j

lemma measurable_dropAt {α : Type*} [MeasurableSpace α] (i : V) (n : ℕ) :
    Measurable (dropAt (α := α) i n) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [dropAt, Function.update_self]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [dropAt, Function.update_of_ne hj]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

lemma dropAt_consAt {α : Type*} (i : V) (n : ℕ) (a : α) (f : V → ℕ → α) :
    dropAt i (n + 1) (consAt i a f) = dropAt i n f := by
  funext j k
  rcases eq_or_ne j i with rfl | hj
  · simp only [dropAt, consAt, Function.update_self, ← Nat.add_assoc]
    rfl
  · simp only [dropAt, consAt, Function.update_of_ne hj]

lemma dropAt_zero {α : Type*} (i : V) (f : V → ℕ → α) : dropAt i 0 f = f := by
  simp [dropAt]

variable [Fintype V]

/-- A map which keeps the law of one coordinate, fed by an independent variable, keeps the product
law. -/
lemma site_preserving {X : V → Type*} [∀ i, MeasurableSpace (X i)] {α : Type*} [MeasurableSpace α]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (κ : Measure α)
    [IsProbabilityMeasure κ] (i : V) (f : α × X i → X i)
    (hf : MeasurePreserving f (κ.prod (μ i)) (μ i)) :
    MeasurePreserving (fun q : α × (∀ j, X j) => Function.update q.2 i (f (q.1, q.2 i)))
      (κ.prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  have hm : Measurable fun q : α × (∀ j, X j) => Function.update q.2 i (f (q.1, q.2 i)) := by
    refine Measurable.of_eval fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      exact hf.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  rw [Measure.infinitePi_eq_pi]
  refine (Measure.pi_eq fun B hB => ?_).symm
  have hbox := MeasurableSet.univ_pi hB
  rw [Measure.map_apply hm hbox, Measure.prod_apply (hm hbox)]
  have hsec : ∀ a, Prod.mk a ⁻¹' ((fun q : α × (∀ j, X j) =>
        Function.update q.2 i (f (q.1, q.2 i))) ⁻¹' Set.pi Set.univ B)
      = Set.pi Set.univ (Function.update B i ((fun y => f (a, y)) ⁻¹' B i)) := by
    intro a
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hprod : ∀ a, Measure.pi μ
        (Set.pi Set.univ (Function.update B i ((fun y => f (a, y)) ⁻¹' B i)))
      = μ i ((fun y => f (a, y)) ⁻¹' B i) * ∏ j ∈ Finset.univ.erase i, μ j (B j) := by
    intro a
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  simp only [hsec, hprod]
  have hint : (∫⁻ a, μ i ((fun y => f (a, y)) ⁻¹' B i) ∂κ) = (κ.prod (μ i)) (f ⁻¹' B i) :=
    (Measure.prod_apply (hf.measurable (hB i))).symm
  have hmeas : Measurable fun a => μ i ((fun y => f (a, y)) ⁻¹' B i) :=
    measurable_measure_prodMk_left (hf.measurable (hB i))
  rw [lintegral_mul_const _ hmeas, hint, hf.measure_preimage (hB i).nullMeasurableSet]
  exact Finset.mul_prod_erase _ (fun j => μ j (B j)) (Finset.mem_univ i)

/-! ### The used letters at a site and the remaining ones -/

/-- The letters `a` at the site `i` followed by an event of the remaining letters have the product
of the two probabilities. -/
lemma infinitePi_prefix {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : V) (S : Set (V → ℕ → X)) (hS : MeasurableSet S)
    (n : ℕ) (a : Fin n → X) :
    (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => μ)
        ({e | ∀ k : Fin n, e i k = a k} ∩ dropAt i n ⁻¹' S)
      = (∏ k, μ {a k})
        * (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => μ) S := by
  classical
  set ν := Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => μ with hν
  induction n with
  | zero =>
    have : {e : V → ℕ → X | ∀ k : Fin 0, e i k = a k} ∩ dropAt i 0 ⁻¹' S = S := by
      ext e
      simp [dropAt_zero]
    rw [this, Fin.prod_univ_zero, one_mul]
  | succ n ih =>
    have hm : ∀ (m : ℕ) (b : Fin m → X),
        MeasurableSet ({e : V → ℕ → X | ∀ k : Fin m, e i k = b k} ∩ dropAt i m ⁻¹' S) := by
      intro m b
      refine MeasurableSet.inter ?_ (measurable_dropAt i m hS)
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k => (measurableSet_singleton (b k)).preimage
        ((measurable_pi_apply (k : ℕ)).comp (measurable_pi_apply i))
    have hpres : MeasurePreserving (fun q : X × (V → ℕ → X) => consAt i q.1 q.2) (μ.prod ν) ν :=
      site_preserving (fun _ : V => Measure.infinitePi fun _ : ℕ => μ) μ i
        (fun q => consSeq q.1 q.2) (consSeq_preserving μ)
    rw [← hpres.measure_preimage (hm (n + 1) a).nullMeasurableSet,
      Measure.prod_apply (hpres.measurable (hm (n + 1) a)), lintegral_fintype]
    have hsec : ∀ l : X, Prod.mk l ⁻¹' ((fun q : X × (V → ℕ → X) => consAt i q.1 q.2) ⁻¹'
          ({e | ∀ k : Fin (n + 1), e i k = a k} ∩ dropAt i (n + 1) ⁻¹' S))
        = if l = a 0 then {e | ∀ k : Fin n, e i k = a k.succ} ∩ dropAt i n ⁻¹' S else ∅ := by
      intro l
      ext e
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, dropAt_consAt,
        Fin.forall_fin_succ, Fin.val_zero, Fin.val_succ]
      have h0 : consAt i l e i 0 = l := by simp [consAt, consSeq]
      have h1 : ∀ k : ℕ, consAt i l e i (k + 1) = e i k := fun k => by simp [consAt, consSeq]
      simp only [h0, h1]
      split_ifs with hl <;> simp [hl]
    have ih' : ν ({e | ∀ k : Fin n, e i k = a k.succ} ∩ dropAt i n ⁻¹' S)
        = (∏ k : Fin n, μ {a k.succ}) * ν S := ih fun k => a k.succ
    rw [Finset.sum_eq_single (a 0)]
    · rw [hsec, ite_eq_left rfl, ih', Fin.prod_univ_succ]
      ring
    · intro l _ hl
      rw [hsec, ite_eq_right hl, measure_empty, zero_mul]
    · simp

/-- The same for an event which depends on the used letters. -/
lemma infinitePi_split {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : V) (n : ℕ) (P : (Fin n → X) → Set (V → ℕ → X))
    (hP : ∀ a, MeasurableSet (P a)) :
    (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => μ)
        {e | dropAt i n e ∈ P fun k => e i k}
      = ∑ a, (∏ k, μ {a k})
        * (Measure.infinitePi fun _ : V => Measure.infinitePi fun _ : ℕ => μ) (P a) := by
  have e1 : {e : V → ℕ → X | dropAt i n e ∈ P fun k => e i k}
      = ⋃ a : Fin n → X, {e | ∀ k : Fin n, e i k = a k} ∩ dropAt i n ⁻¹' P a := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h => ⟨_, fun _ => rfl, h⟩, fun ⟨a, ha, h⟩ => ?_⟩
    rwa [funext ha]
  rw [e1, measure_iUnion, tsum_fintype]
  · exact Finset.sum_congr rfl fun a _ => infinitePi_prefix μ i (P a) (hP a) n a
  · intro a b hab
    refine Set.disjoint_left.2 fun e ha hb => hab (funext fun k => ?_)
    exact (ha.1 k).symm.trans (hb.1 k)
  · intro a
    refine MeasurableSet.inter ?_ (measurable_dropAt i n (hP a))
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => (measurableSet_singleton (a k)).preimage
      ((measurable_pi_apply (k : ℕ)).comp (measurable_pi_apply i))

end HeightStacks
