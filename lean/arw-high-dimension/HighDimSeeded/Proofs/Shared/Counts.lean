/-
Lists of topplings on any set of vertices: runs, the particles at the end and the killed jumps
against the particles at the start, and the independence of one entry of a product measure.
-/
import HighDimSeeded.Proofs.Shared.RunK

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Counts

section Comb
variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {α : V →₀ ℕ}

export RunK (useK_off run_congr cnt cnt_arrive cnt_sleepTry)

lemma run_append (κ : KEnvV V d) (l : List V) (y : V) :
    runListK nxt α κ (l ++ [y]) = toppleK nxt κ (runListK nxt α κ l) y := RunK.run_snoc l y

lemma run_count (κ : KEnvV V d) (l : List V) (z : V) :
    (runListK nxt α κ l).2 z = l.count z := RunK.run_count l z

lemma run_fst_append (κ : KEnvV V d) (l : List V) (y : V) :
    (runListK nxt α κ (l ++ [y])).1
      = useK nxt y (κ.1.2 y (l.count y)) (κ.2 y (l.count y)) (runListK nxt α κ l).1 :=
  RunK.run_fst_snoc l y

lemma legal_prefix {D H : Set V} {κ : KEnvV V d} {l : List V} {y : V}
    (h : LegalW nxt D H α κ (l ++ [y])) :
    LegalW nxt D H α κ l ∧ y ∈ D ∧ keepsW H y < actives ((runListK nxt α κ l).1 y) :=
  RunK.legalW_snoc.1 h

lemma total_update (S : Finset V) (f : V → Option ℕ) {x : V} (hx : x ∈ S)
    (o : Option ℕ) :
    (∑ y ∈ S, cnt (Function.update f x o y)) + cnt (f x) = (∑ y ∈ S, cnt (f y)) + cnt o :=
  RunK.sum_update S f hx o

lemma total_useK (S : Finset V) {x : V} (hx : x ∈ S) (hn : ∀ e, nxt x e ∈ S)
    (ins : Instr d) (keep : Bool) (η : V → Option ℕ) (h : 0 < actives (η x)) :
    (∑ y ∈ S, cnt (useK nxt x ins keep η y)) + (if ins ≠ none ∧ keep = false then 1 else 0)
      = ∑ y ∈ S, cnt (η y) :=
  RunK.sum_useK S hx hn ins keep η h

/-- One more toppling adds one instruction to the count of those with property `P`, if the
instruction used has it. -/
lemma count_append (S : Finset V) (P : V → ℕ → Prop) [∀ x i, Decidable (P x i)]
    (l : List V) {y : V} (hy : y ∈ S) :
    (∑ x ∈ S, ((Finset.range ((l ++ [y]).count x)).filter (P x)).card)
      = (∑ x ∈ S, ((Finset.range (l.count x)).filter (P x)).card)
        + if P y (l.count y) then 1 else 0 := by
  rw [← Finset.add_sum_erase _ _ hy,
    ← Finset.add_sum_erase _ (fun x => ((Finset.range (l.count x)).filter (P x)).card) hy]
  have h : ∑ x ∈ S.erase y, ((Finset.range ((l ++ [y]).count x)).filter (P x)).card
      = ∑ x ∈ S.erase y, ((Finset.range (l.count x)).filter (P x)).card :=
    Finset.sum_congr rfl fun x hx => by
      rw [List.count_append, List.count_singleton,
        ite_eq_right (by simpa using (Finset.ne_of_mem_erase hx).symm), add_zero]
  rw [h, List.count_append, List.count_singleton_self, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
    omega
  · omega

/-- Particles at the end and killed jumps are the particles at the start. -/
lemma particles (S : Finset V) (κ : KEnvV V d) (l : List V)
    (hl : LegalW nxt Set.univ ∅ α κ l) (hS : ∀ y ∈ l, y ∈ S ∧ ∀ e, nxt y e ∈ S) :
    (∑ y ∈ S, cnt ((runListK nxt α κ l).1 y))
        + ∑ y ∈ S, ((Finset.range (l.count y)).filter
            fun i => κ.1.2 y i ≠ none ∧ κ.2 y i = false).card
      = ∑ y ∈ S, cnt (initK α κ.1.1 y) := by
  induction l using List.reverseRecOn with
  | nil => simp [runListK]
  | append_singleton l y ih =>
    obtain ⟨hl', _, ha⟩ := legal_prefix hl
    have ih' := ih hl' fun z hz => hS z (List.mem_append_left _ hz)
    have hy := hS y (by simp)
    have hs := total_useK (nxt := nxt) S hy.1 hy.2 (κ.1.2 y (l.count y)) (κ.2 y (l.count y))
      (runListK nxt α κ l).1 (by simpa [keepsW] using ha)
    rw [run_fst_append, count_append S (fun y i => κ.1.2 y i ≠ none ∧ κ.2 y i = false) l hy.1]
    omega

lemma jumpCount_eq (κ : KEnvV V d) (l : List V) (S : Finset V) (h : ∀ y ∈ l, y ∈ S) :
    jumpCountK κ l
      = ∑ x ∈ S, ((Finset.range (l.count x)).filter fun j => κ.1.2 x j ≠ none).card := by
  refine Finset.sum_subset (fun y hy => h y (List.mem_toFinset.1 hy)) fun x _ hx => ?_
  rw [List.count_eq_zero.2 fun h => hx (List.mem_toFinset.2 h)]
  simp

lemma jumpCount_append (κ : KEnvV V d) (l : List V) (y : V) :
    jumpCountK κ (l ++ [y]) = jumpCountK κ l + if κ.1.2 y (l.count y) ≠ none then 1 else 0 := by
  rw [jumpCount_eq κ (l ++ [y]) (l ++ [y]).toFinset fun z hz => List.mem_toFinset.2 hz,
    jumpCount_eq κ l (l ++ [y]).toFinset
      fun z hz => List.mem_toFinset.2 (List.mem_append_left _ hz),
    count_append _ (fun x j => κ.1.2 x j ≠ none) l (List.mem_toFinset.2 (by simp))]

end Comb

/-! ### Product measures -/

lemma mp_update {ι : Type} [DecidableEq ι] {β : ι → Type} [∀ i, MeasurableSpace (β i)]
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (ν i)] (x : ι) :
    MeasurePreserving (fun q : (∀ i, β i) × β x => Function.update q.1 x q.2)
      ((Measure.infinitePi ν).prod (ν x)) (Measure.infinitePi ν) := by
  have hm : Measurable fun q : (∀ i, β i) × β x => Function.update q.1 x q.2 := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = x
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi ν fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun q : (∀ i, β i) × β x => Function.update q.1 x q.2) ⁻¹' Set.pi (s : Set ι) t
      = Set.pi (s.erase x : Set ι) t ×ˢ (if x ∈ s then t x else Set.univ) := by
    ext ⟨f, b⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i hi.1
        rwa [Function.update_of_ne hi.2] at this
      · split_ifs with hx
        · simpa using h x hx
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hix : i = x
      · subst hix
        rw [ite_eq_left hi] at h2
        simpa using h2
      · rw [Function.update_of_ne hix]
        exact h1 i ⟨hi, hix⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi ν fun i _ => ht i]
  split_ifs with hx
  · exact Finset.prod_erase_mul s (fun i => ν i (t i)) hx
  · rw [measure_univ, mul_one, Finset.erase_eq_of_notMem hx]

/-- The same for one entry of a double array. -/
lemma indep_entry {ι : Type} [DecidableEq ι] {β : Type} [MeasurableSpace β]
    (c : Measure β) [IsProbabilityMeasure c] (x : ι) (i : ℕ) (S : Set (ι → ℕ → β))
    (hS : MeasurableSet S)
    (hinv : ∀ g b, Function.update g x (Function.update (g x) i b) ∈ S ↔ g ∈ S) (B : Set β)
    (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => c) (S ∩ {g | g x i ∈ B})
      = c B * (Measure.infinitePi fun _ : ι => Measure.infinitePi fun _ : ℕ => c) S := by
  set R := Measure.infinitePi fun _ : ℕ => c with hR
  set C := Measure.infinitePi fun _ : ι => R with hC
  have hU : MeasurePreserving (fun q : (ι → ℕ → β) × (ℕ → β) => Function.update q.1 x q.2)
      (C.prod R) C := mp_update (fun _ : ι => R) x
  have hV : MeasurePreserving (fun q : (ℕ → β) × β => Function.update q.1 i q.2)
      (R.prod c) R := mp_update (fun _ : ℕ => c) i
  have h := hU.comp ((MeasurePreserving.id C).prod hV)
  have hm : MeasurableSet (S ∩ {g | g x i ∈ B}) :=
    hS.inter ((show Measurable fun g : ι → ℕ → β => g x i by fun_prop) hB)
  rw [← h.measure_preimage hm.nullMeasurableSet, Measure.prod_apply (h.measurable hm)]
  have sec : ∀ g : ι → ℕ → β,
      (R.prod c) (Prod.mk g ⁻¹' (((fun q : (ι → ℕ → β) × (ℕ → β) => Function.update q.1 x q.2)
          ∘ Prod.map id fun q : (ℕ → β) × β => Function.update q.1 i q.2)
            ⁻¹' (S ∩ {g | g x i ∈ B})))
        = R ((fun h => Function.update g x h) ⁻¹' S) * c B := by
    intro g
    rw [← Measure.prod_prod]
    congr 1
    ext ⟨f, b⟩
    have := hinv (Function.update g x f) b
    rw [Function.update_idem, Function.update_self] at this
    simp [this]
  simp only [sec]
  rw [lintegral_mul_const' _ _ (measure_ne_top _ _), mul_comm]
  congr 1
  rw [← hU.measure_preimage hS.nullMeasurableSet, Measure.prod_apply (hU.measurable hS)]
  rfl

end ArwHighDim.Seeded.Counts
