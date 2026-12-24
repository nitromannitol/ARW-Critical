/-
Whether a site of the truncated stabilization is used more than `j` times does not depend on its
instruction number `j`, and an instruction is independent of the events which do not depend on it.
-/
import ArwPoint.CapStab

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

variable {d : ℕ}

/-! ### Dependence on the used instructions only -/

lemma partCount_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {u : Site d → ℕ}
    (he : ∀ x i, i < u x → ins x i = ins' x i) (x : Site d) :
    partCount d (h, ins) u x = partCount d (h, ins') u x := by
  have h1 : ∀ y, jumpsTo d (h, ins) y x (u y) = jumpsTo d (h, ins') y x (u y) := fun y => by
    unfold jumpsTo
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    rw [show (h, ins).2 y j = (h, ins').2 y j from he y j (Finset.mem_range.1 hj)]
  have h2 : jumpsOut d (h, ins) x (u x) = jumpsOut d (h, ins') x (u x) := by
    unfold jumpsOut
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    rw [show (h, ins).2 x j = (h, ins').2 x j from he x j (Finset.mem_range.1 hj)]
  unfold partCount
  simp only [h1, h2]

lemma act_congr {h : Site d → ℕ} {ins ins' : Site d → ℕ → Instr d} {u : Site d → ℕ}
    (he : ∀ x i, i < u x → ins x i = ins' x i) (x : Site d) :
    Act (h, ins) u x ↔ Act (h, ins') u x := by
  have hs : Slept (h, ins) x (u x) ↔ Slept (h, ins') x (u x) := by
    refine exists_congr fun m => and_congr_right fun hm => ?_
    change ins x m = none ↔ ins' x m = none
    rw [he x m (by omega)]
  unfold Act
  rw [partCount_congr he, hs]

lemma capLegal_congr {V : Finset (Site d)} {K : ℕ} {h : Site d → ℕ}
    {ins ins' : Site d → ℕ → Instr d} {l : List (Site d)}
    (he : ∀ x i, i < l.count x → ins x i = ins' x i) (hl : CapLegal d V K (h, ins) l) :
    CapLegal d V K (h, ins') l := by
  induction l using List.reverseRecOn with
  | nil => exact capLegal_nil _ _ _
  | append_singleton l a ih =>
    have he' : ∀ x i, i < l.count x → ins x i = ins' x i := fun x i hi =>
      he x i (by rw [List.count_append]; omega)
    rw [capLegal_snoc] at hl ⊢
    obtain ⟨hl, haV, ha, haK⟩ := hl
    have hl' := ih he' hl
    refine ⟨hl', haV, ?_, ?_⟩
    · rw [active_iff hl'.1, ← act_congr he']
      exact (active_iff hl.1 a).1 ha
    · have e : jumpsOut d (h, ins') a (l.count a) = jumpsOut d (h, ins) a (l.count a) := by
        unfold jumpsOut
        refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
        rw [show (h, ins').2 a j = (h, ins).2 a j from (he' a j (Finset.mem_range.1 hj)).symm]
      omega

lemma lt_capCount_iff (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) (y : Site d) (j : ℕ) :
    (j : ℕ∞) < capCount d V K ω y ↔ ∃ l, CapLegal d V K ω l ∧ j < l.count y := by
  simp only [capCount, lt_iSup_iff, Nat.cast_lt, exists_prop]

lemma exists_prefix {V : Finset (Site d)} {K : ℕ} {ω : Stacks d} {y : Site d} {j : ℕ}
    {l : List (Site d)} (hl : CapLegal d V K ω l) (hj : j < l.count y) :
    ∃ p, p.count y = j ∧ CapLegal d V K ω (p ++ [y]) := by
  induction l using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton l a ih =>
    have hl0 := ((capLegal_snoc _ _ _ _ _).1 hl).1
    by_cases h : j < l.count y
    · exact ih hl0 h
    · rw [List.count_append, List.count_singleton] at hj
      by_cases ha : a = y
      · subst ha
        simp only [beq_self_eq_true, ite_true] at hj
        exact ⟨l, by omega, hl⟩
      · simp only [beq_iff_eq, ha, ite_false] at hj
        omega

/-- Whether `y` is used more than `j` times does not depend on its instruction number `j`. -/
lemma lt_capCount_congr {V : Finset (Site d)} {K : ℕ} {h : Site d → ℕ}
    {ins ins' : Site d → ℕ → Instr d} {y : Site d} {j : ℕ}
    (he : ∀ x i, ¬ (x = y ∧ i = j) → ins x i = ins' x i)
    (hj : (j : ℕ∞) < capCount d V K (h, ins) y) : (j : ℕ∞) < capCount d V K (h, ins') y := by
  rw [lt_capCount_iff] at hj ⊢
  obtain ⟨l, hl, hjl⟩ := hj
  obtain ⟨p, hp, hpy⟩ := exists_prefix hl hjl
  have hag : ∀ x i, i < p.count x → ins x i = ins' x i := fun x i hi =>
    he x i fun ⟨hx, hi'⟩ => by subst hx hi'; omega
  obtain ⟨hp0, hyV, hya, hyK⟩ := (capLegal_snoc _ _ _ _ _).1 hpy
  have hp' := capLegal_congr hag hp0
  refine ⟨p ++ [y], (capLegal_snoc _ _ _ _ _).2 ⟨hp', hyV, ?_, ?_⟩, ?_⟩
  · rw [active_iff hp'.1, ← act_congr hag]
    exact (active_iff hp0.1 y).1 hya
  · have e : jumpsOut d (h, ins') y (p.count y) = jumpsOut d (h, ins) y (p.count y) := by
      unfold jumpsOut
      refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
      rw [show (h, ins').2 y i = (h, ins).2 y i from (hag y i (Finset.mem_range.1 hi)).symm]
    omega
  · rw [List.count_append, List.count_singleton_self]
    omega

/-! ### Resampling one instruction -/

/-- Replacing one coordinate of a product by an independent copy keeps the product measure. -/
lemma map_update_infinitePi {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    ((Measure.infinitePi μ).prod (μ j)).map (fun p => Function.update p.1 j p.2)
      = Measure.infinitePi μ := by
  have hm : Measurable fun p : (ι → α) × α => Function.update p.1 j p.2 := measurable_update'
  refine Measure.eq_infinitePi μ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun p : (ι → α) × α => Function.update p.1 j p.2) ⁻¹' Set.pi s t
      = (Set.pi (s.erase j : Set ι) t) ×ˢ (if j ∈ s then t j else Set.univ) := by
    ext ⟨w, a⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa [Function.update_of_ne hi.1] using h i hi.2
      · split_ifs with hj
        · simpa using h j hj
        · trivial
    · rintro ⟨h1, h2⟩ i hi
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left hi] at h2
        simpa using h2
      · rw [Function.update_of_ne hij]
        exact h1 i ⟨hij, hi⟩
  rw [e, Measure.prod_prod, Measure.infinitePi_pi μ fun i _ => ht i]
  split_ifs with hj
  · exact Finset.prod_erase_mul s (fun i => μ i (t i)) hj
  · rw [Finset.erase_eq_of_notMem hj, measure_univ, mul_one]

/-- An instruction is independent of the events which do not depend on it. -/
lemma instr_indep {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) (y : Site d) (j : ℕ)
    {A : Set (Site d → ℕ → Instr d)} (hA : MeasurableSet A)
    (hinv : ∀ i i' : Site d → ℕ → Instr d, (∀ x k, ¬ (x = y ∧ k = j) → i x k = i' x k) →
      i ∈ A → i' ∈ A) (S : Set (Instr d)) :
    instrMeasure d lam (A ∩ {i | i y j ∈ S}) = instrMeasure d lam A * instrLaw d lam S := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  set μ := instrMeasure d lam with hμ
  have hμ' : μ = Measure.infinitePi fun _ : Site d => ν := rfl
  have : IsProbabilityMeasure μ := by rw [hμ']; infer_instance
  set T : (Site d → ℕ → Instr d) × Instr d → (Site d → ℕ → Instr d) :=
    fun p => Function.update p.1 y (Function.update (p.1 y) j p.2) with hT
  have hTm : Measurable T := by
    have h0 : Measurable fun q : (ℕ → Instr d) × Instr d => Function.update q.1 j q.2 :=
      measurable_update'
    have h2 : Measurable fun p : (Site d → ℕ → Instr d) × Instr d => (p.1 y, p.2) :=
      ((measurable_pi_apply y).comp measurable_fst).prodMk measurable_snd
    have h1 : Measurable fun p : (Site d → ℕ → Instr d) × Instr d =>
        Function.update (p.1 y) j p.2 := h0.comp h2
    exact measurable_update'.comp (measurable_fst.prodMk h1)
  have hTpre : T ⁻¹' (A ∩ {i | i y j ∈ S}) = A ×ˢ S := by
    ext ⟨i, a⟩
    have hag : ∀ x k, ¬ (x = y ∧ k = j) → T (i, a) x k = i x k := by
      intro x k hxk
      by_cases hx : x = y
      · subst hx
        have hk : k ≠ j := fun hk => hxk ⟨rfl, hk⟩
        simp [hT, hk]
      · simp [hT, hx]
    have hv : T (i, a) y j = a := by simp [hT]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, hv]
    exact and_congr_left' ⟨hinv _ _ hag, hinv _ _ fun x k h => (hag x k h).symm⟩
  -- the map `T` keeps the measure
  have hmap : (μ.prod (instrLaw d lam)).map T = μ := by
    refine Measure.eq_infinitePi (fun _ : Site d => ν) fun s t ht => ?_
    have hpi : MeasurableSet (Set.pi (s : Set (Site d)) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => ht i
    rw [Measure.map_apply hTm hpi, Measure.prod_apply_symm (hTm hpi)]
    set B : Instr d → Set (ℕ → Instr d) := fun a => {w | Function.update w j a ∈ t y} with hB
    by_cases hy : y ∈ s
    · have hsec : ∀ a, (fun i => (i, a)) ⁻¹' (T ⁻¹' Set.pi (s : Set (Site d)) t)
          = Set.pi (s : Set (Site d)) (Function.update t y (B a)) := by
        intro a
        ext i
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
        refine forall₂_congr fun x _ => ?_
        by_cases hx : x = y
        · subst hx
          simp [hT, hB]
        · simp [hT, hx]
      have hBm : ∀ a, MeasurableSet (B a) := fun a =>
        (measurable_update' (a := j)).comp (measurable_id.prodMk measurable_const) (ht y)
      have hval : ∀ a, μ ((fun i => (i, a)) ⁻¹' (T ⁻¹' Set.pi (s : Set (Site d)) t))
          = ν (B a) * ∏ x ∈ s.erase y, ν (t x) := by
        intro a
        rw [hsec a, hμ', Measure.infinitePi_pi]
        · rw [← Finset.mul_prod_erase s _ hy, Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun x hx => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
        · intro x _
          by_cases hx : x = y
          · subst hx
            simpa using hBm a
          · simpa [hx] using ht x
      have hinner : ∫⁻ a, ν (B a) ∂instrLaw d lam = ν (t y) := by
        have h1 := map_update_infinitePi (fun _ : ℕ => instrLaw d lam) j
        have hm : Measurable fun p : (ℕ → Instr d) × Instr d => Function.update p.1 j p.2 :=
          measurable_update'
        have h2 := congrArg (fun m : Measure (ℕ → Instr d) => m (t y)) h1
        simp only [Measure.map_apply hm (ht y)] at h2
        rw [Measure.prod_apply_symm (hm (ht y))] at h2
        exact h2
      simp only [hval]
      rw [lintegral_mul_const _ (Measurable.of_discrete), hinner,
        Finset.mul_prod_erase s (fun x => ν (t x)) hy]
    · have hsec : ∀ a, (fun i => (i, a)) ⁻¹' (T ⁻¹' Set.pi (s : Set (Site d)) t)
          = Set.pi (s : Set (Site d)) t := by
        intro a
        ext i
        simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
        refine forall₂_congr fun x hx => ?_
        have hxy : x ≠ y := fun h => hy (h ▸ hx)
        simp [hT, hxy]
      simp only [hsec, lintegral_const, measure_univ, mul_one]
      rw [hμ', Measure.infinitePi_pi _ fun x _ => ht x]
  calc μ (A ∩ {i | i y j ∈ S})
      = (μ.prod (instrLaw d lam)).map T (A ∩ {i | i y j ∈ S}) := by rw [hmap]
    _ = μ A * instrLaw d lam S := by
        have hS : MeasurableSet {i : Site d → ℕ → Instr d | i y j ∈ S} :=
          (measurable_pi_apply j).comp (measurable_pi_apply y) (MeasurableSet.of_discrete (s := S))
        rw [Measure.map_apply hTm (hA.inter hS), hTpre, Measure.prod_prod]

end ArwPoint
