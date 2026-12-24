/-
The instructions of the model: they can be read by positions, and the directions of the jumps, list by list and in their order, are independent fair coins.

An instruction is made from two independent coins, one which says whether it is a sleep
instruction and one which gives the direction of the jump. For fixed coins of the first kind the
jumps sit at distinct places, so the second coins read there are independent and fair.
-/
import ArwInterface.ConsPieces
import ArwInterface.Jumps
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

namespace Ins

/-- Reading an independent array with a common law at distinct places gives an independent array
with that law. -/
lemma infinitePi_map_reindex {ι κ X : Type*} [Nonempty ι] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : ι → κ) (hf : Function.Injective f) :
    (Measure.infinitePi fun _ : κ => μ).map (fun c i => c (f i))
      = Measure.infinitePi fun _ : ι => μ := by
  classical
  have : Nonempty κ := ⟨f (Classical.arbitrary ι)⟩
  have hm : Measurable fun (c : κ → X) i => c (f i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have h : (fun (c : κ → X) i => c (f i)) ⁻¹' Set.pi s t
      = Set.pi (s.image f : Set κ) fun q => t (Function.invFun f q) := by
    ext c
    simp [Set.mem_pi, Function.leftInverse_invFun hf _]
  rw [h, Measure.infinitePi_pi _ fun _ _ => ht _, Finset.prod_image hf.injOn]
  simp only [Function.leftInverse_invFun hf _]

/-- The fair coin. -/
noncomputable abbrev fairCoin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

lemma fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  rw [fairCoin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- The coin which says whether an instruction is a sleep instruction. -/
noncomputable def sleepCoin (lam : ℝ) : Measure Bool :=
  ENNReal.ofReal (lam / (1 + lam)) • Measure.dirac true
    + ENNReal.ofReal (1 / (1 + lam)) • Measure.dirac false

lemma sleepCoin_true (lam : ℝ) : sleepCoin lam {true} = ENNReal.ofReal (lam / (1 + lam)) := by
  simp [sleepCoin]

lemma sleepCoin_false (lam : ℝ) : sleepCoin lam {false} = ENNReal.ofReal (1 / (1 + lam)) := by
  simp [sleepCoin]

lemma isProbabilityMeasure_sleepCoin {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (sleepCoin lam) := by
  constructor
  have h1 : (0 : ℝ) ≤ lam / (1 + lam) := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (1 + lam) := by positivity
  have h3 : lam / (1 + lam) + 1 / (1 + lam) = 1 := by
    have : (1 + lam) ≠ 0 := by positivity
    field_simp
    ring
  simp only [sleepCoin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, h3, ENNReal.ofReal_one]

/-- The instruction made from the two coins. -/
def instrOf (q : Bool × Bool) : Instr 1 := if q.1 then none else some (0, q.2)

lemma instrOf_eq_none (q : Bool × Bool) : instrOf q = none ↔ q.1 = true := by
  obtain ⟨a, b⟩ := q
  cases a <;> simp [instrOf]

lemma instrOf_eq_up (q : Bool × Bool) :
    instrOf q = some (0, true) ↔ q.1 = false ∧ q.2 = true := by
  obtain ⟨a, b⟩ := q
  cases a <;> simp [instrOf]

lemma measurableSet_instr (s : Set (Instr 1)) : MeasurableSet s := trivial

lemma measurable_instrOf : Measurable instrOf := measurable_of_finite _

lemma instrLaw_eq {lam : ℝ} (hlam : 0 < lam) :
    instrLaw 1 lam = ((sleepCoin lam).prod fairCoin).map instrOf := by
  have := isProbabilityMeasure_sleepCoin hlam
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply measurable_instrOf (measurableSet_instr _)]
  have hs : ∀ p : Fin 1 × Bool, instrLaw 1 lam {a} = instrLaw 1 lam {a} := fun _ => rfl
  cases a with
  | none =>
    have h : instrOf ⁻¹' {none} = ({true} : Set Bool) ×ˢ (Set.univ : Set Bool) := by
      ext ⟨x, y⟩
      simp [instrOf_eq_none]
    rw [h, Measure.prod_prod, sleepCoin_true, measure_univ, mul_one]
    simp [instrLaw, Measure.dirac_apply' _ (measurableSet_instr _)]
  | some p =>
    obtain ⟨d, b⟩ := p
    obtain rfl : d = 0 := Subsingleton.elim _ _
    have h : instrOf ⁻¹' {some (0, b)} = ({false} : Set Bool) ×ˢ ({b} : Set Bool) := by
      ext ⟨x, y⟩
      cases x <;> simp [instrOf]
    rw [h, Measure.prod_prod, sleepCoin_false, fairCoin_singleton]
    have h2 : ENNReal.ofReal (1 / ((1 + lam) * (2 * ((1 : ℕ) : ℝ))))
        = ENNReal.ofReal (1 / (1 + lam)) * 2⁻¹ := by
      have e : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [e, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Nat.cast_one, mul_one, one_div, one_div, mul_inv]
    rw [← h2]
    simp [instrLaw, Measure.dirac_apply' _ (measurableSet_instr _), Fintype.sum_prod_type,
      Set.indicator_apply]
    cases b <;> simp

lemma isProbabilityMeasure_instr {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (instrLaw 1 lam) := by
  have := isProbabilityMeasure_sleepCoin hlam
  rw [instrLaw_eq hlam]
  exact (Measure.isProbabilityMeasure_map_iff measurable_instrOf.aemeasurable).2 inferInstance

/-- The law of one list of instructions. -/
noncomputable abbrev listLaw (lam : ℝ) : Measure (ℕ → Instr 1) :=
  Measure.infinitePi fun _ : ℕ => instrLaw 1 lam

/-- The list made from the two sequences of coins. -/
def listOf (q : (ℕ → Bool) × (ℕ → Bool)) (k : ℕ) : Instr 1 := instrOf (q.1 k, q.2 k)

lemma measurable_listOf : Measurable listOf :=
  Measurable.of_eval fun k => measurable_instrOf.comp
    (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))

lemma listLaw_eq {lam : ℝ} (hlam : 0 < lam) :
    listLaw lam = ((Measure.infinitePi fun _ : ℕ => sleepCoin lam).prod
      (Measure.infinitePi fun _ : ℕ => fairCoin)).map listOf := by
  have := isProbabilityMeasure_sleepCoin hlam
  have := isProbabilityMeasure_instr hlam
  symm
  refine Measure.eq_infinitePi _ fun F t _ => ?_
  have hS : MeasurableSet (Set.pi (F : Set ℕ) t) :=
    MeasurableSet.pi F.countable_toSet fun _ _ => measurableSet_instr _
  rw [Measure.map_apply measurable_listOf hS, Measure.prod_apply (measurable_listOf hS)]
  set h : ℕ → Bool → ℝ≥0∞ := fun i a => fairCoin {b | instrOf (a, b) ∈ t i} with hh
  have inner : ∀ s : ℕ → Bool,
      (Measure.infinitePi fun _ : ℕ => fairCoin) (Prod.mk s ⁻¹' (listOf ⁻¹' Set.pi (F : Set ℕ) t))
        = ∏ i ∈ F, h i (s i) := by
    intro s
    have e : Prod.mk s ⁻¹' (listOf ⁻¹' Set.pi (F : Set ℕ) t)
        = Set.pi (F : Set ℕ) fun i => {b | instrOf (s i, b) ∈ t i} := by
      ext c
      simp [Set.mem_pi, listOf]
    rw [e, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete]
  simp only [inner]
  have hm : ∀ i, Measurable (h i) := fun i => measurable_of_finite _
  have indep : iIndepFun (fun i (s : ℕ → Bool) => h i (s i))
      (Measure.infinitePi fun _ : ℕ => sleepCoin lam) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => sleepCoin lam) (X := h) hm
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun F _ indep
    fun i => (hm i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => sleepCoin lam) i).lintegral_comp (hm i),
    instrLaw_eq hlam, Measure.map_apply measurable_instrOf (measurableSet_instr _),
    Measure.prod_apply (measurable_instrOf (measurableSet_instr _))]
  rfl

/-- There are infinitely many places where the first coin does not say "sleep". -/
lemma ae_infinite_false {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => sleepCoin lam), {t | s t = false}.Infinite := by
  have := isProbabilityMeasure_sleepCoin hlam
  have hlt : sleepCoin lam {true} < 1 := by
    rw [sleepCoin_true]
    refine ENNReal.ofReal_lt_one.2 ?_
    rw [div_lt_one (by positivity)]
    linarith
  have miss : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => sleepCoin lam)
      {s | ∀ j, n ≤ j → s j = true} = 0 := by
    intro n
    have hle : ∀ m : ℕ, (Measure.infinitePi fun _ : ℕ => sleepCoin lam)
        {s | ∀ j, n ≤ j → s j = true} ≤ sleepCoin lam {true} ^ m := by
      intro m
      have hbox : (Measure.infinitePi fun _ : ℕ => sleepCoin lam)
          (Set.pi ((Finset.range m).image (n + ·) : Set ℕ) fun _ => {true})
            = sleepCoin lam {true} ^ m := by
        rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), Finset.prod_const,
          Finset.card_image_of_injective _ (add_right_injective n), Finset.card_range]
      rw [← hbox]
      refine measure_mono fun s hs j hj => ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
      exact hs _ (Nat.le_add_right n i)
    exact le_antisymm
      (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle) bot_le
  have h : ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => sleepCoin lam),
      ∀ n : ℕ, ∃ j, n ≤ j ∧ s j = false := by
    refine ae_all_iff.2 fun n => ?_
    rw [ae_iff]
    refine measure_mono_null ?_ (miss n)
    intro s hs j hj
    by_contra hf
    exact hs ⟨j, hj, by simpa using hf⟩
  filter_upwards [h] with s hs
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨j, hj, e⟩ := hs (n + 1)
  exact ⟨j, e, by omega⟩

lemma measurableSet_infinite_jumps :
    MeasurableSet {w : ℕ → Instr 1 | {t | w t ≠ none}.Infinite} := by
  have h : {w : ℕ → Instr 1 | {t | w t ≠ none}.Infinite}
      = ⋂ n : ℕ, ⋃ j, ⋃ _ : n < j, (fun w : ℕ → Instr 1 => w j) ⁻¹' {none}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop]
    constructor
    · intro hw n
      obtain ⟨j, hj, hn⟩ := hw.exists_gt n
      exact ⟨j, hn, hj⟩
    · intro hw
      refine Set.infinite_of_forall_exists_gt fun n => ?_
      obtain ⟨j, hn, hj⟩ := hw n
      exact ⟨j, hj, hn⟩
  rw [h]
  exact .iInter fun _ => .iUnion fun j => .iUnion fun _ =>
    measurable_pi_apply j (measurableSet_instr _)

lemma ae_infinite_list {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ w ∂listLaw lam, {t | w t ≠ none}.Infinite := by
  have := isProbabilityMeasure_sleepCoin hlam
  rw [listLaw_eq hlam]
  refine (ae_map_iff measurable_listOf.aemeasurable measurableSet_infinite_jumps).2 ?_
  refine (Measure.ae_prod_iff_ae_ae (measurable_listOf measurableSet_infinite_jumps)).2 ?_
  filter_upwards [ae_infinite_false hlam] with s hs
  refine ae_of_all _ fun b => hs.mono fun t (ht : s t = false) => ?_
  simp [listOf, instrOf_eq_none, ht]

open Classical in
/-- The direction of the jump number `k` of a list: `true` if it goes up. -/
noncomputable def dirOf (w : ℕ → Instr 1) (k : ℕ) : Bool :=
  decide (∃ t, w t = some (0, true) ∧ Nat.count (fun s => w s ≠ none) t = k)

lemma measurable_count (t : ℕ) :
    Measurable fun w : ℕ → Instr 1 => Nat.count (fun s => w s ≠ none) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.count_succ]
    refine ih.add (Measurable.ite ?_ measurable_const measurable_const)
    exact measurable_pi_apply (X := fun _ : ℕ => Instr 1) t (measurableSet_instr {a | a ≠ none})

lemma measurable_dirOf : Measurable dirOf := by
  refine Measurable.of_eval fun k => measurable_to_bool ?_
  have h : (fun w => dirOf w k) ⁻¹' {true}
      = ⋃ t, ((fun w : ℕ → Instr 1 => w t) ⁻¹' {some (0, true)})
          ∩ ((fun w => Nat.count (fun s => w s ≠ none) t) ⁻¹' {k}) := by
    ext w
    simp [dirOf]
  rw [h]
  exact .iUnion fun t => (measurable_pi_apply t (measurableSet_instr _)).inter
    (measurable_count t (measurableSet_singleton k))

/-- On the list made from coins, the directions are the second coins at the places of the
jumps. -/
lemma dirOf_listOf (s b : ℕ → Bool) (hs : {t | s t = false}.Infinite) (k : ℕ) :
    dirOf (listOf (s, b)) k = b (Nat.nth (fun t => s t = false) k) := by
  classical
  have hp : (fun t => listOf (s, b) t ≠ none) = fun t => s t = false := by
    funext t
    simp [listOf, instrOf_eq_none]
  have key : (∃ t, listOf (s, b) t = some (0, true)
        ∧ Nat.count (fun u => listOf (s, b) u ≠ none) t = k)
      ↔ b (Nat.nth (fun t => s t = false) k) = true := by
    simp only [hp]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := (instrOf_eq_up _).1 ht
      rwa [Nat.nth_count (p := fun t => s t = false) h1]
    · intro h
      refine ⟨Nat.nth (fun t => s t = false) k, (instrOf_eq_up _).2 ⟨?_, h⟩, ?_⟩
      · exact Nat.nth_mem_of_infinite hs k
      · exact Nat.count_nth_of_infinite hs k
  unfold dirOf
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact key

/-- The directions of the jumps of one list are independent fair coins. -/
lemma listLaw_map_dirOf {lam : ℝ} (hlam : 0 < lam) :
    (listLaw lam).map dirOf = Measure.infinitePi fun _ : ℕ => fairCoin := by
  have := isProbabilityMeasure_sleepCoin hlam
  set P := Measure.infinitePi fun _ : ℕ => sleepCoin lam with hP
  set Q := Measure.infinitePi fun _ : ℕ => fairCoin with hQ
  ext A hA
  rw [listLaw_eq hlam, ← hP, ← hQ, Measure.map_map measurable_dirOf measurable_listOf,
    Measure.map_apply (measurable_dirOf.comp measurable_listOf) hA,
    Measure.prod_apply (measurable_dirOf.comp measurable_listOf hA)]
  have h : ∀ᵐ s ∂P, Q (Prod.mk s ⁻¹' ((dirOf ∘ listOf) ⁻¹' A)) = Q A := by
    filter_upwards [ae_infinite_false hlam] with s hs
    have e : Prod.mk s ⁻¹' ((dirOf ∘ listOf) ⁻¹' A)
        = (fun b k => b (Nat.nth (fun t => s t = false) k)) ⁻¹' A := by
      ext b
      have : dirOf (listOf (s, b)) = fun k => b (Nat.nth (fun t => s t = false) k) :=
        funext fun k => dirOf_listOf s b hs k
      simp [this]
    have hinj : Function.Injective fun k => Nat.nth (fun t => s t = false) k :=
      Nat.nth_injective hs
    rw [e, ← Measure.map_apply (Measurable.of_eval fun _ => measurable_pi_apply _) hA, hQ,
      infinitePi_map_reindex fairCoin _ hinj]
  rw [lintegral_congr_ae h, lintegral_const, measure_univ, mul_one]

/-- The directions of all jumps: the coin `(j, k)` is the direction of the jump number `k` at the
site `j`. -/
noncomputable def dirCoin (ins : Site 1 → ℕ → Instr 1) (p : ℕ × ℕ) : Bool := dirOf (ins (pt p.1)) p.2

lemma measurable_dirCoin : Measurable dirCoin :=
  Measurable.of_eval fun p => (measurable_pi_apply p.2).comp
    (measurable_dirOf.comp (measurable_pi_apply (pt p.1)))

lemma pt_injective : Function.Injective pt := fun a b h => by
  have := congrFun h 0
  simpa [pt] using this

lemma insLaw_map_dirCoin {lam : ℝ} (hlam : 0 < lam) : (insLaw lam).map dirCoin = coinLaw := by
  have := isProbabilityMeasure_instr hlam
  have h1 : Measurable fun (ins : Site 1 → ℕ → Instr 1) (j : ℕ) => ins (pt j) :=
    Measurable.of_eval fun j => measurable_pi_apply (pt j)
  have h2 : Measurable fun (x : ℕ → ℕ → Instr 1) (j : ℕ) => dirOf (x j) :=
    Measurable.of_eval fun j => measurable_dirOf.comp (measurable_pi_apply j)
  have e : dirCoin = (MeasurableEquiv.curry ℕ ℕ Bool).symm
      ∘ (fun (x : ℕ → ℕ → Instr 1) (j : ℕ) => dirOf (x j))
      ∘ fun (ins : Site 1 → ℕ → Instr 1) (j : ℕ) => ins (pt j) := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (h2.comp h1), ← Measure.map_map h2 h1]
  have r : (insLaw lam).map (fun ins j => ins (pt j))
      = Measure.infinitePi fun _ : ℕ => listLaw lam :=
    infinitePi_map_reindex (listLaw lam) pt pt_injective
  rw [r, Measure.infinitePi_map_pi (fun _ : ℕ => listLaw lam) fun _ => measurable_dirOf]
  simp only [listLaw_map_dirOf hlam]
  exact Measure.infinitePi_map_curry_symm fun _ _ : ℕ => fairCoin

/-- When every list has infinitely many jumps, the direction stacks of the model are those of the
coins. -/
lemma sigOf_eq_coinSig (ins : Site 1 → ℕ → Instr 1) (h : ∀ x : Site 1, {t | ins x t ≠ none}.Infinite) :
    sigOf ins = coinSig (dirCoin ins) := by
  classical
  funext j k
  have hw := h (pt j)
  have hn : ins (pt j) (Nat.nth (fun t => ins (pt j) t ≠ none) k) ≠ none :=
    Nat.nth_mem_of_infinite hw k
  obtain ⟨⟨d, b⟩, hdb⟩ := Option.ne_none_iff_exists'.1 hn
  obtain rfl : d = 0 := Subsingleton.elim _ _
  have key : dirCoin ins (j, k) = b := by
    have : (∃ t, ins (pt j) t = some (0, true)
        ∧ Nat.count (fun s => ins (pt j) s ≠ none) t = k) ↔ b = true := by
      constructor
      · rintro ⟨t, ht, rfl⟩
        have htn : ins (pt j) t ≠ none := by simp [ht]
        rw [Nat.nth_count (p := fun t => ins (pt j) t ≠ none) htn, ht] at hdb
        simpa [eq_comm] using hdb
      · rintro rfl
        exact ⟨_, hdb, Nat.count_nth_of_infinite hw k⟩
    unfold dirCoin dirOf
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact this
  unfold sigOf coinSig
  rw [hdb, key]
  rfl

end Ins

/-- The instructions of the model read by positions are an independent array. -/
theorem uncurryLaw_holds : UncurryLaw := by
  intro lam hlam
  have := Ins.isProbabilityMeasure_instr hlam
  have h : Measurable fun (ins : Site 1 → ℕ → Instr 1) (c : Coord) => ins c.1 c.2 :=
    (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm.measurable
  exact ⟨h, Measure.infinitePi_map_curry_symm fun (_ : Site 1) (_ : ℕ) => instrLaw 1 lam⟩

end ArwInterface
