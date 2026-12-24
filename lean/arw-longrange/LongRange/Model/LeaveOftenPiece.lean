/-
`LeaveOftenPiece` (line 93 of the text): every site of a finite set makes infinitely many jumps
which leave the set. Every nonzero step has positive probability, so each site makes each nonzero
jump infinitely often. The argument with finitely many instructions is that of `jumpsOften_holds`
(the library on the density conjecture, nearest-neighbour steps there).
-/
import LongRange.StageBModelPieces
import LongRange.StepLaw
import LongRange.MarkLaws

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange

namespace LeaveOften

variable {d : ℕ}

private lemma weight_pos (α : ℝ) {y : Site d} (hy : y ≠ 0) : 0 < weight α y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hn : 0 < euclNorm y := by
    refine Real.sqrt_pos.2 (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩)
    have : ((y i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  rw [weight, ite_eq_right hy]
  exact Real.rpow_pos_of_pos hn _

/-- In an i.i.d. sequence a letter of positive probability occurs after every time. -/
private lemma often {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure A)
    [IsProbabilityMeasure μ] (a : A) (ha : μ {a} ≠ 0) :
    ∀ᵐ w ∂Measure.infinitePi fun _ : ℕ => μ, ∀ n, ∃ j, n ≤ j ∧ w j = a := by
  set ν : Measure (ℕ → A) := Measure.infinitePi fun _ : ℕ => μ with hν
  have hc : μ {a}ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton a)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ha
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hle : ∀ m : ℕ, ν {w | ¬∃ j, n ≤ j ∧ w j = a} ≤ μ {a}ᶜ ^ m := by
    intro m
    have hbox : ν (Set.pi ((Finset.range m).image (n + ·) : Set ℕ) fun _ => {a}ᶜ)
        = μ {a}ᶜ ^ m := by
      rw [hν, Measure.infinitePi_pi _ (fun _ _ => (measurableSet_singleton a).compl),
        Finset.prod_const, Finset.card_image_of_injective _ (add_right_injective n),
        Finset.card_range]
    rw [← hbox]
    refine measure_mono fun w hw j hj e => ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
    exact hw ⟨_, Nat.le_add_right n i, e⟩
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) hle)
    bot_le

end LeaveOften

open LeaveOften in
theorem LeaveOftenPiece_holds : LeaveOftenPiece := by
  intro hW d lam α r hd hlam hα hr
  obtain ⟨-, c, C, hc, -, h⟩ := hW d hd
  obtain ⟨he, -, hstep, hsum⟩ := h α hα
  have heps : 0 < eps d α := lt_of_lt_of_le (mul_pos hc hα.1) he
  have := Short.StepLawFacts.prob α (fun x => (hstep x).1) hsum
  have := Short.MarkLaws.coin_prob hr.1 hr.2
  have hs1 := Short.MarkLaws.sOf_lt_one hlam
  have hinstr : IsProbabilityMeasure (instrLawP d lam α) := by
    have hs0 := Short.MarkLaws.sOf_nonneg hlam
    have : IsProbabilityMeasure ((stepLaw d α).map some) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
    constructor
    rw [instrLawP, uOf, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hs0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  have : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
  have hpos : ∀ y : Site d, y ≠ 0 → instrLawP d lam α {some y} ≠ 0 := by
    intro y hy
    have hu : 0 < ENNReal.ofReal (uOf lam) := ENNReal.ofReal_pos.2 (by unfold uOf; linarith)
    have hP : 0 < stepLaw d α {y} := by
      rw [Short.StepLawFacts.single]
      exact ENNReal.ofReal_pos.2 (mul_pos heps (weight_pos α hy))
    have hle : ENNReal.ofReal (uOf lam) * stepLaw d α {y} ≤ instrLawP d lam α {some y} := by
      rw [instrLawP, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), smul_eq_mul,
        smul_eq_mul]
      have e : (some : Site d → Step d) ⁻¹' {some y} = {y} := by
        ext z; simp
      rw [e]
      exact le_add_self
    exact ((ENNReal.mul_pos hu.ne' hP.ne').trans_le hle).ne'
  have hae : ∀ᵐ ω ∂law d lam α r, ∀ (x y : Site d), y ≠ 0 →
      ∀ n, ∃ j, n ≤ j ∧ ω.2 x j = some y := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    intro y
    by_cases hy : y = 0
    · exact Eventually.of_forall fun _ h => absurd hy h
    have hmp : MeasurePreserving (fun ω : Env d => ω.2 x) (law d lam α r)
        (Measure.infinitePi fun _ : ℕ => instrLawP d lam α) := by
      unfold law
      exact (measurePreserving_eval_infinitePi
        (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLawP d lam α) x).comp
        measurePreserving_snd
    have h1 := often (instrLawP d lam α) (some y) (hpos y hy)
    rw [← hmp.map_eq] at h1
    filter_upwards [ae_of_ae_map hmp.measurable.aemeasurable h1] with ω hω _
    exact hω
  filter_upwards [hae] with ω hω W x _
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert (0 : Site d) (W.image fun z => z - x))
  rw [Finset.mem_insert, not_or, Finset.mem_image] at hy
  have hout : x + y ∉ W := fun h => hy.2 ⟨x + y, h, add_sub_cancel_left x y⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨j, hj, e⟩ := hω x y hy.1 (a + 1)
  exact ⟨j, ⟨y, e, hout⟩, hj⟩

end ArwLongrange
