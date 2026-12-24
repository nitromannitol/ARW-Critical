import Threshold.RunFacts
import ArwDensity.StackProb

/-
The law is a probability, and the states after a list of topplings, the range and the number of
jumps are measurable.
-/

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-! ### The law -/

lemma isProbabilityMeasure_coin {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (coin p) := ⟨by
  rw [coin, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
    measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp.1 (sub_nonneg.2 hp.2), add_sub_cancel, ENNReal.ofReal_one]⟩

lemma isProbabilityMeasure_law {lam ρ : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (law d lam ρ) := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have := isProbabilityMeasure_coin hρ
  unfold law
  infer_instance

/-! ### The states -/

/-- The new state at `y` depends only on the old states at `x` and at `y`. -/
private lemma useInstr_apply (x y : Site d) (m : Instr d) (η : Site d → Option ℕ) :
    useInstr d x m η y
      = useInstr d x m (Function.update (fun _ => η x) y (η y)) y := by
  have hx : Function.update (fun _ : Site d => η x) y (η y) x = η x := by
    rcases eq_or_ne x y with h | h
    · subst h; simp
    · simp [h]
  have hy : Function.update (fun _ : Site d => η x) y (η y) y = η y := by simp
  generalize Function.update (fun _ : Site d => η x) y (η y) = ζ at hx hy
  cases m with
  | none =>
    simp only [useInstr, Function.update_apply]
    split_ifs <;> simp [hx, hy]
  | some p =>
    by_cases h : y = nbr x p
    · subst h
      simp only [useInstr, Function.update_self]
      refine congrArg arrive ?_
      simp only [Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy.symm
    · simp only [useInstr, Function.update_of_ne h, Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy.symm

lemma measurableSet_state_mem (l : List (Site d)) (y : Site d) (s : Set (Option ℕ)) :
    MeasurableSet {ω : Env d | (runList ω l).1 y ∈ s} := by
  let : MeasurableSpace (Option ℕ) := ⊤
  suffices h : ∀ y : Site d, Measurable fun ω : Env d => (runList ω l).1 y from
    h y (MeasurableSet.of_discrete (s := s))
  induction l using List.reverseRecOn with
  | nil =>
    intro y
    have h1 : Measurable fun ω : Env d => ω.1 y := (measurable_pi_apply y).comp measurable_fst
    exact (measurable_of_countable (fun b : Bool =>
      if y = 0 then some 1 else if b then none else some 0)).comp h1
  | append_singleton l x ih =>
    intro y
    have e : (fun ω : Env d => (runList ω (l ++ [x])).1 y) =
        (fun q : (Option ℕ × Option ℕ) × Instr d =>
            useInstr d x q.2 (Function.update (fun _ => q.1.1) y q.1.2) y) ∘
          fun ω => (((runList ω l).1 x, (runList ω l).1 y), ω.2 x (l.count x)) := by
      funext ω
      rw [runList_snoc_fst]
      exact useInstr_apply x y _ _
    rw [e]
    have hm : Measurable fun ω : Env d => ω.2 x (l.count x) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd)
    exact (measurable_of_countable _).comp (((ih x).prodMk (ih y)).prodMk hm)

lemma measurableSet_legalFor (th : Site d → ℕ∞) (l : List (Site d)) :
    MeasurableSet {ω : Env d | LegalFor th ω l} := by
  have e : {ω : Env d | LegalFor th ω l} = ⋂ (k : ℕ) (h : k < l.length),
      {ω | (runList ω (l.take k)).1 l[k] ∈ {o | th l[k] ≤ (actives o : ℕ∞)}} := by
    ext ω
    simp only [LegalFor, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_state_mem _ _ _

lemma measurableSet_legal (l : List (Site d)) : MeasurableSet {ω : Env d | Legal ω l} := by
  simp only [legal_iff_legalFor]
  exact measurableSet_legalFor _ l

lemma measurableSet_visited (x : Site d) : MeasurableSet {ω : Env d | x ∈ Visited ω} := by
  have e : {ω : Env d | x ∈ Visited ω} = ⋃ l : List (Site d),
      {ω | Legal ω l} ∩ {ω | (runList ω l).1 x ∈ {o | 0 < actives o}} := by
    ext ω
    simp only [Visited, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun l =>
    (measurableSet_legal l).inter (measurableSet_state_mem _ _ _)

/-! ### The range and the number of jumps -/

lemma measurable_R : Measurable (R : Env d → ℕ∞) :=
  measurable_encard.comp (measurable_set_iff.2 fun x =>
    measurableSet_setOfPred.1 (measurableSet_visited x))

lemma measurable_jumpCount (l : List (Site d)) :
    Measurable fun ω : Env d => jumpCount ω l := by
  unfold jumpCount
  refine Finset.measurable_sum _ fun x _ => ?_
  have e : (fun ω : Env d => jumpsOut d (stk ω) x (l.count x))
      = fun ω => ∑ j ∈ Finset.range (l.count x), if ω.2 x j ≠ none then 1 else 0 :=
    funext fun ω => Finset.card_filter (fun j => ω.2 x j ≠ none) _
  rw [e]
  refine Finset.measurable_sum (Finset.range (l.count x)) fun j _ =>
    Measurable.ite ?_ measurable_const measurable_const
  have hm : Measurable fun ω : Env d => ω.2 x j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply x).comp measurable_snd)
  exact hm (show MeasurableSet {i : Instr d | i ≠ none} from trivial)

lemma measurable_J : Measurable (J : Env d → ℕ∞) := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ω : Env d | J ω ≤ a} := fun a => by
    have e : {ω : Env d | J ω ≤ a}
        = ⋂ l : List (Site d), {ω | Legal ω l → (jumpCount ω l : ℕ∞) ≤ a} := by
      ext ω
      simp only [J, iSup_le_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    refine MeasurableSet.iInter fun l => (measurableSet_legal l).imp ?_
    exact ((measurable_of_countable (fun n : ℕ => (n : ℕ∞))).comp (measurable_jumpCount l))
      (MeasurableSet.of_discrete (s := Set.Iic a))
  refine measurable_to_countable' fun b => ?_
  have e : (J : Env d → ℕ∞) ⁻¹' {b}
      = {ω | J ω ≤ b} \ ⋃ (a : ℕ∞) (_ : a < b), {ω | J ω ≤ a} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun h => ⟨h.le, fun a ha => h ▸ ha⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hle a)

theorem MeasurePiece_holds : MeasurePiece := fun _ _ _ hd hlam hρ =>
  ⟨isProbabilityMeasure_law hd hlam hρ, measurable_R, measurable_J,
    fun l x o => measurableSet_state_mem l x {o},
    fun l x => by simp only [runList_snd]; exact measurable_const⟩

end ArwThreshold
