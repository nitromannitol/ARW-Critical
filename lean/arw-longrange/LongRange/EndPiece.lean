/-
The events `R ≥ K` are measurable, and if they have probability at least `a` for arbitrarily
large `K`, then the survival probability is at least `a`.
-/
import LongRange.ShortPieces
import LongRange.MarkLaws
import LongRange.RunTools
import LongRange.StepLaw
import Mathlib.MeasureTheory.MeasurableSpace.NCard

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace EndPiece

variable {d : ℕ}

/-- The new state at `y` depends only on the old states at `x` and at `y`. -/
private lemma useStep_apply (x y : Site d) (m : Step d) (η : Site d → Option ℕ) :
    useStep x m η y = useStep x m (Function.update (fun _ => η x) y (η y)) y := by
  have hx : Function.update (fun _ : Site d => η x) y (η y) x = η x := by
    rcases eq_or_ne x y with h | h
    · subst h; simp
    · simp [h]
  have hy : Function.update (fun _ : Site d => η x) y (η y) y = η y := by simp
  generalize Function.update (fun _ : Site d => η x) y (η y) = ζ at hx hy
  cases m with
  | none =>
    simp only [useStep, Function.update_apply]
    split_ifs <;> simp [hx, hy]
  | some z =>
    by_cases h : y = x + z
    · subst h
      simp only [useStep, Function.update_self]
      refine congrArg arrive ?_
      simp only [Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy.symm
    · simp only [useStep, Function.update_of_ne h, Function.update_apply]
      split_ifs
      · rw [hx]
      · exact hy.symm

private lemma measurableSet_state (l : List (Site d)) (y : Site d) (s : Set (Option ℕ)) :
    MeasurableSet {ω : Env d | (run (seedInit ω.1) ω.2 l).1 y ∈ s} := by
  let : MeasurableSpace (Option ℕ) := ⊤
  have : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
  suffices h : ∀ y : Site d, Measurable fun ω : Env d => (run (seedInit ω.1) ω.2 l).1 y from
    h y (MeasurableSet.of_discrete (s := s))
  induction l using List.reverseRecOn with
  | nil =>
    intro y
    have h1 : Measurable fun ω : Env d => ω.1 y := (measurable_pi_apply y).comp measurable_fst
    exact (measurable_of_countable (fun b : Bool =>
      if y = 0 then some 1 else if b then none else some 0)).comp h1
  | append_singleton l x ih =>
    intro y
    have e : (fun ω : Env d => (run (seedInit ω.1) ω.2 (l ++ [x])).1 y) =
        (fun q : (Option ℕ × Option ℕ) × Step d =>
            useStep x q.2 (Function.update (fun _ => q.1.1) y q.1.2) y) ∘
          fun ω => (((run (seedInit ω.1) ω.2 l).1 x, (run (seedInit ω.1) ω.2 l).1 y),
            ω.2 x (l.count x)) := by
      funext ω
      rw [RunTools.run_snoc_fst]
      exact useStep_apply x y _ _
    rw [e]
    have hm : Measurable fun ω : Env d => ω.2 x (l.count x) :=
      (measurable_pi_apply _).comp ((measurable_pi_apply x).comp measurable_snd)
    exact (measurable_of_countable _).comp (((ih x).prodMk (ih y)).prodMk hm)

private lemma measurableSet_legal (l : List (Site d)) :
    MeasurableSet {ω : Env d | Legal (seedInit ω.1) ω.2 l} := by
  have e : {ω : Env d | Legal (seedInit ω.1) ω.2 l} = ⋂ (k : ℕ) (h : k < l.length),
      {ω | (run (seedInit ω.1) ω.2 (l.take k)).1 l[k] ∈ {o | 0 < actives o}} := by
    ext ω
    simp only [Legal, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_state _ _ _

private lemma measurable_range : Measurable (R : Env d → ℕ∞) := by
  change Measurable fun ω : Env d => {x : Site d | ∃ l : List (Site d),
    Legal (seedInit ω.1) ω.2 l ∧ 0 < actives ((run (seedInit ω.1) ω.2 l).1 x)}.encard
  refine measurable_encard.comp (measurable_set_iff.2 fun x => ?_)
  refine measurableSet_setOfPred.1 ?_
  have e : {ω : Env d | x ∈ {x : Site d | ∃ l : List (Site d),
        Legal (seedInit ω.1) ω.2 l ∧ 0 < actives ((run (seedInit ω.1) ω.2 l).1 x)}}
      = ⋃ l : List (Site d), {ω | Legal (seedInit ω.1) ω.2 l} ∩
        {ω | (run (seedInit ω.1) ω.2 l).1 x ∈ {o | 0 < actives o}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [e]
  exact MeasurableSet.iUnion fun l => (measurableSet_legal l).inter (measurableSet_state _ _ _)

/-- The law of the environment has mass one. -/
private lemma law_prob {lam α r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ x : Site d, 0 ≤ stepP α x) (h1 : HasSum (fun x : Site d => stepP α x) 1) :
    IsProbabilityMeasure (law d lam α r) := by
  have := StepLawFacts.prob α h0 h1
  have hinstr : IsProbabilityMeasure (instrLawP d lam α) := by
    have hs0 := MarkLaws.sOf_nonneg hlam
    have hs1 := (MarkLaws.sOf_lt_one hlam).le
    constructor
    simp only [instrLawP, uOf, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hs0 (by linarith)]
    norm_num
  have := MarkLaws.coin_prob hr.1 hr.2
  unfold law
  infer_instance

end EndPiece

theorem EndPiece_holds : EndPiece := by
  intro hW d hd lam hlam α hα r hr
  have hm : ∀ K : ℕ, MeasurableSet {ω : Env d | (K : ℕ∞) ≤ R ω} := fun K =>
    EndPiece.measurable_range (MeasurableSet.of_discrete (s := Set.Ici (K : ℕ∞)))
  refine ⟨hm, fun a ha => ?_⟩
  obtain ⟨-, c, C, -, -, h⟩ := hW d hd
  obtain ⟨-, -, hstep, hsum⟩ := h α hα
  have := EndPiece.law_prob (d := d) hlam hr (fun x => (hstep x).1) hsum
  set A : ℕ → Set (Env d) := fun K => {ω | (K : ℕ∞) ≤ R ω}
  have hanti : Antitone A := fun K L hKL ω hω =>
    le_trans (show (K : ℕ∞) ≤ L by exact_mod_cast hKL) hω
  have hinter : {ω : Env d | R ω = ⊤} = ⋂ K, A K := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h K => h ▸ le_top, fun h => ENat.eq_top_iff_forall_ge.2 h⟩
  have ht := tendsto_measure_iInter_atTop (μ := law d lam α r)
    (fun K => (hm K).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have ht' := (ENNReal.tendsto_toReal (measure_ne_top (law d lam α r) (⋂ K, A K))).comp ht
  unfold theta
  rw [hinter]
  refine ge_of_tendsto' ht' fun K => ?_
  obtain ⟨K', hK, haK⟩ := ha K
  exact haK.trans (measureReal_mono (hanti hK))

end Short
end ArwLongrange
