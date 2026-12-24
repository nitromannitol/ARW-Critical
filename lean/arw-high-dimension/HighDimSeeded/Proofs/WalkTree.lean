/-
The walk of the threshold model is the tree with full history: at retention probability one every
retention bit is true, and the walk with the single seed is the walk which starts from one active
particle at the origin.
-/
import HighDimSeeded.TailPieces
import ArwDensity.StackProb

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

private lemma walkTree_useK (x : Site d) (ins : Instr d) (η : Site d → Option ℕ) :
    useK nbr x ins true η = useInstr d x ins η := by
  cases ins <;> rfl

private lemma walkTree_init (a : Site d → Bool) :
    initK (Finsupp.single 0 1) (Function.update a 0 false) = initState a := by
  funext x
  by_cases h : x = 0
  · subst h
    simp [initK, initState, arrive]
  · simp [initK, initState, h]

/-- With all retention bits true the two walks topple in the same way. -/
private lemma walkTree_run (ω : Env d) (l : List (Site d)) :
    runListK nbr (Finsupp.single 0 1) (seedEnv true (ω, fun _ _ => true)) l
      = ArwThreshold.runList ω l := by
  have h : toppleK nbr (seedEnv true (ω, fun _ _ => true)) = toppleAt d (stk ω) := by
    funext s x
    exact Prod.ext (walkTree_useK x _ _) rfl
  unfold runListK ArwThreshold.runList
  rw [h, ← walkTree_init]
  rfl

private lemma walkTree_range (ω : Env d) :
    RK nbr (Finsupp.single 0 1) (seedEnv true (ω, fun _ _ => true)) = R ω := by
  simp only [RK, R, VisitedK, Visited, LegalK, ArwThreshold.Legal, walkTree_run]

private lemma walkTree_jumps (ω : Env d) :
    JK nbr (Finsupp.single 0 1) (seedEnv true (ω, fun _ _ => true)) = J ω := by
  simp only [JK, J, LegalK, ArwThreshold.Legal, walkTree_run]
  rfl

private lemma walkTree_seed : Measurable (seedEnv true : KEnv d → KEnv d) := by
  have h : Measurable fun a : Site d → Bool => Function.update a 0 false := by
    refine measurable_pi_iff.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      simp
    · simp only [Function.update_of_ne hx]
      exact measurable_pi_apply x
  exact ((h.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd

theorem WalkTreeStmt_holds : WalkTreeStmt := by
  intro reading d lam r hd hlam hr
  obtain ⟨hmeas, hlaw⟩ := reading d lam r 1 true hd hlam hr ⟨zero_le_one, le_rfl⟩
  have : IsProbabilityMeasure (coin r) :=
    ⟨by simp [coin, ← ENNReal.ofReal_add hr.1 (sub_nonneg.2 hr.2)]⟩
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have : SFinite (ArwThreshold.law d lam r) := by
    unfold ArwThreshold.law
    infer_instance
  have hone : coin01 1 = Measure.dirac true := by simp [coin01, coin]
  have hK : lawK d lam r 1
      = (ArwThreshold.law d lam r).map (fun ω => ((ω, fun _ _ => true) : KEnv d)) := by
    unfold lawK lawKV
    rw [hone, Measure.infinitePi_dirac, Measure.infinitePi_dirac, Measure.prod_dirac]
    rfl
  have hF : Measurable fun κ : KEnv d =>
      ((RK nbr (Finsupp.single 0 1) (seedEnv true κ) : ℝ≥0∞),
        (JK nbr (Finsupp.single 0 1) (seedEnv true κ) : ℝ≥0∞)) :=
    ((measurable_of_countable fun n : ℕ∞ => (n : ℝ≥0∞)).comp
      ((hmeas _).1.comp walkTree_seed)).prodMk
    ((measurable_of_countable fun n : ℕ∞ => (n : ℝ≥0∞)).comp
      ((hmeas _).2.comp walkTree_seed))
  rw [← hlaw, hK, Measure.map_map hF measurable_prodMk_right]
  refine congrArg (fun f => Measure.map f (ArwThreshold.law d lam r)) (funext fun ω => ?_)
  simp only [Function.comp_apply, walkTree_range, walkTree_jumps]

end ArwHighDim.Seeded
