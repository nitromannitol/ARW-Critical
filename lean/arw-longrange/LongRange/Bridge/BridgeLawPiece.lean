/-
The sleepers and the thinned stacks of the torus are independent, and the thinned stacks have the
law of the instructions of the finite network. The moves are images of independent instructions and
marks, and the law of one move is compared with that of the network one atom at a time.
-/
import LongRange.StageBBridgeParts
import LongRange.Model.TorusDominatePiece

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

/-- The move which the instruction `o` and the mark `b` give at the site `x` of the torus. -/
def torusMove {d N : ℕ} (x : Torus d N) (q : TorusInstr d N × Bool) : Move (Torus d N) :=
  if q.2 then q.1.map (fun y => some (x + y))
  else (q.1.map fun y => some (x + y)).map fun _ => none

lemma torusMove_sleep {d N : ℕ} (x : Torus d N) : torusMove x ⁻¹' {none} = {none} ×ˢ Set.univ := by
  ext ⟨o, b⟩
  cases o <;> cases b <;> simp [torusMove]

lemma torusMove_sink {d N : ℕ} (x : Torus d N) :
    torusMove x ⁻¹' {some none} = {none}ᶜ ×ˢ {false} := by
  ext ⟨o, b⟩
  cases o <;> cases b <;> simp [torusMove]

lemma torusMove_jump {d N : ℕ} (x z : Torus d N) :
    torusMove x ⁻¹' {some (some z)} = {some (z - x)} ×ˢ {true} := by
  ext ⟨o, b⟩
  cases o <;> cases b <;> simp [torusMove, eq_sub_iff_add_eq']

lemma torusStep_nonneg {d N : ℕ} [NeZero N] (α : ℝ) (x : Torus d N) : 0 ≤ torusStep α x := by
  have hw : ∀ y : Torus d N, 0 ≤ torusWeight α y := by
    intro y
    unfold torusWeight weight
    split
    · exact le_rfl
    · exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  unfold torusStep torusEps
  exact mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun y _ => hw y)) (hw x)

lemma coin_true (p : ℝ) : coin p {true} = ENNReal.ofReal p := by
  simp [coin]

lemma coin_false (p : ℝ) : coin p {false} = ENNReal.ofReal (1 - p) := by
  simp [coin]

open LawOrder TorusDominate Short.MarkLaws in
theorem BridgeLawPiece_holds : BridgeLawPiece := by
  intro hC d N _ lam α r p hlam hr0 hr1 hp0 hp1 hsum
  obtain ⟨hadm, hrow⟩ := hC d N lam α p hlam hp0 hp1 hsum
  -- the laws of one instruction and of the marks
  have : IsProbabilityMeasure (torusStepLaw d N α) := by
    constructor
    rw [torusStepLaw, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => torusStep_nonneg α x), hsum,
      ENNReal.ofReal_one]
  have hs : Measurable (some : Torus d N → Option (Torus d N)) := .of_discrete
  have : IsProbabilityMeasure (sleepLaw (torusStepLaw d N α) lam) := sleepLaw_prob _ hs hlam
  have : IsProbabilityMeasure (coin r) := coin_prob hr0 hr1
  have : IsProbabilityMeasure (coin p) := coin_prob hp0 hp1.le
  have : IsProbabilityMeasure (keepLaw (Torus d N) p) := by
    unfold keepLaw
    infer_instance
  -- the moves
  have hF : ∀ x : Torus d N, Measurable (torusMove x) := fun _ => .of_discrete
  have hmv : Measurable fun q : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) =>
      fun x j => torusMove x (q.1 x j, q.2 x j) := by
    refine Measurable.of_eval fun x => Measurable.of_eval fun j => ?_
    exact (hF x).comp (by fun_prop)
  have heq : (torusMoves : TorusEnv d N → MStacks (Torus d N))
      = fun ω x j => torusMove x (ω.2.1 x j, ω.2.2 x j) := rfl
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hmv.comp measurable_snd
  have hmap := map_moves (sleepLaw (torusStepLaw d N α) lam) (coin p)
    (e := fun x : Torus d N => x) Function.injective_id torusMove hF
  have hlaw : ∀ x : Torus d N, ((sleepLaw (torusStepLaw d N α) lam).prod (coin p)).map
      (torusMove x) = moveLaw (torusChain d N α p lam) x := by
    intro x
    refine Measure.ext_of_singleton fun m => ?_
    have h0 := sOf_nonneg hlam
    have h1 : 0 ≤ uOf lam := by
      have := sOf_lt_one hlam
      unfold uOf
      linarith
    have hsp : sleepProb (torusChain d N α p lam) x = sOf lam := rfl
    have hu : 1 - sleepProb (torusChain d N α p lam) x = uOf lam := rfl
    rw [Measure.map_apply (hF x) .of_discrete, moveLaw_apply]
    rcases m with _ | _ | z
    · simp only
      rw [torusMove_sleep, Measure.prod_prod, measure_univ, mul_one, sleepLaw_none _ hs, hsp]
    · simp only
      have hc : sleepLaw (torusStepLaw d N α) lam {none}ᶜ = ENNReal.ofReal (uOf lam) := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton _), sleepLaw_none _ hs,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]
        rfl
      rw [torusMove_sink, Measure.prod_prod, hc, coin_false, hu, hrow, ENNReal.ofReal_mul h1]
    · simp only
      have hP : (torusChain d N α p lam).P x z = p * torusStep α (z - x) := rfl
      have hst : torusStepLaw d N α {z - x} = ENNReal.ofReal (torusStep α (z - x)) :=
        torusStepLaw_single α (z - x)
      rw [torusMove_jump, Measure.prod_prod, sleepLaw_some _ hs, hst, coin_true, hu, hP,
        ENNReal.ofReal_mul h1, ENNReal.ofReal_mul hp0,
        mul_comm (ENNReal.ofReal p), mul_assoc]
  simp only [hlaw] at hmap
  have h : (fun ω : TorusEnv d N => (ω.1, torusMoves ω))
      = Prod.map id (fun q : (Torus d N → ℕ → TorusInstr d N) × (Torus d N → ℕ → Bool) =>
          fun x j => torusMove x (q.1 x j, q.2 x j)) := rfl
  rw [h, torusLaw, ← Measure.map_prod_map _ _ measurable_id hmv, Measure.map_id]
  unfold keepLaw moveMeasure
  rw [hmap]

end StageB
end ArwLongrange
