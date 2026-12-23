/-
The second quantity divided by the length converges: its negative is subadditive along the unit
shift, on a shift invariant set of stacks of full measure.
-/
import ExtremalInterval.Pieces
import LatticeProb.Prob.ErgodicTheorems.Kingman

open MeasureTheory Filter
open scoped Topology

namespace ArwExtremal

private lemma shift_shift (a b : ℤ) (I : Instrs) : shiftI a (shiftI b I) = shiftI (a + b) I := by
  funext x i
  simp only [shiftI, add_assoc]

private lemma iterate_shift (m : ℕ) (I : Instrs) : (shiftI 1)^[m] I = shiftI (m : ℤ) I := by
  induction m generalizing I with
  | zero => funext x i; simp [shiftI]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, shift_shift, Nat.cast_add_one]

/-- Gluing and the bound `Yn ≤ n` hold at every translate. -/
private def Regular (I : Instrs) : Prop :=
  ∀ k : ℤ, (∀ m n : ℕ, Yn m (shiftI k I) + Yn n (shiftI m (shiftI k I)) ≤ Yn (m + n) (shiftI k I)) ∧
    ∀ n : ℕ, Yn n (shiftI k I) ≤ n

private lemma regular_shift (m : ℤ) (I : Instrs) : Regular (shiftI m I) ↔ Regular I := by
  constructor
  · intro h k
    have h' := h (k - m)
    rwa [shift_shift, sub_add_cancel] at h'
  · intro h k
    rw [shift_shift]
    exact h (k + m)

theorem pYLimExists_holds : pYLimExists := by
  intro hglue hbound hm hlaw lam hlam
  obtain ⟨hprob, hmp, -⟩ := hlaw lam hlam
  have hS : ∀ k : ℤ, Measurable (shiftI k) := fun k => (hmp k).measurable
  have hY : ∀ n, Measurable (Yn n) := fun n => (hm n).2
  have hGm : MeasurableSet {I : Instrs | Regular I} := by
    simp only [Regular, Set.ofPred_forall, Set.ofPred_and]
    refine MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => ?_
      exact measurableSet_le (((hY m).comp (hS k)).add (((hY n).comp (hS m)).comp (hS k)))
        ((hY (m + n)).comp (hS k))
    · exact MeasurableSet.iInter fun n => measurableSet_le ((hY n).comp (hS k)) measurable_const
  have hGae : ∀ᵐ I ∂instrMeasure lam, Regular I := by
    refine ae_all_iff.2 fun k => (hmp k).quasiMeasurePreserving.ae
      (p := fun J => (∀ m n : ℕ, Yn m J + Yn n (shiftI m J) ≤ Yn (m + n) J) ∧ ∀ n : ℕ, Yn n J ≤ n) ?_
    filter_upwards [hglue lam hlam, hbound lam hlam] with J h1 h2
    exact ⟨h1, fun n => (h2 n).1⟩
  set g : ℕ → Instrs → ℝ := fun n => {I | Regular I}.indicator fun I => -(Yn n I : ℝ) with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hY n)).neg).indicator hGm
  have hgin : ∀ n I, Regular I → g n I = -(Yn n I : ℝ) := fun n I h =>
    Set.indicator_of_mem (s := {I | Regular I}) h _
  have hgout : ∀ n I, ¬ Regular I → g n I = 0 := fun n I h =>
    Set.indicator_of_notMem (s := {I | Regular I}) h _
  have hlow : ∀ (n : ℕ) (I : Instrs), 1 ≤ n → (-1 : ℝ) * n ≤ g n I := by
    intro n I _
    by_cases h : Regular I
    · have h0 := (h 0).2 n
      have e : shiftI 0 I = I := by funext x i; simp [shiftI]
      rw [e] at h0
      rw [hgin n I h, neg_one_mul, neg_le_neg_iff]
      exact_mod_cast h0
    · rw [hgout n I h, neg_one_mul, neg_nonpos]
      exact Nat.cast_nonneg _
  have hK : ∀ᵐ I ∂instrMeasure lam, ∃ L : ℝ, Tendsto (fun n => g n I / (n : ℝ)) atTop (𝓝 L) := by
    refine LatticeProb.ae_tendsto_div (hmp 1) ?_ hgm ?_ hlow
    · intro m n I
      rw [iterate_shift]
      by_cases h : Regular I
      · have h' : Regular (shiftI m I) := (regular_shift _ _).2 h
        rw [hgin _ _ h, hgin _ _ h, hgin _ _ h']
        have h0 := (h 0).1 m n
        have e : shiftI 0 I = I := by funext x i; simp [shiftI]
        rw [e] at h0
        have h1 : (Yn m I : ℝ) + Yn n (shiftI m I) ≤ Yn (m + n) I := by exact_mod_cast h0
        linarith
      · have h' : ¬ Regular (shiftI m I) := fun c => h ((regular_shift _ _).1 c)
        rw [hgout _ _ h, hgout _ _ h, hgout _ _ h', add_zero]
    · refine Integrable.of_bound (hgm 1).aestronglyMeasurable 1 (Eventually.of_forall fun I => ?_)
      have h1 := hlow 1 I le_rfl
      have h2 : g 1 I ≤ 0 := by
        by_cases h : Regular I
        · rw [hgin _ _ h, neg_nonpos]
          exact Nat.cast_nonneg _
        · rw [hgout _ _ h]
      rw [Real.norm_of_nonpos h2]
      rw [Nat.cast_one, mul_one] at h1
      linarith
  filter_upwards [hGae, hK] with I hI hL
  obtain ⟨L, hL⟩ := hL
  refine ⟨-L, hL.neg.congr fun n => ?_⟩
  rw [hgin n I hI, neg_div, neg_neg]

end ArwExtremal
