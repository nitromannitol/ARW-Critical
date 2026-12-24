/-
The four statements of LowerStatements.lean follow from the intermediate statements of Inner.lean,
which are hypotheses here, as are the statements of the library that are used. The only proof taken
from a library here is `ArwMonotonicity.wiredLimit`, which is Theorem 1.1 of the text.
-/
import Hyperuniformity.Inner
import ArwMonotonicity.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

/-- Theorem 1.1, proved in `ArwMonotonicity`. -/
theorem limitExists : LimitExists := by
  intro d hd lam hl
  obtain ⟨μ, hp, hs, ht⟩ := ArwMonotonicity.wiredLimit d hd lam hl
  exact ⟨μ, hp, hs, ht⟩

/-- The passage from finite volume to the limit (l.715). -/
theorem lower_of (fin : VarFinite) (lim : LimitTransfer) (cubes : CubeTransfer) :
    VarianceLowerBound := by
  intro d hd lam hl
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, K, hK, h⟩ := fin d hd lam hl
  obtain ⟨C, hC, hcub⟩ := cubes d hd lam hl K hK
  refine ⟨c / C, div_pos hc hC, fun μ hμ L hL => ?_⟩
  obtain ⟨V0, hV0⟩ := h L hL
  have h1 : c * (L : ℝ) ^ d / loss d L ≤ variance (fTest d K L) μ :=
    ge_of_tendsto (lim d (by omega) lam hl μ hμ K L hL) (eventually_atTop.2 ⟨V0, hV0⟩)
  have h2 := h1.trans (hcub μ hμ L hL)
  have e : c / C * (L : ℝ) ^ d / loss d L = (c * (L : ℝ) ^ d / loss d L) / C := by ring
  rw [e, div_le_iff₀ hC, mul_comm (variance _ _) C]
  exact h2

/-- The logarithmic loss is beaten by every positive power. -/
lemma eventually_log_lt {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, |C| * (Real.log (2 * x) + 1) < c * x ^ ε := by
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] fun x => x ^ ε := isLittleO_log_rpow_atTop hε
  have h2 : (fun _ : ℝ => Real.log 2 + 1) =o[atTop] fun x : ℝ => x ^ ε :=
    Asymptotics.isLittleO_const_left.2
      (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hε)))
  have h3 := (h1.add h2).const_mul_left |C|
  filter_upwards [h3.def (half_pos hc), eventually_gt_atTop (0 : ℝ)] with x hx x0
  have hp : 0 < x ^ ε := Real.rpow_pos_of_pos x0 ε
  have e : Real.log (2 * x) + 1 = Real.log x + (Real.log 2 + 1) := by
    rw [Real.log_mul two_ne_zero x0.ne']; ring
  rw [e]
  rw [Real.norm_of_nonneg hp.le] at hx
  calc |C| * (Real.log x + (Real.log 2 + 1)) ≤ c / 2 * x ^ ε := le_trans (Real.le_norm_self _) hx
    _ < c * x ^ ε := by
      apply mul_lt_mul_of_pos_right (half_lt_self hc) hp

theorem notHyperuniform_of (lower : VarianceLowerBound) : NotHyperuniform := by
  intro d hd lam hl μ hμ α hα C
  obtain ⟨c, hc, h⟩ := lower d (by omega) lam hl
  have hε : (0 : ℝ) < d - α := sub_pos.2 hα
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_log_lt hc hε C)
  obtain ⟨L, hL, hL2⟩ := (ev.and (eventually_ge_atTop 2)).exists
  refine ⟨L, hL2, lt_of_lt_of_le ?_ (h μ hμ L hL2)⟩
  have x0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hlog : 0 < Real.log (2 * (L : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    linarith
  have hloss : 0 < loss d L ∧ loss d L ≤ Real.log (2 * (L : ℝ)) + 1 := by
    unfold loss
    rw [ite_eq_right (by omega : d ≠ 3)]
    split_ifs
    · exact ⟨hlog, by linarith⟩
    · exact ⟨one_pos, by linarith⟩
  rw [lt_div_iff₀ hloss.1]
  have e : (L : ℝ) ^ d = (L : ℝ) ^ ((d : ℝ) - α) * (L : ℝ) ^ α := by
    rw [← Real.rpow_add x0, sub_add_cancel, Real.rpow_natCast]
  have hα0 : 0 < (L : ℝ) ^ α := Real.rpow_pos_of_pos x0 α
  calc C * (L : ℝ) ^ α * loss d L = (C * loss d L) * (L : ℝ) ^ α := by ring
    _ ≤ (|C| * (Real.log (2 * (L : ℝ)) + 1)) * (L : ℝ) ^ α := by
      apply mul_le_mul_of_nonneg_right _ hα0.le
      exact mul_le_mul (le_abs_self C) hloss.2 hloss.1.le (abs_nonneg C)
    _ < (c * (L : ℝ) ^ ((d : ℝ) - α)) * (L : ℝ) ^ α := mul_lt_mul_of_pos_right hL hα0
    _ = c * (L : ℝ) ^ d := by rw [e]; ring

theorem notLittleO_of (lower : VarianceLowerBound) : NotLittleO := by
  intro d hd lam hl μ hμ ht
  obtain ⟨c, hc, h⟩ := lower d (by omega) lam hl
  have hev : ∀ᶠ L : ℕ in atTop, c ≤ variance (count (cube d L)) μ / (L : ℝ) ^ d := by
    filter_upwards [eventually_ge_atTop 2] with L hL
    have x0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have h1 := h μ hμ L hL
    have hloss : loss d L = 1 := by
      unfold loss
      rw [ite_eq_right (by omega : d ≠ 3), ite_eq_right (by omega : d ≠ 4)]
    rw [hloss, div_one] at h1
    rw [le_div_iff₀ (pow_pos x0 d)]
    exact h1
  exact absurd (ge_of_tendsto ht hev) (not_le.2 hc)

/-- The intermediate statements give the four theorems. -/
theorem root (shared : SharedUsed) (rest : RestUsed) (basic : GreenBasic) (free : GreenFree)
    (pTimeZero : PieceTimeZero) (pLink : PieceLink) (pForced : PieceForced) (pUndo : PieceUndo)
    (pIter : PieceIter) (pRatio : PieceRatio) (pPath : PiecePath) (pExit : PieceExit)
    (pCov : PieceCov) (pMean : PieceMean) (pPenalty : PiecePenalty) (pSums : PieceSums)
    (pTransform : PieceTransform) (pMiss : PieceMiss) (pResponse : PieceResponse)
    (pReward : PieceReward) (pFinal : PieceFinal) (pLimit : PieceLimit) (pCubes : PieceCubes) :
    LimitExists ∧ VarianceLowerBound ∧ NotHyperuniform ∧ NotLittleO := by
  have tz := pTimeZero shared
  have link := pLink shared rest
  have undo := pUndo shared rest (pForced shared rest link)
  have iter := pIter shared rest tz link
  have exit := pExit shared iter.1 (pRatio shared iter.1 iter.2) (pPath shared rest tz undo)
  have sums := pSums free
  have mean := pMean shared rest tz
  have miss := pMiss shared rest free sums (pTransform shared rest tz free sums exit)
    (pPenalty shared rest tz link)
  have fin := pFinal shared rest tz free (pCov shared rest) miss
    (pResponse shared rest basic free mean) (pReward shared rest mean)
  have lower := lower_of fin (pLimit shared tz) (pCubes free)
  exact ⟨limitExists, lower, notHyperuniform_of lower, notLittleO_of lower⟩


end ArwLower
