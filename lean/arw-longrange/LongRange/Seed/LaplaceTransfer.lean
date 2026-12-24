/-
The errors of the coupling vanish along a window: the Laplace transform of `J` has the limit of
that of the tree with lookback `h`.

Text: line 159.
-/
import LongRange.StageBSeedParts
import LongRange.WalkMassPiece
import LongRange.Seed.LaplaceLaw
import LongRange.Seed.LaplaceRoot

open MeasureTheory ArwMonotonicity Filter
open scoped Topology ENNReal

namespace ArwLongrange.StageB.Laplace

variable {d : ℕ}

/-- The step laws along `α → 0`. -/
lemma scale (hd : 1 ≤ d) {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝[>] 0)) :
    (∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) (1 / 4)) ∧ (∀ᶠ m in atTop, 0 < eps d (α m)) ∧
    Tendsto (fun m => eps d (α m)) atTop (𝓝 0) ∧
    (∀ m, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) →
      IsStepLaw (fun x : Site d => stepP (α m) x) (eps d (α m))) ∧
    ∀ m, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) → IsProbabilityMeasure (stepLaw d (α m)) := by
  obtain ⟨-, c, C, hc, -, hw⟩ := WalkMassPiece_holds d hd
  have h4 : ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
    hα (Ioc_mem_nhdsGT (by norm_num))
  have hpos : ∀ᶠ m in atTop, 0 < eps d (α m) := by
    filter_upwards [h4] with m hm
    exact lt_of_lt_of_le (mul_pos hc hm.1) (hw _ hm).1
  refine ⟨h4, hpos, ?_, fun m hm => ⟨fun x => ((hw _ hm).2.2.1 x).1, (hw _ hm).2.2.2,
    fun x => ((hw _ hm).2.2.1 x).2.1⟩,
    fun m hm => Short.StepLawFacts.prob _ (fun y => ((hw _ hm).2.2.1 y).1) (hw _ hm).2.2.2⟩
  have h0 : Tendsto (fun m => C * α m) atTop (𝓝 0) := by
    simpa using (hα.mono_right nhdsWithin_le_nhds).const_mul C
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [hpos] with m hm using hm.le
  · filter_upwards [h4] with m hm using (hw _ hm).2.1

/-- **The particle system has the limit of the tree with lookback `h`.** -/
lemma transfer (hCo : CouplePiece) (hA : ActualPiece) (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {k h : ℕ} (hk : 2 ≤ k) (hh : 10 * (seedB d k + k + 1) < h) {a : ℝ} {α : ℕ → ℝ} {n : ℕ → ℕ}
    {r : ℕ → ℝ} (hW : Window d lam k h a α n r) {t : ℝ} (ht : 0 < t) {L : ℝ}
    (htree : Tendsto (fun m => Real.sqrt (n m) *
      ∫ ω, (1 - lapl (t / n m) (treeJ Set.univ h (rootZero ω))) ∂markLaw d lam (α m) (r m))
      atTop (𝓝 L)) :
    Tendsto (fun m => Real.sqrt (n m) * ∫ η, (1 - lapl (t / n m) (J η)) ∂law d lam (α m) (r m))
      atTop (𝓝 L) := by
  obtain ⟨hα4, hepos, he0, -, hprob⟩ := scale hd hW.alpha
  have hn1 : ∀ᶠ m in atTop, 1 ≤ n m := hW.size.eventually_ge_atTop 1
  obtain ⟨αo, hαo, H⟩ := hCo d hd lam hlam k h hk hh
  have hev : ∀ᶠ m in atTop, α m ∈ Set.Ioc 0 αo := hW.alpha (Ioc_mem_nhdsGT hαo)
  have h0 : Tendsto (fun m => Real.sqrt (n m) *
      (∫ η, (1 - lapl (t / n m) (J η)) ∂law d lam (α m) (r m))
      - Real.sqrt (n m) *
        ∫ ω, (1 - lapl (t / n m) (treeJ Set.univ h (rootZero ω))) ∂markLaw d lam (α m) (r m))
      atTop (𝓝 0) := by
    have hB : 3 * k + 1 ≤ seedB d k := by
      have : (4 * k + 10) + k + 10 ≤ seedB d k := by
        rw [seedB]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have h2 := ((tendsto_sqrt_mul_exp (B := seedB d k) hB ht he0 hepos hW.bound hn1).const_mul
      2).add (tendsto_sqrt_mul_pow he0 hepos hW.bound)
    rw [mul_zero, add_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hα4, hev, hepos] with m m4 mo me
    have := hprob m m4
    set N : ℕ := seedL d k (α m) - 1 with hN
    have hN1 : N + 1 = seedL d k (α m) :=
      Nat.sub_add_cancel (Nat.one_le_ceil_iff.2 (pow_pos (inv_pos.2 me) _))
    have K := compare (r := r m) (lam := lam) hA hd hlam m4 (hW.density m) h N
      (z := t / n m) (div_nonneg ht.le (Nat.cast_nonneg _))
    rw [hN1] at K
    have D := (H (α m) mo (r m) (hW.density m) Set.univ (by rw [probReal_univ]; norm_num)).2
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (K.trans (add_le_add le_rfl D))
      (Real.sqrt_nonneg _)).trans_eq ?_
    change Real.sqrt (n m) * (2 * Real.exp (-(t / n m * (N : ℝ))) + eps d (α m) ^ (2 * k + 1))
      = 2 * (Real.sqrt (n m) * Real.exp (-(t / n m * (N : ℝ))))
        + Real.sqrt (n m) * eps d (α m) ^ (2 * k + 1)
    ring
  simpa using h0.add htree

end ArwLongrange.StageB.Laplace
