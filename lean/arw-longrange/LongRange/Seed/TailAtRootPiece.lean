/-
`eq:tail` at `r_h`: the Laplace transforms give the tail of the number `J` of jumps; the number `R`
of visited sites is at most `J + 1` and rarely much below `J`, so it has the same tail.

Text: line 159.
-/
import LongRange.StageBSeed
import LongRange.WalkMassPiece
import LongRange.EndPiece
import LongRange.Model.MeasurablePiece

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The limit tail is continuous at every positive point. -/
private lemma tailLimit_continuousAt {lam : ℝ} (hlam : 0 < lam) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (tailLimit lam a) x := by
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hu0 : 0 < uOf lam := by
    have : sOf lam < 1 := by
      unfold sOf
      exact (div_lt_one (by positivity)).2 (by linarith)
    unfold uOf
    linarith
  set f : ℝ → ℝ := fun t =>
    t ^ (-(3 / 2) : ℝ) * Real.exp (-(a ^ 2 * t) / (4 * sOf lam * uOf lam)) with hf
  set c : ℝ := x / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcont : ∀ t : ℝ, 0 < t → ContinuousAt f t := fun t ht =>
    (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).mul (by fun_prop)
  have hint : IntegrableOn f (Set.Ioi c) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := (-(3 / 2) : ℝ)) (by norm_num) hc0)
      ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      exact (hcont t (hc0.trans ht)).continuousWithinAt
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have ht0 : 0 < t := hc0.trans ht
      have h1 : 0 ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg ht0.le _
      rw [hf, Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
      refine mul_le_of_le_one_right h1 (Real.exp_le_one_iff.2 ?_)
      refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) (by positivity)
      exact mul_nonneg (sq_nonneg a) ht0.le
  have hsplit : ∀ y : ℝ, c < y → ∫ t in Set.Ioi y, f t
      = (∫ t in Set.Ioi c, f t) - ∫ t in c..y, f t := by
    intro y hy
    rw [← intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Set.Ioi_subset_Ioi hy.le))]
    ring
  have hcx : c < x := by
    rw [hc]
    linarith
  have hprim : ContinuousAt (fun y => ∫ t in c..y, f t) x := by
    refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hcont x hx)).continuousAt
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcx.le).2
        (hint.mono_set Set.Ioc_subset_Ioi_self)
    · exact ContinuousAt.stronglyMeasurableAtFilter (s := Set.Ioi 0) isOpen_Ioi
        (fun t ht => hcont t ht) x hx
  have htail : ContinuousAt (fun y => ∫ t in Set.Ioi y, f t) x := by
    have hd : ContinuousAt (fun y => (∫ t in Set.Ioi c, f t) - ∫ t in c..y, f t) x :=
      continuousAt_const.sub hprim
    refine hd.congr ?_
    exact eventually_of_mem (Ioi_mem_nhds hcx) fun y hy => (hsplit y hy).symm
  unfold tailLimit
  exact continuousAt_const.add (continuousAt_const.mul htail)

theorem TailAtRootPiece_holds : TailAtRootPiece := by
  intro laplace cont range d hd lam hlam k h hk hh a α n r w x hx
  classical
  have hJm : Measurable fun ω : Env d => (J ω : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun j : ℕ∞ => (j : ℝ≥0∞))).comp
      ((_root_.ArwLongrange.MeasurablePiece_holds.2.2 d).1)
  have hlapl : ∀ z : ℝ, Measurable (lapl z) := fun z =>
    Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  -- eventually the environment has a probability law
  have hprob : ∀ᶠ m in atTop, IsProbabilityMeasure (law d lam (α m) (r m)) := by
    have hα : ∀ᶠ m in atTop, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
      w.alpha.eventually (Ioc_mem_nhdsGT (by norm_num))
    refine hα.mono fun m hm => ?_
    obtain ⟨-, a₀, a₁, -, -, hmass⟩ := WalkMassPiece_holds d hd
    obtain ⟨-, -, hstep, hsum⟩ := hmass (α m) hm
    exact Short.EndPiece.law_prob hlam (w.density m) (fun y => (hstep y).1) hsum
  set μ : ℕ → Measure ℝ≥0∞ := fun m =>
    if IsProbabilityMeasure ((law d lam (α m) (r m)).map fun ω => (J ω : ℝ≥0∞))
    then (law d lam (α m) (r m)).map fun ω => (J ω : ℝ≥0∞) else Measure.dirac 0 with hμdef
  have hμ : ∀ m, IsProbabilityMeasure (μ m) := by
    intro m
    simp only [hμdef]
    split_ifs with h1
    · exact h1
    · infer_instance
  have hμe : ∀ᶠ m in atTop, μ m = (law d lam (α m) (r m)).map fun ω => (J ω : ℝ≥0∞) := by
    refine hprob.mono fun m hm => ?_
    have := hm
    exact ite_eq_left ((Measure.isProbabilityMeasure_map_iff hJm.aemeasurable).2 this)
  have hJ : ∀ y : ℝ, 0 < y → Tendsto (fun m => Real.sqrt (n m) *
      (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (y * n m) ≤ (J ω : ℝ≥0∞)})
      atTop (𝓝 (tailLimit lam a y)) := by
    intro y hy
    refine (cont lam hlam a μ hμ n w.size (fun t ht => ?_) y hy).congr' ?_
    · refine (laplace d hd lam hlam k h hk hh a α n r w t ht).congr' (hμe.mono fun m e => ?_)
      dsimp only
      rw [e, integral_map (f := fun z => 1 - lapl (t / n m) z) hJm.aemeasurable
        (measurable_const.sub (hlapl _)).aestronglyMeasurable]
    · refine hμe.mono fun m e => ?_
      dsimp only
      rw [e]
      exact congrArg _ (map_measureReal_apply hJm measurableSet_Ici)
  refine ⟨hJ x hx, ?_⟩
  obtain ⟨hle, hrare⟩ := range d hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousAt_iff.1 (tailLimit_continuousAt hlam a hx)
    (ε / 4) (by positivity)
  set δ := min (δ₀ / 2) (x / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδx : δ ≤ x / 2 := min_le_right _ _
  have hδd : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hlow := abs_lt.1 (hclose (x := x - δ) (by
    rw [Real.dist_eq, show x - δ - x = -δ by ring, abs_neg, abs_of_pos hδ]
    exact hδd))
  have hupp := abs_lt.1 (hclose (x := x + δ) (by
    rw [Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ]
    exact hδd))
  have e1 := Metric.tendsto_nhds.1 (hJ (x - δ) (by linarith)) (ε / 4) (by positivity)
  have e2 := Metric.tendsto_nhds.1 (hJ (x + δ) (by linarith)) (ε / 4) (by positivity)
  have e3 := Metric.tendsto_nhds.1
    (hrare lam hlam k h hk hh a α n r w x δ hx hδ) (ε / 4) (by positivity)
  have e4 : ∀ᶠ m in atTop, 1 / δ ≤ (n m : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp w.size).eventually_ge_atTop _
  filter_upwards [e1, e2, e3, e4, hprob] with m h1 h2 h3 h4 h5
  have := h5
  rw [Real.dist_eq] at h1 h2 h3 ⊢
  rw [abs_lt] at h1 h2 h3 ⊢
  have hn : 1 ≤ δ * n m := by
    rw [div_le_iff₀ hδ] at h4
    linarith
  have hupper : (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (R ω : ℝ≥0∞)}
      ≤ (law d lam (α m) (r m)).real
        {ω | ENNReal.ofReal ((x - δ) * n m) ≤ (J ω : ℝ≥0∞)} := by
    refine measureReal_mono fun ω hω => ?_
    have h0 : 0 ≤ (x - δ) * n m := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
    refine le_trans ?_ ((Set.mem_ofPred_eq ▸ hω : _ ≤ (R ω : ℝ≥0∞)).trans (hle ω))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h0 zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linear_combination hn)
  have hlower : (law d lam (α m) (r m)).real
        {ω | ENNReal.ofReal ((x + δ) * n m) ≤ (J ω : ℝ≥0∞)}
      ≤ (law d lam (α m) (r m)).real {ω | ENNReal.ofReal ((x + δ) * n m) ≤ (J ω : ℝ≥0∞) ∧
          (R ω : ℝ≥0∞) < ENNReal.ofReal (x * n m)}
        + (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (R ω : ℝ≥0∞)} := by
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    rcases lt_or_ge (R ω : ℝ≥0∞) (ENNReal.ofReal (x * n m)) with hc | hc
    · exact Or.inl ⟨hω, hc⟩
    · exact Or.inr hc
  have hsq : 0 ≤ Real.sqrt (n m) := Real.sqrt_nonneg _
  have hu := mul_le_mul_of_nonneg_left hupper hsq
  have hl := mul_le_mul_of_nonneg_left hlower hsq
  rw [mul_add] at hl
  constructor
  · linarith [hupp.1, h2.1, h3.2]
  · linarith [hlow.2, h1.2]

end StageB
end ArwLongrange
