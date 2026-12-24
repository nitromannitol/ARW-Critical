/-
`SettleBalancePiece`, `eq:mass` (lines 180-182 of the text): the number of jumps is integrable
and particles are conserved in the mean. An instruction which is used is fresh, so it is a jump
to the sink with probability `1 - p` given that it is not a sleep. Summing over the instructions,
the mean number of jumps to the sink is `1 - p` times the mean number of jumps. The first is
bounded by the number of particles, so the second is finite.
-/
import LongRange.StageBBridgeParts

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Instruction `j` of `x` is used and lies in `T`. -/
private def usedIn (η : Conf V) (x : V) (T : Set (Move V)) (j : ℕ) : Set (MStacks V) :=
  {s | (j : ℕ∞) < odometer (fun _ => 1) s η x ∧ s x j ∈ T}

/-- The number of used instructions of `x` which lie in `T`. -/
private noncomputable def usedCount (η : Conf V) (x : V) (T : Set (Move V)) (s : MStacks V) :
    ℝ≥0∞ :=
  ∑' j, (usedIn η x T j).indicator 1 s

omit [Fintype V] in
private lemma usedCount_eq (η : Conf V) (x : V) (T : Set (Move V)) [DecidablePred (· ∈ T)]
    (s : MStacks V) (n : ℕ) (h : odometer (fun _ => 1) s η x = (n : ℕ∞)) :
    usedCount η x T s = (((Finset.range n).filter fun j => s x j ∈ T).card : ℝ≥0∞) := by
  unfold usedCount
  rw [tsum_eq_sum (s := Finset.range n), Finset.card_filter, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : (j : ℕ∞) < odometer (fun _ => 1) s η x := by
      rw [h]
      exact_mod_cast Finset.mem_range.1 hj
    by_cases hT : s x j ∈ T <;> simp [usedIn, hj', hT]
  · intro j hj
    refine Set.indicator_of_notMem (fun hmem => hj ?_) _
    have := hmem.1
    rw [h] at this
    exact Finset.mem_range.2 (by exact_mod_cast this)

private lemma usedIn_measurable (hfresh : FreshInstrPiece) {N : Data V} (hN : Admissible N)
    (η : Conf V) (x : V) (T : Set (Move V)) (j : ℕ) : MeasurableSet (usedIn η x T j) := by
  have hc : Measurable fun s : MStacks V => s x j :=
    (measurable_pi_apply j).comp (measurable_pi_apply x)
  exact (hfresh V N hN η x j T).1.inter (hc (show MeasurableSet T from trivial))

private lemma lintegral_usedCount (hfresh : FreshInstrPiece) {N : Data V} (hN : Admissible N)
    (η : Conf V) (x : V) (T : Set (Move V)) :
    ∫⁻ s, usedCount η x T s ∂(moveMeasure N)
      = (∑' j : ℕ, moveMeasure N {s | (j : ℕ∞) < odometer (fun _ => 1) s η x})
          * moveLaw N x T := by
  unfold usedCount
  rw [lintegral_tsum fun j =>
      (measurable_one.indicator (usedIn_measurable hfresh hN η x T j)).aemeasurable,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun j => ?_
  rw [lintegral_indicator_one (usedIn_measurable hfresh hN η x T j)]
  exact (hfresh V N hN η x j T).2

/-- A jump goes to the sink with probability `1 - p`. -/
private lemma moveLaw_sink {N : Data V} (hN : Admissible N) {p : ℝ} (hp : p < 1)
    (hrow : ∀ i, ∑ j, N.P i j = p) (x : V) :
    moveLaw N x {some none} = ENNReal.ofReal (1 - p) * moveLaw N x {m | m ≠ none} := by
  have := isProbabilityMeasure_moveLaw hN x
  have h1 : moveLaw N x {m | m ≠ none} = ENNReal.ofReal (1 - sleepProb N x) := by
    have h : ({m | m ≠ none} : Set (Move V)) = {none}ᶜ := rfl
    rw [h, prob_compl_eq_one_sub (show MeasurableSet ({none} : Set (Move V)) from trivial),
      ENNReal.ofReal_sub _ (sleepProb_pos hN x).le, ENNReal.ofReal_one]
    simp only [moveLaw_apply]
  rw [h1, ← ENNReal.ofReal_mul (sub_nonneg.2 hp.le)]
  simp only [moveLaw_apply, hrow]
  rw [mul_comm]

theorem SettleBalancePiece_holds : SettleBalancePiece := by
  intro hsink hset hmeas hmass hfresh V _ _ N hN p hp hrow β a
  classical
  have := fun i => isProbabilityMeasure_moveLaw hN i
  have : IsProbabilityMeasure (moveMeasure N) := by
    unfold moveMeasure
    infer_instance
  set η := initConf β a with hη
  set M : ℕ := ∑ x, β x + (Finset.univ.filter fun x => a x = true).card with hM
  -- the jumps to the sink and all the jumps
  set K : MStacks V → ℝ≥0∞ := fun s => ∑ x, usedCount η x {some none} s with hK
  set J : MStacks V → ℝ≥0∞ := fun s => ∑ x, usedCount η x {m | m ≠ none} s with hJ
  have hcm : ∀ x T, Measurable (usedCount η x T) := fun x T =>
    Measurable.tsum fun j =>
      measurable_one.indicator (usedIn_measurable hfresh hN η x T j)
  have hKm : Measurable K := Finset.measurable_fun_sum _ fun x _ => hcm x _
  have hJm : Measurable J := Finset.measurable_fun_sum _ fun x _ => hcm x _
  have hKJ : ∫⁻ s, K s ∂(moveMeasure N)
      = ENNReal.ofReal (1 - p) * ∫⁻ s, J s ∂(moveMeasure N) := by
    rw [hK, hJ, lintegral_finsetSum _ fun x _ => hcm x _,
      lintegral_finsetSum _ fun x _ => hcm x _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_usedCount hfresh hN, lintegral_usedCount hfresh hN, moveLaw_sink hN hp hrow]
    ring
  -- the sleepers
  have hFm : ∀ v, MeasurableSet {s : MStacks V | settled Finset.univ s η v = none} := fun v =>
    hmeas hset V Finset.univ η {ζ | ζ v = none}
  set F : MStacks V → ℝ := fun s =>
    ∑ v, {s : MStacks V | settled Finset.univ s η v = none}.indicator (fun _ => (1 : ℝ)) s with hF
  have hFint : Integrable F (moveMeasure N) :=
    integrable_finsetSum _ fun v _ => (integrable_const (1 : ℝ)).indicator (hFm v)
  have hFi : ∫ s, F s ∂(moveMeasure N)
      = ∑ v, (moveMeasure N).real {s | settled Finset.univ s η v = none} := by
    rw [hF, integral_finsetSum _ fun v _ => (integrable_const (1 : ℝ)).indicator (hFm v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [integral_indicator_const (1 : ℝ) (hFm v), smul_eq_mul, mul_one]
  -- almost every stack
  have hae : ∀ᵐ s ∂(moveMeasure N),
      J s = ((∑ x, departures s x (odometer (fun _ => 1) s η x).toNat : ℕ) : ℝ≥0∞) ∧
        K s ≤ (M : ℝ≥0∞) ∧ F s + (K s).toReal = (M : ℝ) := by
    filter_upwards [hsink V N hN fun i => by rw [hrow]; exact hp] with s hs
    obtain ⟨l, hl, ho⟩ := (hset V Finset.univ s η).2.1 hs
    have h1 : inside (↑(Finset.univ : Finset V)) (fun _ => 1) = fun _ : V => (1 : ℕ∞) := by
      funext x
      simp [inside]
    rw [h1] at ho
    have hJs : J s
        = ((∑ x, departures s x (odometer (fun _ => 1) s η x).toNat : ℕ) : ℝ≥0∞) := by
      rw [hJ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [usedCount_eq η x _ s _ (ho x), ho x, ENat.toNat_natCast]
      unfold departures
      congr
    have hKs : K s
        = ((∑ x, ((Finset.range (l.count x)).filter fun j => s x j = some none).card : ℕ)
            : ℝ≥0∞) := by
      rw [hK, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [usedCount_eq η x _ s _ (ho x)]
      congr
    have hFs : F s
        = ((Finset.univ.filter fun v => (mrun s η l).1 v = none).card : ℝ) := by
      rw [hF, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, (hset V Finset.univ s η).1 l hl,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hbal := hmass V β a s l hl
    rw [← hη, ← hM] at hbal
    refine ⟨hJs, ?_, ?_⟩
    · rw [hKs]
      exact_mod_cast (by omega : (∑ x, ((Finset.range (l.count x)).filter
        fun j => s x j = some none).card) ≤ M)
    · rw [hFs, hKs, ENNReal.toReal_natCast]
      exact_mod_cast hbal
  have hKfin : ∫⁻ s, K s ∂(moveMeasure N) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) ?_
    calc ∫⁻ s, K s ∂(moveMeasure N) ≤ ∫⁻ _, (M : ℝ≥0∞) ∂(moveMeasure N) :=
          lintegral_mono_ae (hae.mono fun s h => h.2.1)
      _ = M := by simp
  have hJfin : ∫⁻ s, J s ∂(moveMeasure N) ≠ ∞ := by
    intro h
    rw [hKJ, h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (sub_pos.2 hp)).ne'] at hKfin
    exact hKfin rfl
  have hJD : (fun s => (J s).toReal) =ᵐ[moveMeasure N] fun s =>
      ((∑ x, departures s x (odometer (fun _ => 1) s η x).toNat : ℕ) : ℝ) :=
    hae.mono fun s h => by
      change (J s).toReal = _
      rw [h.1, ENNReal.toReal_natCast]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hJm.aemeasurable hJfin).congr hJD, ?_⟩
  have hKint : Integrable (fun s => (K s).toReal) (moveMeasure N) :=
    integrable_toReal_of_lintegral_ne_top hKm.aemeasurable hKfin
  have hsum : ∫ s, F s ∂(moveMeasure N) + ∫ s, (K s).toReal ∂(moveMeasure N) = (M : ℝ) := by
    rw [← integral_add hFint hKint, integral_congr_ae (hae.mono fun s h => h.2.2),
      integral_const, probReal_univ, one_smul]
  have hKi : ∫ s, (K s).toReal ∂(moveMeasure N)
      = (1 - p) * ∫ s, ((∑ x, departures s x
          (odometer (fun _ => 1) s η x).toNat : ℕ) : ℝ) ∂(moveMeasure N) := by
    rw [← integral_congr_ae hJD, integral_toReal hKm.aemeasurable (ae_lt_top hKm hKfin),
      integral_toReal hJm.aemeasurable (ae_lt_top hJm hJfin), hKJ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.2 hp.le)]
  have hMr : (M : ℝ) = (∑ x, (β x : ℝ)) + ((Finset.univ.filter fun x => a x = true).card : ℝ) := by
    rw [hM, Nat.cast_add, Nat.cast_sum]
  rw [hFi, hKi] at hsum
  linarith

end StageB
end ArwLongrange
