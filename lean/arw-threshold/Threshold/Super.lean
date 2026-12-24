/-
Survival above `s`. The average of the weights of the random self-avoiding paths has mean one and
second moment of order `1 / δ`, so with probability of order `δ` one of the paths is retained. A
retained path is visited, so the visited set has points at every distance with probability of order
`δ`, and then it is infinite with that probability.
-/
import Threshold.Measure

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

namespace Super

variable {d : ℕ}

private lemma zero_visited (ω : Env d) : (0 : Site d) ∈ Visited ω :=
  ⟨[], fun k hk => absurd hk (Nat.not_lt_zero k), by simp [runList, initState, actives]⟩

private lemma edgeWeight_nonneg {lam ρ : ℝ} (hu : 0 ≤ uOf lam) (hρ : 0 ≤ 1 + ρ - sOf lam)
    (ω : Env d) (e : Site d × (Fin d × Bool)) : 0 ≤ edgeWeight lam ρ ω e := by
  unfold edgeWeight
  refine div_nonneg (Nat.cast_nonneg _) (div_nonneg ?_ (by positivity))
  split_ifs
  · exact hu
  · exact hρ

/-- A path of positive weight is visited. -/
private lemma endOf_visited (hRV : RetainedVisitedPiece) {lam ρ : ℝ} {ω : Env d} (hg : Good ω)
    {X : List (Fin d × Bool)} (hX : pathWeight lam ρ ω X ≠ 0) : endOf X ∈ Visited ω := by
  classical
  have h : ∀ i, i ≤ X.length → endOf (X.take i) ∈ Visited ω := by
    intro i
    induction i with
    | zero => exact fun _ => zero_visited ω
    | succ i ih =>
      intro hi
      have hi' : i < X.length := hi
      have hmem : (endOf (X.take i), X[i]) ∈ edgesOf X :=
        List.mem_filterMap.2 ⟨i, List.mem_range.2 hi', by simp [List.getElem?_eq_getElem hi']⟩
      have hne : edgeWeight lam ρ ω (endOf (X.take i), X[i]) ≠ 0 := fun h0 =>
        hX (List.prod_eq_zero (List.mem_map.2 ⟨_, hmem, h0⟩))
      have hret : ∃ j < firstK ω (endOf (X.take i)),
          nthJump ω (endOf (X.take i)) j = some X[i] := by
        by_contra hno
        refine hne ?_
        unfold edgeWeight
        rw [Finset.filter_eq_empty_iff.2 fun j hj h =>
          hno ⟨j, Finset.mem_range.1 hj, h⟩]
        simp
      have e : endOf (X.take (i + 1)) = nbr (endOf (X.take i)) X[i] := by
        unfold endOf
        rw [List.take_succ_eq_append_getElem hi', List.foldl_append]
        rfl
      rw [e]
      exact hRV d ω hg _ (ih hi'.le) _ hret
  simpa using h X.length le_rfl

/-- The visited set reaches distance `M`. -/
private def reach (M : ℕ) : Set (Env d) :=
  {ω | ∃ x ∈ Visited ω, M ≤ ∑ i, (x i).natAbs}

private lemma measurableSet_reach (M : ℕ) : MeasurableSet (reach M : Set (Env d)) := by
  have e : (reach M : Set (Env d))
      = ⋃ x : Site d, {ω | x ∈ Visited ω} ∩ {_ω | M ≤ ∑ i, (x i).natAbs} := by
    ext ω
    simp [reach]
  rw [e]
  exact MeasurableSet.iUnion fun x => (measurableSet_visited x).inter (MeasurableSet.const _)

private lemma iInter_reach : (⋂ M, (reach M : Set (Env d))) ⊆ {ω | R ω = ⊤} := by
  intro ω h
  refine Set.encard_eq_top fun hfin => ?_
  obtain ⟨M, hM⟩ := (hfin.image fun x : Site d => ∑ i, (x i).natAbs).bddAbove
  obtain ⟨x, hx, hle⟩ := Set.mem_iInter.1 h (M + 1)
  have h' : ∑ i, (x i).natAbs ≤ M := hM ⟨x, hx, rfl⟩
  omega

/-- A nonnegative variable of mean one which vanishes off `A` shows that `A` is likely if the
second moment is small. -/
private lemma second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : Ω → ℝ) (A : Set Ω) (hA : MeasurableSet A) (hW : Integrable W μ)
    (hW2 : Integrable (fun ω => W ω ^ 2) μ) (h1 : ∫ ω, W ω ∂μ = 1) {B : ℝ} (hB : 0 < B)
    (h2 : ∫ ω, W ω ^ 2 ∂μ ≤ B) (h0 : ∀ᵐ ω ∂μ, W ω ≠ 0 → ω ∈ A) : 1 / B ≤ μ.real A := by
  have hi : Integrable (A.indicator fun _ => B) μ := (integrable_const B).indicator hA
  have hle : ∀ᵐ ω ∂μ, W ω ≤ (W ω ^ 2 / B + A.indicator (fun _ => B) ω) / 2 := by
    filter_upwards [h0] with ω h
    by_cases hw : W ω = 0
    · rw [hw]
      have : 0 ≤ A.indicator (fun _ => B) ω := Set.indicator_nonneg (fun _ _ => hB.le) ω
      positivity
    · rw [Set.indicator_of_mem (h hw)]
      have e : (W ω ^ 2 / B + B) / 2 - W ω = (W ω - B) ^ 2 / (2 * B) := by
        field_simp
        ring
      have : 0 ≤ (W ω - B) ^ 2 / (2 * B) := by positivity
      linarith
  have h := integral_mono_ae hW
    (g := fun ω => (W ω ^ 2 / B + A.indicator (fun _ => B) ω) / 2)
    (((hW2.div_const B).add hi).div_const 2) hle
  rw [h1, integral_div, integral_add (hW2.div_const B) hi, integral_div,
    integral_indicator_const _ hA, smul_eq_mul] at h
  have h3 : (∫ ω, W ω ^ 2 ∂μ) / B ≤ 1 := (div_le_one hB).2 h2
  rw [div_le_iff₀ hB]
  linarith

end Super

open Super in
theorem SuperStep_holds : SuperStep := by
  intro hM hG hRV hEL hW hP hGap hF lam hlam
  obtain ⟨K, C, hK, hC, d₀, hpaths⟩ := hP lam hlam
  have hs : 0 ≤ sOf lam := div_nonneg hlam.le (by linarith)
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by linarith)]
    linarith
  have hu : 0 < uOf lam := by
    unfold uOf
    linarith
  refine ⟨uOf lam / (2 * C), K, by positivity, hK, max d₀ 1, fun d hd δ hδK hδu => ?_⟩
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  have hδ : 0 < δ := lt_of_lt_of_le (div_pos hK (by exact_mod_cast hd1)) hδK
  set ρ : ℝ := sOf lam + δ with hρdef
  have hρ : ρ ∈ Set.Icc (sOf lam) 1 := by
    refine ⟨by linarith, ?_⟩
    have : uOf lam = 1 - sOf lam := rfl
    linarith
  have hρ0 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.trans hρ.1, hρ.2⟩
  have := isProbabilityMeasure_law (d := d) hd1 hlam hρ0
  have hsub : 1 + ρ - sOf lam = 1 + δ := by
    rw [hρdef]
    ring
  set B : ℝ := 2 * C / (uOf lam * δ) with hB
  have hB0 : 0 < B := by positivity
  have hreach : ∀ M : ℕ, 1 / B ≤ (law d lam ρ).real (reach M) := by
    intro M
    obtain ⟨S, wt, hS, hsum, hov⟩ :=
      hpaths d ((le_max_left _ _).trans hd) δ hδK hδu M
    have hpair := fun X (hX : X ∈ S) Y (hY : Y ∈ S) =>
      hW hEL hGap hG hF hM d lam ρ hd1 hlam hρ X Y (hS X hX).2.1 (hS Y hY).2.1
    have hmean : ∀ X ∈ S, ∫ ω, pathWeight lam ρ ω X ∂law d lam ρ = 1 :=
      fun X hX => (hpair X hX X hX).2.1
    have hint : ∀ X ∈ S, Integrable (fun ω => pathWeight lam ρ ω X) (law d lam ρ) := by
      intro X hX
      by_contra h
      have := hmean X hX
      rw [integral_undef h] at this
      exact zero_ne_one this
    set W : Env d → ℝ := fun ω => ∑ X ∈ S, wt X * pathWeight lam ρ ω X with hWdef
    have hWi : Integrable W (law d lam ρ) :=
      integrable_finsetSum _ fun X hX => (hint X hX).const_mul _
    have hsq : (fun ω => W ω ^ 2) = fun ω => ∑ X ∈ S, ∑ Y ∈ S,
        wt X * wt Y * (pathWeight lam ρ ω X * pathWeight lam ρ ω Y) := by
      funext ω
      rw [sq, hWdef]
      dsimp only
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring
    have hi2 : ∀ X ∈ S, ∀ Y ∈ S, Integrable
        (fun ω => wt X * wt Y * (pathWeight lam ρ ω X * pathWeight lam ρ ω Y))
        (law d lam ρ) := fun X hX Y hY => (hpair X hX Y hY).1.const_mul _
    have hW2 : Integrable (fun ω => W ω ^ 2) (law d lam ρ) := by
      rw [hsq]
      exact integrable_finsetSum _ fun X hX =>
        integrable_finsetSum _ fun Y hY => hi2 X hX Y hY
    have h1 : ∫ ω, W ω ∂law d lam ρ = 1 := by
      rw [hWdef, integral_finsetSum _ fun X hX => (hint X hX).const_mul _, ← hsum]
      refine Finset.sum_congr rfl fun X hX => ?_
      rw [integral_const_mul, hmean X hX, mul_one]
    have h2 : ∫ ω, W ω ^ 2 ∂law d lam ρ ≤ B := by
      have hstep : ∫ ω, W ω ^ 2 ∂law d lam ρ ≤ (1 + δ) / uOf lam *
          ∑ X ∈ S, ∑ Y ∈ S, wt X * wt Y * overlap lam ρ X Y := by
        rw [hsq, integral_finsetSum _ fun X hX =>
          integrable_finsetSum _ fun Y hY => hi2 X hX Y hY, Finset.mul_sum]
        refine Finset.sum_le_sum fun X hX => ?_
        rw [integral_finsetSum _ fun Y hY => hi2 X hX Y hY, Finset.mul_sum]
        refine Finset.sum_le_sum fun Y hY => ?_
        rw [integral_const_mul, ← hsub,
          mul_left_comm ((1 + ρ - sOf lam) / uOf lam)]
        exact mul_le_mul_of_nonneg_left (hpair X hX Y hY).2.2
          (mul_nonneg (hS X hX).1 (hS Y hY).1)
      have hu1 : uOf lam ≤ 1 := by
        unfold uOf
        linarith
      have h12 : (1 + δ) / uOf lam ≤ 2 / uOf lam := by
        gcongr
        linarith
      calc _ ≤ _ := hstep
        _ ≤ (1 + δ) / uOf lam * (C / δ) :=
            mul_le_mul_of_nonneg_left hov (by positivity)
        _ ≤ 2 / uOf lam * (C / δ) := mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = B := by
            rw [hB]
            field_simp
    refine second_moment _ W _ (measurableSet_reach M) hWi hW2 h1 hB0 h2 ?_
    filter_upwards [hG d lam ρ hd1 hlam hρ0] with ω hg hne
    obtain ⟨X, hX, hX0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨endOf X, endOf_visited hRV hg (right_ne_zero_of_mul hX0), (hS X hX).2.2.2⟩
  have hanti : Antitone fun M => (reach M : Set (Env d)) :=
    fun M N h ω ⟨x, hx, hN⟩ => ⟨x, hx, h.trans hN⟩
  have hlim := tendsto_measure_iInter_atTop (μ := law d lam ρ)
    (fun M => (measurableSet_reach (d := d) M).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  have hge : 1 / B ≤ (law d lam ρ).real (⋂ M, reach M) := ge_of_tendsto' hlim' hreach
  have e : uOf lam / (2 * C) * δ = 1 / B := by
    rw [hB, one_div_div]
    ring
  rw [e]
  exact hge.trans (measureReal_mono iInter_reach)

end ArwThreshold
