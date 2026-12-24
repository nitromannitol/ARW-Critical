/-
`e:local` of `localization.tex` (l.636-661): below `ρ_c` the number of jumps from `x` is close in
`L^2` to the number computed in the box of radius `R` around `x`, with a stretched exponential
error. The bound on `H_i` (`DecayBound`) and the derivative in the Poisson mean (`Derivative`)
are hypotheses of the statement `Local`.
-/
import Localization.LocalScale

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity Filter
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

open Local

variable {d : ℕ}

/-- `e:local`. -/
theorem Local_holds : Local := by
  intro hdec hder hbal hvis hpc hspread d hd
  obtain ⟨β, hβ, hdec⟩ := hdec d hd
  refine ⟨min β 1, lt_min hβ one_pos, fun lam hlam p hp => ?_⟩
  obtain ⟨-, -, -, -, hmom, hconf⟩ := hspread d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  have := isProbabilityMeasure_instrLaw d lam hd1 hlam
  set μ := stackMeasure d lam p with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    unfold stackMeasure
    infer_instance
  obtain ⟨hfin, hL4, h4⟩ := moments hd1 hlam p hp hmom
  obtain ⟨C1, c1, hc1, hdec⟩ := hdec lam hlam p hp
  obtain ⟨C, c, hC, hc, hone⟩ := one_scale hd hlam p hp hβ hc1 hdec hder hbal hvis hpc hconf hmom
  set β' := min β 1 with hβ'
  have hβ'0 : 0 < β' := lt_min hβ one_pos
  obtain ⟨K, hK0, hK⟩ := dyadic_sum hC hc hβ'0
  set u : Stacks d → ℝ := fun ω => uInf d ω 0 with hu
  set a : ℕ → Stacks d → ℝ := fun R ω => uV d (box d R) ω 0 with ha
  have hu0 : ∀ ω, 0 ≤ u ω := fun ω => Nat.cast_nonneg _
  have hui : Integrable u μ := (hL4 0).integrable (by norm_num)
  have hau : ∀ R, ∀ᵐ ω ∂μ, a R ω ≤ u ω := fun R =>
    hfin.mono fun ω hω => uV_le_uInf _ (hω 0)
  have hai : ∀ R, Integrable (a R) μ := fun R =>
    hui.mono' (measurable_uV _ 0).aestronglyMeasurable ((hau R).mono fun ω hω => by
      rwa [Real.norm_of_nonneg (show 0 ≤ a R ω from Nat.cast_nonneg _)])
  -- from the box of radius `2R` to `ℤ^d`
  have htail : ∀ R : ℕ, 1 ≤ R →
      ∫ ω, (u ω - a (2 * R) ω) ∂μ ≤ K * Real.exp (-c * (R : ℝ) ^ β') := by
    intro R hR
    set b : ℕ → Stacks d → ℝ := fun n => a (2 * (2 ^ n * R)) with hb
    have hlim : Tendsto (fun n => ∫ ω, (b n ω - a (2 * R) ω) ∂μ) atTop
        (𝓝 (∫ ω, (u ω - a (2 * R) ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence u
        (fun n => ((hai _).sub (hai _)).aestronglyMeasurable) hui (fun n => ?_) ?_
      · filter_upwards [hau (2 * (2 ^ n * R)), hfin] with ω h1 hω
        have h2 : a (2 * R) ω ≤ b n ω :=
          uV_mono (box_mono (Nat.mul_le_mul_left 2
            (Nat.le_mul_of_pos_left R (by positivity)))) ω.1 ω.1 ω.2 (fun _ _ => le_rfl) (hω 0)
        have h3 : 0 ≤ a (2 * R) ω := Nat.cast_nonneg _
        have h4 : b n ω ≤ u ω := h1
        rw [Real.norm_of_nonneg (by linarith)]
        linarith
      · filter_upwards [hfin] with ω hω
        obtain ⟨n0, hn0⟩ := eventually_uV_eq ω 0 (hω 0)
        refine (tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop n0] with n hn
        have hle : n0 ≤ 2 * (2 ^ n * R) := by
          have h1 : n < 2 ^ n := Nat.lt_two_pow_self
          have h2 : 2 ^ n ≤ 2 ^ n * R := Nat.le_mul_of_pos_right _ hR
          omega
        simp only [hb, ha, hu, hn0 _ hle]
    refine le_of_tendsto' hlim fun n => ?_
    have htel : ∫ ω, (b n ω - a (2 * R) ω) ∂μ
        = ∑ j ∈ Finset.range n, ∫ ω, (a (4 * (2 ^ j * R)) ω - a (2 * (2 ^ j * R)) ω) ∂μ := by
      have e : ∀ j, 4 * (2 ^ j * R) = 2 * (2 ^ (j + 1) * R) := fun j => by ring
      have e0 : a (2 * R) = b 0 := by simp [hb]
      rw [← integral_finsetSum (Finset.range n)
        (f := fun j ω => a (4 * (2 ^ j * R)) ω - a (2 * (2 ^ j * R)) ω)
        fun j _ => (hai _).sub (hai _), e0]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [e]
      exact (Finset.sum_range_sub (fun j => b j ω) n).symm
    rw [htel]
    exact (Finset.sum_le_sum fun j _ => hone _ (Nat.mul_pos (by positivity) hR)).trans (hK R hR n)
  -- from the box of radius `R`
  set c' := c / 4 ^ β' with hc'
  have hc'0 : 0 < c' := div_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  set m := ∫ ω, u ω ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg hu0
  set C' := max K (m * Real.exp c') with hC'
  have hC'0 : 0 ≤ C' := hK0.trans (le_max_left _ _)
  have hR_bound : ∀ R : ℕ, 1 ≤ R →
      ∫ ω, (u ω - a R ω) ∂μ ≤ C' * Real.exp (-c' * (R : ℝ) ^ β') := by
    intro R hR
    rcases hR.eq_or_lt with h1 | h2
    · subst h1
      have h : ∫ ω, (u ω - a 1 ω) ∂μ ≤ m :=
        integral_mono (hui.sub (hai 1)) hui fun ω =>
          sub_le_self _ (show 0 ≤ a 1 ω from Nat.cast_nonneg _)
      refine h.trans (le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (le_max_right K _) (Real.exp_pos _).le))
      rw [Nat.cast_one, Real.one_rpow, mul_one, mul_assoc, ← Real.exp_add]
      simp
    · set S := R / 2 with hS
      have hS1 : 1 ≤ S := by omega
      have h1 : ∫ ω, (u ω - a R ω) ∂μ ≤ ∫ ω, (u ω - a (2 * S) ω) ∂μ := by
        refine integral_mono_ae (hui.sub (hai _)) (hui.sub (hai _)) (hfin.mono fun ω hω => ?_)
        exact sub_le_sub_left (uV_mono (box_mono (by omega : 2 * S ≤ R)) ω.1 ω.1 ω.2
          (fun _ _ => le_rfl) (hω 0)) _
      refine h1.trans ((htail S hS1).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_)
        (Real.exp_pos _).le hC'0))
      have h4 : (R : ℝ) ^ β' ≤ 4 ^ β' * (S : ℝ) ^ β' := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast (by omega : R ≤ 4 * S)) hβ'0.le
      have h5 : c' * (R : ℝ) ^ β' ≤ c * (S : ℝ) ^ β' := by
        rw [hc', div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
        nlinarith [mul_le_mul_of_nonneg_left h4 hc.le]
      linarith
  -- Hölder, translation
  set M4 := ∫⁻ ω, ENNReal.ofReal (u ω) ^ 4 ∂μ with hM4
  refine ⟨hfin, hL4, C' ^ (1 / 3 : ℝ) * (M4 ^ (1 / 6 : ℝ)).toReal, c' / 3, by positivity,
    fun x R hR => ?_⟩
  set D : Stacks d → ℝ := fun ω => u ω - a R ω with hD
  have hDm : Measurable D := (measurable_uInf 0).sub (measurable_uV _ 0)
  have hD0 : ∀ᵐ ω ∂μ, 0 ≤ D ω := (hau R).mono fun ω h => sub_nonneg.2 h
  have e : (fun ω => uInf d ω x - uBox d R ω x) = D ∘ shiftStacks x := by
    funext ω
    rw [uInf_eq ω x, uBox_eq R ω x]
    rfl
  rw [e, eLpNorm_comp_measurePreserving hDm.aestronglyMeasurable
    (measurePreserving_shiftStacks hd1 hlam p x)]
  refine (eLpNorm_two_le μ D u hDm hD0 (ae_of_all _ fun ω =>
    sub_le_self _ (show 0 ≤ a R ω from Nat.cast_nonneg _))).trans ?_
  have h1 : ∫⁻ ω, ENNReal.ofReal (D ω) ∂μ ≤ ENNReal.ofReal (C' * Real.exp (-c' * (R : ℝ) ^ β')) := by
    have h : ENNReal.ofReal (∫ ω, D ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (D ω) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal (hui.sub (hai R)) hD0
    rw [← h]
    exact ENNReal.ofReal_le_ofReal (hR_bound R hR)
  have h2 : M4 ^ (1 / 6 : ℝ) = ENNReal.ofReal (M4 ^ (1 / 6 : ℝ)).toReal :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4.ne)).symm
  have h3 : (C' * Real.exp (-c' * (R : ℝ) ^ β')) ^ (1 / 3 : ℝ)
      = C' ^ (1 / 3 : ℝ) * Real.exp (-(c' / 3) * (R : ℝ) ^ β') := by
    rw [Real.mul_rpow hC'0 (Real.exp_pos _).le, ← Real.exp_mul]
    ring_nf
  refine (mul_le_mul_left (ENNReal.rpow_le_rpow h1 (by norm_num)) _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC'0 (Real.exp_pos _).le) (by norm_num), h2, h3,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  ring

end ArwLocalization
