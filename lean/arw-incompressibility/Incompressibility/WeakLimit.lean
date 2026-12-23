/-
The mean potential of the centred wired configuration on the cube tends to `0` in mean: the bound
by finitely many sine coefficients and a small remainder, and the limit of each coefficient.
-/
import Incompressibility.Pieces
import ArwDensity.FamilyWired

open MeasureTheory Filter Topology Matrix
open scoped Classical ENNReal
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

theorem WeakLimit_holds : PotBound → ModeLimit → WeakLimit := by
  intro hpot hmode d lam hd hlam μ hμ
  have hd1 : 1 ≤ d := by omega
  have hp := family_wired (d := d) hd1 hlam
  have hprob : IsProbabilityMeasure μ := hμ.1
  set ρ := dens d μ with hρdef
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨C, hC, hbound⟩ := hpot d hd1
  have hQ0 : ∀ r : ℕ,
      0 ≤ ∑ x : cube d r → Bool, wired d lam (cube d r) x * meanPot d r ρ x := fun r =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hp.nonneg _ _)
      (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun r => hb.trans_le (hQ0 r),
    fun ε hε => ?_⟩
  obtain ⟨K, hK1, hKε⟩ : ∃ K : ℕ, 1 ≤ K ∧ C * (1 / (K : ℝ) ^ 2) < ε := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat C).eventually_lt_const hε
    obtain ⟨K, hK1, hKε⟩ := ((eventually_ge_atTop 1).and h).exists
    have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    refine ⟨K, hK1, lt_of_le_of_lt ?_ hKε⟩
    rw [mul_one_div]
    refine div_le_div_of_nonneg_left hC.le (by positivity) ?_
    exact le_self_pow₀ hKR two_ne_zero
  set G : ℕ → ℝ := fun r => C * ((∑ k ∈ freqs d K,
    ∑ x : cube d r → Bool, wired d lam (cube d r) x * |modeCoef d r ρ k x|)
      + 1 / (K : ℝ) ^ 2) with hG
  have hGlim : Tendsto G atTop (𝓝 (C * ((∑ _k ∈ freqs d K, (0 : ℝ)) + 1 / (K : ℝ) ^ 2))) :=
    ((tendsto_finsetSum _ fun k _ => hmode d lam hd hlam μ hμ k).add_const _).const_mul C
  rw [Finset.sum_const_zero, zero_add] at hGlim
  filter_upwards [hGlim.eventually_lt_const hKε, eventually_ge_atTop 1] with r hGr hr
  refine lt_of_le_of_lt ?_ hGr
  have hsub : freqs d (min K r) ⊆ freqs d K :=
    Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc_right (min_le_left _ _)
  have h1 : ∀ x : cube d r → Bool, meanPot d r ρ x
      ≤ C * ((∑ k ∈ freqs d K, |modeCoef d r ρ k x|) + 1 / (K : ℝ) ^ 2) := by
    intro x
    refine (hbound r K hr hK1 ρ hρ x).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) le_rfl
  refine (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h1 x) (hp.nonneg (cube d r) x)).trans (le_of_eq ?_)
  have h2 : ∀ x : cube d r → Bool, wired d lam (cube d r) x
        * (C * ((∑ k ∈ freqs d K, |modeCoef d r ρ k x|) + 1 / (K : ℝ) ^ 2))
      = C * ((∑ k ∈ freqs d K, wired d lam (cube d r) x * |modeCoef d r ρ k x|)
        + wired d lam (cube d r) x * (1 / (K : ℝ) ^ 2)) := by
    intro x
    rw [← Finset.mul_sum]
    ring
  simp only [hG]
  rw [Finset.sum_congr rfl fun x _ => h2 x, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp.sum_one, one_mul, Finset.sum_comm]

end ArwIncompressibility
