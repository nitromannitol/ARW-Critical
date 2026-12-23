/-
Few lattice points lie near the boundary of `n W`: the frontier of a bounded `W` is compact, so
its thickenings have volume close to that of the frontier, which is `0`; and the cubes of side
`1/n` at the lattice points near the frontier lie in a slightly thicker neighbourhood.
-/
import OdometerGrowth.Agreement
import RandomSandpile.Proofs.Sec7.ConfinementLayer
import RandomSandpile.Proofs.Sec7.PegdenSmartRegularityFinite

noncomputable section

open MeasureTheory Filter Topology Metric
open scoped Pointwise ENNReal

namespace OdometerGrowth

theorem frontierCount : FrontierCount := by
  intro d _ W hW hnull κ hκ
  have hF : IsCompact (frontier W) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hW.closure.subset frontier_subset_closure)
  have ht := tendsto_measure_cthickening_of_isCompact (μ := volume) hF
  rw [hnull] at ht
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), volume (cthickening r (frontier W)) < ENNReal.ofReal κ :=
    ht.eventually_lt_const (ENNReal.ofReal_pos.2 hκ)
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ : ℝ := δ / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have h2ρ : volume (cthickening (2 * ρ) (frontier W)) < ENNReal.ofReal κ := by
    refine hsub ?_
    rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)]
    linarith
  refine ⟨ρ, hρ, ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.sqrt d / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hlim.eventually_le_const hρ, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hfin : (discretize (cthickening ρ (frontier W)) n).Finite :=
    RandomSandpile.PegdenSmartRegularity.discretize_finite hF.isBounded.cthickening n
  refine ⟨hfin, ?_⟩
  have hU : ∀ y ∈ hfin.toFinset,
      RandomSandpile.scaledCube n y ⊆ cthickening (2 * ρ) (frontier W) := by
    intro y hy z hz
    obtain ⟨p, hp, hpy⟩ := Set.mem_smul_set.1 (hfin.mem_toFinset.1 hy)
    have hcoord : ∀ i, ‖(z - p) i‖ ≤ 1 / (n : ℝ) := by
      intro i
      have h1 : (n : ℝ) * p i = (y i : ℝ) := by
        have := congrArg (fun q : Rd d => q i) hpy
        simpa [toE] using this
      obtain ⟨ha, hb⟩ := hz i
      have h2 : 0 ≤ z i - p i :=
        sub_nonneg.2 (le_of_mul_le_mul_left (by rw [h1]; exact ha) hn0)
      show ‖z i - p i‖ ≤ 1 / (n : ℝ)
      rw [Real.norm_of_nonneg h2, le_div_iff₀ hn0]
      nlinarith
    have hzp : dist z p ≤ Real.sqrt d / n := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i, ‖(z - p) i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin d, (1 / (n : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2)
        _ = Real.sqrt d / n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), mul_one_div]
    have h3 : z ∈ cthickening ρ (cthickening ρ (frontier W)) :=
      mem_cthickening_of_dist_le z p ρ _ hp (hzp.trans hn)
    rw [two_mul]
    exact cthickening_cthickening_subset hρ.le hρ.le _ h3
  have hcard := RandomSandpile.card_le_volume hn1 hU (ne_top_of_lt h2ρ)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine hcard.trans ?_
  rw [mul_comm κ]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hκ.le h2ρ.le) (by positivity)

end OdometerGrowth

#print axioms OdometerGrowth.frontierCount
