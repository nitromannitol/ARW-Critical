/-
The moments of order `p ≥ 2` of the limit of the read sums.

If the read sums form a martingale, then Burkholder's inequality for martingales with bounded
increments bounds the moment of order `p` of every partial sum by the moment of order `p / 2` of
the sum of all squares, plus the bound of the weights to the power `p`. Fatou's lemma passes this
bound to the almost sure limit.
-/
import ArwInterface.ReadMart
import LatticeProb.Prob.Process.BDGUpper

open MeasureTheory Filter LatticeProb ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwInterface

/-- If the read sums form a martingale, then the limit of the read sums has moments of order
`p ≥ 2` bounded by Burkholder's inequality. -/
theorem freshMoments_of_readMartingale : ReadMartingale → FreshMoments := by
  intro hRM p hp
  obtain ⟨C, hC, hBDG⟩ :=
    LatticeProb.Process.BdgUpperContinuous.discreteBurkholderBoundedAt_ge_two hp
  refine ⟨C, hC, ?_⟩
  intro ι α _ _ _ _ _ _ _ ν _ h hh hint idx hexp hrev w B hwm hB hwB hpred S hS
  have hp0 : 0 < p := by linarith
  rcases hB.eq_or_lt with rfl | hBpos
  · -- With zero weights all sums vanish, so the limit vanishes almost surely.
    have hzero : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => ν), S ω = 0 := by
      filter_upwards [hS] with ω hω
      have h0 : (fun N => readSum idx h w N ω) = fun _ => 0 := by
        funext N
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [abs_nonpos_iff.mp (hwB t ω), zero_mul]
      rw [h0] at hω
      exact (tendsto_nhds_unique tendsto_const_nhds hω).symm
    have hI : ∫⁻ ω, ENNReal.ofReal (|S ω| ^ p) ∂Measure.infinitePi (fun _ : ι => ν) = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
      filter_upwards [hzero] with ω hω
      simp [hω, Real.zero_rpow hp0.ne']
    rw [hI]
    exact zero_le
  · -- The read sums form a martingale which starts at `0`, with increments at most `B`.
    obtain ⟨ℱ, hmart⟩ := hRM ι α ν h hh hint idx hexp hrev w hwm ⟨B, hwB⟩ hpred
    have hinc : ∀ i ω, readSum idx h w (i + 1) ω - readSum idx h w i ω
        = w i ω * h (ω (idx i ω)) := by
      intro i ω
      simp only [readSum, Finset.sum_range_succ]
      ring
    -- The sum of the squares of the first `N` increments is at most the sum of all squares.
    have hsq : ∀ N ω, ENNReal.ofReal (∑ i ∈ Finset.range N,
        (readSum idx h w (i + 1) ω - readSum idx h w i ω) ^ 2) ^ (p / 2)
          ≤ readSq idx h w ω ^ (p / 2) := by
      intro N ω
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      simp only [hinc]
      exact ENNReal.sum_le_tsum _
    -- Burkholder's inequality for every partial sum.
    have hN : ∀ N, ∫⁻ ω, ENNReal.ofReal (|readSum idx h w N ω| ^ p)
          ∂Measure.infinitePi (fun _ : ι => ν)
        ≤ ENNReal.ofReal C * (∫⁻ ω, readSq idx h w ω ^ (p / 2)
            ∂Measure.infinitePi (fun _ : ι => ν) + ENNReal.ofReal (B ^ p)) := by
      intro N
      have key := hBDG (Measure.infinitePi fun _ : ι => ν) ℱ (readSum idx h w) N hBpos hmart
        (fun ω => by simp [readSum]) (fun i _ ω => by
          rw [hinc, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hh _)).trans (hwB i ω))
      calc ∫⁻ ω, ENNReal.ofReal (|readSum idx h w N ω| ^ p) ∂Measure.infinitePi (fun _ : ι => ν)
          = ∫⁻ ω, ENNReal.ofReal |readSum idx h w N ω| ^ p
              ∂Measure.infinitePi (fun _ : ι => ν) := by
            refine lintegral_congr fun ω => ?_
            rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        _ ≤ _ := key
        _ ≤ _ := mul_le_mul' le_rfl (add_le_add (lintegral_mono fun ω => hsq N ω) le_rfl)
    -- Fatou's lemma along the almost sure convergence.
    have hg : Continuous fun x : ℝ => ENNReal.ofReal (|x| ^ p) :=
      ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp0.le).comp continuous_abs)
    have hlim : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ι => ν), ENNReal.ofReal (|S ω| ^ p) =
        liminf (fun N => ENNReal.ofReal (|readSum idx h w N ω| ^ p)) atTop := by
      filter_upwards [hS] with ω hω
      exact ((hg.tendsto (S ω)).comp hω).liminf_eq.symm
    calc ∫⁻ ω, ENNReal.ofReal (|S ω| ^ p) ∂Measure.infinitePi (fun _ : ι => ν)
        = ∫⁻ ω, liminf (fun N => ENNReal.ofReal (|readSum idx h w N ω| ^ p)) atTop
            ∂Measure.infinitePi (fun _ : ι => ν) := lintegral_congr_ae hlim
      _ ≤ liminf (fun N => ∫⁻ ω, ENNReal.ofReal (|readSum idx h w N ω| ^ p)
            ∂Measure.infinitePi (fun _ : ι => ν)) atTop :=
          lintegral_liminf_le' fun N =>
            hg.measurable.comp_aemeasurable (hmart.integrable N).aemeasurable
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hN)

end ArwInterface
