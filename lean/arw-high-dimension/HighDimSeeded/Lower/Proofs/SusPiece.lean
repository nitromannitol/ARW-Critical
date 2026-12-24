/-
Lower half of the seeded theorem: the susceptibility bound on `ℤ^d` from the bound on a large
torus, the comparison with finite boxes and the exhaustion (o.501).
-/
import HighDimSeeded.Lower.Pieces2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower

theorem SusPiece_holds : SusPiece := by
  intro htorus hbox hexh hmeas lam hlam q h hq hqh
  obtain ⟨C, hC, d₀, hT⟩ := htorus lam hlam q h hq hqh
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have htau : Tendsto tauOf atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).congr fun d => ?_
    unfold tauOf
    rw [div_div]
  have hsmall : ∀ᶠ d in atTop, 2 * tauOf d ≤ min (sOf lam) (1 - sOf lam) := by
    have h0 : Tendsto (fun d => 2 * tauOf d) atTop (𝓝 0) := by simpa using htau.const_mul 2
    exact h0.eventually (Iic_mem_nhds (lt_min hs0 (sub_pos.2 hs1)))
  obtain ⟨d₁, h₁⟩ := eventually_atTop.1 hsmall
  refine ⟨C, max (max d₀ d₁) 1, fun d hd α => ?_⟩
  have hd₀ : d₀ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd₁ : d₁ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hdpos : 0 < d := le_trans (le_max_right _ _) hd
  refine ⟨hmeas d hdpos α, fun r hr hlt => ?_⟩
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h2 := abs_le.1 hr
    have h3 := (h₁ d hd₁).trans (min_le_left _ _)
    have h4 := (h₁ d hd₁).trans (min_le_right _ _)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨X, hX⟩ : ∃ X, X = rh d lam h - C * tauOf d ^ q - r := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; linarith
  rw [← hX]
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + C * tauOf d) * (sizeA α : ℝ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ tauOf d := by unfold tauOf; positivity
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg hC.le hτ0)) (Nat.cast_nonneg _)
  rw [← hM]
  have hstep : ∀ ε ∈ Set.Ioo (0 : ℝ) X,
      ∫⁻ ω, (RA α ω : ℝ≥0∞) ∂law d lam r ≤ ENNReal.ofReal (M / (X - ε)) := by
    intro ε hε
    refine hexh d lam r hdpos hlam hr01 α _ fun Λ hΛ => ?_
    obtain ⟨p₁, hp₁, n₀, hn⟩ := hT d hd₀ r hr hlt ε hε.1
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hp₁ zero_lt_one)] with p hp
    have hp1 : p₁ ≤ p := (le_max_left _ _).trans hp.1.le
    have hp0 : 0 ≤ p := (le_max_right _ _).trans hp.1.le
    obtain ⟨n₁, hb⟩ := hbox d lam r p hdpos hlam hr01 ⟨hp0, hp.2⟩ α Λ hΛ
    refine (hb (max n₀ n₁) (le_max_right _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 := hn (max n₀ n₁) (le_max_left _ _) p ⟨hp1, hp.2⟩ (α.mapDomain (toT (max n₀ n₁)))
    have hsize : sizeT (α.mapDomain (toT (max n₀ n₁))) = sizeA α :=
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hsize, ← hX, ← hM] at h5
    rw [le_div_iff₀ (sub_pos.2 hε.2), mul_comm]
    exact h5
  have hlim : Tendsto (fun ε => ENNReal.ofReal (M / (X - ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (M / X))) := by
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have h6 : Tendsto (fun ε : ℝ => X - ε) (𝓝 0) (𝓝 X) := by
      simpa using tendsto_const_nhds.sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact tendsto_const_nhds.div h6 hX0.ne'
  have hE : ∫⁻ ω, (RA α ω : ℝ≥0∞) ∂law d lam r ≤ ENNReal.ofReal (M / X) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hX0] with ε hε
    exact hstep ε hε
  refine (mul_le_mul_right hE (ENNReal.ofReal X)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hX0.le, mul_div_cancel₀ _ hX0.ne']

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.SusPiece_holds
