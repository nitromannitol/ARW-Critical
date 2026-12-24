/-
`p ↑ 1` on a fixed large torus, from the first release: the mean excess is at most `|β|`, `A_0` is a
polynomial in `p`, and the mean number of sites reached tends to its value at `p = 1`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

theorem PLimitFarPiece_holds : PLimitFarPiece := by
  intro hF hK hA hFR d hd lam hlam
  obtain ⟨hR, hC, hE, hM, hMeas, -, -, hT⟩ := hF
  obtain ⟨C, α₀, hC0, hα₀, h⟩ := hFR d hd lam hlam
  refine ⟨C, α₀, hC0, hα₀, fun α hα β hβ => ?_⟩
  obtain ⟨N₁, h₁⟩ := h α hα
  obtain ⟨N₂, h₂⟩ := hA d β hβ
  refine ⟨max (max N₁ N₂) 2, fun N _ hN hodd r hr hlo hhi => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 1 < N := le_trans (le_max_right _ _) hN
  obtain ⟨hne, hsum⟩ := h₂ N hN2 hodd
  set P := torusStep (d := d) (N := N) α
  set ε := torusEps d N α
  -- the mean number of sites reached tends to its value at `p = 1`
  have hT1 : IsProbabilityMeasure (torusLaw d N lam α r 1) :=
    (hT d N lam α r 1 hd hN3 hlam hα.1 hr ⟨zero_le_one, le_rfl⟩).2
  have hreach : Tendsto (fun p => reachMean d N lam α r p (torusArrivals β)) (𝓝[<] 1)
      (𝓝 (reachMean d N lam α r 1 (torusArrivals β))) := by
    unfold reachMean
    refine tendsto_finsetSum _ fun v _ => ?_
    have e : ∀ p, reachProb d N lam α r p (torusArrivals β) {v}
        = (torusLaw d N lam α r p {ω | v ∈ torusVisited β ω}).toReal := by
      intro p
      unfold reachProb Measure.real
      exact congrArg (fun s => (torusLaw d N lam α r p s).toReal)
        (by ext ω; simp [torusVisited])
    simp only [e]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (hK hR hC hE hM hMeas hT d N lam α r hd hN3 hlam hα.1 hr β v)
  have hcont : Tendsto (fun p => aZero lam p r P - C * ε ^ 3) (𝓝[<] 1)
      (𝓝 (aZero lam 1 r P - C * ε ^ 3)) := by
    refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    unfold aZero
    fun_prop
  refine le_of_tendsto (hcont.mul hreach) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 16 : ℝ) < 1 by norm_num)] with p hp
  refine (h₁ N hN1 hodd p ⟨hp.1.le, hp.2⟩ r hr hlo hhi _ hne).trans ?_
  unfold excess
  rw [← hsum, Nat.cast_sum]
  exact sub_le_self _ (mul_nonneg (by linarith [hp.2]) (integral_nonneg fun _ => Nat.cast_nonneg _))

end StageB
end ArwLongrange
