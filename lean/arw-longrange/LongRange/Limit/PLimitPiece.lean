/-
`p ↑ 1` on a fixed large torus (line 305). The excess is at most `|β|`, so `IdentBound` gives
`(A_*(p) - C ε^q) T(p) ≤ |β|`. The number `T(p)` of reached sites tends to `T(1)`, and the Laurent
approximation of `A_*` takes the place of its continuity in `p`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- **L1.** -/
theorem PLimitPiece_holds : PLimitPiece := by
  intro model keep arr ident d hd lam hlam q h hq hqh C₀ hC₀
  obtain ⟨hR, hCo, hE, hMo, hMeas, -, -, hTorus⟩ := model
  obtain ⟨C, α₀, K, hC, hα₀, H⟩ := ident.1 d hd lam hlam q h hq hqh C₀ hC₀
  refine ⟨4 * C, α₀, by positivity, hα₀, fun α hα β hβ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := H α hα
  obtain ⟨N₁, hN₁⟩ := arr d β hβ
  refine ⟨max (max N₀ N₁) 3, fun N _ hN hodd r hr hwin => ?_⟩
  obtain ⟨hne, hsum⟩ := hN₁ N (by omega) hodd
  obtain ⟨Astar, ⟨Q, M, -, -, hQ⟩, hlow, hA⟩ := hN₀ N (by omega) hodd r hr hwin
  have h1N : 1 < N := by omega
  set e : ℝ := torusEps d N α ^ q with he
  set n : ℕ := β.sum fun _ n => n with hn
  set T : ℝ → ℝ := fun p => reachMean d N lam α r p (torusArrivals β) with hT
  -- at every `p < 1`
  have hbelow : ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1,
      (Q.eval p / p ^ M - 2 * (C * e)) * T p ≤ (n : ℝ) := fun p hp => by
    have hex : excess d N lam α r p (torusArrivals β) ≤ (n : ℝ) := by
      have hs : (∑ x : Torus d N, (torusArrivals (N := N) β x : ℝ)) = (n : ℝ) := by
        exact_mod_cast hsum
      have hJ : 0 ≤ ∫ ω, (torusJumps (torusArrivals β) ω : ℝ) ∂(torusLaw d N lam α r p) :=
        integral_nonneg fun _ => Nat.cast_nonneg _
      rw [excess, hs]
      exact sub_le_self _ (mul_nonneg (sub_nonneg.2 hp.2.le) hJ)
    have hQp := (abs_le.1 (hQ p ⟨hp.1, hp.2.le⟩)).1
    have hT0 : 0 ≤ T p := Finset.sum_nonneg fun _ _ => measureReal_nonneg
    exact (mul_le_mul_of_nonneg_right (by linarith) hT0).trans ((hlow p hp _ hne).trans hex)
  -- the limit `p ↑ 1`
  have hTlim : Tendsto T (𝓝[<] 1) (𝓝 (T 1)) := by
    refine tendsto_finsetSum _ fun v _ => ?_
    have hset : {ω : TorusEnv d N | ∀ w ∈ ({v} : Finset (Torus d N)),
          w ∈ visitedSites (fun _ => 1) (torusMoves ω) (initConf (torusArrivals β) ω.1)}
        = {ω | v ∈ torusVisited β ω} := by
      ext ω
      simp [torusVisited]
    simp only [reachProb, hset]
    have := (hTorus d N lam α r 1 hd h1N hlam hα.1 hr ⟨zero_le_one, le_rfl⟩).2
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (keep hR hCo hE hMo hMeas hTorus d N lam α r hd h1N hlam hα.1 hr β v)
  have hQlim : Tendsto (fun p : ℝ => Q.eval p / p ^ M - 2 * (C * e)) (𝓝[<] 1)
      (𝓝 (Q.eval 1 / 1 ^ M - 2 * (C * e))) :=
    (((Q.continuous.tendsto 1).div ((continuous_pow M).tendsto 1)
      (by simp)).sub_const _).mono_left nhdsWithin_le_nhds
  have hlim : (Q.eval 1 / 1 ^ M - 2 * (C * e)) * T 1 ≤ (n : ℝ) := by
    refine le_of_tendsto (hQlim.mul hTlim) ?_
    filter_upwards [Ico_mem_nhdsLT (show (1 / 16 : ℝ) < 1 by norm_num)] with p hp
    exact hbelow p hp
  have hQ1 := (abs_le.1 (hQ 1 ⟨by norm_num, le_rfl⟩)).2
  have hA1 := (abs_le.1 hA).1
  have hT0 : 0 ≤ T 1 := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  exact (mul_le_mul_of_nonneg_right (by linarith) hT0).trans hlim

end StageB
end ArwLongrange
