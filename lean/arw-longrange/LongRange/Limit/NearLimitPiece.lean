/-
The limits of line 305 in order: `TorusSus` on the tori of side `2 m + 1`, then `LatticeBound`.
The window of the lattice lies in that of the torus since `ε ≤ ε_N`. The window also has to lie in
the neighbourhood of `s` where the limit of `A_h` is known, which holds for small `α` since
`ε ≤ C α`.
-/
import LongRange.StageBLimitPieces
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The limits `N → ∞` on the window `|r - s| ≤ C₀ ε^2`. -/
theorem NearLimitPiece_holds : NearLimitPiece := by
  intro walk rootLim _ tsus lat d hd lam hlam q h hq hqh C₀ hC₀
  obtain ⟨C, α₁, hC, hα₁, H⟩ := tsus d hd lam hlam q h hq hqh C₀ hC₀
  obtain ⟨α₂, ρ, hα₂, hρ, R⟩ := rootLim d hd lam hlam h (by omega)
  obtain ⟨-, c, C', hc, hcC, hbd⟩ := WalkMassPiece_holds d hd
  have hC' : 0 < C' := hc.trans_le hcC
  refine ⟨C, min α₁ (min α₂ (min (1 / 4) (ρ / (C₀ * C' ^ 2)))), hC,
    lt_min hα₁ (lt_min hα₂ (lt_min (by norm_num) (by positivity))),
    fun α hα β hβ r hr hwin => ?_⟩
  obtain ⟨h1, h24⟩ := le_min_iff.1 hα.2
  obtain ⟨h2, h34⟩ := le_min_iff.1 h24
  obtain ⟨h4, h5⟩ := le_min_iff.1 h34
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, h4⟩
  have hε : 0 ≤ eps d α := (mul_pos hc hα.1).le.trans (hbd α hα4).1
  have hρwin : |r - sOf lam| ≤ ρ := by
    have hεC : eps d α ≤ C' * α := (hbd α hα4).2.1
    have hsq : α ^ 2 ≤ α := by
      have := hα.1
      nlinarith
    rw [le_div_iff₀ (by positivity)] at h5
    calc |r - sOf lam| ≤ C₀ * eps d α ^ 2 := hwin
      _ ≤ C₀ * (C' * α) ^ 2 := by gcongr
      _ = C₀ * C' ^ 2 * α ^ 2 := by ring
      _ ≤ C₀ * C' ^ 2 * α := by gcongr
      _ ≤ ρ := by linarith
  obtain ⟨N₀, hN₀⟩ := H α ⟨hα.1, h1⟩ β hβ
  obtain ⟨hlim, -, hle⟩ := walk d hd α hα4
  refine lat d lam α r hd hlam hα4 hr β
    (fun m => branchA (fun x : Torus d (2 * m + 1) => torusStep α x) (sOf lam) r 1 h
      - C * torusEps d (2 * m + 1) α ^ q) _ _
    ((R α ⟨hα.1, h2⟩ r hρwin).sub ((hlim.pow q).const_mul C)) ?_
  filter_upwards [hle, eventually_ge_atTop N₀] with m hm hm0
  refine hN₀ (2 * m + 1) (by omega) ⟨m, rfl⟩ r hr (hwin.trans ?_)
  gcongr

end StageB
end ArwLongrange
