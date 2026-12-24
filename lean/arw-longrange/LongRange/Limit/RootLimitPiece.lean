/-
`A_h(1)` on the tori tends to `A_h(1)` on the lattice (lines 130 and 305): `TorusLimitPiece` with
the reduction maps `ℤ^d → T_N` and `δ = 2 ε`. The torus of side `1` carries no step law, so the
sides start where the normalizing constant is at most `2 ε`.
-/
import LongRange.Limit.WalkLimitPiece

open ArwMonotonicity ArwDensity Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

open LimitLift

/-- Reduction modulo `N` in each coordinate. -/
private def reduce (d N : ℕ) : Site d →+ Torus d N where
  toFun x i := (x i : ZMod N)
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

/-- **L2.** -/
theorem RootLimitPiece_holds : RootLimitPiece := by
  intro hM hWT hWL hTL d hd lam hlam h hh
  obtain ⟨δ₀, ρ, hδ₀, hρ, H⟩ := hTL h hh lam hlam
  obtain ⟨-, c, C, hc, hcC, hbd⟩ := hM d hd
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨min (1 / 4) (δ₀ / (2 * C)), ρ, lt_min (by norm_num) (by positivity), hρ,
    fun α hα r hr => ?_⟩
  have hα4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) := ⟨hα.1, hα.2.trans (min_le_left _ _)⟩
  obtain ⟨-, hCα, hstep, hsum⟩ := hbd α hα4
  have hε : 0 ≤ eps d α := (mul_pos hc hα.1).le.trans (hbd α hα4).1
  have hδ : 2 * eps d α ≤ δ₀ := by
    have h1 : α ≤ δ₀ / (2 * C) := hα.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨N₀, hN₀⟩ := (hWT hM d hd).1 α hα4
  refine (tendsto_add_atTop_iff_nat N₀).1 ?_
  have hP : IsStepLaw (fun x : Site d => stepP α x) (2 * eps d α) :=
    ⟨fun x => (hstep x).1, hsum, fun x => (hstep x).2.1.trans (by linarith)⟩
  have hQ : ∀ m, IsStepLaw (fun x : Torus d (2 * (m + N₀) + 1) => torusStep α x)
      (2 * eps d α) := fun m => by
    obtain ⟨-, h2, h1⟩ := hN₀ (2 * (m + N₀) + 1) (by omega) ⟨m + N₀, rfl⟩
    have h0 : 0 ≤ torusEps d (2 * (m + N₀) + 1) α :=
      inv_nonneg.2 (Finset.sum_nonneg fun x _ => WalkShells.weight_nonneg _ _)
    refine ⟨fun x => mul_nonneg h0 (WalkShells.weight_nonneg _ _), h1 ▸ hasSum_fintype _,
      fun x => ?_⟩
    exact (mul_le_of_le_one_right h0 (WalkShells.weight_le_one hα.1 _)).trans h2
  have hlift : ∀ x : Site d, ∀ᶠ m in atTop,
      torusLift (reduce d (2 * (m + N₀) + 1) x) = x := fun x => by
    obtain ⟨n, hn⟩ := WalkShells.exists_box d {x}
    filter_upwards [eventually_ge_atTop n] with m hm
    exact torusLift_cast (monotone_nat_of_le_succ (fun k => WalkShells.box_mono d k)
      (hm.trans (Nat.le_add_right m N₀)) (hn (Finset.mem_singleton_self x)))
  refine H (Site d) (fun x => stepP α x) (2 * eps d α) hP hδ
    (fun m => Torus d (2 * (m + N₀) + 1)) (fun m => reduce d _) (fun _ x => torusStep α x) hQ
    (fun x => ?_) (fun x hx => ?_) r 1 hr ⟨by norm_num, le_rfl⟩
  · have h1 := ((tendsto_add_atTop_iff_nat N₀).2 (hWL d hd α hα4).1).mul_const (weight α x)
    refine h1.congr' ?_
    filter_upwards [hlift x] with m hm
    simp only [torusStep, torusWeight, hm]
  · filter_upwards [hlift x] with m hm h0
    rw [h0] at hm
    exact hx (hm.symm.trans (funext fun _ => ZMod.valMinAbs_zero _))

end StageB
end ArwLongrange
