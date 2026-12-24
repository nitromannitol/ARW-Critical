/-
A pointwise limit of the rescaled interpolated odometers takes values between zero and the
constant of the growth bound.
-/
import ArwPoint.PiecesB

open Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

theorem LimitBounds_holds : LimitBounds := by
  intro hI d m A M hA _ s _ hR1 hst U hU x hx
  refine isClosed_Icc.mem_of_tendsto (hU x hx) (Eventually.of_forall fun k => ?_)
  have hR0 : (0 : ℝ) < s.R k := by exact_mod_cast hR1 k
  have hR2 : (0 : ℝ) < (s.R k : ℝ) ^ 2 := by positivity
  have hcorner : ∀ σ : Fin d → Bool,
      (fun i => ⌊(s.R k : ℝ) * x i⌋ + if σ i then 1 else 0)
        ∈ nbox (0 : Site d) (⌈A * s.R k⌉₊ + 1) := by
    intro σ
    simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]
    intro i
    have h := abs_lt.1 (hx i)
    have hceil : A * s.R k ≤ (⌈A * s.R k⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : -(⌈A * s.R k⌉₊ : ℤ) ≤ ⌊(s.R k : ℝ) * x i⌋ := by
      refine Int.le_floor.2 ?_
      push_cast
      nlinarith [h.1]
    have h2 : ⌊(s.R k : ℝ) * x i⌋ ≤ (⌈A * s.R k⌉₊ : ℤ) := by
      refine Int.floor_le_iff.2 ?_
      push_cast
      nlinarith [h.2]
    push_cast
    split_ifs <;> omega
  have hrange := (hI d (fun z => ((s.t k).u z : ℝ)) (s.R k) (hR1 k)).2.2 x 0
    (M * (s.R k : ℝ) ^ 2) fun σ => ⟨Nat.cast_nonneg _, (hst k).cap _ (hcorner σ)⟩
  refine ⟨div_nonneg hrange.1 hR2.le, ?_⟩
  change interp _ (s.R k) x / (s.R k : ℝ) ^ 2 ≤ M
  rw [div_le_iff₀ hR2]
  exact hrange.2

end ArwPoint
