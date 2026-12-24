/-
From one sequence of cubes to all cubes: if the potential of `η - ρ` on cubes of side `r j` tends
to `0` in probability for some `r j → ∞`, then the density on every large cube concentrates
around `ρ`, with an error exponentially small in the volume.

Definitions and statements.

The cube of side `r` is `ArwDensity.cube d r = {0, ..., r-1}^d`, a translate of the cube
`{1, ..., r}^d` of the text; the walk is translation invariant.
The terminal law is `Net.stat`, the image of the conditioned environment. It is meaningful only
with the measurability statement `AllMeasurable` of `Sampler`.
-/
import ArwStacks.Sampler
import ArwStacks.Green

open MeasureTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- Simple random walk on `V ⊆ ℤ^d` killed on leaving `V`: a letter is a direction. -/
noncomputable def gridNet (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    Net V (fun _ => Fin d × Bool) where
  p _ := PMF.uniformOfFintype (Fin d × Bool)
  head i a := if h : nbr (i : Site d) a ∈ V then some ⟨_, h⟩ else none

/-- The network of the walk has the matrix `walk` of `Green`. -/
def GridNetWalk : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), (gridNet d V).P = walk d V

/-- The average over the cube `C` of side `r` of `|G_C (η - ρ)|`, divided by `r^2`. -/
noncomputable def meanPot (d r : ℕ) (ρ : ℝ) (η : cube d r → Bool) : ℝ :=
  (∑ x, |pot d (cube d r) (fun y => bitReal (η y) - ρ) x|) / (r : ℝ) ^ (d + 2)

/-- The statement for one law of the bits on every finite set. -/
def ThermoFrom (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits V)) : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        (gridNet d (cube d (r j))).stat (ν (cube d (r j))) {η | ε < meanPot d (r j) ρ η})
      atTop (𝓝 0)) →
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      (gridNet d (cube d n)).stat (ν (cube d n))
          {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))

/-- Activated random walk. -/
def ThermoARW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam →
    ThermoFrom d fun _ => iidBits fun _ => lam / (1 + lam)

/-- `ThermoARW` in every dimension. -/
def ThermoARWAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ThermoFrom d fun _ => iidBits fun _ => lam / (1 + lam)

/-- Stochastic sandpile. -/
def ThermoSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ThermoFrom d fun _ => parityBits

end ArwStacks
