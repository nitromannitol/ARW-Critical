import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Graph definitions of the divisible sandpile, word for word from `RWRS/Basic.lean` of the library
nitromannitol/Divisible-Sandpile-RWRS at commit
e462cafefedccc724eddb3015fde8800b54dc347.
-/

open scoped ENNReal

namespace RWRS

variable {V : Type*}

/-- The mass emitted by `v` in one round of parallel toppling,
`(σ(v) - 1)⁺ / deg(v)`. -/
noncomputable def emission (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (v : V) : ℝ :=
  max (σ v - 1) 0 / G.degree v

/-- One round of parallel toppling, `eq:sigma-update`. -/
noncomputable def topple (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (v : V) : ℝ :=
  min (σ v) 1 + ∑ w ∈ G.neighborFinset v, emission G σ w

/-- The configuration `σ_n` after `n` rounds of parallel toppling. -/
noncomputable def config (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (n : ℕ) : V → ℝ :=
  (topple G)^[n] σ

/-- The odometer `u_n(v) = ∑_{k<n} (σ_k(v) - 1)⁺/deg(v)` of `eq:u-update`. -/
noncomputable def odometer (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (n : ℕ) (v : V) : ℝ :=
  ∑ k ∈ Finset.range n, emission G (config G σ k) v

/-- The limiting odometer `u_∞(v) ∈ [0,∞]`. -/
noncomputable def odometerLimit (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) (v : V) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (odometer G σ n v)

/-- The configuration `σ` stabilizes: `u_∞(v) < ∞` for every vertex. -/
def Stabilizes (G : SimpleGraph V) [G.LocallyFinite] (σ : V → ℝ) : Prop :=
  ∀ v : V, odometerLimit G σ v ≠ ⊤

end RWRS
