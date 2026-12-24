import StoredChips.Network
import ArwStacks.Green

/-!
The comparison with the popped lists in law, the inverse estimate, what happens when sites are deleted,
and the bound on the grid.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The comparison with the popped lists in law, the inverse estimate, and what happens when sites are
deleted. -/
def SC0bNet : Prop :=
  (∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (net : Net V A),
    Heredity Ht net ∧ RestrictStationary Ht V ∧
      ∀ ν : Measure (Bits Ht V), PopLaw net ν ∧ DeleteSites net ν) ∧
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht], InverseEstimate.{0, 0} Ht

/-- A deviation of the average height on the cube of side `n`, given a bound `q` for each of the separated
cubes of side `N` in it and a bound `Q` for the ratio of the determinants. -/
def GridBound : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (κ : Measure (Seq Ht)),
    SiteStationary κ → 1 ≤ topHgt Ht → ∀ (d : ℕ) [NeZero d], ∀ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht), ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ N n : ℕ, 1 ≤ N →
    ((cube d n \ copies d N (n / (N + 1))).card : ℝ) ≤ δ / (4 * topHgt Ht) * (n : ℝ) ^ d →
    ∀ Q : ℝ≥0∞,
      ENNReal.ofReal ((1 - ArwStacks.walk d (copies d N (n / (N + 1)))).det
        / (1 - ArwStacks.walk d (cube d n)).det) ≤ Q →
    ∀ q : ℝ≥0∞, q ≤ 1 →
    (∀ k ∈ cube d (n / (N + 1)),
      (gridNet d (copy d N k)).stat (prodLaw κ _) {η | δ / 2 < |dev d (copy d N k) ρ η|} ≤ q) →
    (gridNet d (cube d n)).stat (prodLaw κ _) {η | δ < |dev d (cube d n) ρ η|}
      ≤ Q * 2 ^ ((n / (N + 1)) ^ d) * q ^ ⌈δ / (4 * topHgt Ht) * ((n / (N + 1) : ℕ) : ℝ) ^ d⌉₊

/-- The two parts together. -/
def SC0b : Prop := SC0bNet ∧ GridBound

end HeightStacks
