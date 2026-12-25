import StoredChips.Statements

/-!
The Poisson threshold of a rule with bounded storage is its density: the definitions and the
theorem. The rule, the cubes, the stationary laws and `Concentration` are those of
`StoredChips/Statements.lean`, which is over Mathlib only. The file states, for every rule and every
`d ≥ 1`, the first part of the main theorem of the paper: the threshold lies in `(0, B]`, and it is
the number at which the average height under the stationary law on a cube concentrates. Nothing is
said here about the shape from a point source.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace StoredChips

/-! ### The randomness at the sites -/

/-- The randomness at the sites. At every site: the maps which give the new height at the first,
second, ... arrival, and the directions of the first, second, ... jump. -/
abbrev Stacks (R : Rule) (d : ℕ) :=
  (Site d → ℕ → Fin (R.B + 1) → Fin (R.B + 1)) × (Site d → ℕ → Fin d × Bool)

/-- Everything is independent: the value of a map at the height `h` has the law `K h`, and a
direction is uniform among the `2 d` directions. -/
noncomputable def stacksLaw (R : Rule) (d : ℕ) [NeZero d] : Measure (Stacks R d) :=
  (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
      Measure.pi fun h : Fin (R.B + 1) => (R.K h).toMeasure).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin d × Bool)).toMeasure)

/-- Independent Poisson numbers of mean `p` at the sites of `ℤ^d`. -/
noncomputable def poissonInput (d : ℕ) (p : ℝ≥0) : Measure (Site d → ℕ) :=
  Measure.infinitePi fun _ : Site d => poissonMeasure p

/-! ### Stabilization in a finite set, site by site -/

variable {R : Rule} {d : ℕ}

/-- The height at `x` after `a` arrivals; the height before the first one is `0`. -/
def heightAfter (σ : Stacks R d) (x : Site d) : ℕ → Fin (R.B + 1)
  | 0 => 0
  | a + 1 => σ.1 x a (heightAfter σ x a)

/-- The number of particles that have jumped from `x` after `a` arrivals: the others are stored.
Almost surely the height is at most `a`, because a height rises by at most `1` at an arrival. -/
def sent (σ : Stacks R d) (x : Site d) (a : ℕ) : ℕ := a - heightAfter σ x a

/-- The number of particles that have come to `x`, the initial ones included, when the arrivals in
the list `l` have been taken in: `t x` initial ones, and those which jumped to `x` from sites of
`V`. -/
def arrived (V : Finset (Site d)) (t : Site d → ℕ) (σ : Stacks R d) (l : List (Site d))
    (x : Site d) : ℕ :=
  t x + ∑ y ∈ V,
    ((Finset.range (sent σ y (l.count y))).filter fun k => neighbour y (σ.2 y k) = x).card

/-- The arrivals can be taken in in the order of the list `l`: every entry is a site of `V`, and a
particle waits there when its turn comes. -/
def Legal (V : Finset (Site d)) (t : Site d → ℕ) (σ : Stacks R d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length),
    l[k] ∈ V ∧ (l.take k).count l[k] < arrived V t σ (l.take k) l[k]

/-- `U_V(x)`: the number of jumps from `x` during the stabilization in `V`, that is the
largest number over all legal lists, `⊤` if there is no largest one. -/
noncomputable def jumps (V : Finset (Site d)) (t : Site d → ℕ) (σ : Stacks R d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : Legal V t σ l), (sent σ x (l.count x) : ℕ∞)

/-! ### The threshold -/

/-- The cube of the sites at distance less than `n` from `x` in the maximum norm. -/
def centred {d : ℕ} (x : Site d) (n : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ioo (x i - n) (x i + n)

/-- Fixation at the Poisson mean `p`: almost surely the numbers of jumps from the origin during the
stabilizations in the centred cubes are bounded. All cubes use the same initial particles and the
same randomness at the sites. -/
def Fixates (R : Rule) (d : ℕ) [NeZero d] (p : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂(poissonInput d p).prod (stacksLaw R d),
    ∃ M : ℕ, ∀ n : ℕ, jumps (centred 0 n) ω.1 ω.2 0 ≤ M

/-- The threshold: the supremum of the Poisson means at which there is fixation. As a supremum of
real numbers it would be `0` if these means were unbounded; the theorem says that it is positive, so
it is the least upper bound. -/
noncomputable def rhoc (R : Rule) (d : ℕ) [NeZero d] : ℝ :=
  sSup {r : ℝ | ∃ p : ℝ≥0, (p : ℝ) = r ∧ Fixates R d p}

/-- **The threshold is the density**. For every rule and every `d ≥ 1`
the driven chain has exactly one stationary law on every nonempty finite set, the threshold lies in
`(0, B]`, and under the stationary laws on cubes the average height concentrates at the threshold.
Since a number at which it concentrates is unique, this is the density of `DensityTheorem`. -/
def ThresholdIsDensity : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    0 < rhoc R d ∧ rhoc R d ≤ R.B ∧ Concentration R d (rhoc R d)

end StoredChips
