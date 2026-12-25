import Mathlib

/-!
The definitions that the statement of `Challenge.lean` uses, over Mathlib only, under their library
names: the rule and its driven chain, stabilization site by site, the Poisson threshold, and
fixation for independent inputs with a general law.
-/

set_option autoImplicit false

section

open scoped ENNReal

namespace StoredChips

/-! ### The rule -/

/-- A rule: the largest height `B ≥ 1` and an irreducible stochastic matrix `K` on `{0, ..., B}`
with `K h k = 0` for `k > h + 1`. The matrix may be periodic. -/
structure Rule where
  B : ℕ
  one_le : 1 ≤ B
  K : Fin (B + 1) → PMF (Fin (B + 1))
  jump : ∀ h k, K h k ≠ 0 → (k : ℕ) ≤ h + 1
  irreducible : ∀ h k, Relation.ReflTransGen (fun a b => K a b ≠ 0) h k

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-! ### Stabilization on a finite set -/

/-- The neighbour of `x` in the direction `a`: the coordinate `a.1` changes by `1` or by `-1`. -/
def neighbour {d : ℕ} (x : Site d) (a : Fin d × Bool) : Site d :=
  Function.update x a.1 (x a.1 + if a.2 then 1 else -1)

variable (R : Rule) {d : ℕ}

/-- Heights on `V`. -/
abbrev Heights (V : Finset (Site d)) := V → Fin (R.B + 1)

/-- The heights, and the number of particles that wait at every site. -/
abbrev State (V : Finset (Site d)) := Heights R V × (V → ℕ)

variable {R} {V : Finset (Site d)}

/-- One waiting particle at `i` is taken in: the height becomes `k`, and one particle jumps in each
of the directions `e 0, e 1, ...`. A particle that leaves `V` is lost. -/
def receive (s : State R V) (i : V) (k : Fin (R.B + 1)) {j : ℕ} (e : Fin j → Fin d × Bool) :
    State R V :=
  (Function.update s.1 i k,
    fun x => Function.update s.2 i (s.2 i - 1) x
      + (Finset.univ.filter fun t : Fin j => neighbour (i : Site d) (e t) = (x : Site d)).card)

/-- One step of stabilization: a site with a waiting particle takes in one of them. The site is a
fixed function of the state. A state in which no particle waits does not change. -/
noncomputable def step [NeZero d] (s : State R V) : PMF (State R V) :=
  open Classical in
  if h : ∃ i, 1 ≤ s.2 i then
    (R.K (s.1 h.choose)).bind fun k =>
      (PMF.uniformOfFintype (Fin ((s.1 h.choose : ℕ) + 1 - k) → Fin d × Bool)).map fun e =>
        receive s h.choose k e
  else PMF.pure s

/-- The state after `t` steps of stabilization. -/
noncomputable def run [NeZero d] : ℕ → State R V → PMF (State R V)
  | 0, s => PMF.pure s
  | t + 1, s => (step s).bind (run t)

/-- The probability that the stabilization from `s` ends with the heights `y` and no waiting
particle. The probabilities under the supremum increase with `t`. If with positive probability the
stabilization did not end, the sum over `y` would be less than `1`. -/
noncomputable def ends [NeZero d] (s : State R V) (y : Heights R V) : ℝ :=
  ⨆ t : ℕ, (run t s (y, 0)).toReal

/-! ### The driven chain -/

/-- One step of the driven chain, on weights of heights: a particle is added at a uniform site of
`V` and the configuration is stabilized. -/
noncomputable def driven [NeZero d] (p : Heights R V → ℝ) : Heights R V → ℝ :=
  fun y => (∑ i : V, ∑ x, p x * ends (x, Pi.single i 1) y) / (V.card : ℝ)

/-- `p` is a stationary law of the driven chain on `V`. -/
def IsStationary [NeZero d] (p : Heights R V → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven p = p

/-! ### The average height on a cube -/

/-- The cube of side `m` with the smallest corner `z`. -/
def cube (z : Site d) (m : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Ico (z i) (z i + m)

/-- The average height. -/
noncomputable def average (y : Heights R V) : ℝ := (∑ i, ((y i : ℕ) : ℝ)) / (V.card : ℝ)

open Classical in
/-- The probability of the event `E` under the weights `p`. -/
noncomputable def prob (p : Heights R V → ℝ) (E : Set (Heights R V)) : ℝ :=
  ∑ y, E.indicator p y

/-! ### The two properties -/

/-- On every nonempty finite set the driven chain has exactly one stationary law. -/
def ExistsUniqueStationary (R : Rule) (d : ℕ) [NeZero d] : Prop :=
  ∀ V : Finset (Site d), V.Nonempty → ∃! p : Heights R V → ℝ, IsStationary p

/-- For every `δ > 0`, on every cube of side `m ≥ 1` the average height is within `δ` of `ρ`, except
with probability at most `C exp (-c m^d)`. The constants depend on the rule, on
`d` and on `δ`, not on the cube. -/
def Concentration (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (z : Site d) (m : ℕ), 1 ≤ m →
    ∀ p : Heights R (cube z m) → ℝ, IsStationary p →
      prob p {y | δ < |average y - ρ|} ≤ C * Real.exp (-c * (m : ℝ) ^ d)

end StoredChips

end

section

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

/-- **The threshold is the density.** For every rule and every `d ≥ 1` the driven chain has
exactly one stationary law on every nonempty finite set, the threshold lies in `(0, B]`, and under
the stationary laws on cubes the average height concentrates at the threshold. -/
def ThresholdIsDensity : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    0 < rhoc R d ∧ rhoc R d ≤ R.B ∧ Concentration R d (rhoc R d)

end StoredChips

end

/-! ### The sites in the input law -/

namespace ArwMonotonicity

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

end ArwMonotonicity

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity
open StoredChips (Rule Heights Concentration centred)

namespace HeightStacks.Threshold

/-! ### Independent inputs with any law -/

/-- Independent numbers of particles at the sites, each with the law `ν`. For the Poisson law this
is `StoredChips.poissonInput`. -/
noncomputable def iidInput (d : ℕ) (ν : Measure ℕ) : Measure (Site d → ℕ) :=
  Measure.infinitePi fun _ : Site d => ν

/-- What is asked of the law of one input, besides full support: it is a probability, its mean
is `p`, and some exponential moment is finite. -/
structure InputLaw (ν : Measure ℕ) (p : ℝ≥0) : Prop where
  prob : IsProbabilityMeasure ν
  mean : ∫ n : ℕ, (n : ℝ) ∂ν = p
  expMoment : ∃ a : ℝ, 0 < a ∧ Integrable (fun n : ℕ => Real.exp (a * n)) ν

/-- Fixation for the input law `ν`: `StoredChips.Fixates` with `ν` for the Poisson law. -/
def FixatesFor (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) : Prop :=
  ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
    ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M

/-- **Fixation and the threshold.** With independent inputs of the law `ν` and mean `p` there is
almost sure fixation for `p < ρ_c`; for `p > ρ_c`, if every value has positive probability, fixation
does not hold almost surely. That it then fails almost surely is a stronger statement and is not
claimed here. -/
def FixationThreshold : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
    ((p : ℝ) < StoredChips.rhoc R d → FixatesFor R d ν) ∧
    ((∀ n, ν {n} ≠ 0) → StoredChips.rhoc R d < p → ¬ FixatesFor R d ν)

end HeightStacks.Threshold

end
