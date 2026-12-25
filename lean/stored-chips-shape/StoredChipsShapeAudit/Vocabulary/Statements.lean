import Mathlib

/-!
The definitions that the statement of `Challenge.lean` uses, over Mathlib only, under their library
names: the rule and its driven chain, stabilization site by site, the Poisson threshold, and the
pile of `n` particles at the origin with its scaling limit.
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

end StoredChips

end

section

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace StoredChips.Shape

variable {d : ℕ}

/-! ### Sites that are visited, sites that emit -/

/-- The number of particles that come to `x`, the initial ones `t x` included, when every site `y`
makes its first `u y` jumps in the directions `e y 0, e y 1, ...`. -/
noncomputable def arrivals (t : Site d → ℕ) (e : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ∞)
    (x : Site d) : ℕ∞ :=
  t x + {p : Site d × ℕ | (p.2 : ℕ∞) < u p.1 ∧ neighbour p.1 (e p.1 p.2) = x}.encard

/-- The visited sites: at least one particle comes, the initial ones included. -/
def visited (t : Site d → ℕ) (e : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ∞) : Set (Site d) :=
  {x | 0 < arrivals t e u x}

/-- The emitting sites: at least one particle jumps from them. -/
def emitting (u : Site d → ℕ∞) : Set (Site d) := {x | 0 < u x}

/-- The heights at the end: the height after the last arrival. An infinite number of arrivals, which
has probability zero for the piles below, is read as `0`. -/
noncomputable def heights {B : ℕ} (b : Site d → ℕ → Fin (B + 1)) (t : Site d → ℕ)
    (e : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ∞) (x : Site d) : ℕ :=
  b x (arrivals t e u x).toNat

/-! ### The pile of `n` particles at the origin -/

/-- `n` particles at the origin. -/
def source (d n : ℕ) : Site d → ℕ := Pi.single 0 n

/-- `U_n(x)`: the number of jumps from `x` when `n` particles at the origin are stabilized on `ℤ^d`,
as the supremum over all finite sets outside of which particles are lost. -/
noncomputable def pileJumps {R : Rule} (n : ℕ) (σ : Stacks R d) (x : Site d) : ℕ∞ :=
  ⨆ V : Finset (Site d), jumps V (source d n) σ x

/-- `V_n`: the visited sites. -/
def pileVisited {R : Rule} (n : ℕ) (σ : Stacks R d) : Set (Site d) :=
  visited (source d n) σ.2 (pileJumps n σ)

/-- `η_n`: the heights at the end. -/
noncomputable def pileHeights {R : Rule} (n : ℕ) (σ : Stacks R d) : Site d → ℕ :=
  heights (heightAfter σ) (source d n) σ.2 (pileJumps n σ)

/-! ### Scaling, the ball and the profile -/

/-- Euclidean space `ℝ^d`. -/
abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A site as a point of `ℝ^d`. -/
def toPt (x : Site d) : Pt d := WithLp.toLp 2 fun k => (x k : ℝ)

/-- The scale `R = n^(1/d)`. -/
noncomputable def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)

/-- The site `⌊L x⌋`, taken in every coordinate. -/
noncomputable def cellOf (L : ℝ) (x : Pt d) : Site d := fun k => ⌊L * x k⌋

/-- The sites in the open Euclidean ball of radius `s` about the origin. -/
def latBall (d : ℕ) (s : ℝ) : Set (Site d) := {x | ‖toPt x‖ < s}

/-- The volume `ω_d` of the Euclidean unit ball. -/
noncomputable def ballVol (d : ℕ) : ℝ := (volume (Metric.ball (0 : Pt d) 1)).toReal

/-- The radius `r = (ω_d ρ)^(-1/d)` of the ball of volume `1/ρ`. -/
noncomputable def radius (d : ℕ) (ρ : ℝ) : ℝ := (ballVol d * ρ) ^ (-(d : ℝ)⁻¹)

/-- The profile `F(x) = (2/ω_d) ∫_{|x|}^r (t^(1-d) - t r^(-d)) dt` for `|x| < r`, and `0` for
`|x| ≥ r`. For `d ≥ 2` the integral diverges at `x = 0`; no statement uses the value there. -/
noncomputable def profile (d : ℕ) (ρ : ℝ) (x : Pt d) : ℝ :=
  if ‖x‖ < radius d ρ then
    2 / ballVol d * ∫ t in ‖x‖..radius d ρ, (t ^ ((1 : ℤ) - d) - t * (radius d ρ ^ d)⁻¹)
  else 0

/-- The rescaled jump counts `R^(-2) U_n(⌊R x⌋)`. An infinite count, which has probability zero, is
read as `0`. -/
noncomputable def scaledPile {R : Rule} (n : ℕ) (σ : Stacks R d) (x : Pt d) : ℝ :=
  ((pileJumps n σ (cellOf (scale d n) x)).toNat : ℝ) / scale d n ^ 2

/-! ### The parts of the theorem -/

/-- Finite range: almost surely, for every `n`, finitely many sites are visited and every
jump count is finite. -/
def FiniteRange (R : Rule) (d : ℕ) [NeZero d] : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ n : ℕ, (pileVisited n σ).Finite ∧ ∀ x, pileJumps n σ x ≠ ⊤

/-- The inclusions: almost surely, for every `0 < ε < r` and all large `n`, every site
at distance less than `(r - ε) R` emits, every emitting site is visited, and every visited site is
at distance less than `(r + ε) R`. -/
def Inclusions (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ ε : ℝ, 0 < ε → ε < radius d ρ → ∀ᶠ n in atTop,
    latBall d ((radius d ρ - ε) * scale d n) ⊆ emitting (pileJumps n σ) ∧
      emitting (pileJumps n σ) ⊆ pileVisited n σ ∧
      pileVisited n σ ⊆ latBall d ((radius d ρ + ε) * scale d n)

/-- The limit in `L¹(ℝ^d)`: almost surely the integral of `|R^(-2) U_n(⌊R x⌋) - F(x)|`
tends to `0`. -/
def L1Limit (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, Tendsto
    (fun n : ℕ => ∫⁻ x, ENNReal.ofReal |scaledPile n σ x - profile d ρ x|) atTop (𝓝 0)

/-- The limit locally uniformly off the origin: almost surely, on every compact set without
the origin, `R^(-2) U_n(⌊R x⌋)` tends to `F` uniformly. -/
def LocUnifLimit (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ K : Set (Pt d), IsCompact K → (0 : Pt d) ∉ K →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x ∈ K, |scaledPile n σ x - profile d ρ x| < δ

/-- In dimension one almost surely `R^(-2) U_n(⌊R x⌋)` tends to `F` uniformly on the whole
line, the origin included. -/
def UniformOne (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  d = 1 → ∀ᵐ σ ∂stacksLaw R d, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∀ x : Pt d, |scaledPile n σ x - profile d ρ x| < δ

/-- The weak limit of the heights: almost surely, for every bounded continuous `f`, the sum
of `η_n(x) f(x/R)` over the sites, divided by `n`, tends to `ρ` times the integral of `f` over the
open ball of radius `r`. -/
def WeakHeights (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ f : Pt d →ᵇ ℝ, Tendsto
    (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ᶠ x : Site d, (pileHeights n σ x : ℝ) * f ((scale d n)⁻¹ • toPt x))
    atTop (𝓝 (ρ * ∫ x in Metric.ball (0 : Pt d) (radius d ρ), f x))

/-- **The shape theorem**. For every rule and every `d ≥ 1` the driven chain has exactly one
stationary law on every nonempty finite set, the threshold `ρ_c` lies in `(0, B]`, and the average
height under the stationary laws on cubes concentrates at it. Almost surely the piles of `n`
particles at the origin have finite range, lie between the balls of radii `(r ± ε) n^(1/d)`, where
the ball of radius `r` has volume `1/ρ_c`, have rescaled jump counts that converge to `F` in `L¹`,
locally uniformly off the origin, and uniformly for `d = 1`, and have heights that converge weakly
to `ρ_c` on the ball. The piles of all `n` use the same randomness at the sites. -/
def ShapeTheorem : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    0 < rhoc R d ∧ rhoc R d ≤ R.B ∧ Concentration R d (rhoc R d) ∧ FiniteRange R d ∧
    Inclusions R d (rhoc R d) ∧ L1Limit R d (rhoc R d) ∧ LocUnifLimit R d (rhoc R d) ∧
    UniformOne R d (rhoc R d) ∧ WeakHeights R d (rhoc R d)

end StoredChips.Shape

end
