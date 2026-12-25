import StoredChipsThreshold.Statements

/-!
The shape of the pile of `n` particles started at the origin of `ℤ^d`: the definitions and the
theorem. The rule, the randomness at the sites, the jump counts on finite sets and the threshold
`rhoc` are those of the threshold theorem, in the library `StoredChipsThreshold`.

"S l." is a line of the text `stored-chips.tex`. The file states its main theorem (S l.56-73) for
every rule and every `d ≥ 1`. The piles of all `n` use the same randomness at
the sites.
-/

open MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace StoredChips.Shape

variable {d : ℕ}

/-! ### Sites that are visited, sites that emit (S l.46, 54) -/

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

/-! ### The pile of `n` particles at the origin (S l.54) -/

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

/-! ### Scaling, the ball and the profile (S l.54, 63-71) -/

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

/-- Finite range (S l.63): almost surely, for every `n`, finitely many sites are visited and every
jump count is finite. -/
def FiniteRange (R : Rule) (d : ℕ) [NeZero d] : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ n : ℕ, (pileVisited n σ).Finite ∧ ∀ x, pileJumps n σ x ≠ ⊤

/-- The inclusions (S l.63-66): almost surely, for every `0 < ε < r` and all large `n`, every site
at distance less than `(r - ε) R` emits, every emitting site is visited, and every visited site is
at distance less than `(r + ε) R`. -/
def Inclusions (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ ε : ℝ, 0 < ε → ε < radius d ρ → ∀ᶠ n in atTop,
    latBall d ((radius d ρ - ε) * scale d n) ⊆ emitting (pileJumps n σ) ∧
      emitting (pileJumps n σ) ⊆ pileVisited n σ ∧
      pileVisited n σ ⊆ latBall d ((radius d ρ + ε) * scale d n)

/-- The limit in `L¹(ℝ^d)` (S l.67): almost surely the integral of `|R^(-2) U_n(⌊R x⌋) - F(x)|`
tends to `0`. -/
def L1Limit (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, Tendsto
    (fun n : ℕ => ∫⁻ x, ENNReal.ofReal |scaledPile n σ x - profile d ρ x|) atTop (𝓝 0)

/-- The limit locally uniformly off the origin (S l.67): almost surely, on every compact set without
the origin, `R^(-2) U_n(⌊R x⌋)` tends to `F` uniformly. -/
def LocUnifLimit (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ K : Set (Pt d), IsCompact K → (0 : Pt d) ∉ K →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x ∈ K, |scaledPile n σ x - profile d ρ x| < δ

/-- In dimension one (S l.72) almost surely `R^(-2) U_n(⌊R x⌋)` tends to `F` uniformly on the whole
line, the origin included. -/
def UniformOne (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  d = 1 → ∀ᵐ σ ∂stacksLaw R d, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∀ x : Pt d, |scaledPile n σ x - profile d ρ x| < δ

/-- The weak limit of the heights (S l.72): almost surely, for every bounded continuous `f`, the sum
of `η_n(x) f(x/R)` over the sites, divided by `n`, tends to `ρ` times the integral of `f` over the
open ball of radius `r`. -/
def WeakHeights (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  ∀ᵐ σ ∂stacksLaw R d, ∀ f : Pt d →ᵇ ℝ, Tendsto
    (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ᶠ x : Site d, (pileHeights n σ x : ℝ) * f ((scale d n)⁻¹ • toPt x))
    atTop (𝓝 (ρ * ∫ x in Metric.ball (0 : Pt d) (radius d ρ), f x))

/-- **The shape theorem** (S l.56-73). For every rule and every `d ≥ 1` the driven chain has exactly
one stationary law on every nonempty finite set, the threshold `ρ_c` lies in `(0, B]`, and the
average height under the stationary laws on cubes concentrates at it. Almost surely the piles of `n`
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
