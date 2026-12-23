/-
Statements on dynamic dimensional reduction in the Abelian sandpile.
Only definitions and `def ... : Prop`; nothing is proved here.

Problems 1.2, 1.3 and 1.4 are those of the paper (arXiv 2009.05968). The last section is the
dimensional reduction conjecture for a point source in the plane.

`DimRed.lap` and `LatticeProb.Sandpile.lap` are the same operator written in two ways.
The statements are in `DimRed.Later`.
-/
module

public import Mathlib
public import DimRed.Support.Basic
public import LatticeProb.Sandpile.Toppling

@[expose] public section

/-! ## Statements -/

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

/-! ### Common vocabulary

Folded coordinates lie in `[1, M]`, `M = ⌈N/2⌉`, running from the middle to the edge. Those are
the physical coordinates of the positive orthant of the library's cube, for both parities of `N`:
the fold at `1` is the reflection `x ↦ lo + hi - x`. So no folded process is defined here. -/

/-- `x` is a folded site: every coordinate is in `[1, M]`. -/
def Folded (N : ℕ) (x : Site d) : Prop := ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (sideHalf N : ℤ)

/-- `T_j = j (j + 1) / 2`. -/
def tri (j : ℤ) : ℤ := j * (j + 1) / 2

/-! ### 1. Terminal reduction near a face (Problem 1.3)

Dimensions are written `n + 1` with `1 ≤ n`, so `d = n + 1 ≥ 2`. Coordinate `0` here is the
first coordinate, the direction normal to the face; `j ≠ 0` is a transverse direction, and
`x ∘ j.succAbove` deletes it. -/

/-- The folded sites with `M + 1 - x₁ + ∑_{i ≥ 2} (x_i - 1) ≤ c M`. -/
def Region (n N : ℕ) (c : ℝ) (x : Site (n + 1)) : Prop :=
  Folded N x ∧
    ((((sideHalf N : ℤ) + 1 - x 0 + ∑ i : Fin n, (x i.succ - 1) : ℤ)) : ℝ)
      ≤ c * (sideHalf N : ℝ)

/-- The constant depends on the dimension only, the threshold on both.
The two `odoInfUnif` identities are equalities in `ℕ∞` with a natural number, so they also
say that the terminal odometer is finite there. `sandpInfUnif` reads the odometer through
`toNat`; finiteness at all sites is `DimRed.terminal_odometer_finite`. -/
def CodimZeroTerminal : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∀ x : Site (n + 1), Region n N c x → ∀ j : Fin (n + 1), j ≠ 0 →
      odoInfUnif (n + 1) N x = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
      odoInfUnif n N (fun i => x (j.succAbove i))
        = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
      sandpInfUnif (n + 1) N x = 2 + sandpInfUnif n N (fun i => x (j.succAbove i)) ∧
      sandpInfUnif (n + 1) N x = 2 * ((n + 1 : ℕ) : ℤ) - 1

/-- The same at all faces by symmetry: at every image `y` of such an `x` under a symmetry of the
cube. Coordinate `k` of `y` comes from coordinate `π k` of `x`, so the deleted direction is
transverse to the face when `π k ≠ 0`. The identity symmetry gives `CodimZeroTerminal`. -/
def CodimZeroAllFaces : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∀ x : Site (n + 1), Region n N c x →
    ∀ (π : Equiv.Perm (Fin (n + 1))) (ε : Fin (n + 1) → Bool) (k : Fin (n + 1)), π k ≠ 0 →
      let y := cubeSym (n + 1) N π ε x
      odoInfUnif (n + 1) N y = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
      odoInfUnif n N (fun i => y (k.succAbove i))
        = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
      sandpInfUnif (n + 1) N y = 2 + sandpInfUnif n N (fun i => y (k.succAbove i)) ∧
      sandpInfUnif (n + 1) N y = 2 * ((n + 1 : ℕ) : ℤ) - 1

/-- The region has order `N^d` sites, so the identities hold on a set of codimension zero. It is
said for every `c > 0`. The region is finite, so `ncard` counts it. -/
def RegionLarge : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    c' * (N : ℝ) ^ (n + 1) ≤ (({x : Site (n + 1) | Region n N c x}).ncard : ℝ)

/-! ### 2. The same regions during parallel toppling -/

/-- The distance `M + 1 - x_i` to the exterior along axis `i`. -/
def extDist (N : ℕ) (x : Site d) (i : Fin d) : ℤ := (sideHalf N : ℤ) + 1 - x i

/-- `V_M(i, t)`, the one-dimensional odometer at distance `i`, on the side-`N` segment. -/
def lineOdo (N t : ℕ) (i : ℤ) : ℤ := odoUnif 1 N t (fun _ => (sideHalf N : ℤ) + 1 - i)

/-- `a`, `b` are axes carrying the two smallest distances `s ≤ r`; that there are two different
axes forces `d ≥ 2`. No largeness of `N` is asked. -/
def FirstDeviation : Prop :=
  ∀ (d N : ℕ) (x : Site d), Folded N x → ∀ a b : Fin d, a ≠ b → extDist N x a ≤ extDist N x b →
    (∀ k : Fin d, k ≠ a → extDist N x b ≤ extDist N x k) →
    (extDist N x b = (sideHalf N : ℤ) →
      ∀ t : ℕ, odoUnif d N t x = lineOdo N t (extDist N x a)) ∧
    (extDist N x b ≠ (sideHalf N : ℤ) →
      let tstar : ℕ := (extDist N x b ^ 2 + extDist N x b - extDist N x a + 2).toNat
      (∀ t : ℕ, t < tstar → odoUnif d N t x = lineOdo N t (extDist N x a)) ∧
      odoUnif d N tstar x ≠ lineOdo N tstar (extDist N x a))

/-- On the region, up to time `⌊M²/2⌋`, for every `c < 1/10`. `sandpUnif d N t` is the height after
round `t`. -/
def DynamicRegion : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 < c → c < 1 / 10 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∀ x : Site (n + 1), Region n N c x → ∀ j : Fin (n + 1), j ≠ 0 →
    ∀ t : ℕ, t ≤ sideHalf N ^ 2 / 2 →
      odoUnif (n + 1) N t x = odoUnif n N t (fun i => x (j.succAbove i)) ∧
      odoUnif (n + 1) N t x = lineOdo N t (extDist N x 0) ∧
      sandpUnif (n + 1) N t x = 2 + sandpUnif n N t (fun i => x (j.succAbove i)) ∧
      sandpUnif (n + 1) N t x = 2 * (n : ℤ) + sandpUnif 1 N t (fun _ => x 0)

/-- In the square, deleting coordinate `j` is exact at every time exactly when coordinate `j` is
central (`x_j = 1`), so no full-dimensional region is reduced at every time. Only odometers are
compared, so heights are not assumed to agree. -/
def SquareOnlyCentral : Prop :=
  ∀ (N : ℕ) (x : Site 2), Folded N x → ∀ j : Fin 2,
    (∀ t : ℕ, odoUnif 2 N t x = odoUnif 1 N t (fun i => x (j.succAbove i))) ↔ x j = 1

/-! ### 3. Bounded initial data (Problem 1.4)

The data live on `max(|x|, |y|) < L`, the square of side `2L - 1` centred at `0`. The library's
cube of side `2L - 1` is centred at `(1, 1)`, so a site `z` of that square is the site
`p = z + (1, 1)` here. -/

/-- `b + 4 · 1{|x| > |y|}`, moved to the centre `(1, 1)`. One function on `ℤ²`, independent of `L`;
only its restriction to the cube matters. -/
def cornerData (b : ℕ) : Site 2 → ℤ :=
  fun p => (b : ℤ) + if |p 1 - 1| < |p 0 - 1| then 4 else 0

/-- The centre of a cube of odd side. -/
def mid : Site 2 := fun _ => 1

/-- `D_i u(p) = u(p + e_i) + u(p - e_i) - 2 u(p)`. -/
def secondDiff (u : Site d → ℤ) (p : Site d) (i : Fin d) : ℤ :=
  u (p + unit i) + u (p - unit i) - 2 * u p

/-- The terminal odometer as an integer. -/
noncomputable def termOdo (d N : ℕ) (s₀ : Site d → ℤ) (p : Site d) : ℤ :=
  ((odoInf d N s₀ p).toNat : ℤ)

/-- Both inequalities, with the natural logarithm. Finiteness is stated with them, since `termOdo`
is `0` at an infinite value. `Fin 2` index `0` is `e₁`.
The case `s₀ ≡ 4` of Problem 1.4 is not addressed and stays open. -/
def BoundedDataDiff : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ b : ℕ,
    (∀ p : Site 2, odoInf 2 (2 * L - 1) (cornerData b) p ≠ ⊤) ∧
    Real.log L / 16 - (b : ℝ) / 2
      ≤ (secondDiff (termOdo 2 (2 * L - 1) (cornerData b)) mid 0 : ℝ) ∧
    (secondDiff (termOdo 2 (2 * L - 1) (cornerData b)) mid 1 : ℝ)
      ≤ -(Real.log L / 16) + (3 - (b : ℝ)) / 2

/-- At finite times too, at the centre and for restrictions of one initial configuration, no bound
is uniform in the size and the time. -/
def SecondDiffUnbounded : Prop :=
  ∀ b : ℕ, ∀ C : ℝ, ∃ L : ℕ, 2 ≤ L ∧ ∃ t : ℕ,
    C < |(secondDiff (odo 2 (2 * L - 1) (cornerData b) t) mid 0 : ℝ)|

/-- The negation of Problem 1.4 of the paper, in the plane: it is false that for every bound
`B` on the initial heights there is a bound `C` on the second differences of the odometer,
uniform in the side, the time, the data and the site. -/
def BoundedSecondDiffFalse : Prop :=
  ¬ ∀ B : ℕ, ∃ C : ℤ, ∀ (N t : ℕ) (s₀ : Site 2 → ℤ), (∀ p, 0 ≤ s₀ p ∧ s₀ p ≤ (B : ℤ)) →
    ∀ p : Site 2, inCube 2 N p → ∀ i : Fin 2, |secondDiff (odo 2 N s₀ t) p i| ≤ C

/-! ### 4. Self-similarity for `2d + k` (the clause of Problem 1.2) -/

/-- The constant initial condition `2d + k`. -/
def chips (d k : ℕ) : Site d → ℤ := fun _ => 2 * (d : ℤ) + (k : ℤ)

/-- `τ_j`: the first `t ≥ 1` at which some site `a ∈ [1, j]^d` with largest coordinate `j` has count
at least `j` on side `2j`; `⊤` if there is none. For `k = 0` this is meant to be
`toppleTime d j`, which ranges over the whole inner boundary. -/
noncomputable def tau (d j k : ℕ) : ℕ∞ :=
  sInf ((fun n : ℕ => (n : ℕ∞)) ''
    {n : ℕ | 1 ≤ n ∧ ∃ a : Site d, (∀ i, 1 ≤ a i ∧ a i ≤ (j : ℤ)) ∧ (∃ i, a i = (j : ℤ)) ∧
      (j : ℤ) ≤ odo d (2 * j) (chips d k) n a})

/-- With `h = M - j`. Every `d ≥ 1` and `k ≥ 0`; Problem 1.2 of the paper asks for `d > k + 1`
and asks for dimensional reduction too, which is not claimed. -/
def SelfSimilarityAll : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k N j : ℕ, 1 ≤ j → j < sideHalf N →
    ∀ t : ℕ, (t : ℕ∞) ≤ tau d j k →
    ∀ x : Site d, Folded N x → (∀ i, (sideHalf N : ℤ) - (j : ℤ) < x i) →
      odo d N (chips d k) t x
        = odo d (2 * j) (chips d k) t (fun i => x i - ((sideHalf N : ℤ) - (j : ℤ)))

/-! ### 5. The planar dimensional reduction conjecture for a point source

The sandpile lives on the whole lattice. Background `2d - 2`: height `2` in the plane,
`0` on the line. -/

/-- `2d - 2` chips everywhere and `n` more at the origin. -/
noncomputable def source (d n : ℕ) : Site d → ℤ :=
  fun x => (2 * (d : ℤ) - 2) + (n : ℤ) * Sandpile.dirac 0 x

/-- The configuration after stabilization. It means something only when `s₀` is
stabilizable, which `PointSourceFinite` states. -/
noncomputable def finalConf (s₀ : Site d → ℤ) : Site d → ℤ :=
  Sandpile.pconf s₀
    (Classical.epsilon fun T : ℕ => ∀ t : ℕ, T ≤ t → Sandpile.podo s₀ t = Sandpile.podo s₀ T)

/-- `σ_{n,d}` of the conjecture. -/
noncomputable def sig (d n : ℕ) : Site d → ℤ := finalConf (source d n)

/-- `rad(n, d)`: the radius of the smallest cube containing the sites whose final height is
not the background; `0` if there are none. -/
noncomputable def rad (d n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ x : Site d, sig d n x ≠ 2 * (d : ℤ) - 2 → ∀ i, |x i| ≤ (r : ℤ)}

/-- The two facts that give `sig` and `rad` their meaning, for the line and the plane
(Fey, Levine and Peres). -/
def PointSourceFinite : Prop :=
  ∀ d : ℕ, d = 1 ∨ d = 2 → ∀ n : ℕ,
    Sandpile.Stabilizable (source d n) ∧ {x : Site d | sig d n x ≠ 2 * (d : ℤ) - 2}.Finite

/-- The radius is unbounded, so "all sufficiently large radii" is not empty. The source of the
conjecture states that the radius has order `n^{1/d}`. -/
def RadUnbounded : Prop := ∀ R : ℕ, ∃ n : ℕ, R ≤ rad 2 n

/-- On the outer part of the axis the height is `3`, except possibly at one pair of opposite sites.
"Sufficiently large radii" is read over all `n` with `rad 2 n ≥ R0`. -/
def OuterAxis : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ R0 : ℕ, ∀ n : ℕ, R0 ≤ rad 2 n →
    ∃ p : ℤ, ∀ x : ℤ, (1 - ε) * (rad 2 n : ℝ) < |(x : ℝ)| → |x| ≤ (rad 2 n : ℤ) →
      x ≠ p → x ≠ -p → sig 2 n ![x, 0] = 3

/-- The conjecture for `d = 2`: a `λ < 1` such that for every `n ≥ 1` some `m ≥ 1` makes all but
`O(rad^{d-2}) = O(1)` sites of `A_λ = (Q_rad ∖ Q_{λ rad}) ∩ ℤ` exact matches. `0 < λ` is asked as
well. The counted set lies in `[-rad, rad]`, so `ncard` counts it. -/
def DimReductionBookTwo : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
    {x : ℤ | |x| ≤ (rad 2 n : ℤ) ∧ lam * (rad 2 n : ℝ) < |(x : ℝ)| ∧
      sig 2 n ![x, 0] ≠ 2 + sig 1 m (fun _ => x)}.ncard ≤ C

end DimRed.Later
