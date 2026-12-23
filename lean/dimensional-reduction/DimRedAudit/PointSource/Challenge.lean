module

public import Mathlib

@[expose] public section

/-!
# Dimensional reduction for a point source in the plane: comparator challenge

Mathlib-only comparator challenge for four statements of `DimRed/Later/Statements.lean`, on problems
of Bou-Rabee, *Dynamic dimensional reduction in the Abelian sandpile* (arXiv 2009.05968).

The background is `2d - 2` and `n` more chips stand at the origin. The reduction is stated for the
plane against the line only, on the outer part of the first coordinate axis, up to a bounded number
of sites.

The first block between `VOCABULARY-BEGIN` and `VOCABULARY-END` is the one of the other challenges
in `DimRedAudit/`, byte for byte; the second holds the definitions of this pair. Each theorem is the
body of the `def ... : Prop` of the same content in the library, over these copies. The `sorry`s are
the proofs of the theorems, one per theorem, and are intentional.
-/

-- VOCABULARY-BEGIN
namespace DimRed.StatementAudit

/-! ## 1. The lattice, the hypercube and the fundamental domain (`dimred-corrected-arxiv.tex`, labels `the_theorem` and `subsec:notation`) -/

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The unit vector `e_i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1

/-- The smallest coordinate of the hypercube of side `N`, `1 - ⌊N/2⌋`. -/
def loCoord (N : ℕ) : ℤ := 1 - (N / 2 : ℕ)

/-- `M = ⌈N/2⌉`, `dimred-corrected-arxiv.tex`, label `the_theorem`. -/
def sideHalf (N : ℕ) : ℕ := (N + 1) / 2

/-- The largest coordinate of the hypercube of side `N`, `M = ⌈N/2⌉`. -/
def hiCoord (N : ℕ) : ℤ := (sideHalf N : ℤ)

/-- `x` lies in the hypercube `C_N^{(d)}` of side length `N`: the subsection labelled `subsec:notation` in `dimred-corrected-arxiv.tex` embeds it
as `{x - k : 1 ≤ x_i ≤ 2k}` when `N = 2k` and as `{x + 1 : |x_i| ≤ k}` when `N = 2k + 1`,
the box whose coordinates run from `1 - ⌊N/2⌋` to `⌈N/2⌉`. -/
def inCube (d N : ℕ) (x : Site d) : Prop := ∀ i : Fin d, loCoord N ≤ x i ∧ x i ≤ hiCoord N

instance (d N : ℕ) : DecidablePred (inCube d N) := fun _ => Fintype.decidableForallFintype

/-- `x` lies in the sorted fundamental domain
`S_M^{(d)} = {M ≥ x_1 ≥ ⋯ ≥ x_d ≥ 1}`, `dimred-corrected-arxiv.tex`, label `the_theorem`. -/
def inSimplex (d M : ℕ) (x : Site d) : Prop :=
  (∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (M : ℤ)) ∧ ∀ i j : Fin d, i ≤ j → x j ≤ x i

/-- The hypercube `C_N^{(d)}`, as a finite set. -/
noncomputable def cube (d N : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ => loCoord N) (fun _ => hiCoord N)

/-- The inner boundary `∂C_N^{(d)}`, the sites of the hypercube with a nearest neighbour
outside it, `dimred-corrected-arxiv.tex`, label `the_theorem`. -/
noncomputable def innerBoundary (d N : ℕ) : Finset (Site d) :=
  letI := Classical.decPred fun x : Site d =>
    ∃ i : Fin d, ¬ inCube d N (x + unit i) ∨ ¬ inCube d N (x - unit i)
  (cube d N).filter fun x => ∃ i : Fin d, ¬ inCube d N (x + unit i) ∨ ¬ inCube d N (x - unit i)

/-! ## 2. Parallel toppling (`dimred-corrected-arxiv.tex`, labels `subsec:overview`, `subsec:main_result` and `subsec:notation`) -/

/-- `∑_{y ∼ x} u(y)`, the sum over the `2d` nearest neighbours of `x`. -/
def nbrSum {d : ℕ} (u : Site d → ℤ) (x : Site d) : ℤ :=
  ∑ i : Fin d, (u (x + unit i) + u (x - unit i))

/-- The graph Laplacian `Δ^{(d)} u(x) = -2d u(x) + ∑_{y ∼ x} u(y)`, the subsection labelled `subsec:notation` in `dimred-corrected-arxiv.tex`.
Every function it is applied to below vanishes off the hypercube, which is the paper's
padding `f(y) := 0` for `y ∉ C_N^{(d)}` (dissipating boundary conditions). -/
def lap {d : ℕ} (u : Site d → ℤ) (x : Site d) : ℤ :=
  -(2 * (d : ℤ)) * u x + nbrSum u x

/-- The parallel toppling odometer `v_t` of the initial sandpile `s₀` on `C_N^{(d)}`,
extended by zero off the hypercube.  The subsection labelled `subsec:main_result` in `dimred-corrected-arxiv.tex` defines it by `v_0 ≡ 0`,
`v_{t+1} = v_t + 1{s_t ≥ 2d}`, `s_{t+1} = s_t + Δ(v_{t+1} - v_t)`; this is the equivalent
closed recursion in which `s_t` is replaced by `s₀ + Δ v_t`. -/
def odo (d N : ℕ) (s₀ : Site d → ℤ) : ℕ → Site d → ℤ
  | 0 => fun _ => 0
  | t + 1 => fun x =>
      if inCube d N x then
        odo d N s₀ t x + (if 2 * (d : ℤ) ≤ s₀ x + lap (odo d N s₀ t) x then 1 else 0)
      else 0

/-- The parallel toppling sandpile `s_t = s₀ + Δ v_t`. -/
def sandp (d N : ℕ) (s₀ : Site d → ℤ) (t : ℕ) (x : Site d) : ℤ :=
  s₀ x + lap (odo d N s₀ t) x

/-- The odometer `v_t^{(d,N)}` of the paper's initial condition `s_0^{(d)} ≡ 2d`
(the subsection labelled `subsec:overview` in `dimred-corrected-arxiv.tex`). -/
def odoUnif (d N t : ℕ) (x : Site d) : ℤ := odo d N (fun _ => 2 * (d : ℤ)) t x

/-- The sandpile `s_t^{(d,N)}` of the paper's initial condition `s_0^{(d)} ≡ 2d`. -/
def sandpUnif (d N t : ℕ) (x : Site d) : ℤ := sandp d N (fun _ => 2 * (d : ℤ)) t x

/-- `v_∞`, the terminal odometer, valued in `ℕ∞` so that a site which never stops toppling
has the value `⊤` rather than a junk integer. -/
noncomputable def odoInf (d N : ℕ) (s₀ : Site d → ℤ) (x : Site d) : ℕ∞ :=
  ⨆ t : ℕ, ((odo d N s₀ t x).toNat : ℕ∞)

/-- `v_∞^{(d,N)}` for the initial condition `s_0^{(d)} ≡ 2d`. -/
noncomputable def odoInfUnif (d N : ℕ) (x : Site d) : ℕ∞ :=
  odoInf d N (fun _ => 2 * (d : ℤ)) x

/-- `s_∞^{(d,N)} = 2d + Δ v_∞`, the terminal sandpile for the initial condition
`s_0^{(d)} ≡ 2d`. -/
noncomputable def sandpInfUnif (d N : ℕ) (x : Site d) : ℤ :=
  2 * (d : ℤ) + lap (fun y => ((odoInfUnif d N y).toNat : ℤ)) x

/-- `τ_j = min{t ≥ 1 : v_t^{(d,2j)}(x) ≥ j for some x ∈ ∂C_{2j}^{(d)}}`,
`dimred-corrected-arxiv.tex`, label `the_theorem`, valued in `ℕ∞` so that `⊤` records that no such time exists. -/
noncomputable def toppleTime (d j : ℕ) : ℕ∞ :=
  sInf ((fun n : ℕ => (n : ℕ∞)) ''
    {n : ℕ | 1 ≤ n ∧ ∃ x ∈ innerBoundary d (2 * j), (j : ℤ) ≤ odoUnif d (2 * j) n x})

/-- The sorted fundamental domain `S_M^{(d)}`, as a finite set. -/
noncomputable def simplex (d M : ℕ) : Finset (Site d) :=
  letI := Classical.decPred (inSimplex d M)
  (Finset.Icc (fun _ => (1 : ℤ)) (fun _ => (M : ℤ))).filter (inSimplex d M)

/-- `sup_{x ∈ S_M} f(x)`, the maximum of `f` over the finite domain `S_M` (`0` if empty). -/
noncomputable def simplexMax (d M : ℕ) (f : Site d → ℤ) : ℤ :=
  if h : (simplex d M).Nonempty then (simplex d M).sup' h f else 0

/-- The facet point `(x, c, 1_j)`, the paper's `(\mathbf{x}_i, c, \mathbf{1}_j)`,
`dimred-corrected-arxiv.tex`, label `base_dimension:weak_compatability`. -/
def facetPoint {i : ℕ} (x : Fin i → ℤ) (c : ℤ) (j : ℕ) : Site (i + 1 + j) :=
  Fin.append (Fin.snoc x c) (fun _ : Fin j => (1 : ℤ))

end DimRed.StatementAudit
-- VOCABULARY-END

-- VOCABULARY-BEGIN
namespace DimRed.StatementAudit

/-! ## The definitions of this pair -/

/-- The unit mass at `z`. -/
def dirac {d : ℕ} (z : Site d) : Site d → ℤ := fun x => if x = z then 1 else 0

/-- The parallel toppling odometer on all of `ℤ^d`, with no boundary. -/
def podo {d : ℕ} (s₀ : Site d → ℤ) : ℕ → Site d → ℤ
  | 0 => fun _ => 0
  | t + 1 => fun x =>
      podo s₀ t x + (if 2 * (d : ℤ) ≤ s₀ x + lap (podo s₀ t) x then 1 else 0)

/-- The parallel toppling sandpile on `ℤ^d` after `t` rounds. -/
def pconf {d : ℕ} (s₀ : Site d → ℤ) (t : ℕ) (x : Site d) : ℤ := s₀ x + lap (podo s₀ t) x

/-- The toppling stops: from some time on the odometer does not change. -/
def Stabilizable {d : ℕ} (s₀ : Site d → ℤ) : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → podo s₀ t = podo s₀ T

/-- `2d - 2` chips everywhere and `n` more at the origin. -/
noncomputable def source (d n : ℕ) : Site d → ℤ :=
  fun x => (2 * (d : ℤ) - 2) + (n : ℤ) * dirac 0 x

/-- The configuration after stabilization. It means something only when `s₀` is stabilizable. -/
noncomputable def finalConf {d : ℕ} (s₀ : Site d → ℤ) : Site d → ℤ :=
  pconf s₀ (Classical.epsilon fun T : ℕ => ∀ t : ℕ, T ≤ t → podo s₀ t = podo s₀ T)

/-- `σ_{n,d}`. -/
noncomputable def sig (d n : ℕ) : Site d → ℤ := finalConf (source d n)

/-- `rad(n, d)`: the radius of the smallest cube containing the sites whose final height is
not the background; `0` if there are none. -/
noncomputable def rad (d n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ x : Site d, sig d n x ≠ 2 * (d : ℤ) - 2 → ∀ i, |x i| ≤ (r : ℤ)}

end DimRed.StatementAudit
-- VOCABULARY-END

namespace DimRed.StatementAudit.PointSource

/-- The two facts that give `sig` and `rad` their meaning, for the line and the plane
(Fey, Levine and Peres). -/
theorem point_source_finite :
    ∀ d : ℕ, d = 1 ∨ d = 2 → ∀ n : ℕ,
      Stabilizable (source d n) ∧ {x : Site d | sig d n x ≠ 2 * (d : ℤ) - 2}.Finite := by
  sorry

/-- The radius is unbounded, so "all sufficiently large radii" is not empty. The source of the
conjecture states that the radius has order `n^{1/d}`. -/
theorem radius_unbounded :
    ∀ R : ℕ, ∃ n : ℕ, R ≤ rad 2 n := by
  sorry

/-- For all `n` with large enough radius, on the outer part of the axis the height is `3`, except
possibly at one pair of opposite sites. "Sufficiently large radii" is read over all `n` with
`rad 2 n ≥ R0`. -/
theorem outer_axis :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ R0 : ℕ, ∀ n : ℕ, R0 ≤ rad 2 n →
      ∃ p : ℤ, ∀ x : ℤ, (1 - ε) * (rad 2 n : ℝ) < |(x : ℝ)| → |x| ≤ (rad 2 n : ℤ) →
        x ≠ p → x ≠ -p → sig 2 n ![x, 0] = 3 := by
  sorry

/-- The conjecture for `d = 2`: a `λ < 1` such that for every `n ≥ 1` some `m ≥ 1` makes all but
`O(rad^{d-2}) = O(1)` sites of `A_λ = (Q_rad ∖ Q_{λ rad}) ∩ ℤ` exact matches. `0 < λ` is asked as
well. The counted set lies in `[-rad, rad]`, so `ncard` counts it. -/
theorem planar_dimensional_reduction :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      {x : ℤ | |x| ≤ (rad 2 n : ℤ) ∧ lam * (rad 2 n : ℝ) < |(x : ℝ)| ∧
        sig 2 n ![x, 0] ≠ 2 + sig 1 m (fun _ => x)}.ncard ≤ C := by
  sorry

end DimRed.StatementAudit.PointSource
