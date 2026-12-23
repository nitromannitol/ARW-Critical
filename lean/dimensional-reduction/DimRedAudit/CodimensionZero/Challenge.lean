module

public import Mathlib

@[expose] public section

/-!
# Terminal and dynamic reduction near a face (Problem 1.3): comparator challenge

Mathlib-only comparator challenge for six statements of
`DimRed/Later/Statements.lean` and for the finiteness of the terminal odometer, on problems of Bou-Rabee, *Dynamic dimensional reduction in the Abelian sandpile* (arXiv 2009.05968).

The identities hold on a region with order `N^d` sites of the folded cube, so on a set of
codimension zero. The terminal identities are about Problem 1.3, for the terminal state from
`s_0 = 2d`, on a fixed region near the centres of the faces. In the square, the odometer at a folded site
`x` equals the one-dimensional odometer after deleting coordinate `j` at every round if and only if
`x_j = 1`. This compares odometers only, not heights.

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

/-- The symmetry of the hypercube given by a permutation `π` of the coordinates and the
reflections marked by `ε`. -/
def cubeSym (d N : ℕ) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d) : Site d :=
  fun i => if ε i then x (π i) else (loCoord N + hiCoord N) - x (π i)

/-- `x` is a folded site: every coordinate is in `[1, M]`. -/
def Folded {d : ℕ} (N : ℕ) (x : Site d) : Prop := ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (sideHalf N : ℤ)

/-- `T_j = j (j + 1) / 2`. -/
def tri (j : ℤ) : ℤ := j * (j + 1) / 2

/-- The folded sites with `M + 1 - x₁ + ∑_{i ≥ 2} (x_i - 1) ≤ c M`. -/
def Region (n N : ℕ) (c : ℝ) (x : Site (n + 1)) : Prop :=
  Folded N x ∧
    ((((sideHalf N : ℤ) + 1 - x 0 + ∑ i : Fin n, (x i.succ - 1) : ℤ)) : ℝ)
      ≤ c * (sideHalf N : ℝ)

/-- The distance `M + 1 - x_i` to the exterior along axis `i`. -/
def extDist {d : ℕ} (N : ℕ) (x : Site d) (i : Fin d) : ℤ := (sideHalf N : ℤ) + 1 - x i

/-- `V_M(i, t)`, the one-dimensional odometer at distance `i`, on the side-`N` segment. -/
def lineOdo (N t : ℕ) (i : ℤ) : ℤ := odoUnif 1 N t (fun _ => (sideHalf N : ℤ) + 1 - i)

end DimRed.StatementAudit
-- VOCABULARY-END

namespace DimRed.StatementAudit.CodimensionZero

/-- The terminal odometer of the uniform sandpile `s_0 ≡ 2d` is finite at every site, so the value
which `sandpInfUnif` reads through `toNat` is the true one. -/
theorem terminal_odometer_finite (d N : ℕ) (hd : 1 ≤ d) (y : Site d) :
    odoInfUnif d N y ≠ ⊤ := by
  sorry

/-- The constant depends on the dimension only, the threshold on both.
The two `odoInfUnif` identities are equalities in `ℕ∞` with a natural number, so they also
say that the terminal odometer is finite there. `sandpInfUnif` reads the odometer through
`toNat`; finiteness at all sites is `terminal_odometer_finite`, above. -/
theorem codim_zero_terminal :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site (n + 1), Region n N c x → ∀ j : Fin (n + 1), j ≠ 0 →
        odoInfUnif (n + 1) N x = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        odoInfUnif n N (fun i => x (j.succAbove i))
          = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        sandpInfUnif (n + 1) N x = 2 + sandpInfUnif n N (fun i => x (j.succAbove i)) ∧
        sandpInfUnif (n + 1) N x = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by
  sorry

/-- The same at all faces by symmetry: at every image `y` of such an `x` under a symmetry of the
cube. Coordinate `k` of `y` comes from coordinate `π k` of `x`, so the deleted direction is
transverse to the face when `π k ≠ 0`. The identity symmetry gives `CodimZeroTerminal`. -/
theorem codim_zero_all_faces :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site (n + 1), Region n N c x →
      ∀ (π : Equiv.Perm (Fin (n + 1))) (ε : Fin (n + 1) → Bool) (k : Fin (n + 1)), π k ≠ 0 →
        let y := cubeSym (n + 1) N π ε x
        odoInfUnif (n + 1) N y = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        odoInfUnif n N (fun i => y (k.succAbove i))
          = ((tri (sideHalf N) - tri (x 0 - 1)).toNat : ℕ∞) ∧
        sandpInfUnif (n + 1) N y = 2 + sandpInfUnif n N (fun i => y (k.succAbove i)) ∧
        sandpInfUnif (n + 1) N y = 2 * ((n + 1 : ℕ) : ℤ) - 1 := by
  sorry

/-- The region has order `N^d` sites, so the identities hold on a set of codimension zero. It is
said for every `c > 0`. The region is finite, so `ncard` counts it. -/
theorem region_large :
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      c' * (N : ℝ) ^ (n + 1) ≤ (({x : Site (n + 1) | Region n N c x}).ncard : ℝ) := by
  sorry

/-- Let `d ≥ 2` and let `s ≤ r` be the two smallest distances to the exterior, counted with
repetition. If `r = M`, the odometer at `x` equals the one-dimensional one at distance `s` at
every round. Otherwise the first round at which they differ is `r² + r − s + 2`; they can agree
again later. Here `a`, `b` are axes carrying `s` and `r`; that there are two different axes
forces `d ≥ 2`. No largeness of `N` is asked. -/
theorem first_deviation :
    ∀ (d N : ℕ) (x : Site d), Folded N x → ∀ a b : Fin d, a ≠ b → extDist N x a ≤ extDist N x b →
      (∀ k : Fin d, k ≠ a → extDist N x b ≤ extDist N x k) →
      (extDist N x b = (sideHalf N : ℤ) →
        ∀ t : ℕ, odoUnif d N t x = lineOdo N t (extDist N x a)) ∧
      (extDist N x b ≠ (sideHalf N : ℤ) →
        let tstar : ℕ := (extDist N x b ^ 2 + extDist N x b - extDist N x a + 2).toNat
        (∀ t : ℕ, t < tstar → odoUnif d N t x = lineOdo N t (extDist N x a)) ∧
        odoUnif d N tstar x ≠ lineOdo N tstar (extDist N x a)) := by
  sorry

/-- On the region, up to time `⌊M²/2⌋`, for every `c < 1/10`. `sandpUnif d N t` is the height after
round `t`. -/
theorem dynamic_region :
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 0 < c → c < 1 / 10 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ x : Site (n + 1), Region n N c x → ∀ j : Fin (n + 1), j ≠ 0 →
      ∀ t : ℕ, t ≤ sideHalf N ^ 2 / 2 →
        odoUnif (n + 1) N t x = odoUnif n N t (fun i => x (j.succAbove i)) ∧
        odoUnif (n + 1) N t x = lineOdo N t (extDist N x 0) ∧
        sandpUnif (n + 1) N t x = 2 + sandpUnif n N t (fun i => x (j.succAbove i)) ∧
        sandpUnif (n + 1) N t x = 2 * (n : ℤ) + sandpUnif 1 N t (fun _ => x 0) := by
  sorry

/-- In the square, the odometer at a folded site `x` equals the one-dimensional odometer after
deleting coordinate `j` at every round if and only if `x_j = 1`. This compares odometers only,
not heights. So no full-dimensional region is reduced at every time. -/
theorem square_only_central :
    ∀ (N : ℕ) (x : Site 2), Folded N x → ∀ j : Fin 2,
      (∀ t : ℕ, odoUnif 2 N t x = odoUnif 1 N t (fun i => x (j.succAbove i))) ↔ x j = 1 := by
  sorry

end DimRed.StatementAudit.CodimensionZero
