import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Periodic sandpiles with a ball as limit: statements

The statements for every `d ≥ 2` of `supplementary/abelian-sandpile/spherical.tex` (commit fe0363d;
AI-generated text, unverified). Line numbers below are lines of that file. The errors of S3 and S4
are those of a refinement of logarithmic size (AI-generated text, unverified), stronger than the
square-root error of that file. Only definitions and propositions are here; nothing is proved. The
file uses Mathlib only.

Three conventions.
* `‖·‖` is used on `EuclideanSpace` only, so every length of a cell or a point is Euclidean.
* The degree of a vertex is `Set.ncard` of its set of neighbours and the chips it receives are a
  `finsum` over that set. Both are `0` if the set is infinite (or, for the sum, if the support is);
  `GraphFacts` says that every set of neighbours is finite, so this case does not occur.
* `Metric.hausdorffDist` is `0` if one of the two sets is empty or the distance is infinite. Every
  statement with it also says that the cluster is finite and nonempty, for `N ≥ N₀ ≥ 1`.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

open MeasureTheory

noncomputable section

/-! ## The graph (lines 229-258) -/

/-- The cells `ℤ^d`. -/
abbrev Cell (d : ℕ) := Fin d → ℤ

/-- The `2d` signed directions; `(j, false)` is `+e_j` and `(j, true)` is `-e_j`. -/
abbrev Dir (d : ℕ) := Fin d × Bool

/-- The unit vector of a direction (`e_i`, line 229). -/
def step {d : ℕ} (i : Dir d) : Cell d := Pi.single i.1 (if i.2 then -1 else 1)

/-- The opposite direction (`ī`, line 230). -/
def opp {d : ℕ} (i : Dir d) : Dir d := (i.1, !i.2)

/-- The number of a direction in `{0, …, 2d - 1}` (line 229). -/
def idx {d : ℕ} (i : Dir d) : ℕ := 2 * i.1.val + (if i.2 then 1 else 0)

/-- The `6d` labels, as two copies of `ℤ/3d` (lines 232-245). -/
abbrev Label (d : ℕ) := Bool × Fin (3 * d)

/-- The vertex types of a cell (lines 231-238): the hub `H`, the detectors `A i a` and the
transmitters `B i a j`. -/
inductive Kind (d : ℕ)
  | H
  | A (i : Dir d) (a : Label d)
  | B (i : Dir d) (a : Label d) (j : Dir d)
  deriving DecidableEq, Fintype

/-- The vertices: a cell and a type. -/
abbrev Vertex (d : ℕ) := Cell d × Kind d

/-- A choice of the graphs on the detectors (line 242): for each direction `i` a simple graph on
the labels in which every label has exactly `i` neighbours. The same graphs are used in every
cell. -/
structure DetectorGraphs (d : ℕ) where
  /-- The graph on `A_i`. -/
  G : Dir d → SimpleGraph (Label d)
  /-- It is `i`-regular. -/
  regular : ∀ (i : Dir d) (a : Label d), ((G i).neighborSet a).ncard = idx i

/-- The example of lines 243-245: two copies of `ℤ/3d`, label `a` of the first joined to `a + s` of
the second for `0 ≤ s < i`. That it is `i`-regular is the statement `ExampleRegular` below. -/
def exampleGraph (d : ℕ) (i : Dir d) : SimpleGraph (Label d) :=
  SimpleGraph.fromRel fun a b =>
    a.1 = false ∧ b.1 = true ∧ ∃ s < idx i, b.2.val = (a.2.val + s) % (3 * d)

/-- One orientation or both of every edge of the text (lines 240-257), for the graphs `Γ` on the
detectors. -/
inductive Edge {d : ℕ} (Γ : DetectorGraphs d) : Vertex d → Vertex d → Prop
  /-- The hub is joined to every other vertex of its cell (line 241). -/
  | hub (x : Cell d) (k : Kind d) (hk : k ≠ .H) : Edge Γ (x, .H) (x, k)
  /-- All `A_i` are joined to all `B_i` of the same cell (lines 241-242). -/
  | detectorTransmitter (x : Cell d) (i : Dir d) (a b : Label d) (j : Dir d) :
      Edge Γ (x, .A i a) (x, .B i b j)
  /-- The graph `Γ.G i` on `A_i` (line 242). -/
  | detectors (x : Cell d) (i : Dir d) (a b : Label d) (h : (Γ.G i).Adj a b) :
      Edge Γ (x, .A i a) (x, .A i b)
  /-- Within `B_i`, the vertices with different labels `a` (lines 245-246). -/
  | transmitters (x : Cell d) (i : Dir d) (a a' : Label d) (j j' : Dir d) (h : a ≠ a') :
      Edge Γ (x, .B i a j) (x, .B i a' j')
  /-- `B_i(x, a, j) ∼ A_j(x + e_i, a)` (line 252). -/
  | toDetector (x : Cell d) (i : Dir d) (a : Label d) (j : Dir d) :
      Edge Γ (x, .B i a j) (x + step i, .A j a)
  /-- `B_i(x, a, j) ∼ B_ī(x + e_s, a, j)` for `s ≠ i` (line 253). -/
  | across (x : Cell d) (i : Dir d) (a : Label d) (j s : Dir d) (h : s ≠ i) :
      Edge Γ (x, .B i a j) (x + step s, .B (opp i) a j)

/-- The graph `G_d` for the graphs `Γ` on the detectors: two distinct vertices are adjacent if the
text joins them. -/
def graph {d : ℕ} (Γ : DetectorGraphs d) : SimpleGraph (Vertex d) := SimpleGraph.fromRel (Edge Γ)

/-- The action of `ℤ^d` (lines 295-298). -/
def shift {d : ℕ} (z : Cell d) (v : Vertex d) : Vertex d := (v.1 + z, v.2)

/-- The degree of a vertex. -/
def deg {d : ℕ} (Γ : DetectorGraphs d) (v : Vertex d) : ℕ := ((graph Γ).neighborSet v).ncard

/-! ## The sandpile (lines 99-100 and 214-216) -/

/-- The number of chips at `v` from the start `σ` after the topplings counted by `u`. -/
def chips {d : ℕ} (Γ : DetectorGraphs d) (σ u : Vertex d → ℤ) (v : Vertex d) : ℤ :=
  σ v + (∑ᶠ w ∈ (graph Γ).neighborSet v, u w) - (deg Γ v : ℤ) * u v

/-- `u` counts the topplings of a finite sequence of legal single topplings from `σ`: a vertex may
topple if it has at least as many chips as its degree. -/
inductive Legal {d : ℕ} (Γ : DetectorGraphs d) (σ : Vertex d → ℤ) : (Vertex d → ℤ) → Prop
  | zero : Legal Γ σ 0
  | topple {u : Vertex d → ℤ} (h : Legal Γ σ u) (v : Vertex d)
      (hv : (deg Γ v : ℤ) ≤ chips Γ σ u v) : Legal Γ σ (u + Pi.single v 1)

/-- No vertex may topple. -/
def Stable {d : ℕ} (Γ : DetectorGraphs d) (σ u : Vertex d → ℤ) : Prop :=
  ∀ v, chips Γ σ u v < (deg Γ v : ℤ)

/-- `u` is the odometer of a finished sandpile: reached by legal topplings, and stable. -/
structure Pile {d : ℕ} (Γ : DetectorGraphs d) (σ u : Vertex d → ℤ) : Prop where
  legal : Legal Γ σ u
  stable : Stable Γ σ u

/-- `N` chips at the vertex `s` and no other chips. -/
def source {d : ℕ} (s : Vertex d) (N : ℕ) : Vertex d → ℤ := Pi.single s (N : ℤ)

/-- `T_N`: the vertices that topple at least once. -/
def toppled {d : ℕ} (u : Vertex d → ℤ) : Set (Vertex d) := {v | 0 < u v}

/-! ## Positions, scaling and the radius (lines 101-105 and 296-298) -/

/-- `ℝ^d` with the Euclidean norm. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The point of a cell. -/
def cellPoint {d : ℕ} (x : Cell d) : Space d := WithLp.toLp 2 fun i => (x i : ℝ)

/-- The place of a vertex, for offsets `o` of the types in a cell. -/
def place {d : ℕ} (o : Kind d → Space d) (v : Vertex d) : Space d := cellPoint v.1 + o v.2

/-- `N^(-1/d) T_N`. -/
def scaled {d : ℕ} (o : Kind d → Space d) (N : ℕ) (u : Vertex d → ℤ) : Set (Space d) :=
  (fun v => (N : ℝ) ^ (-(1 / (d : ℝ))) • place o v) '' toppled u

/-- `K = 12 d² + 2 d` (line 98). -/
def bigK (d : ℕ) : ℕ := 12 * d ^ 2 + 2 * d

/-- `D = 12 d² (2 d + 1)` (line 98), the degree of the hub. -/
def bigD (d : ℕ) : ℕ := 12 * d ^ 2 * (2 * d + 1)

/-- `ω_d`, the volume of the unit ball. -/
def unitBallVolume (d : ℕ) : ℝ := (volume (Metric.ball (0 : Space d) 1)).toReal

/-- `(D K ω_d)^(-1/d)` (line 104). -/
def radius (d : ℕ) : ℝ := ((bigD d * bigK d : ℕ) * unitBallVolume d) ^ (-(1 / (d : ℝ)))

/-! ## The statements -/

/-- **The example is admissible** (lines 243-245): `exampleGraph d i` is `i`-regular for every
`d ≥ 2`. So there is a `Γ`, and the statements below for every `Γ` are not empty. -/
def ExampleRegular : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (i : Dir d) (a : Label d), ((exampleGraph d i).neighborSet a).ncard = idx i

/-- **S1** (lines 93-95 and 288-298): for every `Γ` the graph is connected and locally finite with the degrees of
(eq:degrees), and `ℤ^d` acts on it freely with `D + 1` orbits of vertices. -/
def GraphFacts : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d,
    (graph Γ).Connected ∧
    (∀ v : Vertex d, ((graph Γ).neighborSet v).Finite) ∧
    (∀ x : Cell d, deg Γ (x, .H) = bigD d) ∧
    (∀ (x : Cell d) (i : Dir d) (a : Label d), deg Γ (x, .A i a) = bigK d + 1 + idx i) ∧
    (∀ (x : Cell d) (i : Dir d) (a : Label d) (j : Dir d),
      deg Γ (x, .B i a j) = bigK d + 2 * (2 * d) + 1) ∧
    (∀ (z : Cell d) (v w : Vertex d),
      (graph Γ).Adj (shift z v) (shift z w) ↔ (graph Γ).Adj v w) ∧
    (∀ (z : Cell d) (v : Vertex d), shift z v = v → z = 0) ∧
    (∀ v : Vertex d, ∃! k : Kind d, ∃ z : Cell d, shift z (0, k) = v) ∧
    Fintype.card (Kind d) = bigD d + 1

/-- **S2** (lines 365-369 and 485-488): for every `Γ`, every `N` and every source there is exactly
one finished sandpile. -/
def PileExistsUnique : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Γ : DetectorGraphs d, ∀ (N : ℕ) (s : Vertex d),
    ∃! u : Vertex d → ℤ, Pile Γ (source s N) u

/-- **S3** (lines 99-106, 490-495 and 509-632, with the logarithmic error): the toppled set, scaled
by `N^(-1/d)`, is within `(C log (2 + N) + ρ + |z|) N^(-1/d)` of the closed ball of radius
`(D K ω_d)^(-1/d)` in Hausdorff distance. `C` and `N₀` depend on `d` only, not on `Γ`; the source
`(z, k)` is any vertex and `ρ` bounds the offsets. -/
def BallLimit : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ Γ : DetectorGraphs d,
    ∀ (o : Kind d → Space d) (ρ : ℝ), (∀ k, ‖o k‖ ≤ ρ) →
      ∀ (z : Cell d) (k : Kind d), ∀ N ≥ N₀, ∀ u : Vertex d → ℤ, Pile Γ (source (z, k) N) u →
        (toppled u).Finite ∧ (toppled u).Nonempty ∧
        Metric.hausdorffDist (scaled o N u) (Metric.closedBall 0 (radius d)) ≤
          (C * Real.log (2 + N) + ρ + ‖cellPoint z‖) * (N : ℝ) ^ (-(1 / (d : ℝ)))

/-- **S4** (lines 392-395, 480-494 and 630-632, with the logarithmic error): with
`R = (N / (D K ω_d))^(1/d)`, for a source at any vertex of the cell `z` every vertex of a cell with
`|x - z| < R - C log (2 + R)` topples, and every vertex that topples is in a cell with
`|x - z| ≤ R + C log (2 + R)`. This is for every `N`; `C` depends on `d` only, not on `Γ`. -/
def CellBounds : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ Γ : DetectorGraphs d,
    ∀ (z : Cell d) (k : Kind d) (N : ℕ) (u : Vertex d → ℤ), Pile Γ (source (z, k) N) u →
      ∀ (x : Cell d) (k' : Kind d),
        let R : ℝ := ((N : ℝ) / ((bigD d * bigK d : ℕ) * unitBallVolume d)) ^ (1 / (d : ℝ))
        (‖cellPoint (x - z)‖ < R - C * Real.log (2 + R) → 0 < u (x, k')) ∧
        (0 < u (x, k') → ‖cellPoint (x - z)‖ ≤ R + C * Real.log (2 + R))

/-- **S5** (lines 107 and 495-497): the limit ball has positive radius, its complement is path
connected and unbounded, and its boundary is the level set `|x|² = r²` of a real analytic function
whose derivative does not vanish there. -/
def LimitSet : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    let B : Set (Space d) := Metric.closedBall 0 (radius d)
    let f : Space d → ℝ := fun x => ‖x‖ ^ 2
    0 < radius d ∧ IsPathConnected Bᶜ ∧ ¬ Bornology.IsBounded Bᶜ ∧
      frontier B = {x | f x = radius d ^ 2} ∧ AnalyticOnNhd ℝ f Set.univ ∧
      ∀ x ∈ frontier B, Function.Surjective (fderiv ℝ f x)

/-- **S7** (lines 108-109 and 301-303): for `d = 2` there are 241 vertices in a cell, the degrees
are 240 at the hub, `53 + i` at the detectors and 61 at the transmitters, and the limit disk has
area `1/12480`. -/
def RankTwo : Prop :=
  Fintype.card (Kind 2) = 241 ∧
  (∀ Γ : DetectorGraphs 2,
    (∀ x : Cell 2, deg Γ (x, .H) = 240) ∧
    (∀ (x : Cell 2) (i : Dir 2) (a : Label 2), deg Γ (x, .A i a) = 53 + idx i) ∧
    (∀ (x : Cell 2) (i : Dir 2) (a : Label 2) (j : Dir 2), deg Γ (x, .B i a j) = 61)) ∧
  volume (Metric.closedBall (0 : Space 2) (radius 2)) = ENNReal.ofReal (1 / 12480)

/-- **The main statement** (lines 93-109): the example of the detector graphs is admissible; S1, S2,
S3, S5 for every `d ≥ 2`, and S7. S2 is part of it because S3 speaks of every finished sandpile. -/
def MainTheorem : Prop :=
  ExampleRegular ∧ GraphFacts ∧ PileExistsUnique ∧ BallLimit ∧ LimitSet ∧ RankTwo

end

end LaplacianGrowth.PeriodicBall
