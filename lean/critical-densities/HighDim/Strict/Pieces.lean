/-
Definitions and pieces for the strict lower bound of the density of the driven sandpile (`t:strict`,
l.223-254). STATEMENTS ONLY: `def ... : Prop`. Nothing here is proved.

Line numbers "l." are those of driven.tex (SHA256 802fbba52fdb).

Every estimate is stated for one finite set of sites and in every dimension `d ≥ 1`. Only the last
step, the passage to the density of large cubes, uses the hypothesis `Concentrates`.
-/
import HighDim.Defs
import HighDim.LoopBound

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-! ### Definitions -/

section
variable {V : Type}

/-- The alternating bits with phases `h`; the final state of `i` is `h i` (l.223). -/
def par (h : V → Bool) : Bits V := fun i (k : ℤ) => xor (h i) (decide (Odd k))

/-- Two letters at each site: here those at the indices `0` and `-1` (l.225). -/
def two {A : V → Type} (e : Dirs A) : ∀ i, A i × A i := fun i => (e i 0, e i (-1))

/-- One of the two letters at `i` points to `j`. -/
def Points {A : V → Type} (head : ∀ i, A i → Option V) (f : ∀ i, A i × A i) (i j : V) : Prop :=
  head i (f i).1 = some j ∨ head i (f i).2 = some j

/-- The graph of the marked edges (l.225). -/
def markG {A : V → Type} (head : ∀ i, A i → Option V) (f : ∀ i, A i × A i) : SimpleGraph V where
  Adj i j := i ≠ j ∧ Points head f i j ∧ Points head f j i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The edges which can be marked: some letter leads from each end to the other. -/
def meetG {A : V → Type} (head : ∀ i, A i → Option V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (∃ a, head i a = some j) ∧ ∃ a, head j a = some i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The number `M` of marked edges. -/
noncomputable def marks [Fintype V] {A : V → Type} (head : ∀ i, A i → Option V)
    (f : ∀ i, A i × A i) : ℕ :=
  (markG head f).edgeFinset.card

end

/-- The nearest-neighbour graph on `V`, whose edges are counted by `e(V)`. -/
def gridG (d : ℕ) (V : Finset (Site d)) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ((∃ a, nbr (i : Site d) a = j) ∨ ∃ a, nbr (j : Site d) a = i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def edges (d : ℕ) (V : Finset (Site d)) : ℕ := (gridG d V).edgeFinset.card

/-- The probability `a = 1 - (1 - 1/D)²` that one of two letters is a given one of `D` (l.233). -/
noncomputable def hit (D : ℝ) : ℝ := 1 - (1 - 1 / D) ^ 2

/-- The factor of one edge in `eq:neg`. -/
noncomputable def fac (d : ℕ) : ℝ := 1 - (1 - Real.exp (-4)) * hit (2 * d) ^ 2

/-- The lower bound of the mean number of particles on `V`, before the division by the volume. -/
noncomputable def lowV (d : ℕ) (V : Finset (Site d)) : ℝ :=
  V.card / 2 + (-(edges d V * Real.log (fac d)) - V.card * (Real.log 2 / d)) / 36

/-! ### S1 to S5: the gain of the marked edges, `eq:gain` -/

/-- **S1** (l.223). The minimality event is increasing in the phases.
Route: `dep (par h) (-w) - dep (par h) 0` at `i` is `-w i` for even `w i` and `-(w i + 1)` or
`-(w i - 1)` for odd `w i`, as `h i` is `false` or `true`; `arr` is monotone in the jumps.
Exists: monotonicity of `Net.arr` in ArwStacks (LeastMonotone). Size 80. -/
def Rising : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) (net : Net V A) (e : Dirs A)
    (h h' : V → Bool), (∀ i, h i = true → h' i = true) →
      (e, par h) ∈ net.Gev → (e, par h') ∈ net.Gev

/-- **S2** (l.225). A marked edge does not have two empty ends on the minimality event.
Route: the vector `w` equal to `1` at `i` and `j` and to `0` elsewhere gives two jumps back at each
end, so at least one through the edge in each direction. Size 80. -/
def Forbids : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) (net : Net V A) (e : Dirs A)
    (h : V → Bool) (i j : V), (markG net.head (two e)).Adj i j →
      (e, par h) ∈ net.Gev → h i = true ∨ h j = true

/-- **S3** (l.225). A graph of degree at most `2` has a matching of a third of its edges.
Route: a matching of largest size; every edge meets one of its ends; each end has at most one
further edge. Size 100. Extreme cases: no edge, a triangle (equality). -/
def Matching : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), (∀ i, G.degree i ≤ 2) →
    ∃ M : Finset (V × V), (∀ p ∈ M, G.Adj p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      G.edgeFinset.card ≤ 3 * M.card

/-- **S4** (l.225). An increasing set of states without two empty ends on the pairs of `M` has mean
at least `1/2` at a site and at least `4/3` on a pair of `M`.
Route: for a site off `M`, flip it: the states of `U` with the site empty inject into those with it
occupied. For a pair, fix the other sites: the allowed states of the pair are an increasing subset
of three. Size 150. Extreme case: `U` empty, both sides `0`. -/
def Averaging : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (U : Finset (V → Bool)) (M : Finset (V × V)),
    (∀ h ∈ U, ∀ h' : V → Bool, (∀ i, h i = true → h' i = true) → h' ∈ U) →
    (∀ p ∈ M, p.1 ≠ p.2) →
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
    (∀ p ∈ M, ∀ h ∈ U, h p.1 = true ∨ h p.2 = true) →
    ((Fintype.card V : ℝ) / 2 + M.card / 3) * U.card ≤ ∑ h ∈ U, ∑ i, bitReal (h i)

/-- **S5** (`eq:gain`, l.227). The mean number of particles is at least `N/2` and a ninth of the
mean number of marked edges, under the law given the minimality event.
Route: `parityBits` is the image of the uniform phases under `par`; for fixed letters sum over the
phases with S1 to S4 (`M` is at least a third of `marks`, degrees at most `2` since a site has two
letters); integrate over the letters; divide by the probability of the event;
`stat ν` is the law of the bits at `0` given `Gev` (DeleteSites.lean:33). Size 250. -/
def Gain : Prop :=
  Rising → Forbids → Matching → Averaging →
    ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)),
      (V.card : ℝ) / 2
          + (∫ ω, (marks (gridNet d V).head (two ω.1) : ℝ) ∂(gridNet d V).lawG parityBits) / 9
        ≤ ∫ η, ∑ i, bitReal (η i) ∂(gridNet d V).stat parityBits

/-! ### S6 to S8: the marked edges are not too few, `eq:neg` -/

/-- **S6** (l.235). One site: two uniform letters hit the letters of `S` at most as independently
as independent coins of parameter `a`.
Route: expand `1 - c I = (1-c) + c (1-I)`; the probability that none of `l` letters is hit is
`(1 - l/D)² ≤ (1 - 1/D)^(2l)` (Bernoulli's inequality). Size 150. -/
def OneSite : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] (S : Finset L) (c : L → ℝ),
    (∀ l ∈ S, 0 ≤ c l ∧ c l ≤ 1) →
    (∑ p : L × L, ∏ l ∈ S, if p.1 = l ∨ p.2 = l then 1 - c l else 1) / (Fintype.card L : ℝ) ^ 2
      ≤ ∏ l ∈ S, (1 - c l * hit (Fintype.card L))

/-- **S7** (l.235). All sites: `eq:neg` as a finite sum.
Route: replace the letters of one site after the other by independent coins; at each step S6 with
`c` equal to `κ` times the indicator or the probability that the other end points back. Best as an
induction over a set `T` of sites already replaced. Size 300; the riskiest piece. -/
def AllSites : Prop :=
  OneSite → ∀ (V L : Type) [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]
    (head : V → L → Option V),
    (∀ i a b j, head i a = some j → head i b = some j → a = b) →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
      (∑ f : V → L × L, (1 - κ) ^ marks (A := fun _ => L) head f)
          / ((Fintype.card L : ℝ) ^ 2) ^ Fintype.card V
        ≤ (1 - κ * hit (Fintype.card L) ^ 2) ^ (meetG (A := fun _ => L) head).edgeFinset.card

/-- **S8** (`eq:neg`, l.231). Route: S7 at `κ = 1 - e^(-4)`; under `dirLaw` the letters at `0` and
`-1` are independent and uniform; `meetG` of the walk is `gridG`. Size 150. -/
def NegMarks : Prop :=
  OneSite → AllSites → ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)),
    ∫ e, Real.exp (-4 * marks (gridNet d V).head (two e)) ∂(gridNet d V).dirLaw
      ≤ fac d ^ edges d V

/-! ### S9 and S10: the cost of the conditioning, `eq:detcost` -/

/-- **S9** (l.243). `∑ C(2m,m) 4^(-m) / (2m) = log 2`, as a bound of the partial sums.
Route: Wallis, `C(2m,m) 4^(-m) = (2/π) ∫ sin^(2m)` over `[0, π/2]`, and Mathlib's integral of
`log sin`; or the generating function as in the text. Size 120. -/
def LogTwo : Prop :=
  ∀ N : ℕ, ∑ k ∈ Finset.range N,
    ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) / (2 * (k + 1)) ≤ Real.log 2

/-- **S10** (`eq:detcost`, l.239-243). Route: the series of `LoopBound_holds`; `trace_odd`,
`trace_even` and `share_anti` at `k = 1` (the share of even words is at most `1/d`) in
LoopBound.lean; S9. Size 100. -/
def DetCost : Prop :=
  LogTwo → ∀ d : ℕ, 1 ≤ d → ∀ V : Finset (Site d),
    -Real.log (1 - walkM d V).det ≤ V.card * (Real.log 2 / d)

/-! ### S11: the bound on a finite set -/

/-- The bound on every finite set, in every dimension. -/
def FiniteBound : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)),
    lowV d V ≤ ∫ η, ∑ i, bitReal (η i) ∂(gridNet d V).stat parityBits

/-- **S11** (l.247-251). Route: Jensen for `exp` under the law given `Gev`; an integral of a
nonnegative function given `Gev` is at most the integral over the probability of `Gev`, which is
the determinant (`SelectionProb_holds`, `GridNetWalk_holds`); `0 < fac d`. Size 150. -/
def FiniteFrom : Prop := Gain → Rising → Forbids → Matching → Averaging →
  NegMarks → AllSites → OneSite → DetCost → LogTwo → FiniteBound

/-! ### S12 to S14: large cubes and the numbers -/

/-- **S12** (l.251). A cube has nearly `d` edges per site. Route: for each axis the sites which are
not on the last face. Size 120. Extreme cases: `n = 0` and `n = 1`. -/
def CubeEdges : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ n : ℕ, (d : ℝ) * (n - 1) * (n : ℝ) ^ (d - 1) ≤ edges d (cube d n)

/-- **S13** (l.253). Route: `d = 1` by numbers; for `d ≥ 2`, `a ≥ 7/(8d)` and `-log(1-x) ≥ x`.
Size 80. -/
def Numbers : Prop := ∀ d : ℕ, 1 ≤ d → 3 / 4 ≤ -((d : ℝ) ^ 2 * Real.log (fac d))

/-- **S14** (l.251). The density of large cubes is at least every bound which their means have.
Route: the mean of `N/n^d` tends to `ρ` by `Concentrates`, since `0 ≤ N/n^d ≤ 1`; divide
`FiniteBound` on the cube by `n^d` and use S12 and S13. Size 150. -/
def LimitStep : Prop := FiniteBound → CubeEdges → Numbers → DrivenSSMStrict

end ArwHighDim.Strict
