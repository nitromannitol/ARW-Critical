/-
Distant first visits, deferred arrivals and local rewards on the torus (the section of the text on
the forest), and the end of the part on the forest. Definitions and statements only, and the proof
that the pieces give `StageB.ForestEnd`.
-/
import LongRange.StageBProcess

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Forest

open StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-! ## The quantities of the forest -/

/-- The first visits of `x` and `y` are in one tree at distance at most `L`. -/
def Near (H L : ℕ) (σ : PState G) (x y : G) : Prop :=
  ∃ e ∈ σ.done, ∃ i ∈ newV (numBound H (Fintype.card G)) e.tree,
    ∃ j ∈ newV (numBound H (Fintype.card G)) e.tree,
      e.root + posOf e.tree i = x ∧ e.root + posOf e.tree j = y ∧ vdist i j ≤ L

open Classical in
/-- The sum of `K (x - y)` over the ordered pairs of used sites whose first visits are far apart. -/
noncomputable def farPairs (H L : ℕ) (K : G → ℝ) (σ : PState G) : ℝ :=
  ∑ x ∈ σ.used, ∑ y ∈ σ.used, if x ≠ y ∧ ¬ Near H L σ x y then K (x - y) else 0

/-- The number of deferred jumps of all trees. -/
def deferredCount (σ : PState G) : ℝ := (σ.done.map fun e => (e.blocked.length : ℝ)).sum

open Classical in
/-- The local rewards: in each tree, the sum of `c` over the sets of at least two of its sites with
diameter at most `L`. -/
noncomputable def localSum (H L : ℕ) (c : Finset G → ℝ) (σ : PState G) : ℝ :=
  (σ.done.map fun e =>
    ∑ B ∈ (newV (numBound H (Fintype.card G)) e.tree).powerset,
      if 2 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, vdist i j ≤ L then c (B.image (posOf e.tree)) else 0).sum

open Classical in
/-- The sum of `c` over the sets of used sites which have two sites far apart. -/
noncomputable def farSets (H L : ℕ) (c : Finset G → ℝ) (σ : PState G) : ℝ :=
  ∑ A ∈ σ.used.powerset,
    if ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ Near H L σ x y then c A else 0

/-- `B(K)`. -/
noncomputable def bSum (d N : ℕ) [NeZero N] (lam α r p : ℝ) (H L : ℕ) (β : Torus d N → ℕ)
    (K : Torus d N → ℝ) : ℝ :=
  ∫ ω, farPairs H L K (proc H β ω) ∂(torusLaw d N lam α r p)

/-- `E K_0`. -/
noncomputable def kZero (d N : ℕ) [NeZero N] (lam α r p : ℝ) (H : ℕ) (β : Torus d N → ℕ) : ℝ :=
  ∫ ω, deferredCount (proc H β ω) ∂(torusLaw d N lam α r p)

open Classical in
/-- The indicator of `0 < |x| ≤ A`. -/
noncomputable def radK {d N : ℕ} (A : ℝ) (x : Torus d N) : ℝ :=
  if x ≠ 0 ∧ euclNorm (torusLift x) ≤ A then 1 else 0

/-! ## `l:far` (lines 248-262) -/

/-- The first bound of `eq:far`. -/
def FarFirstBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q L H : ℕ, 4 ≤ q → 2 * q + 4 < L → 2 * L + 2 < H →
    ∃ A C α₀ : ℝ, 3 < A ∧ 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ β : Torus d N → ℕ,
          bSum d N lam α r p H L β (torusStep α)
            ≤ C * bSum d N lam α r p H L β (radK A)

/-- Route: orient each pair by the order of the first visits. When the later site is first visited,
call a site found if it is used, is that site, or is the target of a jump which the current tree has
already made and not yet delivered, whether it was made near the earlier site or not; sites of waiting
arrivals are not counted. The bound on the numbers of a tree (`GoodFactsPiece`) shows that such a jump
is delivered. If the ball around the earlier site holds a found site far
from it in the forest, pay with that pair. Else the ball holds a site which is not found, and the
first jump from the later site reaches it with probability at least a multiple of the step from the
earlier site, and then makes its first visit; each such pair is paid once. -/
def FarFirstPiece : Prop :=
  GoodFactsPiece → LinkBound → MarkovPiece → MeasurablePiece → WalkMassPiece → WalkShiftPiece →
    WalkTorusPiece → FarFirstBound

/-- The middle bound of `eq:far`. -/
def FarMiddleBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, ∀ H L : ℕ, 1 ≤ H →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ β : Torus d N → ℕ,
          bSum d N lam α r p H L β (radK A)
            ≤ C * (torusEps d N α)⁻¹ ^ 3
              * bSum d N lam α r p H L β (fun x => torusStep α x ^ 3)

/-- A jump of bounded length has probability at least a multiple of `ε`. -/
def FarMiddlePiece : Prop :=
  MeasurablePiece → WalkMassPiece → WalkTorusPiece → FarMiddleBound

/-- The third bound of `eq:far`. -/
def FarThirdBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q L H : ℕ, 4 ≤ q → 2 * q + 4 < L → 2 * L + 2 < H →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ β : Torus d N → ℕ,
          kZero d N lam α r p H β
            ≤ C * bSum d N lam α r p H L β (torusStep α)
              + C * torusEps d N α ^ q * reachMean d N lam α r p β

/-- From the bound for one tree, summed over the trees.

Route: `MarkovPiece` and `Forest.ThirdBoundPiece`; the shares of the trees add up to at most `B(P)`
and the sizes to `T`. -/
def FarThirdPiece : Prop :=
  LinkBound → MarkovPiece → MeasurablePiece → WalkMassPiece → WalkTorusPiece →
    GoodFactsPiece → ForestBasicPiece → TryCountPiece → CoinPiece → ThirdBoundPiece →
      FarThirdBound

/-- The last assertion of `l:far` (lines 253 and 261): one particle added to the sleepers, at strong
killing. -/
def FarSingleBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q L H : ℕ, 4 ≤ q → 2 * q + 4 < L → 2 * L + 2 < H →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8), ∀ r ∈ Set.Icc (0 : ℝ) 1,
          bSum d N lam α r p H L (Pi.single 0 1) (torusStep α)
              + kZero d N lam α r p H (Pi.single 0 1)
            ≤ C * torusEps d N α ^ q * reachMean d N lam α r p (Pi.single 0 1)

/-- Route: the particles are dominated by a subcritical binary tree; a first deferred jump needs a
coincidence at tree distance more than `H`, and before it there is one tree. -/
def FarSinglePiece : Prop :=
  LinkBound → MarkovPiece → MeasurablePiece → WalkMassPiece → WalkTorusPiece → FarSingleBound

/-! ## `l:local` (lines 270-285) -/

/-- **`l:local`**: the local rewards have mean `a_f T` up to the far third moment. -/
def LocalBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q L H : ℕ, 4 ≤ q → 2 * q + 4 < L → 2 * L + 2 < H →
    ∀ cs Kb : ℝ, ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
          ∀ (c : Finset (Torus d N) → ℝ) (V : TState (Torus d N) H → ℝ) (a : ℝ),
            CoeffOK c (torusStep α) (bStar lam p r) (torusEps d N α) cs →
            LinearOK (torusStep (d := d) (N := N) α) (sOf lam) r p H Kb →
            Solves (torusStep α) (sOf lam) r p H c L V a →
              |a| ≤ C * torusEps d N α ^ 4 ∧
              ∀ β : Torus d N → ℕ,
                |(∫ ω, localSum H L c (proc H β ω) ∂(torusLaw d N lam α r p))
                    - a * reachMean d N lam α r p β|
                  ≤ C * torusEps d N α
                      * bSum d N lam α r p H L β (fun x => torusStep α x ^ 3)
                    + C * torusEps d N α ^ q * reachMean d N lam α r p β

/-- Route: `MarkovPiece` turns the sum of the local rewards into a sum of `pairSum` over the trees;
`OneTreePiece` for each; the shares add up to at most `B(P^3)`, the sizes to `T`, the deferred jumps
to `K_0`, and `ε^4 K_0` is absorbed by `eq:far`. The bound of `a_f` is `StateBoundPiece`. -/
def LocalPiece : Prop :=
  LinkBound → MarkovPiece → MeasurablePiece → WalkMassPiece → WalkTorusPiece → OneTreePiece →
    LastPiece → MeanLinearPiece → VisitPotPiece → ChildPotPiece → StateBoundPiece →
    FarFirstBound → FarMiddleBound → FarThirdBound → LocalBound

/-! ## The end of the part on the forest (lines 262-289) -/

/-- The sets of used sites are those of the local rewards and those with two far sites.

Route: every used site is the first visit of exactly one tree, and sets whose sites are pairwise
near lie in one tree. -/
def SplitSetsPiece : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), ModelOK d N lam α r p → ∀ H L : ℕ, 1 ≤ H →
    ∀ (β : Torus d N → ℕ) (c : Finset (Torus d N) → ℝ),
      (∀ (A : Finset (Torus d N)) (z : Torus d N), c (A.image (· + z)) = c A) →
      (∀ A : Finset (Torus d N), A.card < 2 → c A = 0) →
        ∀ ω, Done (proc H β ω) →
          ∑ A ∈ (proc H β ω).used.powerset, c A
            = localSum H L c (proc H β ω) + farSets H L c (proc H β ω)

/-- **The residual of large diameter is small** (lines 264-268), with the full pair error of
`StageB.ReleaseEnd`, which is `C ε^2 P (P + ε^2)` for the sets through two sites. -/
def ResidualBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q L H : ℕ, 4 ≤ q → 2 * q + 4 < L → 2 * L + 2 < H →
    ∀ η : ℝ, 0 < η → ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ β : Torus d N → ℕ,
          torusEps d N α ^ 2 * bSum d N lam α r p H L β (fun x => torusStep α x ^ 2)
              + torusEps d N α ^ 4 * bSum d N lam α r p H L β (torusStep α)
            ≤ η * bSum d N lam α r p H L β (fun x => torusStep α x ^ 3)

/-- Route: at a far pair split the displacement at a large radius `A'`: below it
`ε^2 P^2 ≤ C ε P^3`, above it `ε^2 P^2 ≤ C A'^(-d) ε^3 P`; then `ε^3 B(P) ≤ C B(P^3)` by the first
two bounds of `eq:far`. -/
def ResidualPiece : Prop :=
  MeasurablePiece → WalkMassPiece → WalkTorusPiece → FarFirstBound → FarMiddleBound →
    ResidualBound

/-- **`eq:combined`** from the release expansion, the two lemmas and the residual.

Route: `Q(A)` is the probability that `A` is a set of used sites (`LinkPiece`); split the sets
(`SplitSetsPiece`); the near ones are the local rewards of `c_A`, which `l:local` compares with
`a_f T`, where `(V_f, a_f)` is given by `AugEnd`; the far pairs give `b_* B(P^3)`, the rest of the
far sets is the residual. `A_* = A_0 + a_f`; its Laurent approximation is that of `AugEnd`. -/
def CombinePiece : Prop :=
  LinkBound → MarkovPiece → MeasurablePiece → SplitSetsPiece → WalkMassPiece → WalkTorusPiece →
    FarFirstBound → FarMiddleBound → FarThirdBound → FarSingleBound → LocalBound →
    ResidualBound → ForestEnd

/-- The pieces give the end statement of the part on the forest. `OneTreePiece` is given by
`Forest.oneTree_of_pieces`. -/
theorem forestEnd_of_pieces
    (mass : WalkMassPiece) (shift : WalkShiftPiece) (torus : WalkTorusPiece)
    (oneTree : OneTreePiece) (last : LastPiece) (lin : MeanLinearPiece) (vpot : VisitPotPiece)
    (child : ChildPotPiece) (state : StateBoundPiece) (facts : GoodFactsPiece)
    (basic : ForestBasicPiece) (tries : TryCountPiece) (coin : CoinPiece)
    (treeThird : ThirdBoundPiece)
    (link : LinkPiece) (meas : MeasurablePiece) (markov : MarkovPiece)
    (split : SplitSetsPiece) (first : FarFirstPiece) (middle : FarMiddlePiece)
    (third : FarThirdPiece) (single : FarSinglePiece) (loc : LocalPiece)
    (resid : ResidualPiece) (combine : CombinePiece) : ForestEnd := by
  have h0 : LinkBound := link facts
  have h1 : FarFirstBound := first facts h0 markov meas mass shift torus
  have h2 : FarMiddleBound := middle meas mass torus
  have h3 : FarThirdBound :=
    third h0 markov meas mass torus facts basic tries coin treeThird
  have h4 : FarSingleBound := single h0 markov meas mass torus
  have h5 : LocalBound :=
    loc h0 markov meas mass torus oneTree last lin vpot child state h1 h2 h3
  have h6 : ResidualBound := resid meas mass torus h1 h2
  exact combine h0 markov meas split mass torus h1 h2 h3 h4 h5 h6

end Forest
end ArwLongrange
