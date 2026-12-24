/-
Single seed: the premises of the claims of `StageBSeed.lean` and the estimates which the text uses
without a statement. Definitions and statements only.

A claim of `StageBSeed.lean` keeps its statement. A `...Step` says from which statements it follows.
Line numbers are those of the text.
-/
import LongRange.StageBBox
import LongRange.StageBThreshold
import LongRange.StageBModelPieces

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

variable {d : ℕ}

/-! ## Estimates which the text uses without a statement -/

/-- No processed vertex sits at the site of an earlier processed vertex which is outside the subtree
of its ancestor `h` generations up. The list of processed vertices has the latest first. -/
def NoOutsideRepeat (K : Set (Site d)) (h n : ℕ) (ω : List (Fin 2) → Mark d) : Prop :=
  (after K h n ω).1.Pairwise fun w v => w.pos = v.pos → w.addr.take (w.addr.length - h) <+: v.addr

/-- **Through `L` processed vertices there is no repeat outside the ancestor subtree**, outside
probability `ε ^ (2 k + 1)`. This is more than the equality of the two explorations: the tail of
`R` needs it.

Text: lines 144 and 159. -/
def CoincidenceBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ∀ K : Set (Site d), 1 / 2 ≤ (stepLaw d α).real K →
        (markLaw d lam α r).real {ω | ¬ NoOutsideRepeat K h (seedL d k α) ω}
          ≤ eps d α ^ (2 * k + 1) ∧
        (markLaw d lam α r).real {ω | ¬ NoOutsideRepeat K h (seedL d k α) (rootZero ω)}
          ≤ eps d α ^ (2 * k + 1)

def CoincidencePiece : Prop :=
  WalkBoundPiece → CoincidenceBound

/-- **A step is omitted with probability `O(ε ^ b₀)`**, `b₀ = 4 k + 10`.

Text: line 163 (shell summation). -/
def ShellBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 2 ≤ k → ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    1 - (stepLaw d α).real (shortSteps d k α) ≤ C * eps d α ^ (4 * k + 10)

def ShellPiece : Prop :=
  WalkMassPiece → ShellBound

/-- **`ν₀ W → u`** as `r → s`, `p → 1` and the masses of the step law tend to `0`.

Text: line 156. -/
def NuWBound : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ lam : ℝ, 0 < lam → ∀ η : ℝ, 0 < η →
    ∃ δ₀ ρ : ℝ, 0 < δ₀ ∧ 0 < ρ ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ → δ ≤ δ₀ →
      ∀ r p : ℝ, |r - sOf lam| ≤ ρ → p ∈ Set.Icc (1 - ρ) 1 →
        |nuZero (h := h) P (sOf lam) r p (Wfun (G := G) (h := h)) - uOf lam| ≤ η

def NuWPiece : Prop :=
  OperatorPiece → RankPiece → NuWBound

/-! ## The claims of the seed and the statements they follow from -/

/-- Text: lines 142-144. -/
def CoupleStep : Prop :=
  CoincidenceBound → CouplePiece

/-- Text: lines 146 and 159. -/
def LinkStep : Prop :=
  OrderPiece → EquationPiece → LinkPiece

/-- Text: line 150. -/
def SmallQStep : Prop :=
  OrderPiece → EquationPiece → SmallQPiece

/-- Text: lines 150-153. -/
def ProjectStep : Prop :=
  OperatorPiece → OrderPiece → EquationPiece → SmallQPiece → ProjectPiece

/-- Text: lines 154-157. -/
def SeedStep : Prop :=
  OperatorPiece → OrderPiece → EquationPiece → ProjectPiece → NuWBound → SeedPiece

/-! ## S3 and S4: the local trial and the open box -/

/-- **The local trial succeeds with probability at least `(1 - o(1)) δ / s`** at `r = r_h + δ`.
The statement of `LocalPiece`.

Text: line 163. -/
def LocalBound : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k h : ℕ, 2 ≤ k → 10 * (seedB d k + k + 1) < h →
    ∀ η : ℝ, 0 < η → ∃ α₀ δ₁ : ℝ, 0 < α₀ ∧ 0 < δ₁ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ δ ∈ Set.Icc (eps d α ^ k) δ₁,
        (1 - η) * δ / sOf lam
          ≤ (markLaw d lam α (rCrit d lam α h + δ)).real (localSuccess d k α)

/-- Text: line 163. -/
def LocalStep : Prop :=
  CouplePiece → LinkPiece → SeedPiece → ShellBound → SpectrumPiece → GammaRootPiece →
    PerturbPiece → CritPiece → LocalBound

/-- `SplitBound` makes the marks of a box a probability measure. Text: line 165. -/
def OpenStep : Prop :=
  SplitBound → LocalBound → OpenBound

/-! ## S6: the tails -/

/-- Text: line 159. -/
def LaplaceStep : Prop :=
  CouplePiece → ActualPiece → LinkPiece → ProjectPiece → NuWBound → OperatorPiece → OrderPiece →
    SpectrumPiece → GammaRootPiece → CritPiece → LaplaceLimit

/-- The bound `R ≤ 1 + J` is in the first part of the conclusion of `FiniteRangePiece`, with one
particle at `0`.

Text: line 159. -/
def RangeStep : Prop :=
  FiniteRangePiece → CouplePiece → ActualPiece → CoincidenceBound → RangeBound

end StageB
end ArwLongrange
