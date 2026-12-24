/-
Facts on the release tree and on means of functions of the coordinates, and the second release with a
further centred bit (`SecondZeroPiece`, line 235 of the text) from them.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here. The theorem at the end only
applies the rows to each other.
-/
import LongRange.StageBReleasePair

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

section Defs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mean under the product law with parameters `ρ`. -/
def cmean (ρ : V → ℝ) (g : (V → Bool) → ℝ) : ℝ := ∑ x : V → Bool, g x * ∏ i, bw (ρ i) (x i)

/-- Two states which differ at the site `z` only. -/
def AgreeOff (z : V) (σ τ : TrSt V) : Prop :=
  (∀ u, u ≠ z → σ.bit u = τ.bit u) ∧ (∀ u, u ≠ z → σ.flag u = τ.flag u) ∧ σ.occ = τ.occ

end Defs

/-! ## The tree mean -/

/-- A constant is its own mean. -/
def TreeConst : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V) (c : ℝ)
    (n k : ℕ) (σ : TrSt V), treeRun s p r H X (fun _ => c) n k σ = c

/-- The tree mean is linear. -/
def TreeLin : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V)
    (a b : ℝ) (g h : TrSt V → ℝ) (n k : ℕ) (σ : TrSt V),
    treeRun s p r H X (fun τ => a * g τ + b * h τ) n k σ =
      a * treeRun s p r H X g n k σ + b * treeRun s p r H X h n k σ

/-- The tree mean is monotone. -/
def TreeMono : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V),
    s ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ g h : TrSt V → ℝ, (∀ τ, g τ ≤ h τ) → ∀ (n k : ℕ) (σ : TrSt V),
      treeRun s p r H X g n k σ ≤ treeRun s p r H X h n k σ

/-- A run over `a + b` addresses is a run over `a` addresses of the run over `b`. -/
def TreeComp : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V)
    (g : TrSt V → ℝ) (a b k : ℕ) (σ : TrSt V),
    treeRun s p r H X g (a + b) k σ =
      treeRun s p r H X (fun τ => treeRun s p r H X g b (k + a) τ) a k σ

/-- A function of the bit and of the flag of a site which is not visited factors out. -/
def TreeFactor : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V) (z : V)
    (φ : Bool → Bool → ℝ) (g : TrSt V → ℝ) (n k : ℕ) (σ : TrSt V),
    (∀ l ∈ Finset.Ico k (k + n), X l ≠ z) →
    treeRun s p r H X (fun τ => φ (τ.bit z) (τ.flag z) * g τ) n k σ =
      φ (σ.bit z) (σ.flag z) * treeRun s p r H X g n k σ

/-- The run does not read a site which is not visited. -/
def TreeAgree : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (H : Finset V) (X : ℕ → V) (z : V)
    (g : TrSt V → ℝ), (∀ τ τ' : TrSt V, AgreeOff z τ τ' → g τ = g τ') →
    ∀ (n k : ℕ) (σ σ' : TrSt V), (∀ l ∈ Finset.Ico k (k + n), X l ≠ z) → AgreeOff z σ σ' →
      treeRun s p r H X g n k σ = treeRun s p r H X g n k σ'

/-- **The tree mean**: the facts above, for every row about the release as a tree.

-/
def TreeCalcPiece : Prop :=
  TreeConst ∧ TreeLin ∧ TreeMono ∧ TreeComp ∧ TreeFactor ∧ TreeAgree

/-! ## Means of functions of the coordinates -/

/-- The coefficient of one coordinate is the mean of the difference. -/
def CfSingle : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ρ : V → ℝ) (f : (V → Bool) → ℝ) (v : V),
    cf ρ f {v} = cmean ρ (fun x => f (Function.update x v true) - f (Function.update x v false))

/-- A centred coordinate which nothing else reads has mean zero. -/
def MeanCentred : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ρ : V → ℝ) (h : (V → Bool) → ℝ) (y : V),
    (∀ x b, h (Function.update x y b) = h x) →
    cmean ρ (fun x => ((if x y then (1 : ℝ) else 0) - ρ y) * h x) = 0

/-- A bounded function has a bounded mean. -/
def MeanBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ρ : V → ℝ) (g : (V → Bool) → ℝ) (M : ℝ),
    (∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) → (∀ x, |g x| ≤ M) → |cmean ρ g| ≤ M

/-- **Means over the coordinates**.

-/
def CubeMeanPiece : Prop := CfSingle ∧ MeanCentred ∧ MeanBound

/-! ## The second release with a further centred bit -/

/-- `SecondZeroPiece` from the two rows above.

-/
def SecondZeroAsmPiece : Prop := TreeCalcPiece → CubeMeanPiece → SecondZeroPiece

theorem secondZero_of_rows (hA : SecondZeroAsmPiece) (ht : TreeCalcPiece) (hc : CubeMeanPiece) :
    SecondZeroPiece :=
  hA ht hc

end

end Release
end StageB
end ArwLongrange
