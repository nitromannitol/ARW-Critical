/-
The powers of the step law and the law of the positions of the addresses of the release tree
(lines 97-99 and 225-229): two rows shared by `MeanLeadPiece`, `PathOnePiece`, `PathTwoPiece` and
`SitePiece` of `StageBReleasePair`, and the statements which close these four rows from them.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here. The theorems at the end
only apply the rows to each other.
-/
import LongRange.StageBReleasePair

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-! ## The powers of the step law -/

section Walk

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The `n`-step probabilities. -/
def walkPow (P : V → V → ℝ) (n : ℕ) (x y : V) : ℝ := (Matrix.of P ^ n) x y

end Walk

/-- Nonnegative, rows of mass one, symmetric, composition, one step. -/
def WalkBasic : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c →
    (∀ n x y, 0 ≤ walkPow P n x y) ∧ (∀ n x, ∑ y, walkPow P n x y = 1) ∧
    (∀ n x y, walkPow P n x y = walkPow P n y x) ∧
    (∀ a b x y, ∑ z, walkPow P a x z * walkPow P b z y = walkPow P (a + b) x y) ∧
    (∀ x y, walkPow P 1 x y = P x y)

/-- One or more steps: atoms at most `ε`. -/
def WalkAtom : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ n, 1 ≤ n → ∀ x y, walkPow P n x y ≤ ε

/-- Two or more steps: atoms at most `c ε^2`. -/
def WalkSupTwo : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ n, 2 ≤ n → ∀ x y, walkPow P n x y ≤ c * ε ^ 2

/-- Three or more steps: atoms at most `c ε^3`. -/
def WalkSupThree : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → Sup3 P ε c → ∀ n, 3 ≤ n → ∀ x y, walkPow P n x y ≤ c * ε ^ 3

/-- Off the diagonal `n` steps cost at most a constant times one step. -/
def WalkOff : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → 1 ≤ c → ∀ n x y, x ≠ y → walkPow P n x y ≤ (1 + c) ^ n * P x y

/-- The sum of the squares of one step, from `Kernel.sq`. -/
def WalkSqSum : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → 1 ≤ c → ∀ x, ∑ y, P x y ^ 2 ≤ 2 * c * ε ^ 2

/-- **Facts on the powers of the step law** (`eq:walk`, lines 97 and 99).

-/
def WalkFactsPiece : Prop :=
  WalkBasic ∧ WalkAtom ∧ WalkSupTwo ∧ WalkSupThree ∧ WalkOff ∧ WalkSqSum

/-! ## The law of the positions of the addresses -/

/-- The position of address `l` is one step after that of address `l / 2`, independently of
every event which reads the steps of earlier addresses only. -/
def PathStepLaw : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ (D : ℕ) (v : V) (l : ℕ), 1 ≤ l → l < 2 ^ D →
    ∀ E : (Fin (2 ^ D) → V) → Prop,
    (∀ Y Y', (∀ i : Fin (2 ^ D), (i : ℕ) < l → Y i = Y' i) → (E Y ↔ E Y')) → ∀ y : V,
    pathProb P D (fun Y => E Y ∧ posY D v Y l = y) =
      ∑ z, pathProb P D (fun Y => E Y ∧ posY D v Y (l / 2) = z) * P z y

/-- Address `k` is after `Nat.size k` steps. -/
def PathLawOne : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ (D : ℕ) (v : V) (k : ℕ), k < 2 ^ D → ∀ x : V,
    pathProb P D (fun Y => posY D v Y k = x) = walkPow P (Nat.size k) v x

/-- Two addresses share `m` steps and then walk `a` and `b` steps. -/
def PathLawTwo : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ (D : ℕ) (v : V) (k l : ℕ), k < 2 ^ D → l < 2 ^ D → k ≠ l →
    ∃ m a b : ℕ, m + a = Nat.size k ∧ m + b = Nat.size l ∧ 1 ≤ a + b ∧ ∀ x y : V,
      pathProb P D (fun Y => posY D v Y k = x ∧ posY D v Y l = y) =
        ∑ z, walkPow P m v z * walkPow P a z x * walkPow P b z y

/-- Both children of address one return to the root site, and a further address is at `w`. -/
def PathSiblings : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ (D : ℕ) (v : V) (l : ℕ), 2 ≤ l → l < 2 ^ D → ∀ w : V,
    pathProb P D (fun Y => (posY D v Y 2 = v ∧ posY D v Y 3 = v) ∧ posY D v Y l = w) =
      (∑ a, P v a ^ 3) * walkPow P (Nat.size l - 2) v w

/-- **The law of the positions**: one address, two addresses, and the two children of address one
(lines 225-229).

-/
def PathLawPiece : Prop :=
  WalkFactsPiece → PathStepLaw ∧ PathLawOne ∧ PathLawTwo ∧ PathSiblings

/-! ## The four rows from the two -/

def PathOneAsmPiece : Prop := WalkFactsPiece → PathLawPiece → PathOnePiece

def PathTwoAsmPiece : Prop := WalkFactsPiece → PathLawPiece → PathTwoPiece

def MeanLeadAsmPiece : Prop :=
  WalkFactsPiece → PathLawPiece → CubeMonoPiece → MeanLeadPiece

def SiteAsmPiece : Prop := WalkFactsPiece → PathLawPiece → SitePiece

theorem pathOne_of_rows (hA : PathOneAsmPiece) (hw : WalkFactsPiece) (hl : PathLawPiece) :
    PathOnePiece := hA hw hl

theorem pathTwo_of_rows (hA : PathTwoAsmPiece) (hw : WalkFactsPiece) (hl : PathLawPiece) :
    PathTwoPiece := hA hw hl

theorem meanLead_of_rows (hA : MeanLeadAsmPiece) (hw : WalkFactsPiece) (hl : PathLawPiece)
    (hm : CubeMonoPiece) : MeanLeadPiece := hA hw hl hm

theorem site_of_rows (hA : SiteAsmPiece) (hw : WalkFactsPiece) (hl : PathLawPiece) :
    SitePiece := hA hw hl

end

end Release
end StageB
end ArwLongrange
