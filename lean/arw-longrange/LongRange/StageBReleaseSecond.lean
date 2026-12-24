/-
`SecondFactsPiece` of `StageBReleasePair` (line 235) in two rows: the probabilities of the events
on the positions of the release tree, and the two facts on the second release from them.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here. The theorem at the end
only applies the rows to each other.
-/
import LongRange.StageBReleaseWalk

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-! ## The bound on the positions -/

section Defs

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- The conclusion of `SitePiece` for one walk, one depth and one root. -/
def SiteBound (P : V → V → ℝ) (ε C : ℝ) (D : ℕ) (j : V) : Prop :=
  (∀ k ∈ Finset.Ico 1 (2 ^ D), ∀ a : V,
    pathProb P D (fun Y => posY D j Y k = a) ≤ C * ε ∧
      (a ≠ j → pathProb P D (fun Y => posY D j Y k = a) ≤ C * P j a)) ∧
  (∀ k ∈ Finset.Ico 2 (2 ^ D), ∀ a : V,
    pathProb P D (fun Y => posY D j Y k = a) ≤ C * ε ^ 2) ∧
  ∀ k ∈ Finset.Ico 1 (2 ^ D), ∀ l ∈ Finset.Ico 1 (2 ^ D), k ≠ l → ∀ a b : V,
    pathProb P D (fun Y => posY D j Y k = a ∧ posY D j Y l = b) ≤ C * ε ^ 2

end Defs

/-! ## Row 1: the events -/

/-- The weights of the choices of steps sum to one. -/
def PathTotal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (D : ℕ),
    (∀ a, ∑ b, P a b = 1) → ∑ Y : Fin (2 ^ D) → V, pathW P D Y = 1

/-- `pathProb` is monotone and subadditive. -/
def PathUnion : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (D : ℕ),
    (∀ x y, 0 ≤ P x y) →
    (∀ E F : (Fin (2 ^ D) → V) → Prop, (∀ Y, E Y → F Y) → pathProb P D E ≤ pathProb P D F) ∧
    (∀ E F : (Fin (2 ^ D) → V) → Prop,
      pathProb P D (fun Y => E Y ∨ F Y) ≤ pathProb P D E + pathProb P D F) ∧
    ∀ (I : Finset ℕ) (E : ℕ → (Fin (2 ^ D) → V) → Prop),
      pathProb P D (fun Y => ∃ k ∈ I, E k Y) ≤ ∑ k ∈ I, pathProb P D (E k)

open Classical in
/-- The means of two functions which differ on an event only. -/
def PathMeanDiff : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (D : ℕ),
    (∀ x y, 0 ≤ P x y) → ∀ (f g : (Fin (2 ^ D) → V) → ℝ) (M : ℝ)
    (E : (Fin (2 ^ D) → V) → Prop), (∀ Y, |f Y - g Y| ≤ M * if E Y then 1 else 0) →
    |∑ Y, pathW P D Y * f Y - ∑ Y, pathW P D Y * g Y| ≤ M * pathProb P D E

/-- The events of the two facts: the law of the first step, a visit to a site, a return to the
root, a visit which is not by the first step, and two different addresses at two sites. -/
def PathVisits : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → ∀ (C : ℝ), 0 < C → ∀ (D : ℕ), 1 ≤ D → ∀ j : V, SiteBound P ε C D j →
    (∀ a : V, pathProb P D (fun Y => posY D j Y 1 = a) = P j a) ∧
    (∀ y : V, pathProb P D (fun Y => Visits D (posY D j Y) y) ≤ 2 ^ D * (C * ε)) ∧
    pathProb P D (fun Y => Visits D (posY D j Y) j) ≤ 2 ^ D * (C * ε ^ 2) ∧
    (∀ v : V, pathProb P D (fun Y => Visits D (posY D j Y) v ∧ posY D j Y 1 ≠ v)
      ≤ 2 ^ D * (C * ε ^ 2)) ∧
    ∀ a b : V, pathProb P D (fun Y => ∃ k ∈ Finset.Ico 1 (2 ^ D), ∃ l ∈ Finset.Ico 1 (2 ^ D),
      k ≠ l ∧ posY D j Y k = a ∧ posY D j Y l = b) ≤ 4 ^ D * (C * ε ^ 2)

/-- The conclusion of the first row. -/
def PathFacts : Prop := PathTotal ∧ PathUnion ∧ PathMeanDiff ∧ PathVisits

/-- **The probabilities of the events on the positions** (line 235).

-/
def SecondPathPiece : Prop := WalkFactsPiece → PathLawPiece → PathFacts

/-! ## Row 2: the two facts -/

/-- **The two facts on the second release from the events** (line 235): `val2` is the mean over the
steps of `tval2`, which `SecondLeadPiece` and `SecondZeroPiece` give off small events.

-/
def SecondAsmPiece : Prop := PathFacts → SecondFactsPiece

theorem second_of_rows (hP : SecondPathPiece) (hA : SecondAsmPiece) (hw : WalkFactsPiece)
    (hl : PathLawPiece) : SecondFactsPiece := hA (hP hw hl)

end

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.second_of_rows
