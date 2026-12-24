/-
The row `StepDomPiece` of the release expansion (line 215 of the text: what one release step does to
the classes of weights), cut into two rows: the weights which grow new labels, and the bound on one
step from them.

STATEMENTS ONLY: definitions, `def ... : Prop` and the theorem which gives `StepDomPiece` from the
two rows. No row is proved here.
-/
import LongRange.StageBRelease

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

section Defs

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- The weight `m` on the base labels `β`, with every other label `l` a copy of its parent (`cpy`)
or one step from it. -/
def forestW (P : V → V → ℝ) {n N : ℕ} (β : Fin n ↪ Fin N) (par : Fin N → Fin N)
    (cpy : Fin N → Bool) (m : (Fin n → V) → ℝ) (z : Fin N → V) : ℝ :=
  m (z ∘ β) * ∏ l ∈ Finset.univ \ Finset.univ.map β,
    (if cpy l then (if z l = z (par l) then 1 else 0) else P (z (par l)) (z l))

/-- The address of the parent. -/
def halfAddr {D : ℕ} (l : Fin (2 ^ D)) : Fin (2 ^ D) :=
  ⟨l.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) l.isLt⟩

end Defs

/-- **Growth of labels** (the grafting of line 215, repeated): if every new label has its parent
among the base labels or earlier in the order `rk`, the weight stays in the class, with the second
constant multiplied at most by `1 + 2c` for each new label. -/
def ForestClass : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → 1 ≤ c → ∀ (n N : ℕ) (β : Fin n ↪ Fin N) (par : Fin N → Fin N)
    (cpy : Fin N → Bool) (rk : Fin N → ℕ),
    (∀ l, l ∉ Set.range β → par l ∈ Set.range β ∨ rk (par l) < rk l) →
    ∀ (m : (Fin n → V) → ℝ) (a b e : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ e → Slots P a b e m →
      Slots P a ((1 + 2 * c) ^ (N - n) * (a + b + ε ^ 2 * e)) e (forestW P β par cpy m)

/-- **The law of the positions**: the steps of a truncated release may be replaced by the positions
of the addresses, the root at `j` and each other address one step from its parent. -/
def LawChange : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (D : ℕ) (j : V),
    (∀ x y z, P (x + z) (y + z) = P x y) → (∀ x, ∑ y, P x y = 1) →
    ∀ F : (Fin (2 ^ D) → V) → ℝ,
    ∑ Y : Fin (2 ^ D) → V, pathW P D Y * F (fun l => posY D j Y l) =
      ∑ z : Fin (2 ^ D) → V,
        (if z 0 = j then ∏ l ∈ Finset.univ.erase 0, P (z (halfAddr l)) (z l) else 0) * F z

/-- **Padding**: `2^D` further labels which carry the weight `m` and change nothing else. -/
def PadWeight : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → 1 ≤ c → ∀ (n D : ℕ) (m : (Fin n → V) → ℝ) (a b e : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ e → Slots P a b e m → ∀ _i : Fin n,
    ∃ w : (Fin (n + 2 ^ D) → V) → ℝ,
      Slots P a ((1 + 2 * c) ^ (2 ^ D) * (a + b + ε ^ 2 * e)) e w ∧
      ∀ x : Fin n → V, ∑ z : Fin (2 ^ D) → V, w (Fin.append x z) = m x

/-- **One visit**: the release of the site of label `i` reaches the site of label `i'` at the
address `k`. The `2^D` new labels are the positions of the addresses, and the step into `k` gives the
factor `ε`. -/
def VisitWeight : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → 1 ≤ c → ∀ (n D : ℕ) (m : (Fin n → V) → ℝ) (a b e : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ e → Slots P a b e m → ∀ (i i' : Fin n) (k : Fin (2 ^ D)), k ≠ 0 →
    ∃ w : (Fin (n + 2 ^ D) → V) → ℝ,
      Slots P a ((1 + 2 * c) ^ (2 ^ D) * (a + b + ε ^ 2 * e)) e w ∧
      ∀ F : (Fin (n + 2 ^ D) → V) → ℝ, (∀ y, 0 ≤ F y) →
        ∑ x : Fin n → V, m x * ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
            (if posY D (x i) Y k = x i' then F (Fin.append x (fun l => posY D (x i) Y l)) else 0) ≤
          ε * ∑ y : Fin (n + 2 ^ D) → V, w y * F y

/-- The first row: the grown weights.

-/
def GraftRowPiece : Prop :=
  GrowPiece → ForestClass ∧ LawChange ∧ PadWeight ∧ VisitWeight

/-- The second row: one release step on the classes, from the bound on its entries and the grown
weights.

-/
def StepDomAsmPiece : Prop := GraftRowPiece → StepDomPiece

/-- The two rows give `StepDomPiece`. -/
theorem stepDomPiece_of_rows (h₁ : GraftRowPiece) (h₂ : StepDomAsmPiece) : StepDomPiece := h₂ h₁

end

end Release
end StageB
end ArwLongrange
