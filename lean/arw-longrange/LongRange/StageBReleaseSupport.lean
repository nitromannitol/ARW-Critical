/-
The terms which occur after `a` releases (`SupportPiece`, lines 213 and 215 of the text), cut into
two rows: first what the truncated release does to the degree of the expansion on the cube, then
the induction on `a` along the three rules.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here.
The theorem at the end only applies the rows to each other.
-/
import LongRange.StageBReleaseBasic

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

section Support

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A nonzero coefficient of `f` has at most `n` sites outside `T`, whatever the centres. -/
def Low (T : Finset V) (n : ℕ) (f : (V → Bool) → ℝ) : Prop :=
  ∀ (ρ : V → ℝ) (B : Finset V), n < (B \ T).card → cf ρ f B = 0

/-- `f` reads the sites of `T` only. -/
def ReadsOn (T : Finset V) (f : (V → Bool) → ℝ) : Prop :=
  ∀ x x' : V → Bool, (∀ i ∈ T, x i = x' i) → f x = f x'

/-! ## The first row: the degree of the truncated release -/

/-- A function which reads `T` only has no site outside `T`. -/
def LowReads : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Finset V) (f : (V → Bool) → ℝ),
    ReadsOn T f → Low T 0 f

/-- The bound passes to linear combinations. -/
def LowSum : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type) (t : Finset ι) (c : ι → ℝ)
    (f : ι → (V → Bool) → ℝ) (T : Finset V) (n : ℕ),
    (∀ k ∈ t, Low T n (f k)) → Low T n (fun x => ∑ k ∈ t, c k * f k x)

/-- More sites and a larger number keep the bound. -/
def LowMono : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T T' : Finset V) (n n' : ℕ) (f : (V → Bool) → ℝ),
    T ⊆ T' → n ≤ n' → Low T n f → Low T' n' f

/-- A factor which reads one site `y` adds `y` to the sites. -/
def LowMul : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Finset V) (n : ℕ) (G : (V → Bool) → ℝ)
    (h : Bool → ℝ) (y : V), Low T n G → Low (insert y T) n (fun a => h (a y) * G a)

/-- Setting the held bits to their values at the start keeps the bound. -/
def LowHeld : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : Finset V) (n : ℕ) (G : (V → Bool) → ℝ)
    (H : Finset V) (z : V → Bool), Low T n G → Low T n (fun x => G (heldBits H x z))

/-- **The truncated release** raises the number of new sites to at most `2 ^ D - 1`, and it does
not read the bit at `j` (lines 213 and 215). -/
def LowTrunc : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (H E C : Finset V)
    (j : V) (g : (V → Bool) → ℝ),
    ReadsOn C g → Low (C.erase j) (2 ^ D - 1) (relTrunc P s p D H E j g)

/-- **The degree of the truncated release** (lines 213 and 215).

-/
def SupportDegreePiece : Prop :=
  LowReads ∧ LowSum ∧ LowMono ∧ LowMul ∧ LowHeld ∧ LowTrunc

/-! ## The second row: the induction on the number of releases -/

/-- **`SupportPiece` from the degree of the truncated release** (lines 213 and 215).

-/
def SupportAsmPiece : Prop := SupportDegreePiece → SupportPiece

theorem support_of_rows (hA : SupportAsmPiece) (hd : SupportDegreePiece) : SupportPiece :=
  hA hd

end Support

end

end Release
end StageB
end ArwLongrange
