/-
Lower half of the seeded theorem, every order: two rows which several other rows use, and the form
of the rows of `Pieces2` which take earlier rows as hypotheses.

Module `HighDimSeeded.Lower.Pieces3`. "o." is orders.tex (SHA256 173b5ae64274).
-/
import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Defs3

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower

namespace LowerCut

/-! ## Releases with sites held, and the unread bits -/

/-- o.323-331: the release of `j` with `H` held, from `hitState E` on the bits of the environment,
has the law of the tree run with independent uniform directions. -/
def HeldReadStmt : Prop :=
  ∀ (b₀ d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (H E : Finset (Torus d n)) (j : Torus d n), j ∉ H → j ∈ E → E ⊆ insert j H →
      ∀ f : (Torus d n → Bool) → (Fin (b₀ + 1) → Conf (Torus d n) × List (Torus d n)) → ℝ≥0∞,
        ∫⁻ κ, f κ.1.1 (fun k =>
            ((levelW tstep κ ↑H j (hitState E κ.1.1, fun _ => 0) k).1.1,
              (levelW tstep κ ↑H j (hitState E κ.1.1, fun _ => 0) k).2)) ∂lawT d n lam r p
          = (∑ σ : Steps d (b₀ + 1), ∫⁻ a, ∫⁻ D,
                f a (runSeen (addrSite tstep σ j) H (extD D) (hitV E a) b₀)
                ∂(Measure.pi fun _ : Node (b₀ + 1) =>
                    (coin (sOf lam)).prod (Measure.pi fun _ : Fin 2 => coin01 p))
              ∂bitLaw d n r) / Fintype.card (Steps d (b₀ + 1))

/-- o.325 and o.330: the weak stabilization does not read the sleeper bits at the sites which it
does not visit. There the state is the initial bit, and the bits there may be drawn again. -/
def UnreadStmt : Prop :=
  ∀ (d n : ℕ) (lam r p : ℝ), 0 < d → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Ico (0 : ℝ) 1 →
    ∀ (α : Torus d n →₀ ℕ) (S : Finset (Torus d n))
      (vis : KEnvV (Torus d n) d → Torus d n → Bool),
      (∀ κ x, vis κ x = true ↔ κ ∈ visT α S x) →
      ∀ g : Conf (Torus d n) → (Torus d n → Bool) → ℝ≥0∞,
        ∫⁻ κ, g (holdT α S κ).1 (vis κ) ∂lawT d n lam r p
          = ∫⁻ κ, ∫⁻ κ', g (fun x => if vis κ x = true then (holdT α S κ).1 x
                else if κ'.1.1 x = true then none else some 0) (vis κ)
              ∂lawT d n lam r p ∂lawT d n lam r p

end LowerCut

/-! ## Rows with their hypotheses -/

def R1ExactPiece : Prop := AbelStmt → MeasStmt → LowerCut.UnreadStmt → R1ExactStmt

def Interp1Piece : Prop := LeastStmt → MeasStmt → FreshStmt → LowerCut.UnreadStmt → Interp1Stmt

def Interp2Piece : Prop := LeastStmt → MeasStmt → FreshStmt → LowerCut.UnreadStmt → Interp2Stmt

def PropagPiece : Prop := ExploStmt → ExploMeasStmt → PropagStmt

end ArwHighDim.Seeded.Lower
