/-
The objects used in the two halves of the piece `BasePiece` of the cut `Poly` (o.383, o.393): the
reading of the terms, sets placed on the lattice, translates, the maps which rename the axes, and
the family of polynomials indexed by the words of directions.
-/
import HighDimSeeded.Lower.Cuts.Poly

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut.Base

/-- The part of a combination of terms which is read: `C = ∅` and `F` satisfies `P`. -/
noncomputable def rd {V : Type} (P : Finset V → Prop)
    (Φ : TermV V →₀ MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  open scoped Classical in Φ.sum fun t c => if t.2.2 = ∅ ∧ P t.2.1 then c else 0

/-- `place0` on the lattice. -/
def placeZ {m : ℕ} (d : ℕ) (B : Finset (Fin m → ℤ)) : Finset (Site d) :=
  B.image fun y i => if h : i.val < m then y ⟨i.val, h⟩ else 0

/-- `F` is a translate of `B`. -/
def IsTr {d : ℕ} (B F : Finset (Site d)) : Prop := ∃ u : Site d, F = B.image (· + u)

/-- Axes renamed and some signs reversed, on the lattice. -/
def axisE {m d : ℕ} (ι : Fin m ↪ Fin d) (flip : Fin m → Bool) (x : Site m) : Site d :=
  fun i => ∑ a, if ι a = i then (if flip a then -x a else x a) else 0

/-- The family of `CountStmt`: a word is one choice of all the directions. -/
noncomputable def fW (lam : ℝ) (b₀ k : ℕ) {m : ℕ} (B : Finset (Fin m → ℤ)) (d : ℕ)
    (w : Fin k × Node (b₀ + 1) → Fin d × Bool) : MvPolynomial (Fin 3) ℝ :=
  rd (IsTr (placeZ d B)) (phiW lam nbr b₀ (0 : Site d) k fun i u => w (i, u))

/-- Reading the image of a combination of terms. -/
lemma rd_mapDomain {V W : Type} [DecidableEq V] [DecidableEq W] (φ : V → W)
    (P : Finset W → Prop) (Φ : TermV V →₀ MvPolynomial (Fin 3) ℝ) :
    rd P (Finsupp.mapDomain (mapT φ) Φ) = rd (fun F => P (F.image φ)) Φ := by
  classical
  unfold rd
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun t _ => ?_
    simp only [mapT, Finset.image_eq_empty]
    split_ifs <;> rfl
  · intro t
    simp
  · intro t a b
    split <;> simp

end ArwHighDim.Seeded.Lower.LowerCut.Base
