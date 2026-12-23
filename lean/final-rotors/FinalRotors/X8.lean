/-
Symmetry in final rotors, o(n): the crossing lemma.
Statements only, `def ... : Prop`; nothing is proved here. `lemCD` is the lemma: `CrossCount` (what the placement
of the disk boundaries takes) and `AlternateLines`.

`C_j` is the change `dE` of the current when the label `k` changes in coordinate `j`, `D_h` the change `dAl` of
the gradient when `ℓ` changes in coordinate `h`, each keeping compatibility with the unchanged label.
Both do not depend on `ζ`. The text calls the rotation of `dAl` the dual change; a primal bond is on `D_h` when
`dAl` is not zero on it.

Where Lean says more or less than the text:
* No minimality is asked of `T`: the fields of `TorusFields` (half-integer sums, divergence, gradient, means)
  are all that the proof reads.
* That the two cycles cross exactly once on the torus is read as: exactly one primal bond modulo `qℤ²` carries both
  changes. A
  primal path and a dual path meet only at midpoints of bonds.
* Being parallel in homology is not a clause: the windings `w` in the two `IsLift` below are multiples of one unit
  vector when `h ≠ j`, by their definition. Being disjoint is the value `0` of the count.
* Strips are level sets of an integer potential of the other family (`IsStrip`). That a level set is connected,
  and lies between two successive lines, is not stated.
* The lines are quantified over. That they exist is the lifting of the simple cycles of `unit_E`, `unit_al`,
  which is not part of this file.
-/
import FinalRotors.X24

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### The two changes -/

/-- The other label compatible with `k` that differs from `ℓ` in coordinate `i` only. -/
def flipL (k ℓ : Z2) (i : Fin 2) : Z2 := Function.update ℓ i (2 * k i - 1 - ℓ i)

/-- The other current label compatible with `ℓ` that differs from `k` in coordinate `j` only. -/
def flipK (k ℓ : Z2) (j : Fin 2) : Z2 := Function.update k j (2 * ℓ j + 1 - k j)

/-- The current change `C_j`: `E` at the flipped label minus `E` at `k`. -/
noncomputable def dE {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k ℓ : Z2) (j : Fin 2) : Fin 2 → Z2 → ℝ :=
  fun a x => T.E ζ (flipK k ℓ j) a x - T.E ζ k a x

/-- The gradient change: `α` at the flipped label minus `α` at `ℓ`. Its rotation is `D_h`. -/
noncomputable def dAl {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k ℓ : Z2) (i : Fin 2) : Fin 2 → Z2 → ℝ :=
  fun a x => T.al ζ (flipL k ℓ i) a x - T.al ζ ℓ a x

/-! ### The counting clause -/

/-- On a bond carrying both changes the two agree (both equal `-2η`). Counted modulo `qℤ²`, such bonds
number one if the coordinates coincide and none otherwise. -/
def CrossCount : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ → ∀ j h : Fin 2,
    (∀ i x, dE T ζ k ℓ j i x ≠ 0 → dAl T ζ k ℓ h i x ≠ 0 → dE T ζ k ℓ j i x = dAl T ζ k ℓ h i x) ∧
    {e : Fin 2 × Z2 | e.2 ∈ fund q ∧ dE T ζ k ℓ j e.1 e.2 ≠ 0 ∧ dAl T ζ k ℓ h e.1 e.2 ≠ 0}.ncard =
      if j = h then 1 else 0

/-! ### Alternation -/

/-- `G` numbers the strips of the change `F`: a potential with integer values. -/
def IsStrip (F : Fin 2 → Z2 → ℝ) (G : Z2 → ℤ) : Prop :=
  ∀ i x, ((G (x + unitStep i) : ℝ) - G x) = F i x

/-- `L` is one lift of the cycle of winding `w` whose unit flow is `F`, oriented along the flow. The lifts are
the translates of `L` by `qℤ²`. -/
def IsLift (q : Z2) (F : Fin 2 → Z2 → ℝ) (w : Z2) (L : LatticeLine) : Prop :=
  L.p = mulG q w ∧ ∀ x d, stepVal F x d = 1 ↔ ∃ n z, x = L.X n + mulG q z ∧ d = L.D n

/-- Every level set of `G` holds exactly one translate of `L`: `G` is constant on each translate, every integer
is taken, and two translates with the same value are the same line. -/
def OnePerStrip (q : Z2) (G : Z2 → ℤ) (L : LatticeLine) : Prop :=
  (∀ z n, G (L.X n + mulG q z) = G (L.X 0 + mulG q z)) ∧
  (∀ v : ℤ, ∃ z, G (L.X 0 + mulG q z) = v) ∧
  (∀ z z', G (L.X 0 + mulG q z) = G (L.X 0 + mulG q z') → ∃ n, L.X 0 + mulG q z' = L.X n + mulG q z)

/-- For `h ≠ j`: exactly one line of `C_j` in each strip of `D_h` (vertices, potential `G`), and exactly one
line of `D_h` (dual vertices: a face is its lower left corner) in each strip of `C_j` (potential `F`). -/
def AlternateLines : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ →
    ∀ j h : Fin 2, h ≠ j →
      (∃ G, IsStrip (dAl T ζ k ℓ h) G) ∧ (∃ F, IsStrip (dualRot (dE T ζ k ℓ j)) F) ∧
      (∀ G, IsStrip (dAl T ζ k ℓ h) G → ∀ L, IsLift q (dE T ζ k ℓ j) (k - flipK k ℓ j) L →
        OnePerStrip q G L) ∧
      (∀ F, IsStrip (dualRot (dE T ζ k ℓ j)) F → ∀ M,
        IsLift q (dualRot (dAl T ζ k ℓ h)) (mulG ![0, 1] (flipL k ℓ h - ℓ)) M → OnePerStrip q F M)

/-- The crossing lemma. -/
def lemCD : Prop := CrossCount ∧ AlternateLines

end FinalRotors
