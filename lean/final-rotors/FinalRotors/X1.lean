/-
The planar observation (eta = ±1/2 with b - eta a gradient and no circuit of one sign), its two
consequences, the extension from a disk, and the last step of the final windows.
Only definitions and `def ... : Prop`; nothing is proved here.

Used as they are: from the library `AcyclicOn`, `topSite`, `topDir`, `dep`, `errField` (b of
the error field), `edges`, `inner`, `edgeOf`, and `Circuit.Loop` with its `wind`; from D2 `stepVal` and
`dualRot` (J eta, faces named by their lower left corners); from D4 `facesIn` and `IsEta`.

A `Loop` is a simple circuit run counterclockwise from its lowest leftmost site. A clockwise
circuit is a `Loop` run backwards, so a circuit that is positive clockwise is one that is negative along the loop.
-/
import FinalRotors.D4

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### The surrounding ring -/

/-- The direction of the arrow at a site of the ring around `[p, q]`: clockwise along the boundary of
`[p - 1, q + 1]`, except at the lower left corner, which points west, out of the rectangle.
The text does not say which site points out. -/
def ringDir (p q x : Z2) : Fin 4 :=
  if x = p - 1 then 2
  else if x 1 = q 1 + 1 ∧ x 0 < q 0 + 1 then 0
  else if x 0 = q 0 + 1 ∧ p 1 - 1 < x 1 then 3
  else if x 1 = p 1 - 1 ∧ p 0 - 1 < x 0 then 2
  else 1

/-- The counts `u` on `[p, q]`, continued outside by the counts `0, 1, 2, 3` whose top arrow is the
ring direction (`topDir` of `![1, 0, 3, 2] d` is `d`). Only the values on the ring are used. -/
noncomputable def ringCounts (p q : Z2) (u : Z2 → ℤ) : Z2 → ℤ :=
  fun x => if x ∈ Finset.Icc p q then u x else (![1, 0, 3, 2] : Fin 4 → ℤ) (ringDir p q x)

/-! ### The two trees and the orientation

`[P, Q]` is the rectangle with the ring and `w` its counts. Its faces are named by their lower left
corners, `Set.Icc P (Q - 1)`; every other face stands for the exterior. -/

/-- The primal edge crossed by the dual step from the face `f` in the direction `k`: the step in the
direction `k - 1` from the corner of `f` that has `f` on its right. -/
def crossEdge (f : Z2) (k : Fin 4) : Fin 2 × Z2 :=
  edgeOf (f + (![![1, 1], ![0, 1], ![0, 0], ![1, 0]] : Fin 4 → Z2) k) (k - 1)

/-- The edge carries a top arrow, from one of its ends to the other. -/
def ArrowEdge (w : Z2 → ℤ) (e : Fin 2 × Z2) : Prop :=
  topSite w e.2 = e.2 + unitStep e.1 ∨ topSite w (e.2 + unitStep e.1) = e.2

/-- The dual tree to the exterior: `par f` is the dual step from the face `f` to its parent. It crosses
no arrow, the parents of every face lead outside, and every edge of `[P, Q]` without an arrow is crossed
from one of its faces. -/
def DualTree (P Q : Z2) (w : Z2 → ℤ) (par : Z2 → Fin 4) : Prop :=
  (∀ f ∈ Set.Icc P (Q - 1), ¬ArrowEdge w (crossEdge f (par f))) ∧
  (∀ f ∈ Set.Icc P (Q - 1), ∃ n : ℕ, (fun g => g + step (par g))^[n] f ∉ Set.Icc P (Q - 1)) ∧
  (∀ e ∈ edges P Q, ¬ArrowEdge w e → ∃ f ∈ Set.Icc P (Q - 1), crossEdge f (par f) = e)

/-- `eta` is `±1/2`, equal to `1/2` along every arrow, and `J eta` is `1/2` from every face to its parent
(the child face is on the right of the positive direction of the edge crossed). -/
def Oriented (P Q : Z2) (w : Z2 → ℤ) (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ) : Prop :=
  (∀ e ∈ edges P Q, |η e.1 e.2| = 1 / 2) ∧
  (∀ x ∈ Set.Icc P Q, topSite w x ∈ Set.Icc P Q → stepVal η x (topDir (w x)) = 1 / 2) ∧
  (∀ f ∈ Set.Icc P (Q - 1), stepVal (dualRot η) f (par f) = 1 / 2)

/-! ### The planar observation -/

/-- With the ring the arrows form a tree with one exit, at the lower left corner, the
complement is a dual tree, and `eta` is oriented by the two. -/
def ring_trees : Prop :=
  ∀ (p q : Z2) (u : Z2 → ℤ), p ≤ q → AcyclicOn u (Set.Icc p q) →
    AcyclicOn (ringCounts p q u) (Set.Icc (p - 1) (q + 1)) ∧
    (∀ x ∈ Set.Icc (p - 1) (q + 1), topSite (ringCounts p q u) x ∈ Set.Icc (p - 1) (q + 1) ↔ x ≠ p - 1) ∧
    ∃ (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ), DualTree (p - 1) (q + 1) (ringCounts p q u) par ∧
      Oriented (p - 1) (q + 1) (ringCounts p q u) par η

/-- No counterclockwise circuit of `eta`: the dual tree could not leave it. -/
def eta_no_ccw : Prop :=
  ∀ (P Q : Z2) (w : Z2 → ℤ) (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ), DualTree P Q w par → Oriented P Q w par η →
    ¬∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ Set.Icc P Q) ∧ ∀ k, 0 < stepVal η (l.x k) (l.d k)

/-- No clockwise dual circuit of `J eta`: the primal tree could not leave it. -/
def eta_no_cw : Prop :=
  ∀ (P Q : Z2) (w : Z2 → ℤ) (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ), AcyclicOn w (Set.Icc P Q) →
    Oriented P Q w par η →
      ¬∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ Set.Icc P (Q - 1)) ∧ ∀ k, stepVal (dualRot η) (l.x k) (l.d k) < 0

/-- `b - eta` is the gradient of a function bounded by an absolute constant on the ring
and on the rim of `[p, q]`. It contains the equality of the curls. -/
def eta_potential : Prop :=
  ∃ C : ℝ, ∀ (p q : Z2) (u : Z2 → ℤ), p ≤ q → AcyclicOn u (Set.Icc p q) →
    ∀ (par : Z2 → Fin 4) (η : Fin 2 → Z2 → ℝ), DualTree (p - 1) (q + 1) (ringCounts p q u) par →
      Oriented (p - 1) (q + 1) (ringCounts p q u) par η →
        ∃ g : Z2 → ℝ,
          (∀ e ∈ edges (p - 1) (q + 1),
            errField (ringCounts p q u) e.1 e.2 = η e.1 e.2 + (g (e.2 + unitStep e.1) - g e.2)) ∧
          ∀ x ∈ Set.Icc (p - 1) (q + 1) \ inner p q, |g x| ≤ C

/-- The observation as the later steps use it: on `[p, q]` it is `IsEta` of D4; the ring and
the bound of the potential on the rim are kept for the translation test. That it also holds on
all of Z² by exhaustion is not stated: every circuit lies in a rectangle. -/
def planarObservation : Prop :=
  ∃ C : ℝ, ∀ (p q : Z2) (u : Z2 → ℤ), p ≤ q → AcyclicOn u (Set.Icc p q) →
    ∃ (η : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ), IsEta u (Set.Icc p q) η ∧
      (∀ e ∈ edges (p - 1) (q + 1), |η e.1 e.2| = 1 / 2 ∧
        errField (ringCounts p q u) e.1 e.2 = η e.1 e.2 + (g (e.2 + unitStep e.1) - g e.2)) ∧
      ∀ x ∈ Set.Icc (p - 1) (q + 1) \ inner p q, |g x| ≤ C

/-! ### The two consequences -/

/-- `b` differs by a gradient, inside `B`, from a field `±1/2` without a counterclockwise circuit.
`IsEta u B eta` gives this for `errField u` on `B`, and for `-(dualRot eta)` on `facesIn B`. -/
def HalfField (B : Set Z2) (b : Fin 2 → Z2 → ℝ) : Prop :=
  ∃ (η : Fin 2 → Z2 → ℝ) (g : Z2 → ℝ),
    (∀ i x, x ∈ B → x + unitStep i ∈ B → |η i x| = 1 / 2) ∧
    (∀ i x, x ∈ B → x + unitStep i ∈ B → b i x = η i x + (g (x + unitStep i) - g x)) ∧
    ¬∃ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ B) ∧ ∀ k, 0 < stepVal η (l.x k) (l.d k)

/-- At most half the length, with a saving of one counterclockwise. The lower bound is the
bound for the same circuit run clockwise. -/
def half_circulation : Prop :=
  ∀ (B : Set Z2) (b : Fin 2 → Z2 → ℝ), HalfField B b →
    ∀ (n : ℕ) [NeZero n] (l : Loop n), (∀ k, l.x k ∈ B) →
      -((n : ℝ) / 2) ≤ ∑ k, stepVal b (l.x k) (l.d k) ∧ ∑ k, stepVal b (l.x k) (l.d k) ≤ (n : ℝ) / 2 - 1

/-- Two such fields with an integer difference: no circuit, in either sense, along which the
difference is positive. The dual statement is this one for the negatives of the dual fields. -/
def half_difference : Prop :=
  ∀ (B : Set Z2) (b b' : Fin 2 → Z2 → ℝ), HalfField B b → HalfField B b' →
    (∀ i x, x ∈ B → x + unitStep i ∈ B → ∃ z : ℤ, b i x - b' i x = z) →
      ∀ (n : ℕ) (l : Loop n), (∀ k, l.x k ∈ B) →
        (¬∀ k, 0 < stepVal (b - b') (l.x k) (l.d k)) ∧ ¬∀ k, stepVal (b - b') (l.x k) (l.d k) < 0

/-! ### From a disk to the plane -/

/-- Away from `z` along a coordinate of largest absolute value of `x - z`. -/
noncomputable def awayDir (z : ℂ) (x : Z2) : Fin 4 :=
  if |(x 1 : ℝ) - z.im| ≤ |(x 0 : ℝ) - z.re| then (if z.re ≤ (x 0 : ℝ) then 0 else 2)
  else (if z.im ≤ (x 1 : ℝ) then 1 else 3)

/-- The counts `u` in the disk, and outside it counts whose top arrow points away. -/
noncomputable def extendAway (z : ℂ) (R : ℝ) (u : Z2 → ℤ) : Z2 → ℤ :=
  fun x => if ‖toC x - z‖ ≤ R then u x else (![1, 0, 3, 2] : Fin 4 → ℤ) (awayDir z x)

/-- The extended arrows have no cycle, in the whole plane, so in every rectangle. -/
def extendAway_acyclic : Prop :=
  ∀ (u : Z2 → ℤ) (z : ℂ) (R : ℝ), AcyclicOn u {x | ‖toC x - z‖ ≤ R} → AcyclicOn (extendAway z R u) Set.univ

/-! ### The path from inside the grid -/

/-- `u`, `v` are the counts of the two systems, `dep d (v x) - dep d (u x)` is `k_d(x)`,
and the third hypothesis says that the two currents agree on the edges of `R`. `S` is a finite set of faces
whose corners lie in `R`; the edge from `x` in direction `d` lies between the faces `face x d` and
`face x (d - 1)`. If `k` has the value `c` on every edge that separates `S` from its complement, then
`v = u + 4c` at every vertex whose four faces are in `S`: the top arrows agree and `D` is `0` or `4`.

The text has four lines of the two periodic families around the square; `S` is the set of
faces they enclose. That the lines enclose a finite set of faces is owed by the steps that say the lines
surround the square. -/
def eq_of_faces : Prop :=
  ∀ (u v : Z2 → ℤ) (R : Set Z2) (c : ℤ) (S : Finset Z2),
    (∀ x q, Loop.face x q ∈ S → x ∈ R) →
    (∀ x ∈ R, u x ≤ v x ∧ v x ≤ u x + 4) →
    (∀ x ∈ R, ∀ d : Fin 4, x + step d ∈ R →
      dep d (v x) - dep d (u x) = dep (d + 2) (v (x + step d)) - dep (d + 2) (u (x + step d))) →
    AcyclicOn u R → AcyclicOn v R →
    (∀ x ∈ R, ∀ d : Fin 4, x + step d ∈ R → ¬ (Loop.face x d ∈ S ↔ Loop.face x (d - 1) ∈ S) →
      dep d (v x) - dep d (u x) = c) →
    ∀ y, (∀ q, Loop.face y q ∈ S) → v y = u y + 4 * c

end FinalRotors
