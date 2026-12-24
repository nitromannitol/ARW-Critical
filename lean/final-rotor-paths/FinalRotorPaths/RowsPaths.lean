/-
Four steps of the proof that the exceptions are joined to the boundary: the two flows. Definitions and `def ... : Prop`
only.

`u` is the list of departure counts, `v(x) = (u + a)(i x)` is `FinalRotors.rotCount`, `T(x)` is
`AlignedRotor.topDir (u x)` and `T'(x)` is `topDir (v x)`, `D = v - u`, `N_d(m)` is `AlignedRotor.dep d m`, and the
directions are numbered 0 east, 1 north, 2 west, 3 south (`AlignedRotor.step`), so a clockwise turn is `d - 1`.
The face with lower left corner `f` has the number `f`; `Circuit.Loop.face x q` is the face at `x` between the
directions `q` and `q + 1`. The face on the right of the step `d` from `x` is `Loop.face x (d - 1)`.

`F(x, d)` has the values -1, 0, 1 and divergence `a(x) - a(J (x - e₁))`: that is `FinalRotors.diffCurrent`, which is
proved (`diffCurrent_holds`). It is not stated again.
-/
import FinalRotors.D0

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### The first flow -/

/-- `k_d(x) = N_d(v(x)) - N_d(u(x))` -/
noncomputable def rotK (A : Set Z2) (u : Z2 → ℕ) (x : Z2) (d : Fin 4) : ℤ :=
  dep d (rotCount A u x) - dep d (u x)

/-- `F(x, d) = k_d(x) - k_{-d}(x + d)` the difference of the two currents along the step `d` from `x`. -/
noncomputable def diffF (A : Set Z2) (u : Z2 → ℕ) (x : Z2) (d : Fin 4) : ℤ :=
  rotK A u x d - rotK A u (x + step d) (d + 2)

/-- The four `k_d(x)` are the indicators of the clockwise interval of length `D(x) = v(x) - u(x)` which
starts just after `T(x)`. The position of `d` in the clockwise order after `T(x)` is `(T(x) - d - 1)`, a number from
0 to 3. That `0 ≤ D ≤ 4` is `rotCount_bounds_holds`. -/
def kInterval : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    ∀ (x : Z2) (d : Fin 4),
      rotK A u x d = if (topDir (u x) - d - 1 : Fin 4).val < rotCount A u x - u x then 1 else 0

/-- **P1.** The interval rule, and the source is exceptional (so that there is a path from 0). -/
def rowP1 : Prop := kInterval ∧ originExceptional

/-! ### The second flow -/

/-- The second flow on the edge from the vertex `x` to the centre of the face `Loop.face x q`, counted from the vertex to
the centre: the unit arrow to the right face of `T(x)` minus the one for `T'(x)`. Here `u` and `w` are the two lists of
counts, `T` the top arrows of `u` and `T'` those of `w`. -/
def secondArrow (u w : Z2 → ℤ) (x : Z2) (q : Fin 4) : ℤ :=
  (if topDir (u x) - 1 = q then 1 else 0) - (if topDir (w x) - 1 = q then 1 else 0)

/-- The corner `x` of the face `f` with `Loop.face x q = f`: lower left, lower right, upper right, upper left. -/
def faceCorner (f : Z2) (q : Fin 4) : Z2 := f + (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) q

/-- **P3.** At every vertex the second flow is `k_q - k_{q+1}`. At every face its inflow is the counterclockwise sum of
`F` round the face (from the corner `faceCorner f q` the next side goes in the direction `q`): the divergence is
`- curl F`. A site that has fired is exceptional exactly when `T ≠ T'`, and then `secondArrow` is one
arrow out and one arrow in; otherwise it vanishes there. -/
def rowP3 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ (x : Z2) (q : Fin 4),
      secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) x q = rotK A u x q - rotK A u x (q + 1)) ∧
    (∀ f : Z2,
      ∑ q : Fin 4, secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) (faceCorner f q) q
        = ∑ q : Fin 4, diffF A u (faceCorner f q) q) ∧
    ∀ x : Z2, 0 < u x → (x ∈ exceptionalSet A u ↔ topDir (u x) ≠ topDir (rotCount A u x))

/-! ### No circuit of the second flow

The graph of vertices and face centres, turned by 45 degrees and rescaled, is the square lattice again: the vertex `x`
goes to `diagVertex x` (the sites of even coordinate sum) and the centre of `Loop.face x q` to `diagVertex x + step q`
(odd sum). A simple counterclockwise circuit of the graph is then a `Circuit.Loop`. -/

/-- The place of the vertex `x` in the turned lattice. -/
def diagVertex (x : Z2) : Z2 := ![x 0 + x 1, x 1 - x 0]

/-- `y` lies in its row between `a` and `b`. -/
def RowBetween (a y b : Z2) : Prop := a 1 = y 1 ∧ b 1 = y 1 ∧ a 0 ≤ y 0 ∧ y 0 ≤ b 0

/-- The circuit `l` of the turned lattice runs with the second flow of `u` and `w`: it leaves every vertex `x` on it,
where `T ≠ T'`, towards the right face of `T(x)`, and it enters every vertex `y` from the right face of `T'(y)`. -/
def IsSecondCircuit (u w : Z2 → ℤ) {m : ℕ} (l : Loop m) : Prop :=
  (∀ (k : ZMod m) (x : Z2), l.x k = diagVertex x → topDir (u x) ≠ topDir (w x) ∧ l.d k = topDir (u x) - 1) ∧
  ∀ (k : ZMod m) (y : Z2), l.x (k + 1) = diagVertex y → l.d k = topDir (w y) + 1

/-- **P4.** For a counterclockwise circuit of the second flow there is a finite set of sites that the top arrows `T` do
not leave, each of them in its row between two vertices of the circuit: the vertices inside or on it. The proof turns by
45 degrees at each vertex and uses that a nearest neighbour step cannot cross the circuit. No property of `u` and `w` is
used. A clockwise circuit is a counterclockwise circuit of the second flow of `w` and `u`. -/
def rowP4 : Prop :=
  ∀ (u w : Z2 → ℤ) (m : ℕ) (l : Loop m), IsSecondCircuit u w l →
    ∃ V : Set Z2, V.Finite ∧ V.Nonempty ∧ (∀ y ∈ V, topSite u y ∈ V) ∧
      ∀ y ∈ V, ∃ a b : Z2, diagVertex a ∈ Set.range l.x ∧ diagVertex b ∈ Set.range l.x ∧ RowBetween a y b

/-- One step of the second flow from the vertex `x` to the vertex `y`, through the face that is on the right of `T(x)`
and on the right of `T'(y)`. -/
def SecondStep (u w : Z2 → ℤ) (x y : Z2) : Prop :=
  topDir (u x) ≠ topDir (w x) ∧ topDir (u y) ≠ topDir (w y) ∧
    Loop.face x (topDir (u x) - 1) = Loop.face y (topDir (w y) - 1)

/-- **P5.** The second flow has no directed circuit through vertices of `B`, if both fields of top arrows are acyclic on
a set `S` which contains every site lying in its row between two sites of `B`. Below `B` is the set of sites with all
four neighbours in the aggregate and `S` the set of fired sites, whose rows are intervals. -/
def rowP5 : Prop :=
  ∀ (u w : Z2 → ℤ) (B S : Set Z2), (∀ a ∈ B, ∀ b ∈ B, ∀ y, RowBetween a y b → y ∈ S) →
    AcyclicOn u S → AcyclicOn w S →
      ∀ x, ¬ Relation.TransGen (fun a b => a ∈ B ∧ b ∈ B ∧ SecondStep u w a b) x x

end FinalRotors
