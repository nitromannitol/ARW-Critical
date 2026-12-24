import FinalRotorPathsAudit.Vocabulary.Growth

/-!
# The final rotors, the two flows, and the statement

The definitions of the libraries, restated under their names.

`finalRotor v x` is the unit vector that the rotor of `x` points to after `v x` departures from `x`: north if there was
none, and otherwise the step of the last one. `exceptionalSet A v` is the set of occupied sites `x` at which the rotor of
`i x` is not the rotor of `x` turned a quarter turn counterclockwise. `rotCount A u x` is the number of departures from
`i x`, plus one if `i x` is occupied. `diffF` is the first flow and `SecondStep` is one step of the second flow.
-/

namespace LaplacianGrowth

/-- There is an edge from `v` to `w`. -/
def Digraph.Adj {V : Type*} (G : Digraph V) (v w : V) : Prop := ∃ i, G.head v i = w

end LaplacianGrowth

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-- At every site the departures go east, south, west, north, and again: indices 0, 3, 2, 1 of `zd 2`, period four,
the same at every site. In terms of rotors: all point north at first, and a rotor turns clockwise by one before it is used. -/
def alignedStack : Stacks (zd 2) := fun _ j =>
  (![0, 3, 2, 1] : Fin 4 → Fin 4) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The sites of the lattice. -/
abbrev Z2 := Fin 2 → ℤ

/-- The four unit steps in the numbering of `zd 2`: 0 east, 1 north, 2 west, 3 south. -/
def step (d : Fin 4) : Z2 := (![![1, 0], ![0, 1], ![-1, 0], ![0, -1]] : Fin 4 → Z2) d

/-- Departures in direction `d` among the first `m` (signed): `q + [s ≥ i(d)]` for `m = 4 q + s`, `0 ≤ s < 4`, with the
order `i = 1, 2, 3, 4` of east, south, west, north. The quotient is the floor. -/
def dep (d : Fin 4) (m : ℤ) : ℤ := (m + (![3, 0, 1, 2] : Fin 4 → ℤ) d) / 4

/-- The direction of the last departure at count `m`: north, east, south, west for `m ≡ 0, 1, 2, 3 (mod 4)`. -/
def topDir (m : ℤ) : Fin 4 := (![1, 0, 3, 2] : Fin 4 → Fin 4) ⟨(m % 4).toNat, by omega⟩

end AlignedRotor

namespace AlignedRotor.Circuit.Loop

open AlignedRotor

/-- The face with corner index `q` at the vertex `v`, named by its lower left corner. -/
def face (v : Z2) (q : Fin 4) : Z2 := v - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) q

end AlignedRotor.Circuit.Loop

namespace FinalRotors

open LaplacianGrowth
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-- Multiplication by `i` on the lattice: `(a, b) ↦ (-b, a)` (`J z = i z`). -/
def mulI (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![-(x 1), x 0]

/-- The final rotor `ρ_n(x)` as a unit vector, read from the departure counts `v`: the step of the last departure from
`x`, and north if there was none. The departure number `k`, counted from `0`, takes the step
`alignedStack x k`, and the stacks have period four, so the last one is `alignedStack x (v x + 3)`; for `v x = 0` this
is the step north, the starting rotor (`finalRotorCheck`). -/
def finalRotor (v : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (zd 2).head x (alignedStack x (v x + 3)) - x

/-- `X_n = {x ∈ A_n : ρ_n(i x) ≠ i ρ_n(x)}`. A site `i x` outside `A` has made no departure, so its rotor
points north. -/
def exceptionalSet (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ) : Set (Fin 2 → ℤ) :=
  {x | x ∈ A ∧ finalRotor v (mulI x) ≠ mulI (finalRotor v x)}

/-- `v(x) = (u + a)(i x)` with `a` the indicator of the aggregate. -/
noncomputable def rotCount (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ) : ℕ :=
  u (mulI x) + A.indicator 1 (mulI x)

/-- Two sites at distance at most `√2`: each coordinate differs by at most one. The two sites may be equal. -/
def KingStep (x y : Fin 2 → ℤ) : Prop := ∀ i, |y i - x i| ≤ 1

/-- `x` is joined inside `X` to the target `T`: a finite sequence starts at `x`, each further site is in `X` and a
`KingStep` from the one before, and its last site is in `T`. The sequence may consist of `x` alone. -/
def JoinedTo (X T : Set (Fin 2 → ℤ)) (x : Fin 2 → ℤ) : Prop :=
  ∃ y ∈ T, Relation.ReflTransGen (fun p q => q ∈ X ∧ KingStep p q) x y

/-- The sites of `A` with a nearest neighbour outside `A`. -/
def nearestBoundary (A : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) := {x | x ∈ A ∧ ∃ z ∉ A, (zd 2).Adj x z}

/-- For every `n` every `x ∈ X_n` is joined inside `X_n` to a site of the aggregate with a nearest neighbour outside it.
The steps are those of length at most `√2`; only the last condition uses nearest neighbours. -/
def finalRotorBoundaryPaths : Prop :=
  ∀ n : ℕ,
    (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x ∈ exceptionalSet A v, JoinedTo (exceptionalSet A v) (nearestBoundary A) x

/-- `I_n`: the sites of `A` with all four neighbours in `A`. -/
def inner4 (A : Set Z2) : Set Z2 := {x | x ∈ A ∧ ∀ d, x + step d ∈ A}

/-- `k_d(x) = N_d(v(x)) - N_d(u(x))` -/
noncomputable def rotK (A : Set Z2) (u : Z2 → ℕ) (x : Z2) (d : Fin 4) : ℤ :=
  dep d (rotCount A u x) - dep d (u x)

/-- `F(x, d) = k_d(x) - k_{-d}(x + d)` the difference of the two currents along the step `d` from `x`. -/
noncomputable def diffF (A : Set Z2) (u : Z2 → ℕ) (x : Z2) (d : Fin 4) : ℤ :=
  rotK A u x d - rotK A u (x + step d) (d + 2)

/-- The corner `x` of the face `f` with `Loop.face x q = f`: lower left, lower right, upper right, upper left. -/
def faceCorner (f : Z2) (q : Fin 4) : Z2 := f + (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) q

/-- One step of the second flow from the vertex `x` to the vertex `y`, through the face that is on the right of `T(x)`
and on the right of `T'(y)`. -/
def SecondStep (u w : Z2 → ℤ) (x y : Z2) : Prop :=
  topDir (u x) ≠ topDir (w x) ∧ topDir (u y) ≠ topDir (w y) ∧
    Loop.face x (topDir (u x) - 1) = Loop.face y (topDir (w y) - 1)

/-- The face from which the second flow enters `x`: the face on the right of `T'(x)`. -/
noncomputable def entryFace (A : Set Z2) (u : Z2 → ℕ) (x : Z2) : Z2 :=
  Loop.face x (topDir (rotCount A u x) - 1)

/-- `c` is one of the four corners of the face `f`. -/
def IsCorner (f c : Z2) : Prop := ∃ q : Fin 4, c = faceCorner f q

/-- One step backwards along the second flow, from `x` to an interior exception `y`: the second flow runs from `y`
through the face `entryFace A u x` to `x`. -/
def SecondBack (A : Set Z2) (u : Z2 → ℕ) (x y : Z2) : Prop :=
  y ∈ inner4 A ∧ y ∈ exceptionalSet A u ∧
    SecondStep (fun z => (u z : ℤ)) (fun z => (rotCount A u z : ℤ)) y x

/-- One step with the first flow, from a site of `I_n` to a nearest neighbour which is exceptional. A path of such steps
stops when it leaves `I_n`. -/
def FirstForward (A : Set Z2) (u : Z2 → ℕ) (a b : Z2) : Prop :=
  a ∈ inner4 A ∧ b ∈ exceptionalSet A u ∧ ∃ d : Fin 4, b = a + step d ∧ 0 < diffF A u a d

/-- The same against the first flow. By `rowL1` the condition says that `F` is positive from `b` to `a`. -/
def FirstBackward (A : Set Z2) (u : Z2 → ℕ) (a b : Z2) : Prop :=
  a ∈ inner4 A ∧ b ∈ exceptionalSet A u ∧ ∃ d : Fin 4, b = a + step d ∧ diffF A u a d < 0

/-- From `c` the first flow leads to the boundary, both forwards and backwards; no path changes its direction. -/
def FirstFlowToBoundary (A : Set Z2) (u : Z2 → ℕ) (c : Z2) : Prop :=
  (∃ b ∈ nearestBoundary A, Relation.ReflTransGen (FirstForward A u) c b) ∧
    ∃ b ∈ nearestBoundary A, Relation.ReflTransGen (FirstBackward A u) c b

/-- The path of the third sentence. The second flow is followed backwards from `x` through interior exceptions to `y`,
perhaps with no step. The face from which the second flow enters `y` has an exceptional corner `c`, which may be `y`.
Either `c` is on the boundary: this is the final step between corners of a face, and there is no switch. Or `c` is in
`I_n` and the first flow leads from `c` to the boundary: this is the one switch. All sites of the path are in `X`. -/
def FlowsToBoundary (A : Set Z2) (u : Z2 → ℕ) (x : Z2) : Prop :=
  ∃ y, Relation.ReflTransGen (SecondBack A u) x y ∧
    ∃ c ∈ exceptionalSet A u, IsCorner (entryFace A u y) c ∧
      (c ∈ nearestBoundary A ∨ (c ∈ inner4 A ∧ FirstFlowToBoundary A u c))

/-- **Proposition `prop:cardinal`**, for every `n`. Second sentence: `finalRotorBoundaryPaths`, which also says that the
aggregate exists. First sentence: every site of `I_n` has fired. Third sentence: from every exception in `I_n` the two
flows lead to the boundary, with at most one switch. -/
def finalRotorCardinal : Prop :=
  finalRotorBoundaryPaths ∧
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x ∈ inner4 A, 0 < u x) ∧
    ∀ x ∈ inner4 A, x ∈ exceptionalSet A u → FlowsToBoundary A u x

end FinalRotors
