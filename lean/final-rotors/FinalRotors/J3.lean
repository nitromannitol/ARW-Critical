/-
Symmetry in final rotors, o(n): the placement of the disk boundaries.
Statements only, `def ... : Prop`; nothing is proved here. The route is that of the text: the sides are the two
lines of `D_h` next to the chosen lift of `C`, each cut is a stretch of a line of `D_j` from its last meeting with
one side before it crosses `C` to its first meeting with the other side after, the second cut is a translate of
the first, and the four stretches are one circuit.

`C` is the current change in coordinate `j` (one lift `L`, translated by `qz`), `h` the other coordinate. `F` and
`G` are integer potentials of the gradient changes `dAl` in coordinates `j` and `h`. A line of `D_i` is a path of
faces (a face is its lower left corner); it is the set of bonds across which the potential steps from `m` to `m+1`.

The statements and what they take:
  `unitArc`        `unit_E`
  `stripExists`    `al0_grad`, `half`, the bound for `P_ell`
  `crossOnce`      `unitArc`, `stripExists`, `half`
  `levelLines`     `cycleLine`, `unit_al`, `stripExists`
  `meeting`        `lineSides`, `linesMeet`, `crossOnce`, `levelLines`
  `ringJoin`       nothing
  `ringLoop`       nothing
  `lineInOut`      `disk_crossed`
  `boxBounds`      `stripExists`
  `oneDisk`        all of the above
  `placement`      `unitArc`, `stripExists`, `oneDisk`

`oneDisk` and `placement` take the potential bound (through the strips) and the diameter of one period
(the uniform bounds), `CycleBound` (`UniformRefs.cycle_al`, `FieldBounds.cycle_al`).
-/
import FinalRotors.X8

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### Strip numbers -/

/-- The coordinates of `x / q`. -/
noncomputable def xi (q x : Z2) (i : Fin 2) : ℝ := if i = 0 then (toC x / toC q).re else (toC x / toC q).im

/-- The bound of the uniform bounds for the potentials (`UniformRefs.pot`, `FieldBounds.pot`). -/
def PotBound (C : ℝ) {q m : Z2} (T : TorusFields q m) : Prop :=
  ∀ ℓ j P P', IsPot q (T.al0 ℓ) P → IsPot q (T.al0 (ℓ + unitStep j)) P' → ∀ x, |P' x - P x| ≤ C

/-- `Ct = E₁ - E₀` for `E₀ = E_k`, `E₁ = E_{k'}`, and `L` is one lift of its circuit, oriented along the flow.
The lifts are the translates of `L` by `qℤ²`. -/
structure IsUnitArc {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k ℓ : Z2) (j : Fin 2)
    (Ct : Fin 2 → Z2 → ℤ) (L : LatticeLine) : Prop where
  eq : ∀ i x, (Ct i x : ℝ) = T.E ζ (flipK k ℓ j) i x - T.E ζ k i x
  sol : ∀ x, ∑ d : Fin 4, flowZ Ct x d = 0
  unit : ∀ i x, Ct i x = 0 ∨ Ct i x = 1 ∨ Ct i x = -1
  period : L.p = mulG q (k - flipK k ℓ j)
  flow : ∀ x d, flowZ Ct x d = 1 ↔ ∃ n z, x = L.X n + mulG q z ∧ d = L.D n
  /-- `len` is the length of the circuit on the torus: the circuit is simple. -/
  simple : ∀ n n' z, L.X n' = L.X n + mulG q z → ∃ t : ℤ, n' = n + t * L.len

/-- From `unit_E`, reversed when the flipped label is `k - e_j`. -/
def unitArc : Prop :=
  ∀ (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ → ∀ j : Fin 2,
    ∃ (Ct : Fin 2 → Z2 → ℤ) (L : LatticeLine), IsUnitArc T ζ k ℓ j Ct L

/-- A strip number of the dual change `i`, with its period and its size. -/
structure IsStripOf (C : ℝ) {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k ℓ : Z2) (i : Fin 2) (G : Z2 → ℤ) : Prop where
  grad : IsStrip (dAl T ζ k ℓ i) G
  quasi : ∀ x z, G (x + mulG q z) = G x + (flipL k ℓ i i - ℓ i) * z i
  size : ∀ x y, |((G x - G y : ℤ) : ℝ) - ((flipL k ℓ i i - ℓ i : ℤ) : ℝ) * (xi q x i - xi q y i)| ≤ 2 * C

/-- The differences of `dAl` are `-1, 0, 1` by `half`; the size is the potential bound and the linear part. -/
def stripExists : Prop :=
  ∀ (C : ℝ) (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → PotBound C T →
    ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ → ∀ i : Fin 2, ∃ G : Z2 → ℤ, IsStripOf C T ζ k ℓ i G

/-- The crossing lemma in the form used here. `F` belongs to the gradient change of the same coordinate (the
transverse line), `G` to the other (the sides). On bonds carrying both changes the two agree (first
clause of `CrossCount`); summed over a period, their product gives `1` when the coordinates coincide and `0`
otherwise (here the two sums are read off the quasi-periodicity of `F` and `G`). -/
def crossOnce : Prop :=
  ∀ (C : ℝ) (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ →
    ∀ (j h : Fin 2), h ≠ j → ∀ (Ct : Fin 2 → Z2 → ℤ) (L : LatticeLine), IsUnitArc T ζ k ℓ j Ct L →
    ∀ F G : Z2 → ℤ, IsStripOf C T ζ k ℓ j F → IsStripOf C T ζ k ℓ h G →
      (∀ z n, F (L.X (n + 1) + mulG q z) = F (L.X n + mulG q z) ∨
        F (L.X (n + 1) + mulG q z) = F (L.X n + mulG q z) + 1) ∧
      (∀ n, F (L.X (n + L.len)) = F (L.X n) + 1) ∧
      (∀ z n, G (L.X n + mulG q z) = G (L.X 0 + mulG q z)) ∧
      (∀ z z' n n', G (L.X n + mulG q z) = G (L.X n' + mulG q z') →
        ∃ n'', L.X n' + mulG q z' = L.X n'' + mulG q z)

/-! ### The sides and the cuts as lines on faces -/

/-- The bound of the uniform bounds for one period of the cycles of `alpha` (`UniformRefs.cycle_al`). -/
def CycleBound (C : ℝ) {q m : Z2} (T : TorusFields q m) : Prop :=
  ∀ (ℓ : Z2) (j : Fin 2) (c : TorusCycle q (mulG ![0, 1] (unitStep j))),
    (∀ i x, dualRot (fun i x => T.al0 (ℓ + unitStep j) i x
      + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x - T.al0 ℓ i x) i x = c.flow i x) → ShortCycle C c

/-- The potential `G` steps between `m` and `m + 1` along the bond `e`. -/
def LevelEdge (G : Z2 → ℤ) (m : ℤ) (e : Z2 × Fin 2) : Prop :=
  (G e.1 = m ∧ G (e.1 + unitStep e.2) = m + 1) ∨ (G e.1 = m + 1 ∧ G (e.1 + unitStep e.2) = m)

/-- The face `f` is on the line. -/
def OnFace (S : LatticeLine) (f : Z2) : Prop := ∃ n, S.X n = f

/-- `S m` is the line between the levels `m` and `m + 1` of `G`, on faces. -/
structure IsLevels (q : Z2) (G : Z2 → ℤ) (i : Fin 2) (S : ℤ → LatticeLine) : Prop where
  edges : ∀ m f d, (S m).OnEdge f d ↔ LevelEdge G m (crossedBy f d)
  apart : ∀ m m' f, OnFace (S m) f → OnFace (S m') f → m = m'
  period : ∀ m, ∃ w : Z2, (w = unitStep (i + 1) ∨ w = -unitStep (i + 1)) ∧ (S m).p = mulG q w
  unit : ∀ x a, |G (x + unitStep a) - G x| ≤ 1

/-- Each level of a strip number is one line, a lift of the cycle of `unit_al`, with a short period. -/
def levelLines : Prop :=
  cycleLine → ∀ (C C' : ℝ) (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → CycleBound C' T →
    ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ → ∀ (i : Fin 2) (G : Z2 → ℤ), IsStripOf C T ζ k ℓ i G →
      ∃ S : ℤ → LatticeLine, IsLevels q G i S ∧
        ∀ lv n (t : ℕ), t ≤ (S lv).len → ‖toC ((S lv).X (n + t) - (S lv).X n)‖ ≤ C' * ‖toC q‖

/-! ### Last and first meeting -/

/-- The translate of a line. -/
def LatticeLine.shift (L : LatticeLine) (v : Z2) : LatticeLine :=
  { X := fun n => L.X n + v, D := L.D, len := L.len, p := L.p, pos := L.pos, p_ne := L.p_ne,
    next := fun n => by
      show L.X (n + 1) + v = L.X n + v + step (L.D n)
      rw [L.next n]; abel,
    per := fun n => by
      show L.X (n + L.len) + v = L.X n + v + L.p
      rw [L.per n]; abel,
    inj := fun _ _ h => L.inj (add_right_cancel h) }

/-- `Lz` crosses from level `a` of `F` to level `a + 1` at its step `n0`; `V` is the line of
`D_j` through that bond. The last face of `V` before the crossing that lies on a side line, and the first after,
lie on the two different lines next to the lift (levels `g - 1` and `g`, `g = G` on the lift); between them `V`
meets no side line, crosses no other bond of any lift of `C`, and stays at levels `g - 1 .. g + 1`. -/
def meeting : Prop :=
  linesMeet → lineSides → ∀ (C : ℝ) (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ →
    ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ → ∀ (j h : Fin 2), h ≠ j →
    ∀ (Ct : Fin 2 → Z2 → ℤ) (L : LatticeLine), IsUnitArc T ζ k ℓ j Ct L →
    ∀ F G : Z2 → ℤ, IsStripOf C T ζ k ℓ j F → IsStripOf C T ζ k ℓ h G →
    ∀ S U : ℤ → LatticeLine, IsLevels q G h S → IsLevels q F j U →
    ∀ (z : Z2) (n0 : ℤ),
      let Lz := L.shift (mulG q z)
      F (Lz.X (n0 + 1)) = F (Lz.X n0) + 1 →
      let g := G (Lz.X n0)
      let V := U (F (Lz.X n0))
      ∃ α β mb mf : ℤ, (mb = g - 1 ∧ mf = g ∨ mb = g ∧ mf = g - 1) ∧
        OnFace (S mb) (V.X α) ∧ OnFace (S mf) (V.X β) ∧
        (∀ t, α < t → t < β → ∀ lv, ¬ OnFace (S lv) (V.X t)) ∧
        (∃ t, α ≤ t ∧ t < β ∧ crossedBy (V.X t) (V.D t) = edgeOf (Lz.X n0) (Lz.D n0)) ∧
        (∀ t, α ≤ t → t < β → ∀ x d, flowZ Ct x d = 1 → crossedBy (V.X t) (V.D t) = edgeOf x d →
          x = Lz.X n0 ∧ d = Lz.D n0) ∧
        (∀ t, α ≤ t → t ≤ β → ∀ x s, Loop.face x s = V.X t → |G x - g| ≤ 1)

/-! ### The four stretches as one circuit -/

/-- A simple path of faces with at least one step. -/
structure FPath where
  n : ℕ
  x : ℕ → Z2
  d : ℕ → Fin 4
  pos : 0 < n
  next : ∀ t < n, x (t + 1) = x t + step (d t)
  inj : Set.InjOn x (Set.Iic n)

def FPath.faces (A : FPath) : Set Z2 := A.x '' Set.Iic A.n

/-- The bonds that the path crosses. -/
def FPath.crossed (A : FPath) : Set (Z2 × Fin 2) := (fun t => crossedBy (A.x t) (A.d t)) '' Set.Iio A.n

/-- A simple closed path of faces: a `Loop` without its starting point and orientation. -/
structure FaceRing (m : ℕ) where
  three : 3 ≤ m
  x : ZMod m → Z2
  d : ZMod m → Fin 4
  inj : Function.Injective x
  next : ∀ i, x (i + 1) = x i + step (d i)

def FaceRing.crossed {m : ℕ} (R : FaceRing m) : Set (Z2 × Fin 2) := Set.range fun i => crossedBy (R.x i) (R.d i)

def loopCrossed {m : ℕ} (Γ : Loop m) : Set (Z2 × Fin 2) := Set.range fun i => crossedBy (Γ.x i) (Γ.d i)

/-- As `DiskData.inside`. -/
def loopInside {m : ℕ} [NeZero m] (Γ : Loop m) : Set Z2 := {v | Γ.wind (v - unitStep 0 - unitStep 1) = 1}

/-- Four paths, each ending where the next begins and otherwise disjoint, are one closed path. -/
def ringJoin : Prop :=
  ∀ A B C D : FPath, A.x A.n = B.x 0 → B.x B.n = C.x 0 → C.x C.n = D.x 0 → D.x D.n = A.x 0 →
    Disjoint A.faces C.faces → Disjoint B.faces D.faces →
    A.faces ∩ B.faces ⊆ {B.x 0} → B.faces ∩ C.faces ⊆ {C.x 0} →
    C.faces ∩ D.faces ⊆ {D.x 0} → D.faces ∩ A.faces ⊆ {A.x 0} →
    ∃ (m : ℕ) (R : FaceRing m), R.crossed = A.crossed ∪ B.crossed ∪ C.crossed ∪ D.crossed ∧
      Set.range R.x ⊆ A.faces ∪ B.faces ∪ C.faces ∪ D.faces

/-- Start a closed path at its lowest, leftmost face and turn it counterclockwise. -/
def ringLoop : Prop :=
  ∀ (n : ℕ) (R : FaceRing n), ∃ (m : ℕ) (_ : NeZero m) (Γ : Loop m),
    loopCrossed Γ = R.crossed ∧ Set.range Γ.x ⊆ Set.range R.x

/-- The circuit meets `C` just once. A lift that the circuit does not cross is outside; one that it
crosses at two bonds is inside exactly between them. -/
def lineInOut : Prop :=
  disk_crossed → ∀ (m : ℕ) [NeZero m] (Γ : Loop m) (L : LatticeLine),
    ((∀ n, edgeOf (L.X n) (L.D n) ∉ loopCrossed Γ) → ∀ n, L.X n ∉ loopInside Γ) ∧
    (∀ n1 n2 : ℤ, n1 < n2 → (∀ n, edgeOf (L.X n) (L.D n) ∈ loopCrossed Γ ↔ n = n1 ∨ n = n2) →
      ∀ n, L.X n ∈ loopInside Γ ↔ n1 < n ∧ n ≤ n2)

/-- The cuts stay near their crossing; a stretch of a side line over `c` periods stays within
`|c p|` and the diameter of one period. -/
def boxBounds : Prop :=
  (∀ (C : ℝ) (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → ∀ (ζ : ℂ) (k ℓ : Z2) (j h : Fin 2), h ≠ j →
    ∀ F G : Z2 → ℤ, IsStripOf C T ζ k ℓ j F → IsStripOf C T ζ k ℓ h G → ∀ (a g : ℤ) (x y : Z2),
      (F x = a ∨ F x = a + 1) → (F y = a ∨ F y = a + 1) → |G x - g| ≤ 1 → |G y - g| ≤ 1 →
      ‖toC (x - y)‖ ≤ (4 * C + 4) * ‖toC q‖) ∧
  (∀ (S : LatticeLine) (B : ℝ), (∀ n (t : ℕ), t ≤ S.len → ‖toC (S.X (n + t) - S.X n)‖ ≤ B) →
    ∀ s c t : ℤ, min s (s + c * S.len) ≤ t → t ≤ max s (s + c * S.len) →
      ‖toC (S.X t - S.X s)‖ ≤ ‖toC (c • S.p)‖ + B)

/-! ### The disks -/

/-- The geometric part of `DiskData`. -/
structure Placed where
  p : Z2
  q : Z2
  m : ℕ
  [nz : NeZero m]
  Γ : Loop m
  n : ℕ
  c : ℕ → Z2
  d : ℕ → Fin 4

attribute [instance] Placed.nz

/-- `DiskData` with this geometry and zero fields; `inside`, `meets`, `crossed` and `C` do not see the fields. -/
def Placed.data (P : Placed) : DiskData :=
  { p := P.p, q := P.q, m := P.m, Γ := P.Γ, n := P.n, c := P.c, d := P.d,
    A := 0, Ct := 0, η0 := 0, η1 := 0, d0 := 0, d1 := 0 }

/-- The clauses of `DiskData.Good` about the geometry and `Ct`. -/
structure Placed.Geom (P : Placed) (Ct : Fin 2 → Z2 → ℤ) : Prop where
  two : 2 ≤ P.n
  next : ∀ j < P.n, P.c (j + 1) = P.c j + step (P.d j)
  inj : Set.InjOn P.c (Set.Iic P.n)
  box : ∀ k, P.Γ.x k ∈ Set.Icc P.p (P.q - unitStep 0 - unitStep 1)
  ends : P.c 0 ∉ P.data.inside ∧ P.c P.n ∉ P.data.inside ∧ ∀ j, 0 < j → j < P.n → P.c j ∈ P.data.inside
  cut : edgeOf (P.c 0) (P.d 0) ∈ P.data.crossed ∧ edgeOf (P.c (P.n - 1)) (P.d (P.n - 1)) ∈ P.data.crossed
  ctEq : ∀ e, P.data.meets e → Ct e.2 e.1 = P.data.C e.2 e.1

/-- One lift `L + qz` of `C` and a stretch `a <= F <= b` of it give one disk: the stretch is interior to the
boundary arc, every edge of the boundary is one where `F` or `G` steps, and the box is at most `b - a + K` periods
about any point of the stretch. -/
def oneDisk : Prop :=
  ∀ C C' : ℝ, 0 ≤ C → 0 ≤ C' → ∃ K : ℝ, ∀ (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ → CycleBound C' T →
    ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ →
    ∀ (j h : Fin 2), h ≠ j → ∀ (Ct : Fin 2 → Z2 → ℤ) (L : LatticeLine), IsUnitArc T ζ k ℓ j Ct L →
    ∀ F G : Z2 → ℤ, IsStripOf C T ζ k ℓ j F → IsStripOf C T ζ k ℓ h G →
    ∀ (z : Z2) (a b : ℤ), a ≤ b →
      ∃ P : Placed, P.Geom Ct ∧
        (∀ n, a ≤ F (L.X n + mulG q z) → F (L.X n + mulG q z) ≤ b →
          ∃ t, 0 < t ∧ t < P.n ∧ P.c t = L.X n + mulG q z) ∧
        (∀ e ∈ P.data.crossed, F (e.1 + unitStep e.2) ≠ F e.1 ∨ G (e.1 + unitStep e.2) ≠ G e.1) ∧
        (∀ x, a ≤ F x → F x ≤ b → G x = G (L.X 0 + mulG q z) →
          Set.Icc P.p P.q ⊆ win ((b - a : ℤ) + K) q x)

/-- A bounded number of disks, each in a bounded number of periods, carry every bond of `C` in
a window of radius `S |q|`; their boundaries lie on the lines of `D`. -/
def placement : Prop :=
  ∀ C C' S : ℝ, 0 ≤ C → 0 ≤ C' → 0 ≤ S → ∃ (N : ℕ) (M : ℝ), ∀ (q m : Z2) (T : TorusFields q m), 5 ≤ ‖toC q‖ →
    PotBound C T → CycleBound C' T →
    ∀ (ζ : ℂ) (k ℓ : Z2), Compatible k ℓ → ∀ j : Fin 2,
      ∃ Ct : Fin 2 → Z2 → ℤ, (∀ i x, (Ct i x : ℝ) = T.E ζ (flipK k ℓ j) i x - T.E ζ k i x) ∧
        (∀ x, ∑ d : Fin 4, flowZ Ct x d = 0) ∧
        ∀ x0 : Z2, ∃ (K : ℕ) (P : Fin K → Placed), K ≤ N ∧ (∀ i, (P i).Geom Ct) ∧
          (∀ i, Set.Icc (P i).p (P i).q ⊆ win M q x0) ∧
          (∀ i, ∀ e ∈ (P i).data.crossed, ∃ h : Fin 2, dAl T ζ k ℓ h e.2 e.1 ≠ 0) ∧
          ∀ x ∈ win S q x0, (∃ d, flowZ Ct x d ≠ 0) → ∃ i t, 0 < t ∧ t < (P i).n ∧ (P i).c t = x

end FinalRotors
