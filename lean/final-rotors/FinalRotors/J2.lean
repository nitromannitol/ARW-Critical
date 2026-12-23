/-
Symmetry in final rotors, o(n): the cut of the disk lemma.
Statements as `def ... : Prop`; the one theorem puts four of them together and checks the constant.

Vertices are sites of Z². A face is named by its lower left corner; `Loop.face x q` (Circuit.lean) is the
face in quadrant `q` of `x` (0 north-east, then counterclockwise). The disk is the inside of a simple
counterclockwise circuit `Γ` of faces. The arc is `c 0, …, c n` with `c 0`, `c n` outside the disk.
`A = E - E₀`; `Ct = E₁ - E₀` is solenoidal on the whole box, and on the edges that meet the disk it is the unit
flow `C` of the arc, so that `A - Ct = E - E₁`. Exchanging `E₀` and `E₁` and reversing the arc replaces
`(A, Ct)` by `(A - Ct, -Ct)` and gives data of the same kind.
-/
import FinalRotors.D2

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit

/-- The flow of an integer edge field out of `x` in direction `d`. -/
def flowZ (F : Fin 2 → Z2 → ℤ) (x : Z2) (d : Fin 4) : ℤ :=
  if d = 0 then F 0 x else if d = 1 then F 1 x
  else if d = 2 then -F 0 (x - unitStep 0) else -F 1 (x - unitStep 1)

/-- The edge `(y, i)`, from `y` to `y + e_i`, that leaves `x` in direction `d`. -/
def edgeOf (x : Z2) (d : Fin 4) : Z2 × Fin 2 :=
  if d = 0 then (x, 0) else if d = 1 then (x, 1)
  else if d = 2 then (x - unitStep 0, 0) else (x - unitStep 1, 1)

/-- The edge crossed by the dual step from the face `f` in direction `d`. -/
def crossedBy (f : Z2) (d : Fin 4) : Z2 × Fin 2 :=
  if d = 0 then (f + unitStep 0, 1) else if d = 1 then (f + unitStep 1, 0)
  else if d = 2 then (f, 1) else (f, 0)

/-- The faces on the left and on the right of an edge. -/
def leftFace (e : Z2 × Fin 2) : Z2 := if e.2 = 0 then e.1 else e.1 - unitStep 0
def rightFace (e : Z2 × Fin 2) : Z2 := if e.2 = 0 then e.1 - unitStep 1 else e.1

/-- A directed circuit of `F`, of either orientation, with all its sites in `S`. -/
def HasDirIn (S : Set Z2) (F : Fin 2 → Z2 → ℤ) : Prop :=
  ∃ (k : ℕ) (l : Loop k), (∀ i, l.x i ∈ S) ∧
    ((∀ i, 0 < flowZ F (l.x i) (l.d i)) ∨ (∀ i, flowZ F (l.x i) (l.d i) < 0))

def HasCcwIn (S : Set Z2) (η : Fin 2 → Z2 → ℝ) : Prop :=
  ∃ (k : ℕ) (l : Loop k), (∀ i, l.x i ∈ S) ∧ ∀ i, 0 < stepVal η (l.x i) (l.d i)

structure DiskData where
  p : Z2
  q : Z2
  m : ℕ
  [nz : NeZero m]
  Γ : Loop m
  n : ℕ
  c : ℕ → Z2
  d : ℕ → Fin 4
  A : Fin 2 → Z2 → ℤ
  Ct : Fin 2 → Z2 → ℤ
  η0 : Fin 2 → Z2 → ℝ
  η1 : Fin 2 → Z2 → ℝ
  d0 : Z2 × Fin 2 → ℕ
  d1 : Z2 × Fin 2 → ℕ

namespace DiskData

attribute [instance] DiskData.nz

variable (X : DiskData)

/-- The sites inside `Γ`. -/
def inside : Set Z2 := {v | X.Γ.wind (v - unitStep 0 - unitStep 1) = 1}

def meets (e : Z2 × Fin 2) : Prop := e.1 ∈ X.inside ∨ e.1 + unitStep e.2 ∈ X.inside

def closedFaces : Set Z2 := {f | ∃ v ∈ X.inside, ∃ k : Fin 4, f = Loop.face v k}

def crossed : Finset (Z2 × Fin 2) := Finset.univ.image fun k : ZMod X.m => crossedBy (X.Γ.x k) (X.Γ.d k)

/-- The unit flow of the arc. -/
def C (i : Fin 2) (x : Z2) : ℤ :=
  ∑ j ∈ Finset.range X.n, if edgeOf (X.c j) (X.d j) = (x, i) then (if X.d j = 0 ∨ X.d j = 1 then 1 else -1) else 0

/-- The hypotheses of the disk lemma. `d0`, `d1` are only used through `off` and `charge` (the charge condition). -/
structure Good : Prop where
  two : 2 ≤ X.n
  next : ∀ j < X.n, X.c (j + 1) = X.c j + step (X.d j)
  inj : Set.InjOn X.c (Set.Iic X.n)
  box : ∀ k, X.Γ.x k ∈ Set.Icc X.p (X.q - unitStep 0 - unitStep 1)
  ends : X.c 0 ∉ X.inside ∧ X.c X.n ∉ X.inside ∧ ∀ j, 0 < j → j < X.n → X.c j ∈ X.inside
  cut : edgeOf (X.c 0) (X.d 0) ∈ X.crossed ∧ edgeOf (X.c (X.n - 1)) (X.d (X.n - 1)) ∈ X.crossed
  sol : ∀ v ∈ Set.Icc X.p X.q, ∑ k : Fin 4, flowZ X.A v k = 0
  solCt : ∀ v ∈ Set.Icc X.p X.q, ∑ k : Fin 4, flowZ X.Ct v k = 0
  ctEq : ∀ e, X.meets e → X.Ct e.2 e.1 = X.C e.2 e.1
  noA : ¬ HasDirIn (Set.Icc X.p X.q) X.A
  noACt : ¬ HasDirIn (Set.Icc X.p X.q) (fun i x => X.A i x - X.Ct i x)
  half : ∀ e, X.meets e → X.η0 e.2 e.1 = 1 / 2 ∨ X.η0 e.2 e.1 = -(1 / 2)
  half1 : ∀ e, X.meets e → X.η1 e.2 e.1 = 1 / 2 ∨ X.η1 e.2 e.1 = -(1 / 2)
  diff : ∀ e, X.meets e → X.η1 e.2 e.1 = X.η0 e.2 e.1 + X.C e.2 e.1
  ccw0 : ¬ HasCcwIn X.inside X.η0
  ccw1 : ¬ HasCcwIn X.inside X.η1
  off : ∀ e, X.meets e → X.C e.2 e.1 = 0 → 0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1 → |X.A e.2 e.1| ≤ X.d0 e
  charge : ∀ j < X.n, max (-flowZ X.A (X.c j) (X.d j)) 0 + max (flowZ X.A (X.c j) (X.d j) - 1) 0
      ≤ X.d0 (edgeOf (X.c j) (X.d j)) + X.d1 (edgeOf (X.c j) (X.d j))

/-- `B`, the first sum of the disk inequality. -/
def B : ℤ := ∑ e ∈ X.crossed, |X.A e.2 e.1|

open Classical in
noncomputable def meeting : Finset (Z2 × Fin 2) := (Finset.Icc X.p X.q ×ˢ Finset.univ).filter X.meets

/-- `D_*`, the second sum of the disk inequality. -/
noncomputable def Dstar : ℤ := ∑ e ∈ X.meeting, ((X.d0 e : ℤ) + X.d1 e)

/-- Mark (iii): `C` turns to the right; listed clockwise from the incoming edge, the outgoing
entries of `A` are `(-1, -1, 1, 1)`. -/
def Corner (j : ℕ) : Prop :=
  X.d j = X.d (j - 1) - 1 ∧ flowZ X.A (X.c j) (X.d (j - 1) + 2) = -1 ∧ flowZ X.A (X.c j) (X.d (j - 1) + 1) = -1 ∧
    flowZ X.A (X.c j) (X.d (j - 1)) = 1 ∧ flowZ X.A (X.c j) (X.d (j - 1) - 1) = 1

/-- Marks (i), (ii), (iii), at the site `c j`. -/
def Mark (j : ℕ) : Prop :=
  ¬ ((flowZ X.A (X.c (j - 1)) (X.d (j - 1)) = 0 ∧ flowZ X.A (X.c j) (X.d j) = 0) ∨
      (flowZ X.A (X.c (j - 1)) (X.d (j - 1)) = 1 ∧ flowZ X.A (X.c j) (X.d j) = 1)) ∨
    (X.d j = X.d (j - 1) ∧ flowZ X.A (X.c j) (X.d j + 1) ≠ 0 ∧ flowZ X.A (X.c j) (X.d j + 3) ≠ 0) ∨
    X.Corner j

open Classical in
noncomputable def marks : Finset ℕ := (Finset.Ioo 0 X.n).filter X.Mark

open Classical in
noncomputable def corners : Finset ℕ := (Finset.Ioo 0 X.n).filter X.Corner

end DiskData

/-- **The disk lemma**, the count, with its constant. -/
def diskCount : Prop :=
  ∀ X : DiskData, X.Good → (X.marks.card : ℤ) ≤ 45 * X.B + 12 * X.Dstar

/-! ### The stream of `A` -/

def IsStreamZ (X : DiskData) (H : Z2 → ℤ) : Prop :=
  ∀ e, X.meets e → X.A e.2 e.1 = H (leftFace e) - H (rightFace e)

def streamRange : Prop :=
  ∀ X : DiskData, X.Good → ∃ H : Z2 → ℤ, IsStreamZ X H ∧ ∀ f ∈ X.closedFaces, ∀ g ∈ X.closedFaces, H f - H g ≤ X.B

/-!
### Level sets, expanded face lists, non-crossing paths

The level `t + 1/2`; a face is high if `t < H f`. -/

/-- A selected edge, oriented with the high face on its left. -/
def Sel (H : Z2 → ℤ) (t : ℤ) (x : Z2) (d : Fin 4) : Prop := t < H (Loop.face x d) ∧ ¬ t < H (Loop.face x (d - 1))

/-- The edges between successive faces of the expanded list at a site entered in direction `d` and
left in direction `d'`; `s = true` is the left side. -/
def sectorDirs (s : Bool) (d d' : Fin 4) : List (Fin 4) :=
  if s then (List.range (d + 1 - d').val).map (fun k : ℕ => d + 1 - Fin.ofNat 4 k)
  else (List.range (d' + 1 - d).val).map (fun k : ℕ => d + 3 + Fin.ofNat 4 k)

/-- The switches on one side, in order: (index of the site on the arc, direction of the edge). -/
def switches (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) : List (ℕ × Fin 4) :=
  (List.range' 1 (X.n - 1)).flatMap fun j =>
    ((sectorDirs s (X.d (j - 1)) (X.d j)).filter fun k =>
      decide (t < H (Loop.face (X.c j) k)) != decide (t < H (Loop.face (X.c j) (k - 1)))).map fun k => (j, k)

def sw (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (a : ℕ) : ℕ × Fin 4 := (switches X H t s).getD a (0, 0)

/-- The switch is a departure from the arc. -/
def departs (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (a : ℕ) : Bool :=
  decide (t < H (Loop.face (X.c (sw X H t s a).1) (sw X H t s a).2))

/-- The high indicator increases here, reading the list along the arc. -/
def isUp (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (a : ℕ) : Bool :=
  if s then !departs X H t s a else departs X H t s a

structure Walk where
  len : ℕ
  w : ℕ → Z2
  e : ℕ → Fin 4

/-- A simple path of selected edges from the departure `a` to the arrival `b`, off the arc inside. -/
structure IsChord (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (s : Bool) (a b : ℕ) (γ : Walk) : Prop where
  pos : 0 < γ.len
  start : γ.w 0 = X.c (sw X H t s a).1 ∧ γ.e 0 = (sw X H t s a).2
  stop : γ.w γ.len = X.c (sw X H t s b).1 ∧ γ.e (γ.len - 1) = (sw X H t s b).2 + 2
  step : ∀ i < γ.len, γ.w (i + 1) = γ.w i + AlignedRotor.step (γ.e i) ∧ Sel H t (γ.w i) (γ.e i)
  simple : Set.InjOn γ.w (Set.Iic γ.len)
  off : ∀ i, 0 < i → i < γ.len → γ.w i ∈ X.inside ∧ ∀ j ≤ X.n, γ.w i ≠ X.c j

def walkEdges (γ : Walk) : Finset (Z2 × Fin 2) := (Finset.range γ.len).image fun i => edgeOf (γ.w i) (γ.e i)

open Classical in
/-- `b_t`: selected edges crossing `Γ`. -/
noncomputable def bt (X : DiskData) (H : Z2 → ℤ) (t : ℤ) : ℕ :=
  (X.crossed.filter fun e => ¬ (t < H (leftFace e) ↔ t < H (rightFace e))).card

open Classical in
/-- `g_t`: selected edges off the arc that go along `η₀`. -/
noncomputable def gt (X : DiskData) (H : Z2 → ℤ) (t : ℤ) : ℕ :=
  (X.meeting.filter fun e => X.C e.2 e.1 = 0 ∧ ¬ (t < H (leftFace e) ↔ t < H (rightFace e)) ∧
    0 < (X.A e.2 e.1 : ℝ) * X.η0 e.2 e.1).card

open Classical in
/-- `m_t`: edges of the arc with low left face and high right face. -/
noncomputable def mt (X : DiskData) (H : Z2 → ℤ) (t : ℤ) : ℕ :=
  ((Finset.range X.n).filter fun j => H (Loop.face (X.c j) (X.d j)) ≤ t ∧ t < H (Loop.face (X.c j) (X.d j - 1))).card

/-- The non-crossing pairing of the switches at one level. -/
structure Pairing (X : DiskData) (H : Z2 → ℤ) (t : ℤ) where
  mate : Bool → ℕ → Option ℕ
  path : Bool → ℕ → Walk
  range : ∀ s a b, mate s a = some b → a < (switches X H t s).length ∧ b < (switches X H t s).length
  symm : ∀ s a b, mate s a = some b → mate s b = some a
  opposite : ∀ s a b, mate s a = some b → departs X H t s a ≠ departs X H t s b
  chord : ∀ s a b, mate s a = some b → departs X H t s a = true → IsChord X H t s a b (path s a)
  noncross : ∀ s a b c e, a < b → b < c → c < e → mate s a = some c → mate s b = some e → False
  disjoint : ∀ s s' a a', departs X H t s a = true → departs X H t s' a' = true →
    (mate s a).isSome → (mate s' a').isSome → (s, a) ≠ (s', a') →
    Disjoint (walkEdges (path s a)) (walkEdges (path s' a'))
  unmatched : ((Finset.range (switches X H t true).length).filter fun a => mate true a = none).card
      + ((Finset.range (switches X H t false).length).filter fun a => mate false a = none).card ≤ bt X H t

def pairing : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, Nonempty (Pairing X H t)

/-! ### Chords, interlacing, circulations -/

/-- If a chord pairs a decrease with an increase further on, its path has a positive step of `η₀`. -/
def chordStep : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ∀ P : Pairing X H t, ∀ s a b, P.mate s a = some b → a < b →
    isUp X H t s a = false → isUp X H t s b = true →
    let k := if departs X H t s a then a else b
    ∃ i < (P.path s k).len, 0 < stepVal X.η0 ((P.path s k).w i) ((P.path s k).e i)

/-- On words: two neighbouring switches on chords of the other type are paired. -/
def interlace : Prop :=
  ∀ (mate : ℕ → Option ℕ) (p r s : ℕ), (∀ a b, mate a = some b → mate b = some a) →
    (∀ a b c e, a < b → b < c → c < e → mate a = some c → mate b = some e → False) →
    mate p = some r → p < r → mate (p + 1) = some s → s < p + 1 → s ≠ p → r = p + 1

/-- All but `4 + b_t + 2 g_t` high intervals are closed. Only the intervals that begin with an
increase are counted here; at most one interval on each side starts its list high, whence `2` instead of `4`. -/
def unjoined : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, ∀ P : Pairing X H t,
    ((Finset.range (switches X H t true).length).filter fun a =>
        isUp X H t true a = true ∧ P.mate true a ≠ some (a + 1)).card
      + ((Finset.range (switches X H t false).length).filter fun a =>
        isUp X H t false a = true ∧ P.mate false a ≠ some (a + 1)).card
      ≤ 2 + bt X H t + 2 * gt X H t

/-- The exchange argument: a circulation that follows `A` cannot be nonzero. -/
def positiveCirculation : Prop :=
  ∀ (p q : Z2) (F A : Fin 2 → Z2 → ℤ), (∀ i x, F i x ≠ 0 → x ∈ Set.Icc p q ∧ x + unitStep i ∈ Set.Icc p q) →
    (∀ v, ∑ k : Fin 4, flowZ F v k = 0) → (∃ i x, F i x ≠ 0) → (∀ i x, F i x ≠ 0 → 0 < F i x * A i x) →
    HasDirIn (Set.Icc p q) A

/-- The left face of edge `j` of the arc is high. -/
def highL (X : DiskData) (H : Z2 → ℤ) (t : ℤ) (j : ℕ) : Prop := t < H (Loop.face (X.c j) (X.d j))

open Classical in
/-- The number of runs of the left list. -/
def leftRuns : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → ∀ t, Nonempty (Pairing X H t) →
    ((Finset.range X.n).filter fun j => highL X H t j ∧ (j = 0 ∨ ¬ highL X H t (j - 1))).card
      ≤ 4 + bt X H t + 2 * gt X H t + 2 * mt X H t

/-! ### The variation, the turns and the constant -/

def leftVar (X : DiskData) (H : Z2 → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (X.n - 1), |H (Loop.face (X.c (j + 1)) (X.d (j + 1))) - H (Loop.face (X.c j) (X.d j))|

def rightVar (X : DiskData) (H : Z2 → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (X.n - 1), |H (Loop.face (X.c (j + 1)) (X.d (j + 1) - 1)) - H (Loop.face (X.c j) (X.d j - 1))|

def variationLeft : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → (∀ f ∈ X.closedFaces, ∀ g ∈ X.closedFaces, H f - H g ≤ X.B) →
    leftVar X H ≤ 10 * X.B + 4 * X.Dstar

/-- The same after exchanging `E₀`, `E₁` and reversing the arc. -/
def variationRight : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → (∀ f ∈ X.closedFaces, ∀ g ∈ X.closedFaces, H f - H g ≤ X.B) →
    rightVar X H ≤ 30 * X.B + 4 * X.Dstar

def cornerCount : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H → (∀ f ∈ X.closedFaces, ∀ g ∈ X.closedFaces, H f - H g ≤ X.B) →
    (X.corners.card : ℤ) ≤ 5 * X.B + 2 * X.Dstar

/-- -/
def marksLe : Prop :=
  ∀ X : DiskData, X.Good → ∀ H, IsStreamZ X H →
    (X.marks.card : ℤ) ≤ leftVar X H + rightVar X H + X.corners.card + 2 * X.Dstar

theorem disk_of_pieces (h1 : streamRange) (h2 : variationLeft) (h3 : variationRight) (h4 : cornerCount)
    (h5 : marksLe) : diskCount := by
  intro X hX
  obtain ⟨H, hH, hR⟩ := h1 X hX
  have a := h2 X hX H hH hR
  have b := h3 X hX H hH hR
  have c := h4 X hX H hH hR
  have d := h5 X hX H hH
  omega

end FinalRotors
