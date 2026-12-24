/-
The steps of Proposition `prop:cardinal` (every exception is joined inside the exceptional set to the boundary).
Definitions and `def ... : Prop` only.

Notation: `u` departure counts, `v(x) = (u + a)(i x)` is `rotCount`, `X` is `exceptionalSet A u`, `T = topDir u`,
`T' = topDir v`, `D = v - u`, `F` is `diffF`, `I_n` is `inner4 A`, the fired set is `{x | 0 < u x}`.
The proof also uses the four steps of `RowsPaths.lean`.
-/
import FinalRotorPaths.RowsPaths
import FinalRotorPaths.Statements
import FinalRotors.J2
import AlignedRotor.Comparison

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### Definitions -/

/-- Any two sites of `S` are joined by nearest-neighbour steps inside `S`. -/
def NNConnected (S : Set Z2) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => b ∈ S ∧ (zd 2).Adj a b) x y

/-- Every strict comparison set of `f` with a translate of itself is connected. -/
def CompConnected (f : Z2 → ℕ) : Prop := ∀ w : Z2, NNConnected {x | f (x + w) < f x}

/-- `f = u + a`, the visits. -/
noncomputable def visits (A : Set Z2) (u : Z2 → ℕ) (x : Z2) : ℕ := u x + A.indicator 1 x

/-- Every row of `S` is an interval. -/
def RowsIv (S : Set Z2) : Prop := ∀ x ∈ S, ∀ k : ℕ, x + k • step 0 ∈ S → ∀ j ≤ k, x + j • step 0 ∈ S

/-- Every column of `S` is an interval. -/
def ColsIv (S : Set Z2) : Prop := ∀ x ∈ S, ∀ k : ℕ, x + k • step 1 ∈ S → ∀ j ≤ k, x + j • step 1 ∈ S

/-- The columns which meet `S` form an interval. -/
def ColumnRange (S : Set Z2) : Prop :=
  ∀ l j : ℤ, (∃ h, ![l, h] ∈ S) → (∃ h, ![j, h] ∈ S) → ∀ m, l ≤ m → m ≤ j → ∃ h, ![m, h] ∈ S

/-- `h` is the highest ordinate of `S` in column `c`. -/
def IsColTop (S : Set Z2) (c h : ℤ) : Prop := ![c, h] ∈ S ∧ ∀ h', ![c, h'] ∈ S → h' ≤ h

/-- Over every column the chords between two column tops stay below the top plus one. -/
def TopChords (S : Set Z2) : Prop :=
  ∀ l m j h1 h h2 : ℤ, l < m → m < j → IsColTop S l h1 → IsColTop S m h → IsColTop S j h2 →
    (m - l) * h2 + (j - m) * h1 < (j - l) * (h + 1)

/-- The image in the horizontal axis. -/
def mirror (S : Set Z2) : Set Z2 := (fun z => ![z 0, -(z 1)]) '' S

/-- `S` consists of all lattice points of its convex hull. -/
def LatticeConvex (S : Set Z2) : Prop := ∀ z, toC z ∈ convexHull ℝ (toC '' S) → z ∈ S

/-- `I_n`: the sites of `A` with all four neighbours in `A`. -/
def inner4 (A : Set Z2) : Set Z2 := {x | x ∈ A ∧ ∀ d, x + step d ∈ A}

/-- The rows of the fired set are intervals, and each ends one step west of the end of the row of `A`. -/
def RowsGood (A : Set Z2) (u : Z2 → ℕ) : Prop :=
  RowsIv {x | 0 < u x} ∧ ∀ x, 0 < u x → u (x + step 0) = 0 → x + step 0 + step 0 ∉ A

/-- `a b` is an edge of the closed path `p`. -/
def PathEdge {m : ℕ} (p : ZMod m → Z2) (a b : Z2) : Prop :=
  ∃ k, (p k = a ∧ p (k + 1) = b) ∨ (p k = b ∧ p (k + 1) = a)

/-! ### Planar lemmas -/

/-- **T1.** The winding function of a simple closed nearest-neighbour path, on faces named by their lower left corner
(used in place of the Jordan curve theorem). -/
def rowT1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (p : ZMod m → Z2), 3 ≤ m → Function.Injective p → (∀ k, (zd 2).Adj (p k) (p (k + 1))) →
    ∃ W : Z2 → ℤ,
      (∀ v, v ∉ Set.range p → ∀ q : Fin 4, W (Loop.face v q) = W v) ∧
      (∀ f, W (f + step 0) ≠ W f ↔ PathEdge p (f + step 0) (f + step 0 + step 1)) ∧
      (∀ f, W (f + step 1) ≠ W f ↔ PathEdge p (f + step 1) (f + step 1 + step 0)) ∧
      (∀ f : Z2, (∀ k, p k 0 ≤ f 0) → W f = 0) ∧ (∀ f : Z2, (∀ k, f 0 < p k 0) → W f = 0) ∧
      (∀ f : Z2, (∀ k, p k 1 ≤ f 1) → W f = 0) ∧ (∀ f : Z2, (∀ k, f 1 < p k 1) → W f = 0)

/-- **T2.** The closing segment. -/
def rowT2 : Prop :=
  ∀ P N : Set Z2, NNConnected P → NNConnected N → Disjoint P N → ∀ (b d q c : Z2) (s : ℤ), (s = 1 ∨ s = -1) →
    b ∈ P → d ∈ P → b 1 = d 1 → b 0 + 2 ≤ d 0 →
    (∀ z ∈ P ∪ N, z 1 = d 1 → ¬ (b 0 < z 0 ∧ z 0 < d 0)) →
    (∀ z ∈ P, (zd 2).Adj d z → z = d + ![0, s]) → (∀ h : ℕ, 0 < h → d - h • ![0, s] ∉ P) →
    q = d + ![-1, s] → q ∈ N → c ∈ N → (∀ z ∈ P, c 0 < z 0) → False

/-- **T3.** Two disjoint connected sets cannot interlace among column tops. -/
def rowT3 : Prop :=
  ∀ P N : Set Z2, NNConnected P → NNConnected N → Disjoint P N → ∀ a b c d : Z2,
    a 0 < b 0 → b 0 < c 0 → c 0 < d 0 → a ∈ N → b ∈ P → c ∈ N → d ∈ P →
    (∀ z ∈ ({a, b, c, d} : Set Z2), ∀ h : ℤ, z 1 < h → ![z 0, h] ∉ P ∪ N) → False

/-! ### The growth and the fired set -/

/-- **S0.** One more particle: its walk `p 0, ..., p k` through occupied sites to the first vacant one -/
def rowS0 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ) (A' : Set Z2) (u' : Z2 → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    IsStackAggregate alignedStack (Pi.single 0 ((n + 1 : ℕ) : ℤ)) A' u' →
    ∃ (k : ℕ) (p : ℕ → Z2), p 0 = 0 ∧ (∀ i < k, p i ∈ A) ∧ p k ∉ A ∧ A' = insert (p k) A ∧
      (∀ i < k, p (i + 1)
        = p i + step (departureDir (u (p i) + ((Finset.range i).filter (fun j => p j = p i)).card))) ∧
      ∀ x, u' x = u x + ((Finset.range k).filter (fun j => p j = x)).card

/-- **F1.** The strings of first departures. -/
def rowF1 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ) (A' : Set Z2) (u' : Z2 → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    IsStackAggregate alignedStack (Pi.single 0 ((n + 1 : ℕ) : ℤ)) A' u' →
    RowsGood A u → RowsIv A' →
    RowsGood A' u' ∨ ∃ x, 0 < u' x ∧ u' (x + step 0) = 0 ∧ x + step 0 ∈ A ∧ A' = insert (x + step 0 + step 0) A

/-- **F2.** The one possible failure does not occur. -/
def rowF2 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ) (A' : Set Z2) (u' : Z2 → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    IsStackAggregate alignedStack (Pi.single 0 ((n + 1 : ℕ) : ℤ)) A' u' →
    RowsGood A u → ∀ x, 0 < u' x → u' (x + step 0) = 0 → x + step 0 ∈ A → A' ≠ insert (x + step 0 + step 0) A

/-- **C1a.** One more site keeps rows and columns intervals. -/
def rowC1a : Prop :=
  ∀ (S : Set Z2) (y : Z2) (f : Z2 → ℕ), S.Finite → RowsIv S → ColsIv S → y ∉ S → (∃ d, y + step d ∈ S) →
    {x | 0 < f x} = insert y S → CompConnected f → RowsIv (insert y S) ∧ ColsIv (insert y S)

/-- **C1.** Rows and columns of the aggregate are intervals. -/
def rowC1 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    RowsIv A ∧ ColsIv A

/-- **F3.** The rows of the fired set, against those of the aggregate. -/
def rowF3 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → RowsGood A u

/-! ### Comparison sets and lattice convexity -/

/-- **G0.** `AlignedRotor.Comparison` with an inequality of the inflows. -/
def rowG0 : Prop :=
  ∀ (R : Finset Z2) (u v : Z2 → ℤ), (∀ x ∈ R, inflow v x ≤ inflow u x) → AcyclicOn u R → ∀ (k : ℤ) (S : Finset Z2),
    S.Nonempty → S ⊆ R → (∀ x ∈ S, v x + 4 * k < u x) →
      (∀ x ∈ S, ∀ d, x + step d ∉ S → u (x + step d) ≤ v (x + step d) + 4 * k) → False

/-- **G1.** Every site of a strict departure excess is joined to the source inside it. -/
def rowG1 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ w x : Z2,
    u (x + w) < u x → Relation.ReflTransGen (fun a b => u (b + w) < u b ∧ (zd 2).Adj a b) x 0

/-- **G2.** The strict comparison sets of the departures and of the visits are connected. -/
def rowG2 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    CompConnected u ∧ CompConnected (visits A u)

/-- **C0.** The symmetries of the lattice. -/
def rowC0 : Prop :=
  ∀ σ : Z2 ≃+ Z2, (∀ a b, (zd 2).Adj (σ a) (σ b) ↔ (zd 2).Adj a b) →
    ∀ f : Z2 → ℕ, CompConnected f → CompConnected (f ∘ σ)

/-- **C2.** The column tops are almost concave (`eq:concavity`). -/
def rowC2 : Prop :=
  ∀ f : Z2 → ℕ, {x | 0 < f x}.Finite → CompConnected f → ∀ i j p h1 h2 h3 h4 : ℤ, 0 < p → i < j →
    IsColTop {x | 0 < f x} i h1 → IsColTop {x | 0 < f x} (i + p) h2 →
    IsColTop {x | 0 < f x} j h3 → IsColTop {x | 0 < f x} (j + p) h4 → h4 - h3 ≤ h2 - h1 + 1

/-- **C3.** The chords. -/
def rowC3 : Prop :=
  ∀ (lo hi : ℤ) (H : ℤ → ℤ),
    (∀ i j p : ℤ, 0 < p → lo ≤ i → i < j → j + p ≤ hi → H (j + p) - H j ≤ H (i + p) - H i + 1) →
    ∀ l m j : ℤ, lo ≤ l → l < m → m < j → j ≤ hi → (m - l) * H j + (j - m) * H l < (j - l) * (H m + 1)

/-- **C4.** From the chords to lattice convexity. -/
def rowC4 : Prop :=
  ∀ S : Set Z2, S.Finite → ColsIv S → ColumnRange S → TopChords S → TopChords (mirror S) → LatticeConvex S

/-- **C5.** `prop:convex`, first sentence. -/
def rowC5 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → LatticeConvex A

/-- **F4.** The fired set. -/
def rowF4 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    LatticeConvex {x | 0 < u x}

/-- **E1.** The sites of `A` whose rotation is not in `A`. -/
def rowE1 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x ∈ A, mulI x ∉ A → u x = 0 ∧ mulI (x - step 0) ∈ A) ∧ ∀ x ∈ A, x + step 0 ∈ A → mulI x ∈ A

/-! ### The proposition -/

/-- **L1.** `diffF`, in four directions, against the difference of the two currents, in two. -/
def rowL1 : Prop :=
  ∀ (A : Set Z2) (u : Z2 → ℕ),
    (∀ x d, diffF A u x (d + 2) = - diffF A u (x + step (d + 2)) d) ∧
    (∀ x d, flowZ (fun i y => cur (fun z => (rotCount A u z : ℤ)) i y - cur (fun z => (u z : ℤ)) i y) x d
      = diffF A u x d) ∧
    ∀ x, ((∑ d, diffF A u x d : ℤ) : ℝ)
      = divg (fun i y => (cur (fun z => (rotCount A u z : ℤ)) i y : ℝ) - cur (fun z => (u z : ℤ)) i y) x

/-- **H1.** Where `D = 4`, or `D = 0` in the aggregate, `F` vanishes; a neighbour of a site with `D = 4` has `D ≠ 0`. -/
def rowH1 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x, (rotCount A u x = u x + 4 ∨ (rotCount A u x = u x ∧ x ∈ A)) → ∀ d, diffF A u x d = 0) ∧
    ∀ x d, rotCount A u x = u x + 4 → rotCount A u (x + step d) ≠ u (x + step d)

/-- **K1.** Every site of `I_n` has fired (the case `x - h = 0` is the same argument with `x - h`). -/
def rowK1 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    ∀ x ∈ inner4 A, 0 < u x

/-- **K2.** The two boundary facts. -/
def rowK2 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x ∈ A, rotCount A u x = u x → 0 < u (x - step 0)) ∧ ∀ x, rotCount A u x = u x + 4 → x - step 1 ∈ A

/-- **K3.** The rotated site has fired at the interior exceptions; it need not elsewhere. -/
def rowK3 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
    (∀ x ∈ inner4 A, 0 < u x ∧ ∑ d, diffF A u x d = 0) ∧
    (∀ x ∈ inner4 A, x ∈ exceptionalSet A u → 0 < u (mulI x)) ∧
    ∀ x ∈ A, ∀ d, diffF A u x d ≠ 0 → x ∈ exceptionalSet A u

/-- **K4a.** Acyclic arrows on a lattice convex set extend to the plane. -/
def rowK4a : Prop :=
  ∀ (u : Z2 → ℤ) (K : Set Z2), K.Finite → LatticeConvex K → AcyclicOn u K →
    ∃ u' : Z2 → ℤ, Set.EqOn u' u K ∧ AcyclicOn u' Set.univ

/-- **K4.** `F` has no directed circuit in `I_n`. -/
def rowK4 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ x,
    ¬ Relation.TransGen
      (fun a b => a ∈ inner4 A ∧ b ∈ inner4 A ∧ ∃ d, b = a + step d ∧ 0 < diffF A u a d) x x

/-- **K6.** The vacant corner. -/
def rowK6 : Prop :=
  ∀ (n : ℕ) (A : Set Z2) (u : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ z, z ∉ A →
    z + ![1, 1] ∈ inner4 A → z + step 0 ∉ exceptionalSet A u → z + step 1 ∉ exceptionalSet A u →
    topDir (u z) ≠ topDir (rotCount A u z) → diffF A u z 0 = 0 → diffF A u z 1 = 0 → False

end FinalRotors
