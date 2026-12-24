/-
The shared part of the papers on two-sided stacks: what incompressibility and the shape of the
point source both use.

Definitions and statements `def ... : Prop`.

Stated in the imported files and not repeated here:
* `Sampler`: the stacks and the statements B0 to B11 and B15 to B17;
* `B5`: backward cycle popping, `BackwardPopping`;
* `Green`: the statements C1 to C8;
* `Thermo`: `gridNet`, `GridNetWalk` and the common lemma `ThermoARW`, `ThermoSSM`.

Added here: facts about restriction which the statements above do not contain, the decoupling
proposition (`TestARW`, `TestSSM`), the quadratic approximation (`GoodScale`), the density along a
sequence of cubes (`FirstARW`, `FirstSSM`), the step from the stacks to the finite chain
(`ChainFromOnes`), the terminal law under relabelling and on separated sets (`StatRelabel`,
`StatProduct`, `GridRestrict`, `GridTranslate`), and propositions which collect these statements.

Line numbers "l." are those of results/06-point-source-shape/source.tex.
-/
import ArwStacks.Thermo
import ArwStacks.B5

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity

namespace ArwStacks

universe u v

/-! ### Restriction and independence (l.453, l.475, l.486; used by `p:test` and by `t:thermo`) -/

section
variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- The data on disjoint sets of sites are independent under the two product bit laws. It is false
for a general stationary law of the bits. -/
def RestrictIndep : Prop :=
  ∀ (net : Net V A) (ν : Measure (Bits V)), ((∃ s : V → ℝ, ν = iidBits s) ∨ ν = parityBits) →
    ∀ (n : ℕ) (S : Fin n → Finset V), Pairwise (fun k l => Disjoint (S k) (S l)) →
      iIndepFun (fun k => (restrictEnv (S k) : Env A → _)) (net.law ν)

def RestrictTransient : Prop :=
  ∀ net : Net V A, net.Transient → ∀ S : Finset V, (net.restrict S).Transient

def RestrictStationary : Prop :=
  ∀ ν : Measure (Bits V), Stationary ν → ∀ S : Finset V, Stationary (restrictBits S ν)

end

/-- The walk killed on leaving a finite set ends. -/
def GridTransient : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)), (gridNet d V).Transient

/-! ### The decoupling proposition `p:test` (l.438-465) -/

variable {d : ℕ}

/-- `D_A(v)`: the sum of `|G_A v|` over `A`, divided by `r^(d+2)`. For a cube `A` of side `r` this
is `r^(-2)` times the average (l.440). -/
noncomputable def dAbs (r : ℕ) (A : Finset (Site d)) (v : A → ℝ) : ℝ :=
  (∑ x, |pot d A v x|) / (r : ℝ) ^ (d + 2)

/-- `D_A^+(v)`. -/
noncomputable def dPos (r : ℕ) (A : Finset (Site d)) (v : A → ℝ) : ℝ :=
  (∑ x, max (pot d A v x) 0) / (r : ℝ) ^ (d + 2)

/-- `D_A^-(v)`. -/
noncomputable def dNeg (r : ℕ) (A : Finset (Site d)) (v : A → ℝ) : ℝ :=
  (∑ x, max (-(pot d A v x)) 0) / (r : ℝ) ^ (d + 2)

/-- `A^+`: the points of `V` which lie in `A` or have a neighbour in `A` (l.449). -/
def nearSet (V A : Finset (Site d)) : Set V :=
  {x | (x : Site d) ∈ A ∨ ∃ y ∈ A, Adj y (x : Site d)}

/-- Proposition `test` for one law of the bits on every finite set, with the constant `C` of the
text. `V = cube d N`, the cubes of the collection are `ArwDensity.shift d z (cube d r)` with `z ∈ Z`.

* The events `EA z` are chosen after `ξ`, `r`, `N` and before the collection `Z` and the event `E`.
  By their type they depend only on the data on the small cube.
* `N` is restricted beforehand to the union of the two cases of the text; in the second case the
  fit is asked everywhere.
* `K0` is a natural number (real in the text). -/
def TestFrom (d : ℕ) [NeZero d] (C : ℝ) (ν : ∀ V : Finset (Site d), Measure (Bits V)) : Prop :=
  ∀ K0 : ℕ, 1 ≤ K0 → ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ δ : ℕ → ℝ, (∀ r, 0 ≤ δ r) ∧ Tendsto δ atTop (𝓝 0) ∧ ∃ r0 : ℕ, 1 ≤ r0 ∧
  ∀ r N : ℕ, r0 ≤ r → 1 ≤ N → (N ≤ K0 * r ∨ N ≤ bigSide d r) →
  ∀ ξ : cube d N → Bool,
  ∃ EA : ∀ z : Site d, Set (Env fun _ : ArwDensity.shift d z (cube d r) => Fin d × Bool),
    (∀ z, MeasurableSet (EA z)) ∧
    (∀ Z : Finset (Site d), (∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d N) →
      (Z : Set (Site d)).PairwiseDisjoint (fun z => ArwDensity.shift d z (cube d r)) →
      ∀ E : Set (cube d N → Bool),
        (∀ η ∈ E, ∀ z ∈ Z, ∀ x ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r)),
          |pot d (cube d N) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2) →
        (N ≤ K0 * r ∨ ∀ η ∈ E, ∀ x,
          |pot d (cube d N) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2) →
        (gridNet d (cube d N)).stat (ν (cube d N)) E
          ≤ 2 * ∏ z ∈ Z,
              (gridNet d (ArwDensity.shift d z (cube d r))).law (ν (ArwDensity.shift d z (cube d r))) (EA z)) ∧
    ∀ (z : Site d) (hz : ArwDensity.shift d z (cube d r) ⊆ cube d N),
      let A := ArwDensity.shift d z (cube d r)
      let P := (gridNet d A).law (ν A) (EA z)
      let π := (gridNet d A).stat (ν A)
      let v : (A → Bool) → A → ℝ := fun ζ x => bitReal (ξ ⟨x, hz x.2⟩) - bitReal (ζ x)
      P ≤ π {ζ | dPos r A (v ζ) ≤ C * ε} + ENNReal.ofReal (δ r) ∧
      P ≤ π {ζ | dNeg r A (v ζ) ≤ C * ε} + ENNReal.ofReal (δ r) ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        P ≤ π {ζ | dAbs r A (v ζ) ≤ b} + ENNReal.ofReal (C * ε / b + δ r)

/-- Activated random walk. The constant depends on the dimension only. -/
def TestARW : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 < lam →
    TestFrom d C fun _ => iidBits fun _ => lam / (1 + lam)

/-- Stochastic sandpile. -/
def TestSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ C : ℝ, 0 < C ∧ TestFrom d C fun _ => parityBits

/-! ### The quadratic approximation `l:good` (l.546-555) -/

/-- At one of boundedly many dyadic scales the potential of `η` is close to a polynomial of degree
at most `2` on the middle half of at least half of the subcubes. `N = 2^n`, the subcubes have side
`2^(n-j)` and are indexed by `k ∈ cube d (2^j)`. -/
def GoodScale : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ τ : ℝ, 0 < τ → ∃ J N0 : ℕ, 1 ≤ J ∧
    ∀ n : ℕ, N0 ≤ 2 ^ n → ∀ η : cube d (2 ^ n) → Bool,
      ∃ j < J, j ≤ n ∧ ∃ K ⊆ cube d (2 ^ j), (2 ^ j) ^ d ≤ 2 * K.card ∧
        ∀ k ∈ K, ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ 2 ∧
          ∀ x ∈ innerCube (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (2 ^ (n - j)) 1,
            |ext0 (cube d (2 ^ n)) (pot d (cube d (2 ^ n)) fun y => bitReal (η y)) x
                - MvPolynomial.eval (fun i => (x i : ℝ)) p| ≤ τ * ((2 ^ (n - j) : ℕ) : ℝ) ^ 2

/-! ### Density along a sequence of cubes, `p:first` (l.574-580) -/

/-- The hypothesis of `ThermoFrom` holds for some density and some sequence of cubes. -/
def FirstFrom (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits V)) : Prop :=
  ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => (gridNet d (cube d (r j))).stat (ν (cube d (r j)))
      {η | ε < meanPot d (r j) ρ η}) atTop (𝓝 0)

def FirstARW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam →
    FirstFrom d fun _ => iidBits fun _ => lam / (1 + lam)

/-- `FirstARW` in every dimension. -/
def FirstARWAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    FirstFrom d fun _ => iidBits fun _ => lam / (1 + lam)

def FirstSSM : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → FirstFrom d fun _ => parityBits

/-! ### From the stacks to the finite chain (l.353) -/

section
universe u₃ v₃
variable {V : Type u₃} [Fintype V] [DecidableEq V] {A : V → Type v₃}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- Activated random walk: with source one at every site, the terminal state on the stacks has the
law of the finite chain started from all ones. With `TerminalLawSourceFree` this gives
`TerminalLawARW`. -/
def ChainFromOnes (net : Net V A) : Prop :=
  ∀ N : ArwMonotonicity.Data V, ArwMonotonicity.Admissible N → net.P = N.P →
    ∀ x : V → Bool,
      net.lawF (iidBits fun i => N.lam i / (1 + N.lam i)) {ω | net.eta ω 1 = x}
        = ENNReal.ofReal (ArwMonotonicity.law N (fun _ => 1) x)

end

/-! ### The terminal law of a translate and of a union of separated sets (l.602, l.640, l.652) -/

/-- Move a function of the sites along a bijection of sites. -/
def relabel {V V' : Type*} (e : V ≃ V') {β : Type*} (x : V → β) : V' → β := fun j => x (e.symm j)

/-- The bijection `e` of the sites, with the bijections `f` of the letters, carries `net` onto
`net'`. -/
def Relabels {V V' : Type*} {A : V → Type*} {A' : V' → Type*} (net : Net V A) (net' : Net V' A')
    (e : V ≃ V') (f : ∀ i, A i ≃ A' (e i)) : Prop :=
  (∀ i, net'.p (e i) = (net.p i).map (f i)) ∧
  ∀ i a, net'.head (e i) (f i a) = (net.head i a).map e

/-- Carrying a network and its law of bits to another one carries the terminal law. -/
def StatRelabel : Prop :=
  ∀ (V V' : Type u) [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    (A : V → Type v) (A' : V' → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [∀ i, Fintype (A' i)] [∀ i, MeasurableSpace (A' i)] [∀ i, MeasurableSingletonClass (A' i)]
    (net : Net V A) (net' : Net V' A') (e : V ≃ V') (f : ∀ i, A i ≃ A' (e i)),
    Relabels net net' e f → net.Transient → ∀ ν : Measure (Bits V), Stationary ν →
      net'.stat (Measure.map (relabel e) ν) = Measure.map (relabel e) (net.stat ν)

/-- If no letter leads from `S` to its complement or back, the terminal law is the product of the
terminal laws of the two restrictions, for both product laws of the bits. -/
def StatProduct : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A), net.Transient → ∀ S : Finset V,
    (∀ i a j, net.head i a = some j → (i ∈ S ↔ j ∈ S)) →
    ∀ ν : Measure (Bits V), ((∃ s : V → ℝ, ν = iidBits s) ∨ ν = parityBits) →
      Measure.map (fun x : V → Bool => (fun i : S => x i.1, fun i : ↥(Sᶜ) => x i.1)) (net.stat ν)
        = ((net.restrict S).stat (restrictBits S ν)).prod
            ((net.restrict Sᶜ).stat (restrictBits Sᶜ ν))

/-- The walk on `V` restricted to the sites of `A ⊆ V` is the walk on `A`, and both product laws
of the bits restrict to the same product law. -/
def GridRestrict : Prop :=
  ∀ (d : ℕ) [NeZero d] (V A : Finset (Site d)), A ⊆ V →
    let S : Finset V := Finset.univ.filter fun x : V => (x : Site d) ∈ A
    ∃ e : S ≃ A, (∀ i, (e i : Site d) = ((i : V) : Site d)) ∧
      Relabels ((gridNet d V).restrict S) (gridNet d A) e (fun _ => Equiv.refl _) ∧
      (∀ s : ℝ, Measure.map (relabel e) (restrictBits S (iidBits fun _ : V => s))
        = iidBits fun _ : A => s) ∧
      Measure.map (relabel e) (restrictBits S (parityBits (V := V))) = parityBits

/-- The walk on `V + z` is the walk on `V` moved by `z`, with the same product laws. -/
def GridTranslate : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (z : Site d),
    ∃ e : V ≃ ArwDensity.shift d z V, (∀ i, (e i : Site d) = (i : Site d) + z) ∧
      Relabels (gridNet d V) (gridNet d (ArwDensity.shift d z V)) e (fun _ => Equiv.refl _) ∧
      (∀ s : ℝ, Measure.map (relabel e) (iidBits fun _ : V => s) = iidBits fun _ => s) ∧
      Measure.map (relabel e) (parityBits (V := V)) = parityBits

/-! ### The statements, collected -/

/-- The statements on one network and one law of the bits that `ThermoARW` and incompressibility use. -/
def NetPart {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)) : Prop :=
  AllMeasurable net ∧ CountCocycle.{v} ∧ ShiftsPreserve net ν ∧ ShiftAction net ∧
  LeastExists net ν ∧ LeastSolves net ∧ LeastMonotone net ∧ LeastRestrict net ∧ ZeroBitTest net ∧
  SelectionProb net ν ∧ Heredity net ∧
  ShiftBijection net ν ∧ InverseEquation net ν ∧ TerminalLawSourceFree net ν ∧
  Selection net ν ∧ FreshDirections net ν ∧ ChainFromOnes net ∧ TerminalLawARW net ∧
  BackwardPopping net ν ∧
  DeleteSites net ν ∧ Cofactor net

/-- Used by the second bound of `p:test` only (l.356-366 and l.503-509), not by `ThermoARW`. -/
def NetPartTwo {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)) : Prop :=
  MeanJumps net ν ∧ OrdinaryAction net ν ∧ OrdinaryTranslate net

/-- The remaining statements on one network: used by nothing in this file. -/
def NetPartRest {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (net : Net V A) (ν : Measure (Bits V)) : Prop :=
  FreshFutureIID net ∧ ZeroAtZero net ∧ MeanJumpsStationary net ν ∧ AdditionsPreserve net ν ∧
  AdditionCocycle net ν ∧ ForwardBackward net ν ∧ GreatestBackward net ν ∧ FlipOneBit net ∧
  OrdinaryCompose net ν ∧ GevMonoZeroBits net

/-- The statements for every finite network with letters, and those which quantify for themselves. -/
def PartB : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
      [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)],
      (∀ (net : Net V A) (ν : Measure (Bits V)), NetPart net ν) ∧
      BitLawsStationary (V := V) ∧ RestrictIndep (V := V) (A := A) ∧
      RestrictTransient (V := V) (A := A) ∧ RestrictStationary (V := V) ∧
      RestrictLaw (V := V) (A := A)) ∧
  InverseEstimate.{u, v}

def PartBTwo : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)],
    ∀ (net : Net V A) (ν : Measure (Bits V)), NetPartTwo net ν

/-- The remaining statements on networks. -/
def PartBRest : Prop :=
  (∀ (V : Type u) [Fintype V] [DecidableEq V] (A : V → Type v)
      [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)],
      (∀ (net : Net V A) (ν : Measure (Bits V)), NetPartRest net ν) ∧
      ForwardRealizes (V := V) (A := A) ∧ MeanLetterJumps (V := V) (A := A)) ∧
  (∀ n : ℕ, LineProb n ∧ LineTree n)

def PartC : Prop :=
  GreenBasic ∧ GreenPointwise ∧ HarmDiff ∧ Restriction ∧ PotentialNet ∧ Detect ∧ DiagDist ∧
  GreenFree

/-- The common lemma and what it rests on beyond `PartB` and `PartC`. -/
def PartT : Prop :=
  GridNetWalk ∧ GridTransient ∧ StatRelabel.{u, v} ∧ StatProduct.{u, v} ∧ GridRestrict ∧
  GridTranslate ∧ TestARW ∧ TestSSM ∧ ThermoARW ∧ ThermoSSM

/-- Used by the shape of the point source only. -/
def PartFirst : Prop :=
  GoodScale ∧ FirstARW ∧ FirstSSM

end ArwStacks
