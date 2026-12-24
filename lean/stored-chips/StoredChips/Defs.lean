import ArwStacks.Statements
import StoredChips.Statements

/-!
Two-sided stacks of states from a finite alphabet with heights.

The file `ArwStacks/Sampler.lean` has bits: at every site a two-sided sequence in `Bool`. Here a
site has a two-sided sequence of states from a finite alphabet `Ht`. Every state has a height, a
natural number at most `topHgt Ht`, and the height rises by at most `1` at every index, so that
`k ↦ k - b(k)` is nondecreasing. The heights `{0, ..., B}` themselves are the instance
`Fin (B + 1)`, the bits are the instance `Bool`. Names and argument order are those of the bit form. The namespace
is another one, so that nothing old changes. What speaks of the letters only is not defined again
but used from `ArwStacks`: `count`, `Dirs`, `Relabels`, `relabel`, `pot`, `dAbs`, `dPos`, `dNeg`,
`nearSet`, and of a network `P`, `Transient`, `green`, `dirLaw`, `arr`, `Super0`, `qsol`, `Acyclic`,
`PopsTo`, `kappa`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwStacks ArwMonotonicity ArwDensity
open StoredChips (Rule State Heights receive run ends)

namespace HeightStacks

universe u v

/-! ### States, heights, and sequences of states -/

/-- An alphabet of states with heights: natural numbers with a common bound. -/
class Alphabet (Ht : Type) where
  /-- a bound for the heights -/
  topHgt : ℕ
  /-- the height of a state -/
  hgt : Ht → ℕ
  hgt_le : ∀ h, hgt h ≤ topHgt

export Alphabet (hgt hgt_le)

/-- The bound for the heights, with the alphabet explicit. -/
abbrev topHgt (Ht : Type) [Alphabet Ht] : ℕ := Alphabet.topHgt Ht

/-- The heights `{0, ..., B}`. -/
instance (B : ℕ) : Alphabet (Fin (B + 1)) := ⟨B, fun h => h, fun h => Nat.lt_succ_iff.1 h.isLt⟩

/-- The bits. -/
instance : Alphabet Bool := ⟨1, fun h => if h then 1 else 0, by decide⟩

@[simp] lemma topHgt_fin (B : ℕ) : topHgt (Fin (B + 1)) = B := rfl

@[simp] lemma hgt_fin {B : ℕ} (h : Fin (B + 1)) : hgt h = (h : ℕ) := rfl

/-- Two-sided sequences of states whose height rises by at most `1` at every index. -/
structure Seq (Ht : Type) [Alphabet Ht] where
  val : ℤ → Ht
  rise : ∀ k, hgt (val (k + 1)) ≤ hgt (val k) + 1

instance {Ht : Type} [Alphabet Ht] : CoeFun (Seq Ht) fun _ => ℤ → Ht := ⟨Seq.val⟩

/-- The sigma-algebra of the coordinates. -/
instance {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] : MeasurableSpace (Seq Ht) :=
  MeasurableSpace.comap Seq.val inferInstance

/-- The sequence seen from the index `n`. -/
def Seq.move {Ht : Type} [Alphabet Ht] (n : ℤ) (s : Seq Ht) : Seq Ht where
  val k := s (n + k)
  rise k := by rw [← add_assoc]; exact s.rise (n + k)

/-- One sequence of states at every site. In the bit form: `V → ℤ → Bool`. -/
abbrev Bits (Ht : Type) [Alphabet Ht] (V : Type u) := V → Seq Ht

abbrev Env (Ht : Type) [Alphabet Ht] {V : Type u} (A : V → Type v) := Dirs A × Bits Ht V

/-- The network of the letters is the old one. This name makes `net.zsol`, `net.stat`, ... those of
this file, while `net.P`, `net.qsol`, ... stay those of `ArwStacks`. -/
abbrev Net (V : Type u) (A : V → Type v) := ArwStacks.Net V A

/-- The height of a state as a real number. -/
def bitReal {Ht : Type} [Alphabet Ht] (b : Ht) : ℝ := (hgt b : ℝ)

variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

def shiftBits (n : V → ℤ) (b : Bits Ht V) : Bits Ht V := fun i => (b i).move (n i)

/-- The hypothesis on the law of the heights. -/
structure Stationary (ν : Measure (Bits Ht V)) : Prop where
  prob : IsProbabilityMeasure ν
  shift : ∀ n : V → ℤ, MeasurePreserving (shiftBits n) ν ν

/-- Directions shifted by `m`, heights by `n`. -/
def shift (m n : V → ℤ) (ω : Env Ht A) : Env Ht A := (fun i k => ω.1 i (m i + k), shiftBits n ω.2)

/-- `b(z)`. -/
def bit (b : Bits Ht V) (z : V → ℤ) : V → ℤ := fun i => (hgt (b i (z i)) : ℤ)

/-- `z - b(z)`, the jumps out after `z` arrivals. -/
def dep (b : Bits Ht V) (z : V → ℤ) : V → ℤ := z - bit b z

/-- Jumps out after `z` further arrivals. -/
def dL (b : Bits Ht V) (z : V → ℤ) : V → ℤ := dep b z - dep b 0

def T (ω : Env Ht A) (z : V → ℤ) : Env Ht A := shift (dL ω.2 z) z ω

/-! ### The signed equations -/

namespace Net

variable (net : Net V A)

/-- The unconditioned product law. -/
noncomputable def law (ν : Measure (Bits Ht V)) : Measure (Env Ht A) :=
  (ArwStacks.Net.dirLaw net).prod ν

/-- Supersolution of `z = t + arr (z - b(z))`. -/
def Super (ω : Env Ht A) (t z : V → ℤ) : Prop := ∀ j, t j + net.arr ω.1 (dep ω.2 z) j ≤ z j

noncomputable def zsol (ω : Env Ht A) (t : V → ℤ) : V → ℤ := least {z | net.Super ω t z}

noncomputable def ysol (ω : Env Ht A) (t : V → ℤ) : V → ℤ := dep ω.2 (net.zsol ω t)

/-- The terminal states. -/
noncomputable def eta (ω : Env Ht A) (t : V → ℤ) : V → Ht :=
  fun i => ω.2 i (net.zsol ω t i)

/-- No directed cycle among the letters at index zero. -/
def Fev : Set (Env Ht A) := {ω | net.Acyclic fun i => ω.1 i 0}

/-- No nonzero `w ≥ 0` can be taken back. -/
def Gev : Set (Env Ht A) :=
  {ω | ∀ w : V → ℕ, w ≠ 0 →
    ∃ j, -net.arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j < w j}

noncomputable def lawF (ν : Measure (Bits Ht V)) : Measure (Env Ht A) := (net.law ν)[|net.Fev]

noncomputable def lawG (ν : Measure (Bits Ht V)) : Measure (Env Ht A) := (net.law ν)[|net.Gev]

noncomputable def H (ω : Env Ht A) (z : V → ℤ) : V → ℤ := z - net.arr ω.1 (dL ω.2 z)

noncomputable def zL (ω : Env Ht A) (t : V → ℤ) : V → ℤ := least {z | t ≤ net.H ω z}

/-- The shift by the solution of `z = t + arr (z - b(z))`. -/
noncomputable def Phi (t : V → ℤ) (ω : Env Ht A) : Env Ht A :=
  shift (net.ysol ω t) (net.zsol ω t) ω

/-- The law of the terminal heights. -/
noncomputable def stat (ν : Measure (Bits Ht V)) : Measure (V → Ht) :=
  Measure.map (fun ω => net.eta ω 1) (net.lawF ν)

/-- Restriction to a set of sites: letters leaving the set go to the sink. -/
def restrict (S : Finset V) : Net S (fun i => A i.1) := ArwStacks.Net.restrict net S

/-- The environment after popping. Positive directions are kept. -/
noncomputable def popped (ω : Env Ht A) : Env Ht A :=
  (fun i l => if l ≤ 0 then ω.1 i (l - net.kappa ω.1 i) else ω.1 i l,
    fun i => (ω.2 i).move (-(net.kappa ω.1 i : ℤ)))

/-- The translation by the ordinary walk solution with source `s`. -/
noncomputable def R (s : V → ℤ) (ω : Env Ht A) : Env Ht A :=
  shift (net.qsol ω.1 s) (net.qsol ω.1 s) ω

/-- The letters after the terminal state of the source `t`: the next one has the index `0`. -/
noncomputable def restDirs (ω : Env Ht A) (t : V → ℤ) : ∀ i, ℕ → A i :=
  fun i n => ω.1 i (net.ysol ω t i + (n + 1))

/-- The heights from the terminal state of the source `t` on: the present one has the index `0`. -/
noncomputable def restHeights (ω : Env Ht A) (t : V → ℤ) : V → ℕ → Ht :=
  fun i n => ω.2 i (net.zsol ω t i + n)

end Net

def restrictEnv (S : Finset V) (ω : Env Ht A) : Env Ht (fun i : S => A i.1) :=
  (fun i => ω.1 i.1, fun i => ω.2 i.1)

noncomputable def restrictBits (S : Finset V) (ν : Measure (Bits Ht V)) : Measure (Bits Ht S) :=
  Measure.map (fun b (i : S) => b i.1) ν

/-! ### Independent copies of one law at the sites -/

/-- The law of the sequence at one site is invariant under shifts. -/
structure SiteStationary (κ : Measure (Seq Ht)) : Prop where
  prob : IsProbabilityMeasure κ
  shift : ∀ n : ℤ, MeasurePreserving (Seq.move n) κ κ

/-- Independent copies of the law `κ` at the sites. In the bit form: `iidBits` or `parityBits`. -/
noncomputable def prodLaw (κ : Measure (Seq Ht)) (V : Type u) : Measure (Bits Ht V) :=
  Measure.infinitePi fun _ => κ

/-! ### The law of the heights: stationary chains, independent over the sites -/

/-- The matrix of the rule as a kernel. -/
noncomputable def rowKernel (R : Rule) : Kernel (Fin (R.B + 1)) (Fin (R.B + 1)) :=
  Kernel.ofFunOfCountable fun h => (R.K h).toMeasure

instance (R : Rule) : IsMarkovKernel (rowKernel R) :=
  ⟨fun h => PMF.toMeasure.isProbabilityMeasure (R.K h)⟩

/-- `κ` is the law of the two-sided stationary chain with the matrix of the rule and the invariant
probability `mu`: every finite window has the law of the chain started from `mu`. The place `a` of
the window is arbitrary, so `κ` is invariant under shifts. -/
structure IsSiteLaw (R : Rule) (mu : PMF (Fin (R.B + 1))) (κ : Measure (Seq (Fin (R.B + 1)))) : Prop where
  invariant : mu.bind R.K = mu
  prob : IsProbabilityMeasure κ
  window : ∀ (a : ℤ) (n : ℕ) (h : Fin (n + 1) → Fin (R.B + 1)),
    κ {s | ∀ i : Fin (n + 1), s (a + (i : ℕ)) = h i}
      = mu (h 0) * ∏ i : Fin n, R.K (h i.castSucc) (h i.succ)

/-- The law of the two-sided stationary chain. That it exists is `P3a1_holds`; `0` if it did not. -/
noncomputable def siteLaw (R : Rule) : Measure (Seq (Fin (R.B + 1))) :=
  if h : ∃ κ, ∃ mu, IsSiteLaw R mu κ then h.choose else 0

/-- Independent stationary chains at the sites. -/
noncomputable def nuK (R : Rule) (V : Type u) : Measure (Bits (Fin (R.B + 1)) V) :=
  prodLaw (siteLaw R) V

/-- The law of the forward chain from the height `h`; the index `0` is `h`. -/
noncomputable def chainLaw (R : Rule) (h : Fin (R.B + 1)) : Measure (ℕ → Fin (R.B + 1)) :=
  Kernel.trajMeasure (X := fun _ => Fin (R.B + 1)) (Measure.dirac h) fun n =>
    (rowKernel R).comap (fun x : Finset.Iic n → Fin (R.B + 1) => x ⟨n, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)

/-- The chains of the rule from the heights `x`, forward and independent; the index `0` is `x`. -/
noncomputable def heightStack (R : Rule) (x : V → Fin (R.B + 1)) :
    Measure (V → ℕ → Fin (R.B + 1)) :=
  Measure.infinitePi fun i => chainLaw R (x i)

/-- Fresh letters at the indices `0, 1, ...`. -/
noncomputable def dirStack (net : Net V A) : Measure (∀ i, ℕ → A i) :=
  Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure

/-! ### The walk on `V ⊆ ℤ^d` -/

/-- Simple random walk killed on leaving `V`, the old network. -/
noncomputable def gridNet (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    Net V (fun _ => Fin d × Bool) := ArwStacks.gridNet d V

/-- `π_V` as weights: the terminal law on `V` for the rule `R`. -/
noncomputable def statVec (R : Rule) {d : ℕ} [NeZero d] (V : Finset (Site d)) :
    Heights R V → ℝ :=
  fun x => ((gridNet d V).stat (nuK R V) {x}).toReal

/-- The state after `t` steps of stabilization, read from given letters `e` and heights `b`: the
arrival at `i` replaces the height by `b i 1` and uses the next letters of `i`. The site is that of
`StoredChips.step`. -/
noncomputable def fwd {R : Rule} {d : ℕ} {V : Finset (Site d)} :
    ℕ → State R V → (V → ℕ → Fin d × Bool) → (V → ℕ → Fin (R.B + 1)) → State R V
  | 0, s, _, _ => s
  | t + 1, s, e, b =>
    if h : ∃ i, 1 ≤ s.2 i then
      fwd t
        (receive s h.choose (b h.choose 1)
          fun n : Fin ((s.1 h.choose : ℕ) + 1 - b h.choose 1) => e h.choose n)
        (Function.update e h.choose
          fun n => e h.choose (n + ((s.1 h.choose : ℕ) + 1 - b h.choose 1)))
        (Function.update b h.choose fun n => b h.choose (n + 1))
    else s

/-! ### Statements on potentials and on the laws on cubes -/

variable {d : ℕ}

/-- The average over the cube `C` of side `r` of `|G_C (η - ρ)|`, divided by `r^2`. -/
noncomputable def meanPot (d r : ℕ) (ρ : ℝ) (η : cube d r → Ht) : ℝ :=
  (∑ x, |pot d (cube d r) (fun y => bitReal (η y) - ρ) x|) / (r : ℝ) ^ (d + 2)

/-- The average height minus `ρ`. -/
noncomputable def dev (d : ℕ) (V : Finset (Site d)) (ρ : ℝ) (η : V → Ht) : ℝ :=
  (∑ x, bitReal (η x)) / (V.card : ℝ) - ρ

/-- One of the copies of the cube of side `N`: spacing `N + 1`, the first one starts at
`(1, ..., 1)`. -/
def copy (d N : ℕ) (k : Site d) : Finset (Site d) :=
  ArwDensity.shift d (fun i => ((N : ℤ) + 1) * k i + 1) (cube d N)

/-- The `m ^ d` copies. -/
def copies (d N m : ℕ) : Finset (Site d) := (cube d m).biUnion (copy d N)

/-- The decoupling lemma for one law of the heights on every finite set, in the form of
`ArwStacks.TestFrom`; see there for the order of the choices. -/
def TestFrom (d : ℕ) [NeZero d] (C : ℝ) (ν : ∀ V : Finset (Site d), Measure (Bits Ht V)) : Prop :=
  ∀ K0 : ℕ, 1 ≤ K0 → ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∃ δ : ℕ → ℝ, (∀ r, 0 ≤ δ r) ∧ Tendsto δ atTop (𝓝 0) ∧ ∃ r0 : ℕ, 1 ≤ r0 ∧
  ∀ r N : ℕ, r0 ≤ r → 1 ≤ N → (N ≤ K0 * r ∨ N ≤ bigSide d r) →
  ∀ ξ : cube d N → Ht,
  ∃ EA : ∀ z : Site d, Set (Env Ht fun _ : ArwDensity.shift d z (cube d r) => Fin d × Bool),
    (∀ z, MeasurableSet (EA z)) ∧
    (∀ Z : Finset (Site d), (∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d N) →
      (Z : Set (Site d)).PairwiseDisjoint (fun z => ArwDensity.shift d z (cube d r)) →
      ∀ E : Set (cube d N → Ht),
        (∀ η ∈ E, ∀ z ∈ Z, ∀ x ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r)),
          |pot d (cube d N) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2) →
        (N ≤ K0 * r ∨ ∀ η ∈ E, ∀ x,
          |pot d (cube d N) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2) →
        (gridNet d (cube d N)).stat (ν (cube d N)) E
          ≤ 2 * ∏ z ∈ Z,
              (gridNet d (ArwDensity.shift d z (cube d r))).law
                (ν (ArwDensity.shift d z (cube d r))) (EA z)) ∧
    ∀ (z : Site d) (hz : ArwDensity.shift d z (cube d r) ⊆ cube d N),
      let A := ArwDensity.shift d z (cube d r)
      let P := (gridNet d A).law (ν A) (EA z)
      let π := (gridNet d A).stat (ν A)
      let v : (A → Ht) → A → ℝ := fun ζ x => bitReal (ξ ⟨x, hz x.2⟩) - bitReal (ζ x)
      P ≤ π {ζ | dPos r A (v ζ) ≤ C * ε} + ENNReal.ofReal (δ r) ∧
      P ≤ π {ζ | dNeg r A (v ζ) ≤ C * ε} + ENNReal.ofReal (δ r) ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        P ≤ π {ζ | dAbs r A (v ζ) ≤ b} + ENNReal.ofReal (C * ε / b + δ r)

/-- The hypothesis of `ThermoFrom` holds for some density between `0` and the bound of the heights and some sequence of cubes. -/
def FirstFrom (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits Ht V)) : Prop :=
  ∃ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht), ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => (gridNet d (cube d (r j))).stat (ν (cube d (r j)))
      {η | ε < meanPot d (r j) ρ η}) atTop (𝓝 0)

/-- The average height on the cube of side `n` at the origin concentrates at `ρ`, for large `n`. -/
def BoxConcentration (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits Ht V))
    (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    (gridNet d (cube d n)).stat (ν (cube d n))
        {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))

/-- Smallness along one sequence of cubes gives concentration on all large cubes. -/
def ThermoFrom (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits Ht V)) : Prop :=
  ∀ ρ ∈ Set.Icc (0 : ℝ) (topHgt Ht), ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
        (gridNet d (cube d (r j))).stat (ν (cube d (r j))) {η | ε < meanPot d (r j) ρ η})
      atTop (𝓝 0)) →
    BoxConcentration d ν ρ

end HeightStacks
