/-
The density along a sequence of cubes (`p:first`, l.574-613), in steps.  Definitions and
`def ... : Prop` only; `FirstRoot.lean` proves `FirstARW` and `FirstSSM` from the steps and from
`GoodScale`, `TestARW`, `TestSSM`, `PotentialNet`, `StatRelabel` and `GridTranslate`.

The text treats a general stack model; here `ν` is the law of the bits on every finite set.
-/
import ArwStacks.Statements

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

/-- The law of the bits on every finite set of sites. -/
abbrev Bitlaw (d : ℕ) := ∀ V : Finset (Site d), Measure (Bits V)

variable (d : ℕ) [NeZero d]

/-- The terminal law of the walk on `V`. -/
noncomputable abbrev law (ν : Bitlaw d) (V : Finset (Site d)) : Measure (V → Bool) :=
  (gridNet d V).stat (ν V)

/-- The bits seen on a smaller set. -/
def res {U A : Finset (Site d)} (h : A ⊆ U) (η : U → Bool) : A → Bool :=
  fun x => η ⟨x.1, h x.2⟩

/-- A polynomial at a lattice point. -/
noncomputable def ev (q : MvPolynomial (Fin d) ℝ) (x : Site d) : ℝ :=
  MvPolynomial.eval (fun i => (x i : ℝ)) q

/-- `D_A(ζ - c) ≤ t`. -/
def close (r : ℕ) (A : Finset (Site d)) (c t : ℝ) : Set (A → Bool) :=
  {ζ | dAbs r A (fun x => bitReal (ζ x) - c) ≤ t}

/-- The terminal law of a translate is the translated terminal law. -/
def Inv (ν : Bitlaw d) : Prop :=
  ∀ (V : Finset (Site d)) (z : Site d),
    ∃ e : V ≃ ArwDensity.shift d z V, (∀ i, (e i : Site d) = (i : Site d) + z) ∧
      law d ν (ArwDensity.shift d z V) = Measure.map (relabel e) (law d ν V)

/-- `e:bad_conc` (l.584). -/
def Bad (ν : Bitlaw d) (b p : ℝ) (r1 : ℕ) : Prop :=
  ∀ r : ℕ, r1 ≤ r → ∀ c : ℝ,
    law d ν (cube d r) (close d r (cube d r) c (2 * b)) ≤ ENNReal.ofReal (1 - p)

/-- `e:bad_conc` on every translate. -/
def BadAll (ν : Bitlaw d) (b p : ℝ) (r1 : ℕ) : Prop :=
  ∀ r : ℕ, r1 ≤ r → ∀ (z : Site d) (c : ℝ),
    law d ν (ArwDensity.shift d z (cube d r))
      (close d r (ArwDensity.shift d z (cube d r)) c (2 * b)) ≤ ENNReal.ofReal (1 - p)

/-- The conclusion of Step 1 (l.582). -/
def Concentrated (ν : Bitlaw d) : Prop :=
  ∀ b p : ℝ, 0 < b → b < 1 → 0 < p → p < 1 → ∀ r1 : ℕ, ∃ r ≥ r1, ∃ c : ℝ,
    ENNReal.ofReal (1 - p) < law d ν (cube d r) (close d r (cube d r) c (2 * b))

/-- The configurations on the cube of side `2 ^ n` which have the property of `l:good` at the
scale `j` (l.551-555). -/
def Good (n j : ℕ) (τ : ℝ) : Set (cube d (2 ^ n) → Bool) :=
  {η | ∃ K ⊆ cube d (2 ^ j), (2 ^ j) ^ d ≤ 2 * K.card ∧
    ∀ k ∈ K, ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ 2 ∧
      ∀ x ∈ innerCube (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (2 ^ (n - j)) 1,
        |ext0 (cube d (2 ^ n)) (pot d (cube d (2 ^ n)) fun y => bitReal (η y)) x - ev d q x|
          ≤ τ * ((2 ^ (n - j) : ℕ) : ℝ) ^ 2}

/-! ### Facts on the terminal law -/

/-- The terminal law is a probability. -/
def StatProb : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (ν : Measure (Bits V)), Stationary ν →
    IsProbabilityMeasure ((gridNet d V).stat ν)

/-- Both laws of the bits give translation invariant terminal laws. -/
def LawMoved : Prop :=
  ∀ (d : ℕ) [NeZero d],
    (∀ s : ℝ, Inv d fun _ => iidBits fun _ => s) ∧ Inv d fun _ => parityBits

/-- `e:bad_conc` moves with the cube. -/
def BadMoved : Prop :=
  ∀ (d : ℕ) [NeZero d] (ν : Bitlaw d), Inv d ν → ∀ b p : ℝ, ∀ r1 : ℕ,
    Bad d ν b p r1 → BadAll d ν b p r1

/-! ### The classes (l.586-600) -/

/-- Item 3 (l.591): boundedly many functions approximate `q - g` for all quadratic `q` which are
within `A` of `g`. -/
def PolyCover : Prop :=
  ∀ d : ℕ, ∃ D : ℕ, ∀ (S : Finset (Site d)) (g : Site d → ℝ) (A η : ℝ), 0 ≤ A → 0 < η →
    ∃ T : Finset (Site d → ℝ), (T.card : ℝ) ≤ (1 + 2 * A / η) ^ D ∧
      ∀ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ 2 → (∀ x ∈ S, |ev d q x - g x| ≤ A) →
        ∃ t ∈ T, ∀ x ∈ S, |ev d q x - g x - t x| ≤ η

/-- A potential close to a quadratic polynomial near `A` is the potential of a constant there
(l.602-605). -/
def SubFit : Prop :=
  ∀ (d : ℕ) [NeZero d] (V A : Finset (Site d)) (h : A ⊆ V) (v : V → ℝ)
    (q : MvPolynomial (Fin d) ℝ), q.totalDegree ≤ 2 → (∀ x ∈ A, ∀ a, nbr x a ∈ V) →
    ∀ e : ℝ, (∀ x ∈ nearSet V A, |pot d V v x - ev d q x| ≤ e) →
      ∃ c : ℝ, ∀ x : A, |pot d A (fun y => v ⟨y.1, h y.2⟩ - c) x| ≤ 2 * e

/-- The subcubes of side `r = 2 ^ (n - j - κ)` in the middle of the cubes of side `2 ^ (n - j)`
(l.600). -/
def Tiles : Prop :=
  ∀ (d n j κ : ℕ), 3 ≤ κ → j + κ ≤ n →
    ∃ Z : Site d → Finset (Site d),
      (∀ k ∈ cube d (2 ^ j), (Z k).card = (2 ^ (κ - 2)) ^ d) ∧
      (∀ k ∈ cube d (2 ^ j), ∀ k' ∈ cube d (2 ^ j), k ≠ k' → Disjoint (Z k) (Z k')) ∧
      (∀ k ∈ cube d (2 ^ j), ∀ z ∈ Z k,
        ArwDensity.shift d z (cube d (2 ^ (n - j - κ))) ⊆ cube d (2 ^ n) ∧
        ∀ x ∈ ArwDensity.shift d z (cube d (2 ^ (n - j - κ))),
          x ∈ innerCube (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (2 ^ (n - j)) 1 ∧
          ∀ a, nbr x a ∈ innerCube (fun i => ((2 ^ (n - j) : ℕ) : ℤ) * k i) (2 ^ (n - j)) 1 ∧
            nbr x a ∈ cube d (2 ^ n)) ∧
      ∀ k ∈ cube d (2 ^ j), ∀ k' ∈ cube d (2 ^ j), ∀ z ∈ Z k, ∀ z' ∈ Z k', z ≠ z' →
        Disjoint (ArwDensity.shift d z (cube d (2 ^ (n - j - κ))))
          (ArwDensity.shift d z' (cube d (2 ^ (n - j - κ))))

/-! ### One class and one scale (l.600-606) -/

/-- The bound of one class, with `p:test`. -/
def ClassBound : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (C : ℝ) (ν : Bitlaw d), 0 < C → TestFrom d C ν →
    ∀ K0 : ℕ, 1 ≤ K0 → ∀ ε b p : ℝ, 0 < ε → ε < 1 → ε ≤ b → b ≤ 1 → 0 < p → p < 1 →
    C * ε / b ≤ p / 4 →
    ∃ r0 : ℕ, ∀ r N : ℕ, r0 ≤ r → 1 ≤ N → N ≤ K0 * r → ∀ (ξ : cube d N → Bool)
      (Z : Finset (Site d)), (∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d N) →
      (Z : Set (Site d)).PairwiseDisjoint (fun z => ArwDensity.shift d z (cube d r)) →
      ∀ c : Site d → ℝ,
      (∀ z ∈ Z, ∀ h : ArwDensity.shift d z (cube d r) ⊆ cube d N,
        res d h ξ ∈ close d r (ArwDensity.shift d z (cube d r)) (c z) (ε / 8)) →
      (∀ z ∈ Z, law d ν (ArwDensity.shift d z (cube d r))
        (close d r (ArwDensity.shift d z (cube d r)) (c z) (2 * b)) ≤ ENNReal.ofReal (1 - p)) →
      ∀ E : Set (cube d N → Bool),
        (∀ η ∈ E, ∀ z ∈ Z, ∀ x ∈ nearSet (cube d N) (ArwDensity.shift d z (cube d r)),
          |pot d (cube d N) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2) →
        law d ν (cube d N) E ≤ 2 * ENNReal.ofReal (1 - p / 2) ^ Z.card

/-- All classes of one scale: `e:class_count` times the bound of a class (l.595-607). -/
def ScaleBound : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ C4 : ℝ, 0 < C4 ∧ ∀ (C : ℝ) (ν : Bitlaw d), 0 < C →
    TestFrom d C ν → ∀ ε b p : ℝ, 0 < ε → ε < 1 → ε ≤ b → b ≤ 1 → 0 < p → p < 1 →
    C * ε / b ≤ p / 4 → ∀ r1 : ℕ, BadAll d ν b p r1 → ∀ κ : ℕ, 3 ≤ κ → ∀ J : ℕ,
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ j < J, j ≤ n →
      law d ν (cube d (2 ^ n)) (Good d n j (ε / (16 * ((2 : ℝ) ^ κ) ^ 2)))
        ≤ ENNReal.ofReal (2 * Real.exp
            ((C4 * (1 + Real.log ((2 : ℝ) ^ κ / ε)) - p * ((2 : ℝ) ^ κ / 4) ^ d / 4)
              * ((2 : ℝ) ^ j) ^ d))

/-- The choice of `K = 2 ^ κ` (l.608-611). -/
def Numbers : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ C4 ε p : ℝ, 0 < C4 → 0 < ε → ε < 1 → 0 < p → ∃ κ : ℕ, 3 ≤ κ ∧ ∀ J : ℕ,
    ∑ j ∈ Finset.range J, 2 * Real.exp
      ((C4 * (1 + Real.log ((2 : ℝ) ^ κ / ε)) - p * ((2 : ℝ) ^ κ / 4) ^ d / 4)
        * ((2 : ℝ) ^ j) ^ d) < 1

/-! ### Step 2 (l.611-613) -/

/-- `D_r(1)` is of order one. -/
def MassBounds : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ c C : ℝ, 0 < c ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
    c ≤ dAbs r (cube d r) (fun _ => 1) ∧ dAbs r (cube d r) (fun _ => 1) ≤ C

/-- The limit of the constants. -/
def Limit : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ ν : Bitlaw d,
    (∀ V, IsProbabilityMeasure (law d ν V)) → Concentrated d ν → FirstFrom d ν

end Fi

end ArwStacks
