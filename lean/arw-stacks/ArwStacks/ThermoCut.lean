/-
The lemma `t:thermo` of the text (l.617-657, without `p:first`), in steps.  Definitions and
`def ... : Prop` only; `ThermoRoot.lean` proves `ThermoARW` and `ThermoSSM` from the steps and from
`TestARW` or `TestSSM`, `PotentialNet`, `Detect`, `StatRelabel`, `GridRestrict`, `GridTranslate` and
`StatProduct`.
-/
import ArwStacks.Statements

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

variable (d : ℕ) [NeZero d]

/-- The law of the bits: independent with parameter `s` for `some s` (activated random walk),
alternating with a random phase for `none` (stochastic sandpile). -/
noncomputable def bits (β : Option ℝ) {V : Type*} : Measure (Bits V) :=
  β.elim parityBits fun s => iidBits fun _ => s

/-- The terminal law of the walk on `V` with the bits of law `bits β`. -/
noncomputable abbrev law (β : Option ℝ) (V : Finset (Site d)) : Measure (V → Bool) :=
  (gridNet d V).stat (bits β)

/-- The bits seen on a smaller set. -/
def res {U A : Finset (Site d)} (h : A ⊆ U) (η : U → Bool) : A → Bool :=
  fun x => η ⟨x.1, h x.2⟩

/-- The density of ones on `V`, minus `ρ`. -/
noncomputable def dev (V : Finset (Site d)) (ρ : ℝ) (η : V → Bool) : ℝ :=
  (∑ x, bitReal (η x)) / (V.card : ℝ) - ρ

/-- One of the copies of the cube of side `R`: spacing `R + 1`, the first one starts at
`(1, ..., 1)`. -/
def copy (R : ℕ) (k : Site d) : Finset (Site d) :=
  ArwDensity.shift d (fun i => ((R : ℤ) + 1) * k i + 1) (cube d R)

/-- The `m ^ d` copies (l.646). -/
def copies (R m : ℕ) : Finset (Site d) := (cube d m).biUnion (copy d R)

/-- The sites of `U` outside `A` can be deleted one by one, each next to a site which is already
outside. -/
def Peel (U A : Finset (Site d)) : Prop :=
  ∀ D : Finset (Site d), D.Nonempty → D ⊆ U \ A → ∃ x ∈ D, ∃ y, Adj x y ∧ y ∉ D ∧ y ∉ A

/-! ### The law on translates, on subsets and on separated sets -/

/-- The terminal law of a translate. -/
def Moved : Prop :=
  ∀ (d : ℕ) [NeZero d] (β : Option ℝ) (V : Finset (Site d)) (z : Site d),
    ∃ e : V ≃ ArwDensity.shift d z V, (∀ i, (e i : Site d) = (i : Site d) + z) ∧
      law d β (ArwDensity.shift d z V) = Measure.map (relabel e) (law d β V)

/-- The deletion bound (l.644) for two finite sets. -/
def Delete : Prop :=
  ∀ (d : ℕ) [NeZero d] (β : Option ℝ) (U A : Finset (Site d)) (h : A ⊆ U) (F : Set (A → Bool)),
    law d β U {η | res d h η ∈ F}
      ≤ ENNReal.ofReal ((1 - walk d A).det / (1 - walk d U).det) * law d β A F

/-- The ratio of determinants is at most `2d` for each deleted site (l.645-650). -/
def DetRatio : Prop :=
  ∀ (d : ℕ) [NeZero d] (U A : Finset (Site d)), A ⊆ U → Peel d U A →
    (1 - walk d A).det / (1 - walk d U).det ≤ (2 * (d : ℝ)) ^ (U \ A).card

/-- On sets with no edge between them the events are at most independent (l.652). -/
def Separated : Prop :=
  ∀ (d : ℕ) [NeZero d] (β : Option ℝ) (J : Finset (Site d)) (A : Site d → Finset (Site d)),
    (∀ k ∈ J, ∀ k' ∈ J, k ≠ k' → ∀ x ∈ A k, ∀ y ∈ A k', x ≠ y ∧ ¬Adj x y) →
    ∀ (F : ∀ k, Set (A k → Bool)) (I : Finset (Site d)), I ⊆ J →
      law d β (J.biUnion A) {η | ∀ k ∈ I, ∀ h : A k ⊆ J.biUnion A, res d h η ∈ F k}
        ≤ ∏ k ∈ I, law d β (A k) (F k)

/-! ### The copies in a large cube -/

/-- The geometry of l.646-650. -/
def GridFacts : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ R n : ℕ, 1 ≤ R →
    (∀ k ∈ cube d (n / (R + 1)), copy d R k ⊆ cube d n) ∧
    (∀ k ∈ cube d (n / (R + 1)), ∀ k' ∈ cube d (n / (R + 1)), k ≠ k' →
      ∀ x ∈ copy d R k, ∀ y ∈ copy d R k', x ≠ y ∧ ¬Adj x y) ∧
    Peel d (cube d n) (copies d R (n / (R + 1))) ∧
    (cube d n \ copies d R (n / (R + 1))).card ≤ d * (n / (R + 1) + R) * n ^ (d - 1)

/-- The part of `GridFacts` which holds in every dimension. -/
def GridFactsAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ R n : ℕ, 1 ≤ R →
    (∀ k ∈ cube d (n / (R + 1)), copy d R k ⊆ cube d n) ∧
    (∀ k ∈ cube d (n / (R + 1)), ∀ k' ∈ cube d (n / (R + 1)), k ≠ k' →
      ∀ x ∈ copy d R k, ∀ y ∈ copy d R k', x ≠ y ∧ ¬Adj x y) ∧
    (cube d n \ copies d R (n / (R + 1))).card ≤ d * (n / (R + 1) + R) * n ^ (d - 1)

/-- In dimension at least two the sites outside the copies can be deleted one by one. -/
def GridPeel : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ R n : ℕ, 1 ≤ R →
    Peel d (cube d n) (copies d R (n / (R + 1)))

/-- Dimension one: the ratio of the determinants for the copies in an interval. A site which
separates two copies costs `2 (R + 1)`, a site of the excess strip costs `2`. -/
def DetRatioLine : Prop :=
  ∀ R n : ℕ, 1 ≤ R →
    (1 - walk 1 (copies 1 R (n / (R + 1)))).det / (1 - walk 1 (cube 1 n)).det
      ≤ (2 * ((R : ℝ) + 1)) ^ (n / (R + 1)) * 2 ^ (n - n / (R + 1) * (R + 1))

/-- A deviation of the density on the large cube forces many copies to deviate (l.651). -/
def BadCubes : Prop :=
  ∀ (d : ℕ) [NeZero d] (R n : ℕ), 1 ≤ R → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < 1 →
    (∀ k ∈ cube d (n / (R + 1)), copy d R k ⊆ cube d n) →
    (∀ k ∈ cube d (n / (R + 1)), ∀ k' ∈ cube d (n / (R + 1)), k ≠ k' →
      ∀ x ∈ copy d R k, ∀ y ∈ copy d R k', x ≠ y ∧ ¬Adj x y) →
    ((cube d n \ copies d R (n / (R + 1))).card : ℝ) ≤ δ / 4 * (n : ℝ) ^ d →
    ∀ η : cube d n → Bool, δ < |dev d (cube d n) ρ η| →
      ∃ I ⊆ cube d (n / (R + 1)), δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d ≤ I.card ∧
        ∀ k ∈ I, ∀ h : copy d R k ⊆ cube d n, δ / 2 < |dev d (copy d R k) ρ (res d h η)|

/-- Step 3 (l.644-655): the large cube, given a bound for every copy and a bound `Q` for the ratio
of the determinants. -/
def GridBound : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ β : Option ℝ, ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ R n : ℕ, 1 ≤ R →
    ((cube d n \ copies d R (n / (R + 1))).card : ℝ) ≤ δ / 4 * (n : ℝ) ^ d →
    ∀ Q : ℝ≥0∞,
      ENNReal.ofReal ((1 - walk d (copies d R (n / (R + 1)))).det / (1 - walk d (cube d n)).det) ≤ Q →
    ∀ q : ℝ≥0∞, q ≤ 1 →
    (∀ k ∈ cube d (n / (R + 1)),
      law d β (copy d R k) {η | δ / 2 < |dev d (copy d R k) ρ η|} ≤ q) →
    law d β (cube d n) {η | δ < |dev d (cube d n) ρ η|}
      ≤ Q * 2 ^ ((n / (R + 1)) ^ d) * q ^ ⌈δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊

/-- The numbers of l.655: the exponent is of order `-n ^ d`. -/
def Rate : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ r2 : ℕ, 1 ≤ r2 ∧ ∀ r : ℕ, r2 ≤ r →
    ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      let m := n / (r ^ (d + 2) + 1)
      let B := d * (m + r ^ (d + 2)) * n ^ (d - 1)
      (B : ℝ) ≤ δ / 4 * (n : ℝ) ^ d ∧
      (2 * (d : ℝ≥0∞)) ^ B * 2 ^ (m ^ d)
          * ENNReal.ofReal (Real.exp (-((r ^ (d * (d + 1)) : ℕ) : ℝ))) ^ ⌈δ / 4 * (m : ℝ) ^ d⌉₊
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))

/-- Dimension one: the numbers, with the side `bigSide 1 r` and `manyCount 1 r` small cubes. -/
def RateLine : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ r2 : ℕ, 1 ≤ r2 ∧ ∀ r : ℕ, r2 ≤ r →
    ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      let R := bigSide 1 r
      let m := n / (R + 1)
      ((m + R : ℕ) : ℝ) ≤ δ / 4 * (n : ℝ) ∧
      ENNReal.ofReal ((2 * ((R : ℝ) + 1)) ^ m * 2 ^ (n - m * (R + 1))) * 2 ^ m
          * ENNReal.ofReal (Real.exp (-((manyCount 1 r : ℕ) : ℝ))) ^ ⌈δ / 4 * (m : ℝ)⌉₊
        ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ)))

/-! ### One large cube (l.623-642) -/

/-- Step 2, the part without probability (l.633-640): a configuration close to `ξ` with a deviating
density gives many disjoint cubes of side `r` on which `ξ` itself is detected.  `σ` is the sign of
the deviation; the hypothesis on `c` is the conclusion of `Detect` at the side `r`. -/
def Many : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ δ c ε σ : ℝ, 0 < δ → 0 < c →
    2 * ε ≤ c / 2 → (σ = 1 ∨ σ = -1) → ∀ r : ℕ, 1 ≤ r →
    (∀ (z : Site d) (v : ArwDensity.shift d z (cube d r) → ℝ),
      (∀ x, |v x| ≤ 1) → δ / 2 * (r : ℝ) ^ d ≤ ∑ x, v x →
        c * (r : ℝ) ^ (d + 2) ≤ ∑ x, max (pot d (ArwDensity.shift d z (cube d r)) v x) 0) →
    ∀ η ξ : cube d (bigSide d r) → Bool,
    (∀ x, |pot d (cube d (bigSide d r)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
      ≤ ε * (r : ℝ) ^ 2) →
    δ < σ * dev d (cube d (bigSide d r)) ρ η →
    ∃ Z : Finset (Site d),
      (∀ z ∈ Z, ArwDensity.shift d z (cube d r) ⊆ cube d (bigSide d r)) ∧
      (Z : Set (Site d)).PairwiseDisjoint (fun z => ArwDensity.shift d z (cube d r)) ∧
      δ / 2 * ((manyCount d r : ℕ) : ℝ) ≤ Z.card ∧
      ∀ z ∈ Z, ∀ h : ArwDensity.shift d z (cube d r) ⊆ cube d (bigSide d r),
        c / 2 ≤ dPos r (ArwDensity.shift d z (cube d r))
          (fun x => σ * (bitReal (res d h ξ x) - ρ))

/-- Step 2 for one element `ξ` of the net (l.640-642), with `p:test`.  `p` bounds the probability
`p_r` of the text on every translate. -/
def OneConfig : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (C : ℝ) (β : Option ℝ), 0 < C → TestFrom d C (fun _ => bits β) →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ δ c ε σ : ℝ, 0 < δ → 0 < c → 0 < ε → ε < 1 → 2 * ε ≤ c / 2 →
    C * ε ≤ c / 4 → (σ = 1 ∨ σ = -1) →
    ∃ δt : ℕ → ℝ, Tendsto δt atTop (𝓝 0) ∧ ∃ r0 : ℕ, ∀ r : ℕ, r0 ≤ r →
    (∀ (z : Site d) (v : ArwDensity.shift d z (cube d r) → ℝ),
      (∀ x, |v x| ≤ 1) → δ / 2 * (r : ℝ) ^ d ≤ ∑ x, v x →
        c * (r : ℝ) ^ (d + 2) ≤ ∑ x, max (pot d (ArwDensity.shift d z (cube d r)) v x) 0) →
    ∀ p : ℝ≥0∞, p ≤ 1 →
    (∀ z : Site d, law d β (ArwDensity.shift d z (cube d r))
        {ζ | c / 4 ≤ dAbs r (ArwDensity.shift d z (cube d r)) (fun x => bitReal (ζ x) - ρ)}
      + ENNReal.ofReal (δt r) ≤ p) →
    ∀ ξ : cube d (bigSide d r) → Bool,
      law d β (cube d (bigSide d r))
        {η | (∀ x, |pot d (cube d (bigSide d r)) (fun y => bitReal (η y) - bitReal (ξ y)) x|
              ≤ ε * (r : ℝ) ^ 2) ∧ δ < σ * dev d (cube d (bigSide d r)) ρ η}
        ≤ 2 * p ^ ⌈δ / 2 * ((manyCount d r : ℕ) : ℝ)⌉₊

/-- The claim `e:amp` (l.635), for arbitrarily large `r`. -/
def Amplified (β : Option ℝ) (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ r2 : ℕ, ∃ r ≥ r2,
    law d β (cube d (bigSide d r)) {η | δ < |dev d (cube d (bigSide d r)) ρ η|}
      ≤ ENNReal.ofReal (Real.exp (-((manyCount d r : ℕ) : ℝ)))

/-- `e:amp` from the hypothesis of `ThermoFrom`, for a law of the bits for which `p:test` holds. -/
def Amplify : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ β : Option ℝ,
    (∃ C : ℝ, 0 < C ∧ TestFrom d C fun _ => bits β) → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j => law d β (cube d (r j))
      {η | ε < meanPot d (r j) ρ η}) atTop (𝓝 0)) →
    Amplified d β ρ

end Th

end ArwStacks
