/-
The decoupling proposition in steps. Each step is a statement `def ... : Prop`; nothing is
proved in this file. `S1Root` shows that the steps give `TestARW` and `TestSSM`.

`V` is the big cube, `A` a small one, `r` the side of the small
cube, `ξ` the fixed configuration, `m` and `k` the integers with `B = 2 d m` and `m0 = 2 d k`.
-/
import ArwStacks.Statements

open MeasureTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- Environments of the walk on `V`. -/
abbrev GridEnv (d : ℕ) (V : Finset (Site d)) := Env fun _ : V => Fin d × Bool

/-! ### Objects -/

section
variable {d : ℕ}

/-- The number of steps from `x` which leave `V`; `p_V (x) = exits V x / (2 d)`. -/
noncomputable def exits (V : Finset (Site d)) (x : V) : ℕ :=
  (Finset.univ.filter fun a : Fin d × Bool => nbr (x : Site d) a ∉ V).card

/-- The source `ξ - 2 d m p_V`. -/
noncomputable def src (V : Finset (Site d)) (ξ : V → Bool) (m : ℤ) : V → ℤ :=
  fun x => (if ξ x then 1 else 0) - m * exits V x

/-- `G_V (η - ξ)`. -/
noncomputable def diffPot (V : Finset (Site d)) (η ξ : V → Bool) : V → ℝ :=
  pot d V fun y => bitReal (η y) - bitReal (ξ y)

/-- Forget the sites of `V` outside `A`. -/
def resEnv {V A : Finset (Site d)} (h : A ⊆ V) (ω : GridEnv d V) : GridEnv d A :=
  (fun i => ω.1 ⟨i.1, h i.2⟩, fun i => ω.2 ⟨i.1, h i.2⟩)

/-- The two product laws of the bits, one for every finite set. -/
def BitFamily (ν : ∀ V : Finset (Site d), Measure (Bits V)) : Prop :=
  (∃ q : ℝ, ∀ V, ν V = iidBits fun _ => q) ∨ ∀ V, ν V = parityBits

variable [NeZero d]

/-- The departures are `-h` and are spread evenly over the directions, up to `err`, where
`h = G (η - t)` and `η` is the terminal state. -/
def InvGood (V : Finset (Site d)) (ω : GridEnv d V) (t : V → ℤ) (err : ℝ) : Prop :=
  ∀ i,
    |((gridNet d V).ysol ω t i : ℝ)
        + ∑ j, greenMat d V i j * (bitReal ((gridNet d V).eta ω t j) - (t j : ℝ))| ≤ err ∧
    ∀ a : Fin d × Bool,
      |(count (ω.1 i) {a} ((gridNet d V).ysol ω t i) : ℝ)
        - ((gridNet d V).p i a).toReal * ((gridNet d V).ysol ω t i : ℝ)| ≤ err

/-- Few letters are popped at every site, and the popped environment is good. -/
def LocalGood (V : Finset (Site d)) (ω : GridEnv d V) (t : V → ℤ) (err : ℝ) : Prop :=
  (∀ i, ((gridNet d V).kappa ω.1 i : ℝ) ≤ err) ∧ InvGood V ((gridNet d V).popped ω) t err

/-- On the sites of `W` the raw departures are about `-2 d m`, and `-m` in each direction. -/
def NearGood (V : Finset (Site d)) (ω : GridEnv d V) (t : V → ℤ) (m : ℕ) (W : Set V)
    (err : ℝ) : Prop :=
  ∀ i ∈ W, |((gridNet d V).ysol ω t i : ℝ) + 2 * d * m| ≤ 3 * err ∧
    ∀ a : Fin d × Bool, |(count (ω.1 i) {a} ((gridNet d V).ysol ω t i) : ℝ) + m| ≤ 4 * err

/-- The event `E_A`. -/
def EvA (A : Finset (Site d)) (ξ : A → Bool) (m k : ℕ) (err : ℝ) : Set (GridEnv d A) :=
  {ω | (∀ i, ((gridNet d A).ysol ω (src A ξ (m + k)) i : ℝ) ≤ -(2 * d * m) + 3 * err) ∧
    ∀ i, -(2 * d * m) - 3 * err ≤ ((gridNet d A).ysol ω (src A ξ (m - k)) i : ℝ)}

end

/-! ### The steps -/

/-- S1a. The Green matrix of the walk is symmetric and `G_V p_V = 1`. -/
def S1a : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)),
    (gridNet d V).green = greenMat d V ∧
    (∀ i j, (gridNet d V).P i j = (gridNet d V).P j i) ∧
    ∀ i, ∑ j, greenMat d V i j * (exits V j : ℝ) = 2 * d

/-- S1f. The numbers: every error is small for large `r`, uniformly in `N` between `r` and a
multiple of `r^(d+2)`. -/
def S1f : Prop :=
  ∀ (d K0 : ℕ) (C C0 c2 ε τ : ℝ), 1 ≤ d → 1 ≤ K0 → 0 < C → 0 < C0 → 0 < ε → 0 < τ →
  ∃ r0 : ℕ, 1 ≤ r0 ∧ ∀ r N : ℕ, r0 ≤ r → r ≤ N → N ≤ K0 * r ^ (d + 2) →
  ∀ B : ℝ, 4 * (r : ℝ) ^ 2 ≤ B → B ≤ c2 * (r : ℝ) ^ 2 →
    let g : ℝ := max 1 (C0 * Real.log (2 * N))
    let v : ℝ := (2 * d + 5) * Real.log (2 * N)
    let Λ : ℝ := C * (Real.sqrt (B * g * v) + g * v)
    1 ≤ v ∧ Λ ≤ ε * (r : ℝ) ^ 2 ∧ Λ ≤ B / 4 ∧
    C * ((2 * d + 1) * (N : ℝ) ^ d) * Real.exp (-v) ≤ τ ∧
    (N : ℝ) ^ d * (1 - 1 / g) ^ (⌊ε * (r : ℝ) ^ 2⌋₊ + 1) ≤ τ

/-- S1b1. Given the terminal state, the departures of the conditioned environment are good. -/
def S1b1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (K0 : ℕ) (c2 ε τ : ℝ), 1 ≤ K0 → 0 < ε → 0 < τ →
  ∃ r0 : ℕ, 1 ≤ r0 ∧ ∀ r N : ℕ, r0 ≤ r → r ≤ N → N ≤ K0 * r ^ (d + 2) →
  ∀ (z0 : Site d) (V : Finset (Site d)), V ⊆ ArwDensity.shift d z0 (cube d N) →
  ∀ ν : Measure (Bits V), Stationary ν → ∀ (t : V → ℤ) (η : V → Bool) (B : ℝ),
    4 * (r : ℝ) ^ 2 ≤ B → B ≤ c2 * (r : ℝ) ^ 2 →
    (∀ i, B / 2 ≤ ∑ j, greenMat d V i j * (bitReal (η j) - (t j : ℝ)) ∧
      ∑ j, greenMat d V i j * (bitReal (η j) - (t j : ℝ)) ≤ 2 * B) →
    (gridNet d V).lawF ν
        {ω | (gridNet d V).eta ω t = η ∧ ¬ InvGood V ω t (ε * (r : ℝ) ^ 2)}
      ≤ ENNReal.ofReal τ * (gridNet d V).lawF ν {ω | (gridNet d V).eta ω t = η}

/-- S1b2. The popped counts are small everywhere. -/
def S1b2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (K0 : ℕ) (ε τ : ℝ), 1 ≤ K0 → 0 < ε → 0 < τ →
  ∃ r0 : ℕ, 1 ≤ r0 ∧ ∀ r N : ℕ, r0 ≤ r → r ≤ N → N ≤ K0 * r ^ (d + 2) →
  ∀ (z0 : Site d) (V : Finset (Site d)), V ⊆ ArwDensity.shift d z0 (cube d N) →
    (gridNet d V).dirLaw {e | ∃ i, ε * (r : ℝ) ^ 2 < ((gridNet d V).kappa e i : ℝ)}
      ≤ ENNReal.ofReal τ

/-- S1b3. A terminal state for which the potential is under control forces, with probability at
least one half, the raw departures on `W`. -/
def S1b3 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (K0 : ℕ) (c2 ε : ℝ), 1 ≤ K0 → 0 < ε → ε < 1 →
  ∃ r0 : ℕ, 1 ≤ r0 ∧ ∀ r N : ℕ, r0 ≤ r → r ≤ N → N ≤ K0 * r ^ (d + 2) →
  ∀ (z0 : Site d) (V : Finset (Site d)), V ⊆ ArwDensity.shift d z0 (cube d N) →
  ∀ ν : Measure (Bits V), Stationary ν → ∀ (ξ η : V → Bool) (m : ℕ),
    4 * (r : ℝ) ^ 2 ≤ 2 * d * m → (2 * d * m : ℝ) ≤ c2 * (r : ℝ) ^ 2 →
    (∀ i, |diffPot V η ξ i| ≤ d * m) →
    ∀ W : Set V, (∀ i ∈ W, |diffPot V η ξ i| ≤ ε * (r : ℝ) ^ 2) →
    (gridNet d V).stat ν {η}
      ≤ 2 * (gridNet d V).law ν
          ({ω | (gridNet d V).eta ((gridNet d V).popped ω) (src V ξ m) = η} ∩
            {ω | NearGood V ω (src V ξ m) m W (ε * (r : ℝ) ^ 2)})

/-- S1c1. Departures which are about `-m` in each direction near `A` trap the departures on `A`
between those of the two sources on `A`. No probability. -/
def S1c1 : Prop :=
  ∀ (d : ℕ) [NeZero d] (V A : Finset (Site d)) (h : A ⊆ V) (ω : GridEnv d V) (ξ : V → Bool)
    (m k : ℕ) (q : ℝ) (z : V → ℤ),
    (∀ s, ∃ w, IsLeast {x | (gridNet d A).Super (resEnv h ω) s x} w) →
    IsLeast {x | (gridNet d V).Super ω (src V ξ m) x} z →
    (∀ i ∈ nearSet V A, ∀ a : Fin d × Bool, |(count (ω.1 i) {a} (dep ω.2 z i) : ℝ) + m| ≤ q) →
    q ≤ k →
    ∀ x : A,
      (gridNet d A).ysol (resEnv h ω) (src A (fun x => ξ ⟨x, h x.2⟩) (m + k)) x
          ≤ dep ω.2 z ⟨x, h x.2⟩ ∧
      dep ω.2 z ⟨x, h x.2⟩
          ≤ (gridNet d A).ysol (resEnv h ω) (src A (fun x => ξ ⟨x, h x.2⟩) (m - k)) x

/-- S1c2. Restriction preserves the product laws, and disjoint sets are independent. -/
def S1c2 : Prop :=
  ∀ (d : ℕ) [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits V)), BitFamily ν →
  ∀ V : Finset (Site d),
    (∀ (A : Finset (Site d)) (h : A ⊆ V),
      MeasurePreserving (resEnv h) ((gridNet d V).law (ν V)) ((gridNet d A).law (ν A))) ∧
    ∀ (Z : Finset (Site d)) (A : Site d → Finset (Site d)) (h : ∀ z ∈ Z, A z ⊆ V),
      (Z : Set (Site d)).PairwiseDisjoint A →
      ∀ F : ∀ z, Set (GridEnv d (A z)), (∀ z, MeasurableSet (F z)) →
        (gridNet d V).law (ν V) (⋂ z, ⋂ hz : z ∈ Z, resEnv (h z hz) ⁻¹' F z)
          = ∏ z ∈ Z, (gridNet d (A z)).law (ν (A z)) (F z)

/-- S1d1. On one cube, both properties of `LocalGood` hold with high probability. -/
def S1d1 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ (c2 ε τ : ℝ), 0 < ε → 0 < τ →
  ∃ r0 : ℕ, 1 ≤ r0 ∧ ∀ r : ℕ, r0 ≤ r →
  ∀ (z0 : Site d) (A : Finset (Site d)), A ⊆ ArwDensity.shift d z0 (cube d r) →
  ∀ ν : Measure (Bits A), Stationary ν → ∀ (ξ : A → Bool) (m : ℕ),
    4 * (r : ℝ) ^ 2 ≤ 2 * d * m → (2 * d * m : ℝ) ≤ c2 * (r : ℝ) ^ 2 →
    (∀ (ζ : A → Bool) (i : A), |diffPot A ζ ξ i| ≤ d * m) →
    (gridNet d A).law ν {ω | ¬ LocalGood A ω (src A ξ m) (ε * (r : ℝ) ^ 2)} ≤ ENNReal.ofReal τ

/-- S1d2. On `E_A` and the good events the potentials of the two terminal states are bounded.
No probability. -/
def S1d2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ r : ℕ, 1 ≤ r → ∀ (z0 : Site d) (A : Finset (Site d)),
  A = ArwDensity.shift d z0 (cube d r) →
  ∀ (ξ : A → Bool) (m k : ℕ) (ε : ℝ) (ω : GridEnv d A), 0 < ε → ε < 1 →
    4 * (r : ℝ) ^ 2 ≤ 2 * d * ((m : ℝ) - k) →
    (∀ (ζ : A → Bool) (i : A), |diffPot A ζ ξ i| ≤ d * ((m : ℝ) - k)) →
    (2 * d * k : ℝ) ≤ 12 * d * ε * (r : ℝ) ^ 2 →
    ω ∈ EvA A ξ m k (ε * (r : ℝ) ^ 2) →
    LocalGood A ω (src A ξ (m + k)) (ε * (r : ℝ) ^ 2) →
    LocalGood A ω (src A ξ (m - k)) (ε * (r : ℝ) ^ 2) →
    (∃ k', (gridNet d A).PopsTo ω.1 k') →
    (∀ s, (∃ w, IsLeast {x | (gridNet d A).Super ω s x} w) ∧
      ∃ w, IsLeast {x | (gridNet d A).Super ((gridNet d A).popped ω) s x} w) →
    let ω' := (gridNet d A).popped ω
    let tm := src A ξ (m + k)
    let tp := src A ξ (m - k)
    let v : (A → ℤ) → A → ℝ := fun t x => bitReal (ξ x) - bitReal ((gridNet d A).eta ω' t x)
    dPos r A (v tm) ≤ (12 * d + 5) * ε ∧
    dNeg r A (v tp) ≤ (12 * d + 5) * ε ∧
    dAbs r A (v tm) ≤ (12 * d + 9) * ε
      + (∑ i, (((gridNet d A).ysol ω' tp i : ℝ) - ((gridNet d A).ysol ω' tm i : ℝ)))
          / (r : ℝ) ^ (d + 2)

/-- S1e. Markov: the departures of the two sources are close on average. -/
def S1e : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ r : ℕ, 1 ≤ r → ∀ (z0 : Site d) (A : Finset (Site d)),
  A = ArwDensity.shift d z0 (cube d r) →
  ∀ ν : Measure (Bits A), Stationary ν → ∀ (ξ : A → Bool) (m k : ℕ) (b : ℝ), 0 < b →
    (gridNet d A).law ν
        {ω | b / 2 ≤ (∑ i, (((gridNet d A).ysol ((gridNet d A).popped ω) (src A ξ (m - k)) i : ℝ)
          - ((gridNet d A).ysol ((gridNet d A).popped ω) (src A ξ (m + k)) i : ℝ)))
            / (r : ℝ) ^ (d + 2)}
      ≤ ENNReal.ofReal (8 * d * k / (b * (r : ℝ) ^ 2))

end ArwStacks
