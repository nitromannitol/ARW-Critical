import ArwStacks.Thermo

/-!
# Incompressibility of activated random walk, `d ≥ 2`

The theorem and the intermediate claims. `π_U` is `ArwMonotonicity.wired d lam U`,
`π` is any `μ` with `ArwDensity.IsWiredLimit d lam μ`, and `ρ` is `ArwDensity.dens d μ`.
The cube `{1, …, L}^d` of the theorem is `pcube d L`. The intermediate claims on cubes use
`ArwDensity.cube d L = {0, …, L-1}^d`, a translate, as the common lemma of `ArwStacks` does.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity ArwStacks

namespace ArwIncompressibility

variable {d : ℕ}

/-- `{1, …, L}^d`. -/
def pcube (d L : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) L

/-- The number of occupied sites of `B`. -/
noncomputable def occ (B : Finset (Site d)) (ω : Site d → Bool) : ℕ :=
  (B.filter fun i => ω i = true).card

/-- A pattern on `U`, read as vacant outside `U`. -/
noncomputable def zeroExt (U : Finset (Site d)) (x : U → Bool) : Site d → Bool :=
  fun i => if h : i ∈ U then x ⟨i, h⟩ else false

/-- The `π_U` probability of an event. -/
noncomputable def wiredPr (lam : ℝ) (U : Finset (Site d)) (E : Set (Site d → Bool)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : U → Bool => zeroExt U x ∈ E), wired d lam U x

/-- At least `a * L^d` particles in the cube. -/
def upperEv (d L : ℕ) (a : ℝ) : Set (Site d → Bool) :=
  {ω | a * (L : ℝ) ^ d ≤ (occ (pcube d L) ω : ℝ)}

/-- At most `a * L^d` particles in the cube. -/
def lowerEv (d L : ℕ) (a : ℝ) : Set (Site d → Bool) :=
  {ω | (occ (pcube d L) ω : ℝ) ≤ a * (L : ℝ) ^ d}

/-- The theorem: volume-order exponential bounds for both tails, for `π` and for `π_U` in every
finite domain containing the cube. The upper bounds hold for every `L ≥ 1`. -/
def Incompressibility : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    (∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ) ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ, 1 ≤ L0 ∧
        (∀ L : ℕ, 1 ≤ L →
          μ.real (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d))) ∧
        (∀ L : ℕ, L0 ≤ L →
          μ.real (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)))

/-- Independent wired configurations on disjoint non-adjacent parts of `U` are stochastically
below the wired configuration on `U` restricted to these parts. -/
def BlockDomination : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    ∀ (n : ℕ) (A : Fin n → Finset (Site d)) (U : Finset (Site d)) (hsub : ∀ k, A k ⊆ U),
      (∀ k l, k ≠ l → ∀ x ∈ A k, ∀ y ∈ A l, x ≠ y ∧ ¬ Adj x y) →
      ∀ F : ((k : Fin n) → (A k → Bool)) → ℝ, Monotone F →
        (∑ x : (k : Fin n) → (A k → Bool), (∏ k, wired d lam (A k) (x k)) * F x) ≤
          ∑ y : U → Bool, wired d lam U y * F (fun k a => y ⟨a, hsub k a.2⟩)

/-- The centred configuration on the cube tested against the product sine of frequency `k`,
divided by the volume. -/
noncomputable def modeCoef (d r : ℕ) (ρ : ℝ) (k : Fin d → ℕ) (x : cube d r → Bool) : ℝ :=
  (∑ z : cube d r, (bitReal (x z) - ρ) *
      ∏ i, Real.sin (Real.pi * (k i : ℝ) * (((z : Site d) i : ℝ) + 1) / ((r : ℝ) + 1))) /
    (r : ℝ) ^ d

/-- Every fixed sine coefficient of the centred wired configuration tends to `0` in mean. -/
def ModeLimit : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ k : Fin d → ℕ,
      Tendsto (fun r : ℕ =>
        ∑ x : cube d r → Bool, wired d lam (cube d r) x * |modeCoef d r (dens d μ) k x|)
        atTop (𝓝 0)

/-- The average over the cube of `|G (η - ρ)|`, divided by `r^2`, tends to `0` in mean. -/
def WeakLimit : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ →
      Tendsto (fun r : ℕ =>
        ∑ x : cube d r → Bool, wired d lam (cube d r) x * meanPot d r (dens d μ) x)
        atTop (𝓝 0)

/-- The upper tail on all large cubes, for the wired law of the cube itself. -/
def BoxTail : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ L : ℕ in atTop,
        wiredPr lam (cube d L) {ω | (dens d μ + δ) * (L : ℝ) ^ d ≤ (occ (cube d L) ω : ℝ)} ≤
          Real.exp (-(b * (L : ℝ) ^ d))

end ArwIncompressibility
