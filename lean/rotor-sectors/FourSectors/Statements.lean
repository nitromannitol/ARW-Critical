import AlignedRotor

/-!
Four sectors of first entries in aligned rotor aggregation: definitions and statements only.
Every statement is a `def ... : Prop`; the proofs are in the other files, and `Final` has the four
results together.
Directions `d : Fin 4` are those of `step`: 0 east, 1 north, 2 west, 3 south.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-! ### The process and the sectors -/

/-- The first particle ever to stand on `z` came there from `z - step d`. -/
def FirstEntry (z : Z2) (d : Fin 4) : Prop := ∃ n : ℕ, 1 ≤ n ∧
  (newWalk (released n) (stopTime (released n))).2 = z ∧
  (newWalk (released n) (stopTime (released n) - 1)).2 = z - step d

/-- `arg z` in `(-π, π]`. -/
noncomputable def angle (z : Z2) : ℝ := Complex.arg (toC z)

/-- The sector of direction `σ` at margin `ε`. -/
def InSector (ε θ : ℝ) : Fin 4 → Prop :=
  ![|θ| < Real.pi / 2 - ε,
    Real.pi / 2 + ε < θ ∧ θ < 3 * Real.pi / 4 - ε,
    3 * Real.pi / 4 + ε < |θ|,
    -(3 * Real.pi / 4) + ε < θ ∧ θ < -(Real.pi / 2) - ε]

/-- Angular distance to the nearest of the rays `±π/2`, `±3π/4`. -/
noncomputable def beta (θ : ℝ) : ℝ :=
  min (min |θ - Real.pi / 2| |θ + Real.pi / 2|) (min |θ - 3 * Real.pi / 4| |θ + 3 * Real.pi / 4|)

/-! ### Final theorems -/

/-- Every site other than the origin is entered, first from exactly one direction. -/
def FirstEntryUnique : Prop := ∀ z : Z2, z ≠ 0 → ∃! d : Fin 4, FirstEntry z d

/-- **Main theorem.** The four sectors: away from the four rays, every site far from the origin is first entered from the
direction of its sector. -/
def Theorem1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Z2, R ≤ zdNorm z → ∀ σ : Fin 4, InSector ε (angle z) σ → FirstEntry z σ

/-- The angular error: where the direction of first entry is not that of the sector, the angle is close to one of the four
rays. The constants `C` and `R` are not explicit. -/
def RateTheorem : Prop :=
  ∃ C R : ℝ, ∀ z : Z2, R ≤ zdNorm z → ∀ σ : Fin 4, InSector 0 (angle z) σ → ¬ FirstEntry z σ →
    beta (angle z) ≤ C * Real.sqrt (Real.log (zdNorm z) / zdNorm z)

/-- The limiting proportions of the directions east, north, west, south among the occupied sites other than the origin. -/
def LimitingProportions : Prop :=
  ∀ d : Fin 4, Filter.Tendsto
    (fun n : ℕ => (({z : Z2 | (released n).σ z = 1 ∧ z ≠ 0 ∧ FirstEntry z d}.ncard : ℝ)) / ((n : ℝ) - 1))
    Filter.atTop (nhds (![1 / 2, 1 / 8, 1 / 4, 1 / 8] d))

/-! ### Definitions used in the proof -/

/-- All visits: departures, plus one on an occupied site. -/
noncomputable def visits (G : Agg) (x : Z2) : ℕ := G.v x + G.A.indicator (fun _ => 1) x

/-- `z` has exactly one visit, is not the origin, and the visit came from `z - step d`. -/
def SingleEntry (G : Agg) (z : Z2) (d : Fin 4) : Prop :=
  z ≠ 0 ∧ z ∈ G.A ∧ G.v z = 0 ∧ dep d (G.v (z - step d)) = 1

/-- The sites where the visits exceed those at the shifted site. -/
def Dset (G : Agg) (w : Z2) : Set Z2 := {x | visits G (x - w) < visits G x}

/-- The radial profile. -/
noncomputable def prof (r s : ℝ) : ℝ := if s ≤ r then (s ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * Real.log (r / s) else 0

/-- The obstacle. -/
noncomputable def obstQ (G : Agg) (x : Z2) : ℝ :=
  if zdNorm x ≤ G.r then (zdNorm x ^ 2 - G.r ^ 2) / 4
    - (G.n : ℝ) * (potentialKernel 2 x - potentialKappa - Real.log G.r / (2 * Real.pi)) else 0

/-- `L = ⌈log r⌉ ^ 4`. -/
noncomputable def ell (r : ℝ) : ℕ := ⌈Real.log r⌉₊ ^ 4

/-- The shifts along which visit counts are compared, per sector. -/
def shifts : Fin 4 → List Z2 :=
  ![[![1, 0]],
    [![-1, 0], ![0, 1], ![1, 1]],
    [![-1, 0], ![-1, -1], ![-1, 1], ![-2, -1]],
    [![-1, 0], ![0, -1], ![1, -1]]]

/-- The shift of the repetition. Sector 3 needs none. -/
def rep : Fin 4 → Z2 := ![![1, 0], ![1, 1], ![-1, 1], 0]

/-! ### The intermediate statements -/

/-- The aggregate is a disk up to an error `C log r`. -/
def ShapeLog : Prop :=
  ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ G : Agg, r₀ ≤ G.r →
    zdBall 2 (G.r - C * Real.log G.r) ⊆ G.A ∧ G.A ⊆ zdBall 2 (G.r + C * Real.log G.r)

/-- The obstacle is close to the radial profile, and its Laplacian. -/
def ObstQ : Prop := ∃ c r₀ : ℝ, 0 < c ∧ ∀ G : Agg, r₀ ≤ G.r →
  (∀ x, G.r / 3 ≤ zdNorm x → |obstQ G x - prof G.r (zdNorm x)| ≤ c) ∧
  (∀ x, |zdNorm x - G.r| ≤ 2 → |obstQ G x| ≤ c) ∧
  (∀ x, zdNorm x < G.r - 1 → lap (obstQ G) x = 1 - (if x = 0 then (G.n : ℝ) else 0)) ∧
  (∀ x, G.r + 1 < zdNorm x → lap (obstQ G) x = 0) ∧
  (∀ x, x ≠ 0 → |lap (obstQ G) x| ≤ c)

/-- First and second differences of the potential kernel. -/
def KernelDiff : Prop := ∃ C : ℝ, 0 < C ∧
  (∀ d x, |latticeDiff (step d) (potentialKernel 2) x| ≤ C / (1 + zdNorm x)) ∧
  (∀ d e x, |latticeDiff (step d) (latticeDiff (step e) (potentialKernel 2)) x| ≤ C / (1 + zdNorm x) ^ 2) ∧
  (∀ d x, 2 ≤ zdNorm x → |latticeDiff (step d) (potentialKernel 2) x
      - Inner.inner ℝ (toC x) (toC (step d)) / (2 * Real.pi * zdNorm x ^ 2)| ≤ C / zdNorm x ^ 2)

/-- Counts and sums over lattice sites in disks and annuli. -/
def LatticeSums : Prop := ∃ C : ℝ, 0 < C ∧
  (∀ (S : Finset Z2) (x : Z2) (R : ℝ), 2 ≤ R → (∀ y ∈ S, zdNorm (y - x) ≤ R) →
      ∑ y ∈ S, ((1 + zdNorm (y - x)) ^ 2)⁻¹ ≤ C * Real.log R) ∧
  (∀ (S : Finset Z2) (p : ℂ) (a W D : ℝ), 0 ≤ W → 0 ≤ D →
      (∀ y ∈ S, a ≤ zdNorm y ∧ zdNorm y ≤ a + W ∧ ‖toC y - p‖ ≤ D) → (S.card : ℝ) ≤ C * (D + 1) * (W + 1)) ∧
  (∀ (S : Finset Z2) (p : ℂ) (a W ρ : ℝ), 0 ≤ W → 1 ≤ ρ →
      (∀ y ∈ S, a ≤ zdNorm y ∧ zdNorm y ≤ a + W ∧ ρ ≤ ‖toC y - p‖) →
      ∑ y ∈ S, (‖toC y - p‖ ^ 2)⁻¹ ≤ C * (W + 1) / ρ) ∧
  (∀ (S : Finset Z2) (x : Z2) (a W M : ℝ), 0 ≤ W → 2 ≤ M →
      (∀ y ∈ S, a ≤ zdNorm y ∧ zdNorm y ≤ a + W ∧ zdNorm (y - x) ≤ M) →
      ∑ y ∈ S, (1 + zdNorm (y - x))⁻¹ ≤ C * (W + 1) * Real.log M)

open Classical in
/-- The cut inequality for the sites of `Dset`, and their connection to the origin inside `Dset`. -/
def CutLemma : Prop := ∀ (G : Agg) (w : Z2),
  (∀ B : Finset Z2, (↑B : Set Z2) ⊆ Dset G w → (0 : Z2) ∉ B →
    (B.filter fun x => G.v x = 0 ∨ topSite (fun y => (G.v y : ℤ)) x ∉ B).card ≤
      ∑ y ∈ (B.biUnion fun x => Finset.univ.image fun d => x + step d).filter
        (fun y => y ∈ Dset G w ∧ y ∉ B), visits G y) ∧
  (∀ x ∈ Dset G w, Relation.ReflTransGen (fun a b => b ∈ Dset G w ∧ ∃ d, b = a + step d) x 0)

/-- Every site other than the origin has exactly one direction of first entry; it is read from the aggregates just before
and just after the site is occupied. -/
def Entry : Prop := ∀ z : Z2, z ≠ 0 → (∃! d, FirstEntry z d) ∧
  ∀ d, FirstEntry z d → ∃ G H : Agg, H.n + 1 = G.n ∧ SingleEntry G z d ∧ z ∉ H.A

/-- The comparisons of visit counts near `z`. -/
def Mono (G : Agg) (σ : Fin 4) (z : Z2) (N : ℕ) : Prop :=
  ∀ y, zdNorm (y - z) ≤ 3 * N → ∀ w ∈ shifts σ, visits G y ≤ visits G (y - w)

/-- One repetition step in the sector of direction `σ`. -/
def Step (σ : Fin 4) : Prop := ∀ (G : Agg) (d : Fin 4) (z y : Z2) (N : ℕ), d ≠ σ → 10 ≤ N → 3 * N + 5 < zdNorm z →
  Mono G σ z N → zdNorm (y - z) ≤ 2 * N → SingleEntry G y d → σ ≠ 3 ∧ SingleEntry G (y - rep σ) d

/-- `N` repetition steps in a row. -/
def ColourChain : Prop := ∀ (G : Agg) (σ d : Fin 4) (z : Z2) (N : ℕ), d ≠ σ → 10 ≤ N → 3 * N + 5 < zdNorm z →
  Mono G σ z N → SingleEntry G z d → σ ≠ 3 ∧ SingleEntry G (z - (N : ℤ) • rep σ) d

/-- The odometer and its increments are close to the radial profile in an annulus. -/
def CoarseGradient : Prop := ∃ C r₀ : ℝ, 0 < C ∧ ∀ G : Agg, r₀ ≤ G.r →
  (∀ x y : Z2, G.r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * G.r → G.r / 3 ≤ zdNorm y → zdNorm y ≤ 2 * G.r →
    |G.U x - G.U y - (prof G.r (zdNorm x) - prof G.r (zdNorm y))| ≤ C * (1 + zdNorm (x - y) * Real.log G.r ^ 2)) ∧
  (∀ x : Z2, G.r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * G.r →
    |G.U x - prof G.r (zdNorm x)| ≤ C * (1 + (max (G.r - zdNorm x) 0 + Real.log G.r) * Real.log G.r ^ 2))

/-- Sizes of the visit counts, near the circle and deeper inside. -/
def SizeBound : Prop := ∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ G : Agg, r₀ ≤ G.r → ∀ x : Z2,
  G.r / 2 ≤ zdNorm x → zdNorm x ≤ 2 * G.r →
    (|G.r - zdNorm x| ≤ (ell G.r : ℝ) → (visits G x : ℝ) ≤ C * (ell G.r : ℝ) ^ 2) ∧
    ((ell G.r : ℝ) ≤ G.r - zdNorm x →
      c * (G.r - zdNorm x) ^ 2 ≤ (visits G x : ℝ) ∧ (visits G x : ℝ) ≤ C * (G.r - zdNorm x) ^ 2)

/-- A lower bound for the odometer's increase along an inward shift. -/
def Interior : Prop := ∀ c : ℝ, 0 < c → ∃ C r₀ : ℝ, 0 < C ∧ ∀ G : Agg, r₀ ≤ G.r → ∀ x w : Z2,
  G.r / 2 ≤ zdNorm x → zdNorm x ≤ 2 * G.r → zdNorm w ≤ (ell G.r : ℝ) ^ 10 →
    c * zdNorm x ≤ Inner.inner ℝ (toC x) (toC w) → 0 < G.r - zdNorm x →
      c / 2 * (G.r - zdNorm x) - C * (1 + zdNorm w * Real.log G.r ^ 2) ≤ G.U (x - w) - G.U x

/-- The comparison of visit counts along the shift `w`, at sites where `w` points outward by at least `η`. -/
def Direction (w : Z2) (η : ℝ) : Prop := ∃ r₀ : ℝ, ∀ G : Agg, r₀ ≤ G.r → ∀ x : Z2,
  G.r / 2 ≤ zdNorm x → η * zdNorm x ≤ Inner.inner ℝ (toC x) (toC w) → visits G x ≤ visits G (x - w)

/-- The comparison along every shift. -/
def DirectionAll : Prop := ∀ w : Z2, w ≠ 0 → ∀ η : ℝ, 0 < η → Direction w η

/-- A vector badly approximable by lattice directions; it is used for unit vectors. -/
def BadlyApprox (ν : ℂ) (b : ℝ) : Prop := ∀ d : Z2, d ≠ 0 → b ≤ |Inner.inner ℝ ν (toC d)| * zdNorm d

/-- Badly approximable directions are dense. -/
def Irrational2 : Prop := ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → ∃ θ ∈ Set.Ioo θ₁ θ₂, ∃ b : ℝ, 0 < b ∧
  BadlyApprox (Complex.exp (θ * Complex.I)) b

/-- The violations cross the rectangle. -/
def CrossingData (G : Agg) (v : Z2) (ν : ℂ) : Prop := ∀ τ : ℝ, |τ| ≤ Real.sqrt G.r / 2 →
  ∃ y ∈ Dset G v, |G.r - Inner.inner ℝ ν (toC y)| ≤ 2 * (ell G.r : ℝ) ∧ |Inner.inner ℝ (Complex.I * ν) (toC y) - τ| ≤ 1

/-- If the comparison along `v` fails, its violations cross a rectangle at the boundary, for arbitrarily large aggregates. -/
def Crossing : Prop := ∀ v : Z2, v ≠ 0 → ∀ η : ℝ, 0 < η → ¬ Direction v η →
  ∃ ν : ℂ, ∃ b : ℝ, ‖ν‖ = 1 ∧ 0 < b ∧ BadlyApprox ν b ∧ η / 2 ≤ Inner.inner ℝ ν (toC v) ∧
    ∀ r₀ : ℝ, ∃ G : Agg, r₀ ≤ G.r ∧ CrossingData G v ν

/-- If the violations cross the rectangle, there is a long path of last departures along which violations are inherited. -/
def LongPath : Prop := ∀ v : Z2, v ≠ 0 → ∀ η : ℝ, 0 < η → ∀ ν : ℂ, ‖ν‖ = 1 → η / 2 ≤ Inner.inner ℝ ν (toC v) →
  ∃ r₀ : ℝ, ∀ G : Agg, r₀ ≤ G.r → CrossingData G v ν → ∃ p : ℕ → Z2,
    Set.InjOn p (Set.Iic (ell G.r ^ 9)) ∧
    (∀ k < ell G.r ^ 9, p (k + 1) = topSite (fun y => (G.v y : ℤ)) (p k)) ∧
    (∀ k ≤ ell G.r ^ 9, p k ∈ Dset G v ∧ |G.r - zdNorm (p k)| ≤ (ell G.r : ℝ) ∧
        |G.r - Inner.inner ℝ ν (toC (p k))| ≤ (ell G.r : ℝ) ^ 12 ∧
        |Inner.inner ℝ (Complex.I * ν) (toC (p k))| ≤ Real.sqrt G.r) ∧
    (∀ w : Z2, zdNorm w ≤ (ell G.r : ℝ) ^ 10 → η / 2 ≤ Inner.inner ℝ ν (toC w) →
        ∀ i j, i ≤ j → j ≤ ell G.r ^ 9 → p i ∈ Dset G w → p j ∈ Dset G w)

end AlignedRotor.FourSectors
