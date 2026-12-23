/-
The torus at a primitive period, the conclusion of the torus proposition as a structure, and the good
periods of the good periods lemma. Only definitions; nothing is proved here.

Gaussian integers are pairs `Fin 2 → ℤ`; `toC` is the library's map to the complex plane.
An edge field is `Fin 2 → (Fin 2 → ℤ) → ℝ`: value `F i x` on the edge from `x` to `x + e_i`.
-/
import AlignedRotor.Statements
import AlignedRotor.Circuit
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

/-! ### Gaussian integers and the torus ℤ²/qℤ² -/

/-- The Gaussian integer of a pair. -/
def gi (q : Z2) : GaussianInt := ⟨q 0, q 1⟩

/-- The product of two Gaussian integers written as pairs. -/
def mulG (q z : Z2) : Z2 := ![q 0 * z 0 - q 1 * z 1, q 0 * z 1 + q 1 * z 0]

/-- `N = |q|²`. -/
noncomputable def NN (q : Z2) : ℝ := Complex.normSq (toC q)

/-- One site in each class modulo `q`. -/
def fund (q : Z2) : Set Z2 :=
  {x | 0 ≤ (toC x * (starRingEnd ℂ) (toC q)).re ∧ (toC x * (starRingEnd ℂ) (toC q)).re < NN q ∧
       0 ≤ (toC x * (starRingEnd ℂ) (toC q)).im ∧ (toC x * (starRingEnd ℂ) (toC q)).im < NN q}

/-- Periodic under `qℤ²`. -/
def Periodic (q : Z2) (F : Fin 2 → Z2 → ℝ) : Prop := ∀ i x z, F i (x + mulG q z) = F i x

/-- `⟨F⟩`, the spatial mean as a point of the plane. -/
noncomputable def mean (q : Z2) (F : Fin 2 → Z2 → ℝ) : ℂ :=
  (∑ᶠ x ∈ fund q, ((F 0 x : ℂ) + (F 1 x : ℂ) * I)) / (NN q : ℂ)

/-- `F` has the fractional class `φ`. -/
def FracClass (φ : Z2 → ℂ) (F : Fin 2 → Z2 → ℝ) : Prop :=
  ∀ x, (∃ n : ℤ, F 0 x - (φ x).re = n) ∧ (∃ n : ℤ, F 1 x - (φ x).im = n)

/-- `L₀ x = m x̄ / q̄`. -/
noncomputable def L0 (q m x : Z2) : ℂ := toC m * (starRingEnd ℂ) (toC x) / (starRingEnd ℂ) (toC q)

/-! ### Directed edges and the two circuit exclusions -/

/-- The value of an edge field along the step `d` from `x`. -/
def stepVal (F : Fin 2 → Z2 → ℝ) (x : Z2) (d : Fin 4) : ℝ :=
  if d = 0 then F 0 x else if d = 1 then F 1 x
  else if d = 2 then -F 0 (x - unitStep 0) else -F 1 (x - unitStep 1)

/-- The field on the dual lattice obtained by a quarter-turn; the face with lower left corner `f`
is the dual vertex `f`. -/
def dualRot (F : Fin 2 → Z2 → ℝ) : Fin 2 → Z2 → ℝ :=
  fun i f => if i = 0 then -F 1 (f + unitStep 0) else F 0 (f + unitStep 1)

/-- A simple counterclockwise circuit along which `F` is positive. -/
def HasCcw (F : Fin 2 → Z2 → ℝ) : Prop :=
  ∃ (n : ℕ) (l : Loop n), ∀ k, 0 < stepVal F (l.x k) (l.d k)

/-- A simple clockwise circuit along which `F` is positive: a counterclockwise one, run backwards. -/
def HasCw (F : Fin 2 → Z2 → ℝ) : Prop :=
  ∃ (n : ℕ) (l : Loop n), ∀ k, stepVal F (l.x k) (l.d k) < 0

/-- The planar properties of an orientation field, sec. 2.3. -/
def Excl (η : Fin 2 → Z2 → ℝ) : Prop := ¬ HasCcw η ∧ ¬ HasCw (dualRot η)

/-! ### Unit changes: a flow along one simple cycle of the torus -/

/-- A closed walk on the torus of winding `h`, simple modulo `q`, given by a periodic lift. -/
structure TorusCycle (q h : Z2) where
  len : ℕ
  pos : 0 < len
  x : ℕ → Z2
  d : ℕ → Fin 4
  next : ∀ n, x (n + 1) = x n + step (d n)
  dper : ∀ n, d (n + len) = d n
  winding : ∀ n, x (n + len) = x n + mulG q h
  simple : ∀ n k, n < len → k < len → (∃ z, x n = x k + mulG q z) → n = k

/-- The unit flow of a torus cycle, as a periodic edge field. -/
noncomputable def TorusCycle.flow {q h : Z2} (c : TorusCycle q h) : Fin 2 → Z2 → ℝ :=
  fun i y => ∑ n ∈ Finset.range c.len,
    (Set.indicator {p : Z2 | (∃ z, c.x n = p + mulG q z) ∧ c.d n = ![(0 : Fin 4), 1] i} (fun _ => (1 : ℝ)) y
      - Set.indicator {p : Z2 | (∃ z, c.x (n + 1) = p + mulG q z) ∧ c.d n = ![(2 : Fin 4), 3] i}
          (fun _ => (1 : ℝ)) y)

/-! ### The torus proposition -/

/-- `(1 + i)/2`. -/
noncomputable def hhalf : ℂ := (1 + I) / 2

/-- `ℓ - k` lies in the four corners, where the index `ℓ` of the text is `toC ℓ + (1+i)/2`. -/
def Compatible (k ℓ : Z2) : Prop := ∀ i, ℓ i - k i = 0 ∨ ℓ i - k i = -1

/-- A constant edge field. -/
def constField (c : ℂ) : Fin 2 → Z2 → ℝ := fun i _ => if i = 0 then c.re else c.im

/-- The conclusion of the torus proposition. The parts after subtracting the means do not depend on `ζ`;
they are `E0 k` and `al0 ℓ`. -/
structure TorusFields (q m : Z2) where
  c : ℂ
  E0 : Z2 → Fin 2 → Z2 → ℝ
  al0 : Z2 → Fin 2 → Z2 → ℝ
  E0_per : ∀ k, Periodic q (E0 k)
  E0_mean : ∀ k, mean q (E0 k) = 0
  E0_div : ∀ k x, divg (E0 k) x = 0
  E0_class : ∀ k, FracClass (fun x => L0 q m x + (toC k - c) / (starRingEnd ℂ) (toC q)) (E0 k)
  /-- `al0 ℓ` is the gradient of a periodic potential, `P_ℓ`. -/
  al0_grad : ∀ ℓ, ∃ P : Z2 → ℝ, (∀ x z, P (x + mulG q z) = P x) ∧ ∀ i x, al0 ℓ i x = P (x + unitStep i) - P x
  al0_mean : ∀ ℓ, mean q (al0 ℓ) = 0
  al0_class : ∀ ℓ, FracClass
    (fun x => hhalf - L0 q m x + (c - toC ℓ - hhalf) / (starRingEnd ℂ) (toC q)) (al0 ℓ)
  /-- `η = E_k + α_ℓ`; the parameter `ζ` cancels. -/
  half : ∀ k ℓ, Compatible k ℓ → ∀ i x,
    E0 k i x + al0 ℓ i x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x = 1 / 2 ∨
    E0 k i x + al0 ℓ i x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x = -(1 / 2)
  excl : ∀ k ℓ, Compatible k ℓ → Excl (fun i x =>
    E0 k i x + al0 ℓ i x + constField ((toC ℓ + hhalf - toC k) / (starRingEnd ℂ) (toC q)) i x)
  /-- `E_{k+e_j} - E_k` is the unit flow of a simple cycle of winding `-e_j`. -/
  unit_E : ∀ (k : Z2) (j : Fin 2), ∃ cyc : TorusCycle q (-unitStep j), ∀ i x,
    E0 (k + unitStep j) i x + constField (-(toC (unitStep j)) / (starRingEnd ℂ) (toC q)) i x - E0 k i x
      = cyc.flow i x
  /-- the same on the dual for `J α`, of winding `i e_j` -/
  unit_al : ∀ (ℓ : Z2) (j : Fin 2), ∃ cyc : TorusCycle q (mulG ![0, 1] (unitStep j)), ∀ i x,
    dualRot (fun i x => al0 (ℓ + unitStep j) i x + constField (toC (unitStep j) / (starRingEnd ℂ) (toC q)) i x
      - al0 ℓ i x) i x = cyc.flow i x

namespace TorusFields

variable {q m : Z2} (T : TorusFields q m)

/-- `E_k` at parameter `ζ`: mean `(ζ - k)/q̄`. -/
noncomputable def E (ζ : ℂ) (k : Z2) : Fin 2 → Z2 → ℝ :=
  fun i x => T.E0 k i x + constField ((ζ - toC k) / (starRingEnd ℂ) (toC q)) i x

/-- `α_ℓ` at parameter `ζ`: mean `(ℓ - ζ)/q̄`. -/
noncomputable def al (ζ : ℂ) (ℓ : Z2) : Fin 2 → Z2 → ℝ :=
  fun i x => T.al0 ℓ i x + constField ((toC ℓ + hhalf - ζ) / (starRingEnd ℂ) (toC q)) i x

end TorusFields

/-- The torus proposition. -/
def TorusExists : Prop :=
  ∀ q m : Z2, 5 ≤ ‖toC q‖ → IsCoprime (gi m) (star (gi q)) → Nonempty (TorusFields q m)

/-! ### Good periods -/

/-- `μ = q̄ (λ q̄ - m)`, so that `M s = μ s̄`. -/
noncomputable def mu (lam : ℂ) (q m : Z2) : ℂ :=
  (starRingEnd ℂ) (toC q) * (lam * (starRingEnd ℂ) (toC q) - toC m)

/-- `M s`, the matrix `M`. -/
noncomputable def Mmap (lam : ℂ) (q m : Z2) (s : ℂ) : ℂ := mu lam q m * (starRingEnd ℂ) s

/-- `ε = ‖M‖`. -/
noncomputable def epsOf (lam : ℂ) (q m : Z2) : ℝ := ‖mu lam q m‖

/-- Case I (`one`): `-MJ` is close to diagonal. Case II: `M` is. -/
def OffDiag (one : Bool) (σ : ℝ) (lam : ℂ) (q m : Z2) : Prop :=
  (if one then |(mu lam q m).re| else |(mu lam q m).im|) ≤ σ ^ 2 * epsOf lam q m

/-- The distance to the nearest Gaussian integer. -/
noncomputable def distZi (z : ℂ) : ℝ := ‖z - ((round z.re : ℂ) + (round z.im : ℂ) * I)‖

/-- The Diophantine condition, with `v` an inverse of `m̄` modulo `q`, i.e. `m v̄ ≡ 1` modulo `q̄`. -/
def Dioph (c0 : ℝ) (q m : Z2) : Prop :=
  ∃ v : Z2, (∃ t : GaussianInt, gi m * star (gi v) - 1 = t * star (gi q)) ∧
    ∀ w : Z2, 0 < ‖toC w‖ → ‖toC w‖ ≤ ‖toC q‖ ^ ((1 : ℝ) / 6) →
      c0 * ‖toC w‖ ^ (-(2 : ℝ)) ≤ distZi (toC v / toC q * toC w)

/-- A good approximation of `λ` of the given type, conditions 1 and 2. -/
def Approx (one : Bool) (σ c0 : ℝ) (lam : ℂ) (q m : Z2) : Prop :=
  5 ≤ ‖toC q‖ ∧ IsCoprime (gi m) (star (gi q)) ∧ σ ^ 3 ≤ epsOf lam q m ∧ epsOf lam q m ≤ 2 * σ ^ 3 ∧
    OffDiag one σ lam q m ∧ Dioph c0 q m

/-- The shift condition at scale `S`. -/
def Shift (C S : ℝ) (lam : ℂ) : Prop :=
  ∃ y g : Z2, 0 < ‖toC y‖ ∧ ‖toC y‖ ≤ S ^ ((1 : ℝ) / 6) ∧
    S ^ (-((1 : ℝ) / 4)) ≤ ‖toC g - lam * (starRingEnd ℂ) (toC y)‖ ∧
    ‖toC g - lam * (starRingEnd ℂ) (toC y)‖ ≤ C * S ^ (-((1 : ℝ) / 6))

/-- `S₀`, the largest power of two at most `r^{1/20}`. -/
noncomputable def S0 (r : ℝ) : ℝ := (2 : ℝ) ^ ⌊Real.logb 2 (r ^ ((1 : ℝ) / 20))⌋

/-- The first two periods of the good periods lemma, types I and II, and the shift condition. -/
def GoodPair (σ K0 c0 Cs r : ℝ) (lam : ℂ) (q₁ m₁ q₂ m₂ : Z2) : Prop :=
  Approx true σ c0 lam q₁ m₁ ∧ Approx false σ c0 lam q₂ m₂ ∧
    r ^ ((1 : ℝ) / 1000) ≤ ‖toC q₂‖ ∧ ‖toC q₁‖ ≤ r ^ ((1 : ℝ) / 500) ∧ K0 * ‖toC q₂‖ ≤ ‖toC q₁‖ ∧
    Shift Cs (S0 r) lam

/-- The good periods lemma, as far as the density uses it: outside a small set of `λ` modulo `ℤ²`
there is a good first pair. -/
def GoodPeriods (c0 Cs : ℝ) : Prop :=
  0 < c0 ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ K0 : ℝ, 1 ≤ K0 →
    ∃ γ C : ℝ, 0 < γ ∧ ∀ᶠ r : ℝ in Filter.atTop,
      MeasureTheory.volume {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧
          ¬ ∃ q₁ m₁ q₂ m₂, GoodPair σ K0 c0 Cs r lam q₁ m₁ q₂ m₂}
        ≤ ENNReal.ofReal (C * r ^ (-γ))

end FinalRotors
