/-
The pieces of the shape of the point source, activated random walk, second half: the limit equation
(`p:pde`), the absence of bounded quadratic odometers (`p:grow`), the convergence of the killed
odometer (`p:killed_conv`), compactness (`l:compact`), confinement in empty regions
(`p:empty_path`), finiteness and the main theorem.

Definitions and `def ... : Prop` only; the proofs are in other files.
A piece of the form `A → B → X` is proved by deriving `X` from `A` and `B`.
Line numbers "l." are those of results/06-point-source-shape/source.tex at commit 3a349ca743da.
-/
import ArwPoint.PiecesA
import ArwPoint.TupleFacts

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

/-! ### Common notions -/

/-- The probabilities of `E R` decay exponentially in `R`. -/
def ExpSmall {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Set Ω) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → P (E R) ≤ ENNReal.ofReal (C * Real.exp (-c * R))

/-- `L g = g - P g` for a real function. -/
noncomputable def lapR {d : ℕ} (g : Site d → ℝ) (x : Site d) : ℝ := g x - nbrAvg g x

/-- `D` is dense in `C^1` among the test functions of `(-A, A)^d`, with supports in one compact. -/
def DenseC1 {d : ℕ} (A : ℝ) (D : Set (E d → ℝ)) : Prop :=
  ∀ φ : E d → ℝ, IsTest A φ → ∃ K : Set (E d), IsCompact K ∧ K ⊆ openCube d A ∧
    ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ D, tsupport ψ ⊆ K ∧ tsupport φ ⊆ K ∧
      ∀ x, |φ x - ψ x| ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε

/-- The same with the Laplacians in place of the first derivatives. -/
def DenseC2 {d : ℕ} (A : ℝ) (D : Set (E d → ℝ)) : Prop :=
  ∀ φ : E d → ℝ, IsTest A φ → ∃ K : Set (E d), IsCompact K ∧ K ⊆ openCube d A ∧
    ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ D, tsupport ψ ⊆ K ∧ tsupport φ ⊆ K ∧
      ∀ x, |φ x - ψ x| ≤ ε ∧ |Laplacian.laplacian φ x - Laplacian.laplacian ψ x| ≤ ε

/-- (T3) for the test functions of `D`, as asked in `Pde`. -/
def T3cond {d : ℕ} {m : Model d} (s : Seq m) (A M : ℝ) (D : Set (E d → ℝ)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) →
    ∀ φ ∈ D, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      |stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (stepLevel n lev (s.R k)) φ| ≤ δ

/-- (T4), as asked in `Pde`. -/
def T4cond {d : ℕ} {m : Model d} (s : Seq m) (A M C6 : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) →
    ∀ h : ℚ, 0 < h → ∀ᶠ k in atTop,
      ∑ y ∈ nbox (0 : Site d) ⌈A * s.R k⌉₊,
        psiDir (m.arrow (s.ω k)) M h (s.R k) (stepLevel n lev (s.R k) y) y
        ≤ C6 * Real.sqrt h * (s.R k : ℝ) ^ d

/-- (T5), as asked in `Pde`. -/
def T5cond {d : ℕ} {m : Model d} (s : Seq m) (A ρ : ℝ) : Prop :=
  ∀ b γ : ℚ, 0 < b → 0 < γ → ∀ᶠ j : ℕ in atTop, ∀ᶠ k in atTop,
    T5 ⌈A * s.R k⌉₊ (s.R k) b γ (1 / (j + 1)) ρ (s.t k)

/-- `ηb` is the weak limit of the occupations `η k` read at scales `R k`. -/
def WeakOcc {d : ℕ} (A : ℝ) (R : ℕ → ℕ) (η : ℕ → Site d → Bool) (ηb : E d → ℝ) : Prop :=
  ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ openCube d A →
    Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊,
        (if η k y then (1 : ℝ) else 0) * φ (scaled (R k) y)) / (R k : ℝ) ^ d)
      atTop (𝓝 (∫ x, ηb x * φ x))

/-- The source term of the seed: `0` without seeds, `2 1_{limit box}` with seeds. -/
def SeedLimit {d : ℕ} (S : ℕ → Finset (Site d)) (R : ℕ → ℕ) (qs : E d → ℝ) : Prop :=
  ((∀ k, S k = ∅) ∧ qs = 0) ∨
    ∃ lo hi : Fin d → EReal, FacesTo (fun k => (S k : Set (Site d))) R lo hi ∧
      qs = (limitBox lo hi).indicator fun _ => 2

/-- `g` is the weak derivative of `f` in the direction `e`. -/
def WeakDeriv {d : ℕ} (f g : E d → ℝ) (e : E d) : Prop :=
  ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, f x * fderiv ℝ φ x e = -∫ x, g x * φ x

/-- The box of half side `A` about `x0`. -/
def boxE {d : ℕ} (x0 : E d) (A : ℝ) : Set (E d) := {x | ∀ i, |x i - x0 i| < A}

/-! ## Interpolation and compactness of functions -/

/-- Multilinear interpolation: continuity, values at lattice points, maximum principle. -/
def InterpProps : Prop :=
  ∀ (d : ℕ) (u : Site d → ℝ) (R : ℕ), 1 ≤ R →
    Continuous (interp u R) ∧ (∀ y, interp u R (scaled R y) = u y) ∧
    ∀ (x : E d) (c C : ℝ),
      (∀ σ : Fin d → Bool, u (fun i => ⌊(R : ℝ) * x i⌋ + if σ i then 1 else 0) ∈ Set.Icc c C) →
      interp u R x ∈ Set.Icc c C

/-- A limit of rescaled odometers takes values in `[0, M]` (l.829). -/
def LimitBounds : Prop :=
  InterpProps → ∀ (d : ℕ) (m : Model d) (A M : ℝ), 0 < A → 0 ≤ M → ∀ s : Seq m,
    Tendsto s.R atTop atTop → (∀ k, 1 ≤ s.R k) →
    (∀ k, Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) →
    ∀ U : E d → ℝ, (∀ x ∈ openCube d A, Tendsto (fun k => s.U k x) atTop (𝓝 (U x))) →
      ∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M

/-! ## The limit equation, `p:pde` (l.857-900) -/

/-- A countable family of test functions dense in `C^1` (l.859). -/
def TestSet : Prop :=
  ∀ (d : ℕ) (A : ℝ), 0 < A →
    ∃ D : Set (E d → ℝ), D.Countable ∧ (∀ φ ∈ D, IsTest A φ) ∧ DenseC1 A D

/-- A point outside the limit box is a limit of points outside the domains (l.874). -/
def FacesOutside : Prop :=
  ∀ (d : ℕ) (A : ℝ) (W : ℕ → Set (Site d)) (R : ℕ → ℕ) (lo hi : Fin d → EReal),
    Tendsto R atTop atTop → FacesTo W R lo hi → ∀ x ∈ openCube d A, x ∉ limitBox lo hi →
      ∃ z : ℕ → Site d, (∀ k, z k ∉ W k) ∧ Tendsto (fun k => scaled (R k) (z k)) atTop (𝓝 x)

/-- The odometer is close to a step profile with rational levels (l.876-878). -/
def StepApprox : Prop :=
  InterpProps → ∀ (d : ℕ) [NeZero d] (m : Model d) (s : Seq m) (A M : ℝ), 0 < A → 1 ≤ M →
    Tendsto s.R atTop atTop → (∀ k, 1 ≤ s.R k) → ∀ U : E d → ℝ,
    TendstoLocallyUniformlyOn s.U U atTop (openCube d A) → ContinuousOn U (openCube d A) →
    (∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M) →
    ∀ K : Set (E d), IsCompact K → K ⊆ openCube d A → ∀ h : ℚ, 0 < h →
      ∃ n : ℕ, 1 ≤ n ∧ ∃ lev : Site d → ℚ, (∀ c, 0 ≤ lev c ∧ (lev c : ℝ) ≤ M) ∧
        ∀ᶠ k in atTop, ∀ y : Site d, scaled (s.R k) y ∈ K →
          |((s.t k).u y : ℝ) - (stepLevel n lev (s.R k) y : ℝ)| ≤ h * (s.R k : ℝ) ^ 2

/-- The direction noise read at the odometer itself vanishes (l.876-882). -/
def WeakDirC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p C6 : ℝ), 0 < A → 1 ≤ M →
    ∀ s : Seq m, s.Basic A M p → ∀ D : Set (E d → ℝ), (∀ φ ∈ D, IsTest A φ) → DenseC1 A D →
    T3cond s A M D → T4cond s A M C6 → ∀ U : E d → ℝ,
    TendstoLocallyUniformlyOn s.U U atTop (openCube d A) → ContinuousOn U (openCube d A) →
    (∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M) →
    ∀ φ : E d → ℝ, IsTest A φ →
      Tendsto (fun k => stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (s.t k).u φ) atTop (𝓝 0)

def WeakDir : Prop := InterpProps → StepApprox → WeakDirC

/-- Summation by parts of the lattice Laplacian and of the divergence (l.884). -/
def LapByParts : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (a : Site d → ℕ → Fin d × Bool) (u : Site d → ℕ) (N : ℕ), 2 ≤ N →
    ∀ g : Site d → ℝ, (∀ y ∉ nbox (0 : Site d) (N - 2), g y = 0) →
      (∑ x ∈ nbox (0 : Site d) N, lap u x * g x
          = ∑ x ∈ nbox (0 : Site d) N, (u x : ℝ) * lapR g x) ∧
      (∑ x ∈ nbox (0 : Site d) N, divE a u x * g x
          = ∑ y ∈ nbox (0 : Site d) N, ∑ e : Fin d × Bool,
              disc a y e (u y) * (g (nbr y e) - g y))

/-- Summation by parts against the potential of a finite set (l.886, for the noise of the
input). -/
def PotByParts : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (v : V → ℝ) (g : Site d → ℝ), (∀ y ∉ V, g y = 0) →
    ∑ x : V, v x * g x = ∑ x : V, pot d V v x * lapR g x

/-- Lattice Riemann sums of a continuous function with compact support. -/
def RiemannSum : Prop :=
  ∀ (d : ℕ) (A : ℝ), 0 < A → ∀ g : E d → ℝ, Continuous g → HasCompactSupport g →
    tsupport g ⊆ openCube d A →
    Tendsto (fun R : ℕ => (∑ y ∈ nbox (0 : Site d) ⌈A * R⌉₊, g (scaled R y)) / (R : ℝ) ^ d)
      atTop (𝓝 (∫ x, g x))

/-- Taylor expansion of the lattice Laplacian of a test function. -/
def TaylorLap : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ y : Site d,
      |lapR (fun z => φ (scaled R z)) y
          + Laplacian.laplacian φ (scaled R y) / (2 * d * (R : ℝ) ^ 2)| ≤ C / (R : ℝ) ^ 3

/-- Lattice points over a compact subset of the limit box are deep inside the domains. -/
def SupportInside : Prop :=
  ∀ (d : ℕ) (A : ℝ), 0 < A → ∀ (W : ℕ → Set (Site d)) (R : ℕ → ℕ) (lo hi : Fin d → EReal),
    Tendsto R atTop atTop → FacesTo W R lo hi →
    ∀ K : Set (E d), IsCompact K → K ⊆ openCube d A ∩ limitBox lo hi →
    ∀ᶠ k in atTop, ∀ y : Site d, scaled (R k) y ∈ K →
      y ∈ nbox (0 : Site d) (⌈A * R k⌉₊ - 2) ∧ y ∈ W k ∧ ∀ e, nbr y e ∈ W k

/-- Riemann sums over the seed cubes (l.887). -/
def CubeRiemann : Prop :=
  RiemannSum → ∀ (d : ℕ) (A : ℝ), 0 < A → ∀ (S : ℕ → Finset (Site d)) (R : ℕ → ℕ)
    (lo hi : Fin d → EReal), Tendsto R atTop atTop →
    FacesTo (fun k => (S k : Set (Site d))) R lo hi →
    ∀ g : E d → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ openCube d A →
      Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊,
          if y ∈ S k then g (scaled (R k) y) else 0) / (R k : ℝ) ^ d)
        atTop (𝓝 (∫ x, (limitBox lo hi).indicator g x))

/-- The distributional equation with the limit density on the right, `e:dist_pde`
(l.884-890). -/
def DistPdeC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p : ℝ), 0 < A → 1 ≤ M → 0 ≤ p →
    ∀ s : Seq m, s.Basic A M p →
    (∀ φ : E d → ℝ, IsTest A φ →
      Tendsto (fun k => stepSum (m.arrow (s.ω k)) ⌈A * s.R k⌉₊ (s.R k) (s.t k).u φ) atTop (𝓝 0)) →
    ∀ U : E d → ℝ, TendstoLocallyUniformlyOn s.U U atTop (openCube d A) →
      ContinuousOn U (openCube d A) →
    ∀ lo hi : Fin d → EReal, FacesTo (fun k => (s.t k).V) s.R lo hi →
    ∀ qs : E d → ℝ, SeedLimit (fun k => (s.t k).S) s.R qs →
    ∀ ηb : E d → ℝ, Measurable ηb → (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) →
      WeakOcc A s.R (fun k => (s.t k).η) ηb →
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube d A ∩ limitBox lo hi →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x = ∫ x, (p + qs x - ηb x) * φ x

def DistPde : Prop :=
  InterpProps → LapByParts → PotByParts → RiemannSum → TaylorLap → SupportInside → CubeRiemann →
    DistPdeC

/-- Where the limit odometer is positive the limit density is `ρ` (l.892-894). -/
def EtaRhoC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p ρ : ℝ), 0 < A → 1 ≤ M →
    ∀ s : Seq m, s.Basic A M p → T5cond s A ρ →
    ∀ U : E d → ℝ, TendstoLocallyUniformlyOn s.U U atTop (openCube d A) →
      ContinuousOn U (openCube d A) →
    ∀ lo hi : Fin d → EReal, FacesTo (fun k => (s.t k).V) s.R lo hi →
    ∀ ηb : E d → ℝ, Measurable ηb → (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) →
      WeakOcc A s.R (fun k => (s.t k).η) ηb →
    ∀ᵐ x : E d, x ∈ openCube d A → x ∈ limitBox lo hi → 0 < U x → ηb x = ρ

def EtaRho : Prop := InterpProps → SupportInside → EtaRhoC

/-! ### The limit equation, Step 3: the equation on the set where the odometer vanishes (l.896-900) -/

/-- Cut-off of a solution of a Poisson equation with bounded right side: one weak derivative in
`L^2` and an equation on the whole space. -/
def CutLap : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ Ω : Set (E d), IsOpen Ω → ∀ U f : E d → ℝ, ContinuousOn U Ω →
    Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, U x * Laplacian.laplacian φ x = ∫ x, f x * φ x) →
    ∀ χ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    ∃ g : Fin d → E d → ℝ, ∃ G : E d → ℝ,
      (∀ j, MemLp (g j) 2 volume ∧
        WeakDeriv (fun x => χ x * U x) (g j) (EuclideanSpace.single j 1)) ∧
      MemLp G 2 volume ∧
      (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, χ x * U x * Laplacian.laplacian φ x = ∫ x, G x * φ x) ∧
      ∀ᵐ x : E d, x ∈ interior (χ ⁻¹' {1}) → G x = f x

/-- `Δv = G ∈ L^2` gives second weak derivatives in `L^2` whose trace is `G`. -/
def SecondDeriv : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (v G : E d → ℝ) (g : Fin d → E d → ℝ), Continuous v →
    HasCompactSupport v → MemLp G 2 volume →
    (∀ j, MemLp (g j) 2 volume ∧ WeakDeriv v (g j) (EuclideanSpace.single j 1)) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, v x * Laplacian.laplacian φ x = ∫ x, G x * φ x) →
    ∃ H : Fin d → Fin d → E d → ℝ,
      (∀ j k, MemLp (H j k) 2 volume ∧ WeakDeriv (g j) (H j k) (EuclideanSpace.single k 1)) ∧
      ∀ᵐ x : E d, ∑ j, H j j x = G x

/-- A weak derivative vanishes almost everywhere where the function vanishes. -/
def LevelSet : Prop :=
  ∀ (d : ℕ) (g h : E d → ℝ) (e : E d), MemLp g 2 volume → MemLp h 2 volume → WeakDeriv g h e →
    ∀ᵐ x : E d, g x = 0 → h x = 0

def ZeroSetC : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ Ω : Set (E d), IsOpen Ω → ∀ U f : E d → ℝ, ContinuousOn U Ω →
    Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, U x * Laplacian.laplacian φ x = ∫ x, f x * φ x) →
    ∀ᵐ x : E d, x ∈ Ω → U x = 0 → f x = 0

def ZeroSet : Prop := CutLap → SecondDeriv → LevelSet → ZeroSetC

/-- Proposition `pde` for every model. -/
def PdeC : Prop := ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ m : Model d, Pde m

def PdeAsm : Prop :=
  InterpProps → LimitBounds → TestSet → FacesOutside → WeakDirC → DistPdeC → EtaRhoC →
    ZeroSetC → PdeC

/-! ## No bounded quadratic odometer, `p:grow` (l.904-924) -/

/-- The bad event of `p:grow`. -/
def growEvent (d : ℕ) [NeZero d] (lam M : ℝ) (A R : ℕ) (p : ℝ≥0) (ρ : ℝ) :
    Set ((Site d → ℕ) × (Site d → (arwModel d lam).α)) :=
  {ω | ∃ t : Tuple d, Stabilizes (arwModel d lam) (A * R) M R ω.1 ω.2 t ∧ (R : ℝ) ^ 2 ≤ t.u 0 ∧
    (((p : ℝ) < ρ ∧ t.S = ∅) ∨ (ρ < p ∧ ↑(nbox (0 : Site d) (A * R)) ⊆ t.V))}

/-- The bad event is measurable and local (l.913). -/
def EventMeasLocal : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ M : ℝ, 1 ≤ M → ∀ A R : ℕ, 2 ≤ A → 1 ≤ R →
    ∀ (p : ℝ≥0) (ρ : ℝ), MeasurableSet (growEvent d lam M A R p ρ) ∧
      LocalOn (arwModel d lam) (nbox (0 : Site d) (A * R + 1)) (growEvent d lam M A R p ρ)

/-- Diagonal extraction (l.788): if `E` does not decay exponentially, then there is a sequence of
points of `E` which avoids every given exponentially small family. -/
def DiagExtract : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (E : ℕ → Set Ω)
    (T : ℕ → ℕ → Set Ω), (∀ i, ExpSmall P (T i)) → ¬ ExpSmall P E →
    ∃ R : ℕ → ℕ, StrictMono R ∧ (∀ k, 1 ≤ R k) ∧ ∃ ω : ℕ → Ω, (∀ k, ω k ∈ E (R k)) ∧
      ∀ i, ∀ᶠ k in atTop, ω k ∉ T i (R k)

/-- (T2) fails with exponentially small probability for the Poisson field (l.796-798). -/
def PoissonPotC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A → ∀ (p : ℝ≥0) (δ : ℝ), 0 < δ →
    ExpSmall (poissonInput (arwModel d lam) p) fun R => {ω | ¬ T2 ⌈A * R⌉₊ R p δ ω.1}

def PoissonPot : Prop := GreenBasic → PoissonPotC

/-- The stabilizations on a small cube take few different inputs (l.818). -/
def T5Cover : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam M : ℝ, 0 < lam → 1 ≤ M → ∀ R s : ℕ, 1 ≤ R → 1 ≤ s →
    ∀ z : Site d, ∃ F : Finset (Site d → ℕ),
      F.card ≤ (s + 1) ^ (2 * d) * (2 * d * ⌊M * (R : ℝ) ^ 2⌋₊ + 3) ^ (2 * d * s ^ (d - 1)) ∧
      ∀ (N : ℕ) (ν0 : Site d → ℕ) (ω : Site d → (arwModel d lam).α) (t : Tuple d),
        Stabilizes (arwModel d lam) N M R ν0 ω t →
        (∀ x ∈ ArwDensity.shift d z (cube d s), x ∈ nbox (0 : Site d) (N - 1)) →
        (ArwDensity.shift d z (cube d s) : Set (Site d)) ⊆ t.V →
        ∃ w ∈ F, ∀ x ∈ ArwDensity.shift d z (cube d s),
          (t.u x : ℕ∞) = (arwModel d lam).jumps (ArwDensity.shift d z (cube d s))
              (fun y => ν0 y + w y) ω x ∧
          t.η x = (arwModel d lam).occ (ArwDensity.shift d z (cube d s))
              (fun y => ν0 y + w y) ω x

/-- (T5) fails with exponentially small probability (l.812-822). -/
def T5ProbC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ A M : ℝ, 0 < A → 1 ≤ M →
    ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 → Concentrates d (arwModel d lam).nu ρ →
    ∀ b γ α : ℝ, 0 < b → 0 < γ → 0 < α →
      ExpSmall (poissonInput (arwModel d lam) p) fun R => {ω | ∃ t : Tuple d,
        Stabilizes (arwModel d lam) ⌈A * R⌉₊ M R ω.1 ω.2 t ∧ ¬ T5 ⌈A * R⌉₊ R b γ α ρ t}

def T5Prob : Prop := HighARW → T5Cover → T5ProbC

/-- Countably many exponentially small bad sets outside which every sequence of tuples satisfies
the hypotheses of `Pde` (l.786-822). -/
def CondListC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ A M : ℝ, 0 < A → 1 ≤ M →
    ∀ (p : ℝ≥0) (ρ : ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 → Concentrates d (arwModel d lam).nu ρ →
    ∀ D : Set (E d → ℝ), D.Countable → (∀ φ ∈ D, IsTest A φ) →
    ∃ C6 : ℝ, ∃ T : ℕ → ℕ → Set ((Site d → ℕ) × (Site d → (arwModel d lam).α)),
      (∀ i, ExpSmall (poissonInput (arwModel d lam) p) (T i)) ∧
      ∀ s : Seq (arwModel d lam), Tendsto s.R atTop atTop → (∀ k, 1 ≤ s.R k) →
        (∀ k, Stabilizes (arwModel d lam) ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) →
        (∀ i, ∀ᶠ k in atTop, (s.ν0 k, s.ω k) ∉ T i (s.R k)) →
        s.Basic A M p ∧ T3cond s A M D ∧ T4cond s A M C6 ∧ T5cond s A ρ

def CondList : Prop :=
  DirLpProb → StepDirProb → FluctDirProb → ArrowPush → PoissonPotC → T5ProbC → CondListC

/-- The faces of a sequence of cubes or of `ℤ^d` converge along a subsequence (l.916). -/
def FaceLimits : Prop :=
  ∀ (d : ℕ) (W : ℕ → Set (Site d)) (R : ℕ → ℕ),
    (∀ k, (∃ Q : Finset (Site d), IsCube Q ∧ W k = ↑Q) ∨ W k = Set.univ) → (∀ k, 1 ≤ R k) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ lo hi : Fin d → EReal,
      FacesTo (fun k => W (ψ k)) (fun k => R (ψ k)) lo hi

/-- Weak limits of occupations along a subsequence (l.882). -/
def EtaLimit : Prop :=
  ∀ (d : ℕ) (A : ℝ), 0 < A → ∀ (R : ℕ → ℕ) (η : ℕ → Site d → Bool), Tendsto R atTop atTop →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ηb : E d → ℝ, Measurable ηb ∧
      (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) ∧ WeakOcc A (fun k => R (ψ k)) (fun k => η (ψ k)) ηb

def LimitDataC : Prop :=
  ∀ (d : ℕ) (m : Model d) (A M : ℝ), 0 < A → ∀ s : Seq m, Tendsto s.R atTop atTop →
    (∀ k, 1 ≤ s.R k) →
    (∀ k, Stabilizes m ⌈A * s.R k⌉₊ M (s.R k) (s.ν0 k) (s.ω k) (s.t k)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (∃ lo hi : Fin d → EReal,
        FacesTo (fun k => (s.t (ψ k)).V) (fun k => s.R (ψ k)) lo hi) ∧
      (∃ qs : E d → ℝ, SeedLimit (fun k => (s.t (ψ k)).S) (fun k => s.R (ψ k)) qs) ∧
      ∃ ηb : E d → ℝ, Measurable ηb ∧ (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) ∧
        WeakOcc A (fun k => s.R (ψ k)) (fun k => (s.t (ψ k)).η) ηb

def LimitData : Prop := FaceLimits → EtaLimit → LimitDataC

/-- Domains containing the box have a limit box containing the cube. -/
def FacesCover : Prop :=
  ∀ (d A : ℕ) (W : ℕ → Set (Site d)) (R : ℕ → ℕ) (lo hi : Fin d → EReal),
    Tendsto R atTop atTop → FacesTo W R lo hi →
    (∀ k, (nbox (0 : Site d) (A * R k) : Set (Site d)) ⊆ W k) → openCube d A ⊆ limitBox lo hi

/-- Maximum principle for continuous functions which are subharmonic as distributions. -/
def WeakMax : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ O : Set (E d), IsOpen O → Bornology.IsBounded O → ∀ w : E d → ℝ,
    ContinuousOn w (closure O) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, w x * Laplacian.laplacian φ x) →
    (∀ x ∈ frontier O, w x ≤ 0) → ∀ x ∈ O, w x ≤ 0

def PosPropagateC : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ Ω : Set (E d), IsOpen Ω → IsPreconnected Ω → ∀ U : E d → ℝ,
    ContinuousOn U Ω → (∀ x ∈ Ω, 0 ≤ U x) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∀ x, 0 ≤ φ x) → ∫ x, U x * Laplacian.laplacian φ x ≤ 0) →
    (∃ x ∈ Ω, 0 < U x) → ∀ x ∈ Ω, 0 < U x

/-- A nonnegative superharmonic function positive somewhere is positive (l.922). -/
def PosPropagate : Prop := WeakMax → PosPropagateC

def GrowMaxC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (A M p ρ : ℝ), 0 < A → M < |p - ρ| * A ^ 2 / 4 →
    ∀ Ω : Set (E d), IsOpen Ω → Ω ⊆ openCube d A → ∀ U : E d → ℝ,
    ContinuousOn U (openCube d A) → (∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M) →
    (∀ x ∈ openCube d A, x ∉ Ω → U x = 0) →
    ∀ qs : E d → ℝ, Measurable qs → (∀ x, qs x ∈ Set.Icc (0 : ℝ) 2) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p + qs x - ρ) * (if 0 < U x then 1 else 0) * φ x) →
    0 < U 0 → (p < ρ → qs = 0 → False) ∧ (ρ < p → Ω = openCube d A → False)

/-- The comparison argument of l.918-922. -/
def GrowMax : Prop := WeakMax → PosPropagate → GrowMaxC

/-- Proposition `grow` for activated random walk. -/
def GrowC : Prop := ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam)

/-- Proposition `compact` for every model. -/
def CompactC : Prop := ∀ (d : ℕ), 1 ≤ d → ∀ m : Model d, Compact m

def GrowAsm : Prop :=
  InterpProps → EventMeasLocal → DiagExtract → CondListC → CompactC → PdeC → LimitDataC →
    FacesCover → GrowMaxC →
      ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam)

/-! ## The convergence of the killed odometer, `p:killed_conv` (l.1070-1172) -/

/-- Stabilizations of finite sets are finite almost surely. -/
def BoxFiniteC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ (V : Finset (Site d)) (h : Site d → ℕ),
    ∀ᵐ ins ∂instrMeasure d lam,
      (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (h, ins) x ≠ ⊤

def BoxFinite : Prop := WalkConc → JumpsLeWalk → ArrowPush → BoxFiniteC

/- `TupleBalance` (the balance equation for the stabilization of a finite set, l.709-719)
and `SubStab` (the abelian property with particles arriving from outside, l.709-719 and l.1208)
are stated in `TupleFacts.lean`. -/

/-- The stabilization of a cube is a tuple in the sense of (L1)-(L3). -/
def KilledTupleC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ W : Finset (Site d), IsCube W →
    ∀ (h : Site d → ℕ) (ins : Site d → ℕ → Instr d), (∀ x, odoV d W (h, ins) x ≠ ⊤) →
    ∀ (N R : ℕ) (M : ℝ),
      (∀ x ∈ nbox (0 : Site d) (N + 1),
        ((((arwModel d lam).jumps W h ins x).toNat : ℕ) : ℝ) ≤ M * (R : ℝ) ^ 2) →
      Stabilizes (arwModel d lam) N M R h ins
        ⟨↑W, ∅, fun x => ((arwModel d lam).jumps W h ins x).toNat,
          fun x => (arwModel d lam).occ W h ins x⟩

def KilledTuple : Prop := TupleBalance → SubStab → KilledTupleC

/-- Stabilizations (L1)-(L3) of activated random walk do not see the particles outside `B_N`.
-/
def StabCongr : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ) (N : ℕ) (M : ℝ) (R : ℕ) (ν0 ν0' : Site d → ℕ)
    (ω : Site d → (arwModel d lam).α) (t : Tuple d), (∀ x ∈ nbox (0 : Site d) N, ν0 x = ν0' x) →
    Stabilizes (arwModel d lam) N M R ν0 ω t → Stabilizes (arwModel d lam) N M R ν0' ω t

/-- Translation covariance of the model. -/
def ShiftInv : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ z : Site d,
    MeasurePreserving (fun ins : Site d → ℕ → Instr d => fun y => ins (y + z))
      (instrMeasure d lam) (instrMeasure d lam) ∧
    ∀ (Q : Finset (Site d)) (h : Site d → ℕ) (ins : Site d → ℕ → Instr d) (x : Site d),
      (arwModel d lam).jumps (Q.image fun y => y - z) (fun y => h (y + z)) (fun y => ins (y + z)) x
          = (arwModel d lam).jumps Q h ins (x + z) ∧
      (arwModel d lam).occ (Q.image fun y => y - z) (fun y => h (y + z)) (fun y => ins (y + z)) x
          = (arwModel d lam).occ Q h ins (x + z) ∧
      ∀ k, (arwModel d lam).arrow (fun y => ins (y + z)) x k = (arwModel d lam).arrow ins (x + z) k

/-- The global upper bound, `l:global_bound` (l.1078-1104). -/
def GlobalBoundC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 1 ≤ K →
    ExpSmall (instrMeasure d lam) fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
      ∃ x ∈ nbox (0 : Site d) (K * R),
        ¬ (arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x
          ≤ (⌊2 * (n : ℝ) * greenAt d (nbox (0 : Site d) (K * R)) 0 x + (R : ℝ) ^ 2⌋₊ : ℕ∞)}

def GlobalBound : Prop := GreenBasic → WalkConc → JumpsLeWalk → ArrowPush → GlobalBoundC

/-- Sums and size of the global bound `2 n G + R²` (l.1094-1104). -/
def GreenSumsC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ K : ℕ, 1 ≤ K →
    let w := fun (R n : ℕ) (x : Site d) =>
      2 * (n : ℝ) * greenAt d (nbox (0 : Site d) (K * R)) 0 x + (R : ℝ) ^ 2
    (∃ C : ℝ, ∀ R n : ℕ, 1 ≤ R → n < (R + 1) ^ d →
      ∑ x ∈ nbox (0 : Site d) (K * R), w R n x ≤ C * (R : ℝ) ^ (d + 2)) ∧
    (∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ R n : ℕ, 1 ≤ R → n < (R + 1) ^ d →
      ∀ x ∈ nbox (0 : Site d) (K * R), b * R ≤ supNorm x → w R n x ≤ C * (R : ℝ) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop, ∀ n : ℕ, n < (R + 1) ^ d →
      ∑ x ∈ (nbox (0 : Site d) (K * R)).filter (fun x => (supNorm x : ℝ) ≤ b * R), w R n x
        ≤ ε * (R : ℝ) ^ (d + 2))

def GreenSums : Prop := GreenBasic → GreenPointwise → GreenSumsC

/-- A reading of the instruction lists: distinct addresses, each chosen from the values read
before. -/
def IsReading {d : ℕ} (next : (Site d → ℕ → Instr d) → ℕ → Site d × ℕ) : Prop :=
  (∀ n, Measurable fun ω => next ω n) ∧ (∀ ω, Function.Injective (next ω)) ∧
  ∀ (ω ω' : Site d → ℕ → Instr d) (n : ℕ),
    (∀ i < n, ω (next ω i).1 (next ω i).2 = ω' (next ω i).1 (next ω i).2) → next ω n = next ω' n

/-- Azuma inequality along a reading, with the number of jumps read as the clock
(l.1106-1113). -/
def ReadAzuma : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ next : (Site d → ℕ → Instr d) → ℕ → Site d × ℕ,
    IsReading next → ∀ (V : Finset (Site d)) (g : Site d → Instr d → ℝ), (∀ x, g x none = 0) →
    (∀ x, ∑ e : Fin d × Bool, g x (some e) = 0) → ∀ b : ℝ, 0 < b → (∀ x v, |g x v| ≤ b) →
    (∀ x ∉ V, ∀ v, g x v = 0) → ∀ (n N : ℕ) (t : ℝ), 0 < t → 1 ≤ N →
    instrMeasure d lam {ω |
        t ≤ |∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2)| ∧
        ((Finset.range n).filter fun i =>
          (next ω i).1 ∈ V ∧ ω (next ω i).1 (next ω i).2 ≠ none).card ≤ N}
      ≤ ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * b ^ 2 * N)))

/-- The stabilization of a finite set is a reading of the instructions. -/
def ReadStab : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (h : Site d → ℕ),
    ∃ next : (Site d → ℕ → Instr d) → ℕ → Site d × ℕ, IsReading next ∧
    ∀ ω : Site d → ℕ → Instr d, (∀ x, odoV d V (h, ω) x ≠ ⊤) → ∀ᶠ n : ℕ in atTop,
      ∀ g : Site d → Instr d → ℝ, (∀ x, g x none = 0) → (∀ x ∉ V, ∀ v, g x v = 0) →
        ∑ i ∈ Finset.range n, g (next ω i).1 (ω (next ω i).1 (next ω i).2)
          = ∑ x ∈ V, ∑ j ∈ Finset.range (odoV d V (h, ω) x).toNat, g x (ω x j)

/-- The direction noise of the point source vanishes (l.1106-1113). -/
def GlobalNoiseC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 1 ≤ K →
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ C0 ε : ℝ, 0 < ε →
      ExpSmall (instrMeasure d lam) fun R => {ins | ∃ n : ℕ, n < (R + 1) ^ d ∧
        let u := fun x =>
          ((arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins x).toNat
        (∑ x ∈ nbox (0 : Site d) (K * R), (u x : ℝ)) ≤ C0 * (R : ℝ) ^ (d + 2) ∧
          ε < |stepSum ((arwModel d lam).arrow ins) (K * R) R u φ|}

def GlobalNoise : Prop := ReadAzuma → ReadStab → BoxFiniteC → GlobalNoiseC

/-- A countable family of test functions dense with their Laplacians. -/
def TestC2 : Prop :=
  ∀ (d : ℕ) (A : ℝ), 0 < A →
    ∃ D : Set (E d → ℝ), D.Countable ∧ (∀ φ ∈ D, IsTest A φ) ∧ DenseC2 A D

/-- The rescaled killed odometers and occupations along a sequence have the limits `U`, `ηb`. -/
def KilledLim (d : ℕ) [NeZero d] (lam : ℝ) (K : ℕ) (ρ : ℝ) (R n : ℕ → ℕ)
    (ins : ℕ → Site d → ℕ → Instr d) (U ηb : E d → ℝ) : Prop :=
  ContinuousOn U {0}ᶜ ∧ (∀ x ≠ 0, 0 ≤ U x) ∧ (∀ x ≠ 0, x ∉ openCube d K → U x = 0) ∧
  TendstoLocallyUniformlyOn (fun k x => interp (fun z =>
      (((arwModel d lam).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) z).toNat
        : ℝ)) (R k) x / (R k : ℝ) ^ 2) U atTop {0}ᶜ ∧
  Measurable ηb ∧ (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ openCube d K →
    Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) (K * R k),
        (if (arwModel d lam).occ (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) y
          then (1 : ℝ) else 0) * φ (scaled (R k) y)) / (R k : ℝ) ^ d)
      atTop (𝓝 (∫ x, ηb x * φ x))) ∧
  ∀ᵐ x : E d, x ∈ openCube d K → ηb x = if 0 < U x then ρ else 0

/-- Compactness and the limit equation on one box away from the source (l.1130-1140). -/
def KilledBoxC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 1 ≤ K →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (arwModel d lam).nu ρ →
    ∀ (x0 : E d) (A : ℝ), 0 < A → (∃ i, 2 * A < |x0 i|) → ∀ M : ℝ, 1 ≤ M →
    ∃ T : ℕ → ℕ → Set (Site d → ℕ → Instr d), (∀ i, ExpSmall (instrMeasure d lam) (T i)) ∧
    ∀ (R n : ℕ → ℕ) (ins : ℕ → Site d → ℕ → Instr d), Tendsto R atTop atTop → (∀ k, 1 ≤ R k) →
      (∀ i, ∀ᶠ k in atTop, ins k ∉ T i (R k)) →
      (∀ k x, odoV d (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k), ins k) x ≠ ⊤) →
      (∀ᶠ k in atTop, ∀ y : Site d, (∀ i, |(y i : ℝ) / R k - x0 i| ≤ 2 * A) →
        ((((arwModel d lam).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) y).toNat
          : ℕ) : ℝ) ≤ M * (R k : ℝ) ^ 2) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U ηb : E d → ℝ,
        TendstoLocallyUniformlyOn (fun k x => interp (fun z =>
            (((arwModel d lam).jumps (nbox (0 : Site d) (K * R (ψ k))) (Pi.single 0 (n (ψ k)))
              (ins (ψ k)) z).toNat : ℝ)) (R (ψ k)) x / (R (ψ k) : ℝ) ^ 2) U atTop (boxE x0 A) ∧
        ContinuousOn U (boxE x0 A) ∧ (∀ x ∈ boxE x0 A, 0 ≤ U x) ∧
        (∀ x ∈ boxE x0 A, x ∉ openCube d K → U x = 0) ∧
        Measurable ηb ∧ (∀ x, ηb x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ boxE x0 A →
          Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) (K * R (ψ k)),
              (if (arwModel d lam).occ (nbox (0 : Site d) (K * R (ψ k))) (Pi.single 0 (n (ψ k)))
                (ins (ψ k)) y then (1 : ℝ) else 0) * φ (scaled (R (ψ k)) y))
                / (R (ψ k) : ℝ) ^ d) atTop (𝓝 (∫ x, ηb x * φ x))) ∧
        ∀ᵐ x : E d, x ∈ boxE x0 A → ηb x = if 0 < U x then ρ else 0

def KilledBox : Prop :=
  InterpProps → EtaLimit → ShiftInv → KilledTupleC → StabCongr → CondListC → CompactC → PdeC →
    KilledBoxC

/-- Diagonal extraction over countably many boxes. -/
def KilledCompactC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 1 ≤ K →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (arwModel d lam).nu ρ →
    ∃ T : ℕ → ℕ → Set (Site d → ℕ → Instr d), (∀ i, ExpSmall (instrMeasure d lam) (T i)) ∧
    ∀ (R n : ℕ → ℕ) (ins : ℕ → Site d → ℕ → Instr d), Tendsto R atTop atTop → (∀ k, 1 ≤ R k) →
      (∀ k, n k < (R k + 1) ^ d) → (∀ i, ∀ᶠ k in atTop, ins k ∉ T i (R k)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U ηb : E d → ℝ,
        KilledLim d lam K ρ (fun k => R (ψ k)) (fun k => n (ψ k)) (fun k => ins (ψ k)) U ηb

def KilledCompact : Prop := KilledBoxC → GlobalBoundC → GreenSumsC → BoxFiniteC → KilledCompactC

/-- The singular equation for the limit (Step 1, l.1141-1146). -/
def KilledEqC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 1 ≤ K → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∀ (R n : ℕ → ℕ) (ins : ℕ → Site d → ℕ → Instr d) (U ηb : E d → ℝ), Tendsto R atTop atTop →
    (∀ k, 1 ≤ R k) → (∀ k, R k ^ d ≤ n k) → (∀ k, n k < (R k + 1) ^ d) →
    (∀ᶠ k in atTop, ∀ x ∈ nbox (0 : Site d) (K * R k),
      (arwModel d lam).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) x
        ≤ (⌊2 * (n k : ℝ) * greenAt d (nbox (0 : Site d) (K * R k)) 0 x + (R k : ℝ) ^ 2⌋₊ : ℕ∞)) →
    ∀ D : Set (E d → ℝ), (∀ φ ∈ D, IsTest K φ) → DenseC2 K D →
    (∀ φ ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      |stepSum ((arwModel d lam).arrow (ins k)) (K * R k) (R k) (fun x =>
        ((arwModel d lam).jumps (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) x).toNat)
        φ| ≤ ε) →
    KilledLim d lam K ρ R n ins U ηb →
    (∀ k x, odoV d (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k), ins k) x ≠ ⊤) →
    IntegrableOn U (openCube d K) ∧ ∀ φ : E d → ℝ, IsTest K φ →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = φ 0 - ∫ x, (if 0 < U x then ρ else 0) * φ x

def KilledEq : Prop :=
  InterpProps → LapByParts → RiemannSum → TaylorLap → GreenSumsC → KilledTupleC → KilledEqC

/-- The radial profile solves the singular equation (Step 2, l.1148-1156). -/
def ProfileSolvesC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ : ℝ, 0 < ρ →
    LocallyIntegrable (profile d ρ) volume ∧ ContinuousOn (profile d ρ) {0}ᶜ ∧
    (∀ x : E d, x ≠ 0 → critRad d ρ ≤ ‖x‖ → profile d ρ x = 0) ∧
    (∀ x : E d, x ≠ 0 → ‖x‖ < critRad d ρ → 0 < profile d ρ x) ∧
    (∀ x : E d, x ≠ 0 → 0 ≤ profile d ρ x) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      -(1 / (2 * d)) * ∫ x, profile d ρ x * Laplacian.laplacian φ x
        = φ 0 - ∫ x, (if 0 < profile d ρ x then ρ else 0) * φ x

def ProfileSolves : Prop := ProfileSolvesC

/-- A locally integrable solution of `Δw = h` with `h` bounded, continuous off `0`, is bounded
near `0` (l.1162). -/
def BoundedNear0 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (w h : E d → ℝ) (r : ℝ), 0 < r → IntegrableOn w (Metric.ball 0 r) →
    ContinuousOn w (Metric.ball 0 r \ {0}) → Measurable h → (∃ B : ℝ, ∀ x, |h x| ≤ B) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 r →
      ∫ x, w x * Laplacian.laplacian φ x = ∫ x, h x * φ x) →
    ∃ B : ℝ, ∀ x ∈ Metric.ball (0 : E d) (r / 2), x ≠ 0 → |w x| ≤ B

def PuncturedMaxC : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ O : Set (E d), IsOpen O → Bornology.IsBounded O → ∀ w : E d → ℝ,
    ContinuousOn w (closure O \ {0}) → (∃ B : ℝ, ∀ x ∈ O, x ≠ 0 → w x ≤ B) →
    (∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O \ {0} →
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, w x * Laplacian.laplacian φ x) →
    (∀ x ∈ frontier O, x ≠ 0 → w x ≤ 0) → ∀ x ∈ O, x ≠ 0 → w x ≤ 0

/-- Maximum principle with one removable point. -/
def PuncturedMax : Prop := WeakMax → PuncturedMaxC

/-- Uniqueness for the singular equation (Step 3, l.1158-1170). -/
def SingularUniqueC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ : ℝ, 0 < ρ → ∀ K : ℕ, 2 * critRad d ρ + 4 < K →
    ∀ U : E d → ℝ, ContinuousOn U {0}ᶜ → (∀ x ≠ 0, 0 ≤ U x) →
    (∀ x ≠ 0, x ∉ openCube d K → U x = 0) → IntegrableOn U (openCube d K) →
    (∀ φ : E d → ℝ, IsTest K φ →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = φ 0 - ∫ x, (if 0 < U x then ρ else 0) * φ x) →
    ∀ x : E d, x ≠ 0 → U x = profile d ρ x

def SingularUnique : Prop := ProfileSolvesC → BoundedNear0 → PuncturedMaxC → SingularUniqueC

/-- Proposition `killed_conv` for activated random walk. -/
def KilledC : Prop := ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → KilledConv (arwModel d lam)

def KilledAsm : Prop :=
  GlobalBoundC → GreenSumsC → GlobalNoiseC → BoxFiniteC → TestC2 → DiagExtract → KilledCompactC →
    KilledEqC → SingularUniqueC → KilledC

/-! ## Compactness, `l:compact` (l.825-851) -/

/-- Maximum principle on a finite set of the lattice. -/
def DiscreteMax : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (w : Site d → ℝ) (c : ℝ),
    (∀ x ∈ V, w x ≤ nbrAvg w x) → (∀ x ∈ V, ∀ e, nbr x e ∉ V → w (nbr x e) ≤ c) → ∀ x ∈ V, w x ≤ c

/-- Oscillation inside the domains (l.835-841). -/
def OscInteriorC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p : ℝ), 0 < A → 1 ≤ M → 0 ≤ p →
    ∀ s : Seq m, s.Basic A M p → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ a0 : ℝ, 0 < a0 → a0 ≤ 1 →
    ∀ᶠ k in atTop, ∀ z : Site d,
      let a : ℕ := ⌊a0 * s.R k⌋₊
      (∀ x ∈ ArwDensity.shift d z (cube d a), x ∈ nbox (0 : Site d) (⌈A * s.R k⌉₊ - 1)) →
      (ArwDensity.shift d z (cube d a) : Set (Site d)) ⊆ (s.t k).V →
      ∀ x y : Site d, (∀ i, (z i : ℝ) + a / 4 ≤ x i ∧ (x i : ℝ) ≤ z i + 3 * a / 4) →
        (∀ i, (z i : ℝ) + a / 4 ≤ y i ∧ (y i : ℝ) ≤ z i + 3 * a / 4) →
        |((s.t k).u x : ℝ) - (s.t k).u y|
          ≤ (s.R k : ℝ) ^ 2 * (C * Real.sqrt a0 + C * a0 ^ 2 + C * supNorm (x - y) / a + δ)

def OscInterior : Prop := DirLpBound → GreenBasic → HarmDiff → Restriction → OscInteriorC

/-- The odometer is small near points outside the domains (l.843-849). -/
def NearOutsideC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p : ℝ), 0 < A → 1 ≤ M → 0 ≤ p →
    ∀ s : Seq m, s.Basic A M p → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ a0 : ℝ, 0 < a0 → a0 ≤ 1 →
    ∀ᶠ k in atTop, ∀ x z : Site d,
      let a : ℕ := ⌊a0 * s.R k⌋₊
      (∀ i, |x i| + (a : ℤ) + 2 ≤ (⌈A * s.R k⌉₊ : ℤ)) → z ∉ (s.t k).V → 4 * supNorm (x - z) ≤ a →
      ((s.t k).u x : ℝ)
        ≤ (s.R k : ℝ) ^ 2 * (C * a0 ^ 2 + C * Real.sqrt a0 + δ + C * supNorm (x - z) / a)

def NearOutside : Prop :=
  DirLpBound → GreenBasic → Restriction → DiscreteMax → NearOutsideC

/-- Asymptotic equicontinuity of the rescaled odometers. -/
def EquicontC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ (m : Model d) (A M p : ℝ), 0 < A → 1 ≤ M → 0 ≤ p →
    ∀ s : Seq m, s.Basic A M p → ∀ Kc : Set (E d), IsCompact Kc → Kc ⊆ openCube d A →
    ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ k in atTop, ∀ x y : Site d, scaled (s.R k) x ∈ Kc →
      scaled (s.R k) y ∈ Kc → ‖scaled (s.R k) x - scaled (s.R k) y‖ ≤ θ →
      |((s.t k).u x : ℝ) - (s.t k).u y| ≤ ε * (s.R k : ℝ) ^ 2

def Equicont : Prop := OscInteriorC → NearOutsideC → EquicontC

/-- Arzelà-Ascoli for sequences which are equicontinuous only in the limit. -/
def AsymArzela : Prop :=
  ∀ (d : ℕ) (O : Set (E d)), IsOpen O → ∀ f : ℕ → E d → ℝ, (∀ k, Continuous (f k)) →
    (∀ Kc : Set (E d), IsCompact Kc → Kc ⊆ O → ∃ B : ℝ, ∀ᶠ k in atTop, ∀ x ∈ Kc, |f k x| ≤ B) →
    (∀ Kc : Set (E d), IsCompact Kc → Kc ⊆ O → ∀ ε : ℝ, 0 < ε → ∃ θ : ℝ, 0 < θ ∧
      ∀ᶠ k in atTop, ∀ x ∈ Kc, ∀ y ∈ Kc, ‖x - y‖ ≤ θ → |f k x - f k y| ≤ ε) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U : E d → ℝ,
      TendstoLocallyUniformlyOn (fun k => f (ψ k)) U atTop O ∧ ContinuousOn U O

def CompactAsm : Prop := InterpProps → LimitBounds → EquicontC → AsymArzela → CompactC

/-! ## Pairs, barrier and empty paths (l.975-1062) -/

/-- A legal sequence in which no site makes more than `K` jumps. -/
def CapLegal (d : ℕ) (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) (l : List (Site d)) : Prop :=
  Legal d V ω l ∧
    ∀ (k : ℕ) (h : k < l.length), jumpsOut d ω l[k] ((l.take k).count l[k]) < K

/-- Instructions used at `x` when `V` is stabilized with at most `K` jumps per site. -/
noncomputable def capCount (d : ℕ) (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : CapLegal d V K ω l), (l.count x : ℕ∞)

/-- `u^(K)`. -/
noncomputable def capJumps (d : ℕ) (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) (x : Site d) : ℕ :=
  jumpsOut d ω x (capCount d V K ω x).toNat

/-- Particles retained at `x`. -/
noncomputable def capRet (d : ℕ) (V : Finset (Site d)) (K : ℕ) (ω : Stacks d) (x : Site d) : ℕ :=
  partCount d ω (fun y => (capCount d V K ω y).toNat) x

/-- `m(x) = E u^(K)(x)`. -/
noncomputable def capM (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ)
    (x : Site d) : ℝ :=
  ∫ ins, (capJumps d V K (h, ins) x : ℝ) ∂instrMeasure d lam

/-- `r(x)`. -/
noncomputable def capR (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ)
    (x : Site d) : ℝ :=
  ∫ ins, (capRet d V K (h, ins) x : ℝ) ∂instrMeasure d lam

/-- Basic facts on the truncated stabilization: it is finite, legal sequences reach it, and it is
monotone in the particles and in the domain (l.979-981). -/
def CapStabC : Prop :=
  ∀ (d : ℕ) [NeZero d] (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d), (∀ y, {j | ins y j ≠ none}.Infinite) →
    (∀ x, capCount d V K (h, ins) x ≠ ⊤ ∧ capJumps d V K (h, ins) x ≤ K) ∧
    (∃ l : List (Site d), CapLegal d V K (h, ins) l ∧
      ∀ x, (l.count x : ℕ∞) = capCount d V K (h, ins) x) ∧
    (∀ (W : Finset (Site d)) (h' : Site d → ℕ), V ⊆ W → (∀ x, h x ≤ h' x) →
      ∀ x, capCount d V K (h, ins) x ≤ capCount d W K (h', ins) x) ∧
    Measurable (fun i : Site d → ℕ → Instr d => capCount d V K (h, i))

def CapStab : Prop := CapStabC

/-- Expected mass balance, `e:cap_bal` (l.982). -/
def CapBalanceC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ (V : Finset (Site d)) (K : ℕ)
    (h : Site d → ℕ), (∀ x ∉ V, h x = 0) → ∀ x ∈ V,
    capR d lam V K h x
      = h x + (∑ e : Fin d × Bool, capM d lam V K h (nbr x e)) / (2 * d) - capM d lam V K h x

def CapBalance : Prop := CapStabC → CapBalanceC

/-- Lemma `pair` (l.985-996). -/
def CapPairC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ (V : Finset (Site d)) (K : ℕ), 1 ≤ K →
    ∀ (h : Site d → ℕ) (x : Site d) (e : Fin d × Bool), x ∈ V → nbr x e ∈ V →
      lam / (1 + lam) / K * capM d lam V K h x
        ≤ capR d lam V K h x + capR d lam V K h (nbr x e)

def CapPair : Prop := CapStabC → CapPairC

/-- The barrier (l.1000-1011), a deterministic fact. -/
def CapBarrier : Prop :=
  ∀ (d : ℕ) [NeZero d] (c : ℝ), 0 < c → ∃ C : ℝ, ∃ c1 : ℝ, 0 < c1 ∧ ∀ K : ℕ, 2 ≤ K →
    ∀ L : ℕ, 4 ≤ L → ∀ f : Site d → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ K) →
    (∀ x ∈ nbox (0 : Site d) (L - 3), (1 + c / K) * f x ≤ nbrAvg (nbrAvg f) x) →
    f 0 ≤ C * K * Real.exp (-c1 * L / Real.sqrt K)

/-- The boundary input of `D_K(x)`: `2 d K` at every site of the inner boundary. -/
def dkInput (d K : ℕ) (x : Site d) (y : Site d) : ℕ :=
  if y ∈ nbox x (K ^ 2) ∧ supNorm (y - x) = K ^ 2 then 2 * d * K else 0

/-- `D_K(x)` (l.1017). -/
def DKEvent (d K : ℕ) (x : Site d) : Set (Site d → ℕ → Instr d) :=
  {ins | 1 ≤ capJumps d (nbox x (K ^ 2)) K (dkInput d K x, ins) x}

/-- `e:DK_prob` (l.1018). -/
def DKProbC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∃ c1 : ℝ, 0 < c1 ∧
    ∀ K : ℕ, 2 ≤ K → ∀ x : Site d,
      instrMeasure d lam (DKEvent d K x)
        ≤ ENNReal.ofReal (C * K * Real.exp (-c1 * (K : ℝ) ^ ((3 : ℝ) / 2)))

def DKProb : Prop := CapStabC → CapBalanceC → CapPairC → CapBarrier → DKProbC

/-- A site with a jump, in an empty box where no site makes `K` jumps, has `D_K` (l.1020). -/
def DKDetC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ K : ℕ, 2 ≤ K →
    ∀ (ins : Site d → ℕ → Instr d), (∀ y, {j | ins y j ≠ none}.Infinite) →
    ∀ (V : Set (Site d)) (h : Site d → ℕ) (x : Site d), (nbox x (K ^ 2) : Set (Site d)) ⊆ V →
    (∀ y ∈ nbox x (K ^ 2), h y = 0) →
    (∀ y ∈ nbox x (K ^ 2 + 1), odoIn (arwModel d lam) V h ins y < K) →
    1 ≤ odoIn (arwModel d lam) V h ins x → ins ∈ DKEvent d K x

def DKDet : Prop := SubStab → CapStabC → DKDetC

/-- A local event which depends only on the instructions in `B`. -/
def DependsOn {d : ℕ} (B : Finset (Site d)) (S : Set (Site d → ℕ → Instr d)) : Prop :=
  MeasurableSet S ∧ ∀ ω ω' : Site d → ℕ → Instr d, (∀ y ∈ B, ω y = ω' y) → (ω ∈ S ↔ ω' ∈ S)

/-- Step 1 of `p:empty_path` (l.1038-1050): a long empty path is covered by local events at dyadic
scales. `K s z` is the event at scale `2^s R0` about `z`, of radius `b s`. -/
def CoverC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam) →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (arwModel d lam).nu ρ →
    ∃ A : ℕ, 2 ≤ A ∧ ∃ c8 : ℝ, 0 < c8 ∧ ∃ C8 : ℝ, ∃ R0min : ℕ, ∀ R0 : ℕ, R0min ≤ R0 →
      let b : ℕ → ℕ := fun j => 4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0))
      ∃ Kev : ℕ → Site d → Set (Site d → ℕ → Instr d),
        (∀ j z, DependsOn (nbox z (b j)) (Kev j z)) ∧
        (∀ j z, instrMeasure d lam (Kev j z)
          ≤ ENNReal.ofReal (C8 * Real.exp (-c8 * (2 ^ j * R0 : ℕ)))) ∧
        ∀ (H l : ℕ) (x0 : Site d), 4 * (R0 ^ 4 + 2) ≤ H →
          ∀ᵐ ins ∂instrMeasure d lam,
            LongEmptyPath (arwModel d lam) (1 / (16 * (A : ℝ) ^ 2)) H l x0 ins →
            ∃ Γ : List (Site d), Γ.IsChain Adj ∧ Γ.head? = some x0 ∧
              (∃ xe, Γ.getLast? = some xe ∧ ∃ i, (l : ℤ) ≤ |xe i - x0 i|) ∧
              ∀ x ∈ Γ, ∃ (j : ℕ) (z : Site d), x ∈ nbox z (b j) ∧ ins ∈ Kev j z

def Cover : Prop :=
  DKProbC → DKDetC → BoxFiniteC → SubStab → ShiftInv → KilledTupleC → StabCongr → CoverC

/-- A disjoint chain of balls inside a cover of a path (l.1052-1054). -/
def VitaliChainC : Prop :=
  ∀ (d : ℕ) [NeZero d] (Γ : List (Site d)) (x0 xe : Site d) (l : ℕ), 1 ≤ l → Γ.IsChain Adj →
    Γ.head? = some x0 → Γ.getLast? = some xe → (∃ i, (l : ℤ) ≤ |xe i - x0 i|) →
    ∀ F : Finset (Site d × ℕ), (∀ x ∈ Γ, ∃ q ∈ F, x ∈ nbox q.1 q.2) → (∀ q ∈ F, 1 ≤ q.2) →
    ∃ ch : List (Site d × ℕ), ch ≠ [] ∧ (∀ q ∈ ch, q ∈ F) ∧
      ch.Pairwise (fun q q' => Disjoint (nbox q.1 q.2) (nbox q'.1 q'.2)) ∧
      (∀ q ∈ ch.head?, x0 ∈ nbox q.1 (3 * q.2)) ∧
      ch.IsChain (fun q q' => supNorm (q.1 - q'.1) ≤ 3 * q.2 + 3 * q'.2 + 1) ∧
      l ≤ 7 * (ch.map Prod.snd).sum

def VitaliChain : Prop := VitaliChainC

/-- The sum over chains of independent events (l.1056-1062). -/
def PeierlsC : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ A : ℕ, 2 ≤ A → ∀ c8 : ℝ, 0 < c8 →
    ∀ C8 : ℝ, ∀ R0min : ℕ, ∃ R0 : ℕ, R0min ≤ R0 ∧ 2 ≤ R0 ∧
    let b : ℕ → ℕ := fun j => 4 * (R0 ^ 4 + 2 + A * (2 ^ j * R0))
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ Kev : ℕ → Site d → Set (Site d → ℕ → Instr d),
      (∀ j z, DependsOn (nbox z (b j)) (Kev j z)) →
      (∀ j z, instrMeasure d lam (Kev j z)
        ≤ ENNReal.ofReal (C8 * Real.exp (-c8 * (2 ^ j * R0 : ℕ)))) →
      ∀ (l : ℕ) (x0 : Site d), 1 ≤ l →
        instrMeasure d lam {ins | ∃ ch : List (Site d × ℕ), ch ≠ [] ∧
            (∀ q ∈ ch, ins ∈ Kev q.2 q.1) ∧
            ch.Pairwise (fun q q' => Disjoint (nbox q.1 (b q.2)) (nbox q'.1 (b q'.2))) ∧
            (∀ q ∈ ch.head?, x0 ∈ nbox q.1 (3 * b q.2)) ∧
            ch.IsChain (fun q q' => supNorm (q.1 - q'.1) ≤ 3 * b q.2 + 3 * b q'.2 + 1) ∧
            l ≤ 7 * (ch.map fun q => b q.2).sum}
          ≤ ENNReal.ofReal (C * Real.exp (-c * l))

def Peierls : Prop := PeierlsC

/-- Proposition `empty_path` for activated random walk. -/
def EmptyPathC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPath (arwModel d lam)

def EmptyAsm : Prop := CoverC → VitaliChainC → PeierlsC →
    ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam) →
      EmptyPath (arwModel d lam)

/-! ## Finiteness and the main theorem (l.1070-1213) -/

/-- The point-source stabilization on `ℤ^d` is finite almost surely and confined to a box
(l.1072-1076). `K` is the box, so that stabilizations of larger boxes agree. -/
def FiniteC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ → Concentrates d (arwModel d lam).nu ρ →
    ∀ n : ℕ, ∀ᵐ ins ∂instrMeasure d lam,
    ∃ L : ℕ, ∀ W : Finset (Site d), nbox (0 : Site d) L ⊆ W →
      ∀ x, odoV d W (Pi.single 0 n, ins) x = odoV d (nbox (0 : Site d) L) (Pi.single 0 n, ins) x ∧
        odoV d (nbox (0 : Site d) L) (Pi.single 0 n, ins) x ≠ ⊤

/-- A stabilization with no jump out of a box is stable on every larger domain (l.1076,
l.1206). -/
def NoExit : Prop :=
  ∀ (d : ℕ) [NeZero d] (V W : Finset (Site d)), V ⊆ W → ∀ (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d), (∀ x ∉ V, h x = 0) → (∀ x, odoV d V (h, ins) x ≠ ⊤) →
    (∀ x ∉ V, partCount d (h, ins) (fun y => (odoV d V (h, ins) y).toNat) x = 0) →
    ∀ x, odoV d W (h, ins) x = odoV d V (h, ins) x

/-- A particle which reaches a site has a path of sites with jumps from the source (l.1074,
l.1199). -/
def PathOut : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam → ∀ (V : Finset (Site d)) (n : ℕ)
    (ins : Site d → ℕ → Instr d), (∀ x, odoV d V (Pi.single 0 n, ins) x ≠ ⊤) →
    ∀ y : Site d, y ≠ 0 →
      0 < partCount d (Pi.single 0 n, ins) (fun z => (odoV d V (Pi.single 0 n, ins) z).toNat) y
        ∨ 1 ≤ (arwModel d lam).jumps V (Pi.single 0 n) ins y →
      ∃ Γ : List (Site d), Γ.IsChain Adj ∧ Γ.head? = some 0 ∧ Γ.getLast? = some y ∧
        ∀ x ∈ Γ, x ≠ y → 1 ≤ (arwModel d lam).jumps V (Pi.single 0 n) ins x

def FiniteStab : Prop :=
  EmptyPathC → WalkConc → GreenBasic → JumpsLeWalk → ArrowPush → BoxFiniteC → PathOut → NoExit →
    FiniteC

/-- The walk odometer is monotone in the number of particles. -/
def WalkMono : Prop :=
  ∀ (d : ℕ) (V : Finset (Site d)) (h h' : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
    (∀ x, h x ≤ h' x) → ∀ x, walkOdo d V h a x ≤ walkOdo d V h' a x

/-- The inner ball near the origin (l.1181-1189). -/
def SmallBallC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    ∃ b : ℝ, 0 < b ∧ ∀ b' : ℝ, 0 < b' → b' ≤ b → ExpSmall (instrMeasure d lam) fun R =>
      {ins | ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧
        ∃ x : Site d, (supNorm x : ℝ) ≤ b' * R / 2 ∧
          (arwModel d lam).jumps (nbox (0 : Site d) ⌊b' * R⌋₊) (Pi.single 0 n) ins x = 0}

def SmallBall : Prop :=
  WalkConc → GreenBasic → GreenPointwise → FillAbelian → FillShift → ArrowPush → WalkMono →
    BoxFiniteC → SmallBallC

/-- A long path of jumps through an empty annulus where the killed odometer is small has
exponentially small probability (l.1195-1205). -/
def NoCrossC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < ρ →
    Concentrates d (arwModel d lam).nu ρ → ∀ r1 r2 : ℝ, critRad d ρ < r1 → r1 < r2 →
    ∀ K : ℕ, 2 * critRad d ρ + 4 < K → r2 < K →
    ExpSmall (instrMeasure d lam) fun R => {ins | ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧
      ∃ y : Site d, r2 * R ≤ ‖toE d y‖ ∧
        (0 < partCount d (Pi.single 0 n, ins) (fun z =>
              (odoV d (nbox (0 : Site d) (K * R)) (Pi.single 0 n, ins) z).toNat) y
          ∨ 1 ≤ (arwModel d lam).jumps (nbox (0 : Site d) (K * R)) (Pi.single 0 n) ins y)}

def NoCross : Prop := EmptyPathC → KilledC → ProfileSolvesC → PathOut → BoxFiniteC → NoCrossC

/-- Theorem `main` for activated random walk, given the density and its properties
(l.1178-1213). -/
def MainC : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → 0 < rhoC d lam → rhoC d lam ≤ 1 →
    Concentrates d (arwModel d lam).nu (rhoC d lam) →
    MainFor d (instrMeasure d lam) (visited d) (jumps d) (rhoC d lam)

def MainAsm : Prop :=
  FiniteC → SmallBallC → NoCrossC → KilledC → ProfileSolvesC → NoExit → BoxFiniteC → MainC

end ArwPoint
