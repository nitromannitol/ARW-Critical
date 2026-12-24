-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The statements for §2 (the Gaussian representation, l.192-368) and §3
(sites below a scale barrier, l.369-526).  Each is a `Prop`; none is proved here.
-/
import D4.PieceDefs

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### §2.1: the kernels (lem:scales, l.209-255) -/

/-- S01. An allowed `χ` exists. -/
def S01_admissible : Prop := ∃ χ : 𝓢(ℝ, ℝ), Admissible χ

/-- S02. Finite range, for the lattice kernel and for `κ` (l.210, l.221). -/
def S02_range : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ R : ℝ, 1 ≤ R ∧
  (∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0) ∧
  (∀ x : E4, R < ‖x‖ → kappa χ x = 0)

/-- S03. `0 < K_t(0)`, `|K_t(x)| ≤ K_t(0)` for **every** `t > 0` (used at
l.427-431, l.626-630, l.988-993), and `K_t(0) = O(t)` at zero (l.216). -/
def S03_origin : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  (∀ t : ℝ, 0 < t → 0 < Klat χ t 0 ∧ ∀ x : Z4, |Klat χ t x| ≤ Klat χ t 0) ∧
  ∃ C : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, Klat χ t 0 ≤ C * t

/-- S04. `K_t(0)` is bounded below for `t ≥ 1` (used in §4 without being said). -/
def S04_lower : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ,
    1 ≤ t → c ≤ Klat χ t 0

/-- S05. eq:decomp (l.213, proof l.231-244). -/
def S05_decomp : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ ξ ∈ torusBox, ξ ≠ 0 →
  IntegrableOn (fun t => Khat χ t ξ / t) (Set.Ioi 0) ∧
  ∫ t in Set.Ioi 0, Khat χ t ξ / t = nuStar ^ 2 / (1 - lam ξ) ^ 2

/-- S06. eq:scalebounds (l.218-219, proof l.246-254).  The term `t²/(6 I_2)` of
eq:kernel is itself `O(t⁻²)` and belongs to the first bound. -/
def S06_scalebounds : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
  (∀ x : Z4, |Klat χ t x - kappa χ (t⁻¹ • toE x)| ≤ C / t ^ 2) ∧
  (∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
    Klat χ t 0 - Klat χ t x ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2))

/-- S07. The properties of `κ` used in §3 and §5 (l.253-254, l.512). -/
def S07_kappa : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → Continuous (kappa χ) ∧ kappa χ 0 = 1 ∧
  ∃ C : ℝ, ∀ x : E4, 0 ≤ 1 - kappa χ x ∧ 1 - kappa χ x ≤ C * ‖x‖ ^ 2

/-! ### §2.2: the scale process (l.257-367) -/

/-- S08. `V`, `τ`, `c_*` (l.263-267). -/
def S08_variance : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ContinuousOn (Vsc χ) (Set.Ici 0) ∧ StrictMonoOn (Vsc χ) (Set.Ici 0) ∧ Vsc χ 0 = 0 ∧
  Tendsto (Vsc χ) atTop atTop ∧
  (∀ t : ℝ, 0 < t → IntegrableOn (fun q => Klat χ q 0 / q) (Set.Ioc 0 t)) ∧
  (∀ s : ℝ, 0 ≤ s → 0 ≤ tau χ s ∧ Vsc χ (tau χ s) = s) ∧
  ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → |Vsc χ N - Real.log N - cstar χ| ≤ C / N ^ 2

/-- S09. The lattice Gaussian family exists (l.258-276). -/
def S09_latticeInput : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N : ℝ, 1 ≤ N →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl

/-- S10. The two continuum fields exist (l.101-115). -/
def S10_input : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F

/-- S11. The distribution `𝒳` exists (l.107-108, l.311-317). -/
def S11_scaleLimit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∃ Xlim : (E4 → ℝ) → Ω → ℝ, IsScaleLimit P X Xlim

/-- S12. eq:Flimit for `F_N` (l.337-350): one `C_N`, bounded in every `L^p`
uniformly in `N`. -/
def S12_pinnedGrowthLattice : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ Cp : ℕ → ℝ,
  ∀ N : ℝ, 1 ≤ N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∃ CN : Ω → ℝ, (∀ᵐ ω ∂P, ∀ x : Z4, |Fl x ω| ≤ CN ω * Real.log (2 + ‖toE x‖ / N)) ∧
    ∀ p : ℕ, 1 ≤ p → MemLp CN p P ∧ ∫ ω, |CN ω| ^ p ∂P ≤ Cp p

/-- S13. The same for `F` (l.342). -/
def S13_pinnedGrowth : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ x : E4, |F x ω| ≤ C * Real.log (2 + ‖x‖)

/-- S14. Couplings exist along a subsequence (l.289-318): coarse paths and pinned
field converge almost surely, `h_n` in `L²` on tests. -/
def S14_coupling : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ Nk : ℕ → ℝ,
  Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
  ∃ s : ℕ → ℕ, StrictMono s ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
      (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ),
      IsCoupling χ (fun k => Nk (s k)) P h Fl X F Xlim

/-- S15. The representation (l.274-287): the odometer of the sandpile has the law
of `(ν/ν_*)(S_j Y_N - Y_N)`. -/
def S15_representation : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N : ℝ, 1 ≤ N →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ ν : ℝ, 0 < ν → ∀ j : ℕ,
    IdentDistrib (fun σ x => Sandpile.odometer σ j x)
      (fun ω x => ν / nuStar * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x)) (massesLaw ν) P

/-! ### §3: barrier events (l.369-491) -/

/-- P01. eq:normalization (l.377-378). -/
def P01_normalization : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  Tendsto (fun N : ℝ => N ^ 2 * Real.exp (-(slope (Vsc χ N)) ^ 2 * Vsc χ N / 2) *
    Vsc χ N ^ (-(3 : ℝ) / 2)) atTop (𝓝 (Real.exp (-2 * cstar χ)))

/-- P02. `h_·(x)` has the covariance of standard Brownian motion (l.269). -/
def P02_brownian : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ N : ℝ, 1 ≤ N → ∀ x : Z4,
  ∀ s ∈ Set.Icc 0 (Vsc χ N), ∀ s' ∈ Set.Icc 0 (Vsc χ N), covH χ N s s' x x = min s s'

/-- P03. The density of Brownian motion with drift killed at a barrier
(eq:killed and l.393-395).  `r` is the gap `b + a t - B_t`. -/
def P03_killed : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (a b : ℝ) (t : ℝ≥0), 0 < b → 0 < t →
  ∀ g : ℝ → ℝ≥0∞, Measurable g →
    ∫⁻ ω in {ω | ∀ s ≤ t, B s ω - a * s ≤ b}, g (b + a * t - B t ω) ∂P =
      ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (Real.exp (a * (r - b) - a ^ 2 * t / 2) * killedDensity t b r) * g r

/-- P03, second part: the bound and the limit of `k_t` in eq:killed (l.386-393). -/
def P09_killedBound : Prop :=
  (∀ t d r : ℝ, 0 < t → 0 ≤ d → 0 ≤ r → 0 ≤ killedDensity t d r ∧
    killedDensity t d r ≤ Real.sqrt (2 / Real.pi) * d * r * t ^ (-(3 : ℝ) / 2)) ∧
  ∀ d r : ℝ, Tendsto (fun q : ℝ × ℝ × ℝ => q.1 ^ ((3 : ℝ) / 2) * killedDensity q.1 q.2.1 q.2.2)
    (atTop ×ˢ (𝓝 d ×ˢ 𝓝 r)) (𝓝 (Real.sqrt (2 / Real.pi) * d * r))

/-- P08. The Gaussian tilt identity (l.395-398): weighting a centred Gaussian family
by `exp(λZ - λ² Var Z / 2)` adds `λ Cov(Y, Z)` to the mean of each member. -/
def P08_tilt : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ι : Type) (Y : ι → Ω → ℝ), IsGaussianProcess Y P → (∀ i, Measurable (Y i)) →
  (∀ i, ∫ ω, Y i ω ∂P = 0) → ∀ (i0 : ι) (lam : ℝ) (G : (ι → ℝ) → ℝ≥0∞), Measurable G →
  ∫⁻ ω, G (fun i => Y i ω) *
      ENNReal.ofReal (Real.exp (lam * Y i0 ω - lam ^ 2 * variance (Y i0) P / 2)) ∂P =
    ∫⁻ ω, G (fun i => Y i ω + lam * covariance (Y i) (Y i0) P) ∂P

/-- P04. `P(E_x) ≍ N^{-2}` and eq:strip (l.401-404, proof l.416-422). -/
def P04_onePoint : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ b L : ℝ, 0 < b → 0 ≤ L →
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x : Z4,
      c ≤ N ^ 2 * (P {ω | Ev (Vsc χ N) b L h ω x}).toReal ∧
      N ^ 2 * (P {ω | Ev (Vsc χ N) b L h ω x}).toReal ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε < min 1 (b / 2) →
        (P {ω | |Mx (Vsc χ N) h ω x - b| ≤ ε ∧ mlat (Vsc χ N) - L - 1 ≤ h (Vsc χ N) x ω}).toReal
          ≤ C * ε / N ^ 2

/-- P05. eq:pairpoint (l.424-458), for `0 < |y| ≤ R N`; here `l = V(|y|/R)`,
`k = n - l`. -/
def P05_pairPoint : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ b L : ℝ, 0 < b → 0 ≤ L →
  ∀ R : ℝ, 1 ≤ R → (∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0) →
  ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∀ y : Z4, 0 < ‖toE y‖ → ‖toE y‖ ≤ R * N →
        let n := Vsc χ N
        let l := Vsc χ (‖toE y‖ / R)
        (P {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y}).toReal ≤
          C * Real.exp (-(slope n) ^ 2 * (2 * n - (n - l)) / 2) *
            (1 + (n - l)) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ))

/-- P06. eq:meso, both parts, and the whole lattice with a Gaussian factor
(l.405-412, proof l.460-470). -/
def P06_meso : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ b L : ℝ, 0 < b → 0 ≤ L →
  (∀ C0 : ℝ, ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∑' y : Z4, {y : Z4 | ‖toE y‖ ≤ C0 * N}.indicator (pairWeight χ N b L P h) y ≤ C) ∧
  (∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ H : ℝ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      ∑' y : Z4, {y : Z4 | H < ‖toE y‖ ∧ ‖toE y‖ ≤ ε * N}.indicator
        (pairWeight χ N b L P h) y ≤ η) ∧
  (∀ T c : ℝ, 0 < T → 0 < c → ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      Summable (fun y : Z4 => pairWeight χ N b L P h y * Real.exp (-c * ‖toE y‖ ^ 2 / (T * N ^ 2)))
          ∧
      ∑' y : Z4, pairWeight χ N b L P h y * Real.exp (-c * ‖toE y‖ ^ 2 / (T * N ^ 2)) ≤ C)

/-- P07. eq:shortkernel and eq:boxkernel (l.473-491), with `b = 1` replaced by any
`b` and `L`. -/
def P07_kernelSums : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ b L : ℝ, 0 < b → 0 ≤ L →
  (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      N ^ 2 * ∑' y : Z4, (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal *
        ∑' i : ℕ, {i : ℕ | H < i ∧ (i : ℝ) < δ * N ^ 2}.indicator (fun i => pk i 0 y) i ≤ η) ∧
  (∀ η : ℝ, 0 < η → ∃ H : ℕ, ∀ M : ℝ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      N ^ 2 * ∑' y : Z4, {y : Z4 | ‖toE y‖ ≤ 2 * M}.indicator
        (fun y => (P {ω | Ev (Vsc χ N) b L h ω 0 ∧ Ev (Vsc χ N) b L h ω y}).toReal *
          ∑' i : ℕ, {i : ℕ | H < i}.indicator (fun i => pk i 0 y) i) y ≤ η)

/-! ### §3.1: the continuum measures (l.493-526) -/

/-- M01. The measures before the limit have mean `b dx` and are martingales
(l.496-502). -/
def M01_martingale : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F → ∀ b : ℕ, 1 ≤ b →
  ∃ ℱ : Filtration ℕ mΩ, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Martingale (fun k ω => ∫ x, f x ∂approxMeasure X b k ω) ℱ P ∧
    ∀ k, ∫ ω, ∫ x, f x ∂approxMeasure X b k ω ∂P = (b : ℝ) * ∫ x, f x

/-- M02. The energy bound uniform in `k` (l.509-520). -/
def M02_energy : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F → ∀ b : ℕ, 1 ≤ b → ∀ R : ℝ,
  ∃ C : ℝ, ∀ k : ℕ,
    ∫⁻ ω, ∫⁻ x in Metric.closedBall 0 R, ∫⁻ y in Metric.closedBall 0 R,
      (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂approxMeasure X b k ω ∂approxMeasure X b k ω ∂P
      ≤ ENNReal.ofReal C

/-- M03. The limit measures exist (l.521-522, eq:Db). -/
def M03_limit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F → ∀ b : ℕ, 1 ≤ b →
  ∃ D : Ω → Measure E4, IsBarrierMeasure P X b D

/-- M04. eq:energy, growth, order in `b` and stationarity (l.522-526). -/
def M04_properties : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
  ∀ D : ℕ → Ω → Measure E4, (∀ b, 1 ≤ b → IsBarrierMeasure P X b (D b)) →
    (∀ b, 1 ≤ b → ∀ᵐ ω ∂P, GoodMeasure (D b ω)) ∧
    (∀ b, 1 ≤ b → ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      ∫ ω, ∫ x, f x ∂D b ω ∂P = (b : ℝ) * ∫ x, f x) ∧
    (∀ b b', 1 ≤ b → b ≤ b' → ∀ᵐ ω ∂P, D b ω ≤ D b' ω) ∧
    (∀ b, 1 ≤ b → ∀ z : E4, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      IdentDistrib (fun ω => ∫ x, f (x - z) ∂D b ω) (fun ω => ∫ x, f x ∂D b ω) P P)

end D4
