/-
The comparison of §5 (lem:heat, l.815-885) in four steps.  Each is a `Prop`; none is proved
here.  `H03_comparison` follows from them and `H01_finitePoints` (D4/Proofs/H03_comparison.lean).
Line numbers `l.N` refer to the text `d4-diffusive.tex`.

The unknown is `w = w0 + potQ μ q`, where `q` is a density relative to `dr μ(dy)` and
`w0 ≤ 0`; in the comparison `w0 = -c` and `q = (dμ1/dμ2) g1(y, v1) - g2(y, v2)`.
-/
import D4.Pieces.Heat
import Mathlib.Analysis.InnerProductSpace.Laplacian

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology ContDiff

namespace D4

/-- A source density relative to `dr μ(dy)` with polynomial growth in space (l.819-822). -/
structure PolyDensity (q : ℝ → E4 → ℝ) : Prop where
  measurable : Measurable (Function.uncurry q)
  growth : ∃ (C : ℝ) (k : ℕ), ∀ r y, |q r y| ≤ C * (1 + ‖y‖) ^ k

/-- The potential `heat (q dr μ)` of a signed density. -/
noncomputable def potQ (μ : Measure E4) (q : ℝ → E4 → ℝ) (t : ℝ) (x : E4) : ℝ :=
  ∫ r in Set.Ioo 0 t, ∫ y, heatKernelBM 4 (t - r) x y * q r y ∂μ

/-- The potential with the kernel aged by `ε`. -/
noncomputable def potMoll (μ : Measure E4) (q : ℝ → E4 → ℝ) (ε t : ℝ) (x : E4) : ℝ :=
  ∫ r in Set.Ioo 0 t, ∫ y, heatKernelBM 4 (t - r + ε) x y * q r y ∂μ

/-- `p_ε * (q(t, ·) μ)`. -/
noncomputable def fluxMoll (μ : Measure E4) (q : ℝ → E4 → ℝ) (ε t : ℝ) (x : E4) : ℝ :=
  ∫ y, heatKernelBM 4 ε x y * q t y ∂μ

/-- The convex function of l.841-842: zero on `(-∞, 0]`, positive on `(0, ∞)`, with derivative
`Real.smoothTransition`, which is monotone with values in `[0, 1]`. -/
noncomputable def heatEta (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, Real.smoothTransition u

/-- The backward heat operator `-∂_t - Δ/8`. -/
noncomputable def backOp (ψ : ℝ × E4 → ℝ) (p : ℝ × E4) : ℝ :=
  -(deriv (fun s => ψ (s, p.2)) p.1)
    - Laplacian.laplacian (fun z => ψ (p.1, z)) p.2 / 8

/-- A nonnegative smooth compactly supported test function on time and space. -/
structure HeatTest (ψ : ℝ × E4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  nonneg : ∀ p, 0 ≤ ψ p

/-- Step 1 (l.839-851).  The space mollification of `w` is the potential with the aged kernel,
and `(∂_t - Δ/8) η(w^ε) ≤ η'(w^ε) p_ε * (q μ)` with zero initial value, tested against
nonnegative functions that may reach time zero. -/
def H03a_mollified : Prop := ∀ μ : Measure E4, GoodMeasure μ → ∀ q : ℝ → E4 → ℝ, PolyDensity q →
  ∀ ε : ℝ, 0 < ε → ∀ w0 : ℝ, w0 ≤ 0 →
  (∀ t : ℝ, 0 ≤ t → ∀ x : E4,
    ∫ z : E4, heatKernelBM 4 ε x z * (w0 + potQ μ q t z) = w0 + potMoll μ q ε t x) ∧
  ∀ ψ : ℝ × E4 → ℝ, HeatTest ψ →
    ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
        heatEta (w0 + potMoll μ q ε p.1 p.2) * backOp ψ p ≤
      ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
        ψ p * (Real.smoothTransition (w0 + potMoll μ q ε p.1 p.2) * fluxMoll μ q ε p.1 p.2)

/-- Step 2 (eq:molltrace, l.852-861, and the continuity in time of l.782-783).  At a point of
finite potentials the potential is continuous in time, and the mollification converges to its
value there, in the mean for the kernel `p_ε`. -/
def H03b_trace : Prop := ∀ μ : Measure E4, GoodMeasure μ → ∀ q : ℝ → E4 → ℝ, PolyDensity q →
  ∀ x : E4, FinitePot μ x →
  ContinuousOn (fun t => potQ μ q t x) (Set.Ici 0) ∧
  ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun ε => ∫⁻ z : E4,
        ENNReal.ofReal (heatKernelBM 4 ε x z * |potMoll μ q ε t z - potQ μ q t x|))
      (𝓝[>] 0) (𝓝 0)

/-- Step 3 (l.862-875).  If `q ≤ 0` where `w > 0`, then `η(w)` is a distributional
subsolution of the heat equation with zero initial value.  It is measurable and its mass on
balls grows at most polynomially (l.880-881). -/
def H03c_subsolution : Prop := ∀ μ : Measure E4, GoodMeasure μ →
  ∀ q : ℝ → E4 → ℝ, PolyDensity q → ∀ w0 : ℝ, w0 ≤ 0 → ∀ T : ℝ, 0 < T →
  (∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ y ∂μ, 0 < w0 + potQ μ q r y → q r y ≤ 0) →
  Measurable (fun p : ℝ × E4 => heatEta (w0 + potQ μ q p.1 p.2)) ∧
  (∃ (C : ℝ) (k : ℕ), ∀ R : ℝ, 1 ≤ R →
    ∫⁻ p in Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R,
      ENNReal.ofReal (heatEta (w0 + potQ μ q p.1 p.2)) ≤ ENNReal.ofReal (C * R ^ k)) ∧
  ∀ ψ : ℝ × E4 → ℝ, HeatTest ψ → (∀ p : ℝ × E4, T ≤ p.1 → ψ p = 0) →
    ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4),
      heatEta (w0 + potQ μ q p.1 p.2) * backOp ψ p ≤ 0

/-- Step 4 (l.876-881).  Duality with the backward heat potential: a nonnegative subsolution
with zero initial value and polynomial growth vanishes almost everywhere. -/
def H03d_duality : Prop := ∀ T : ℝ, 0 < T → ∀ f : ℝ × E4 → ℝ, Measurable f → (∀ p, 0 ≤ f p) →
  (∃ (C : ℝ) (k : ℕ), ∀ R : ℝ, 1 ≤ R →
    ∫⁻ p in Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R, ENNReal.ofReal (f p) ≤
      ENNReal.ofReal (C * R ^ k)) →
  (∀ ψ : ℝ × E4 → ℝ, HeatTest ψ → (∀ p : ℝ × E4, T ≤ p.1 → ψ p = 0) →
    ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4), f p * backOp ψ p ≤ 0) →
  ∀ᵐ p ∂volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set E4)), f p = 0

lemma heatEta_of_nonpos {s : ℝ} (hs : s ≤ 0) : heatEta s = 0 := by
  unfold heatEta
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro u hu
    rw [Set.uIcc_of_ge hs] at hu
    exact Real.smoothTransition.zero_of_nonpos hu.2

end D4
