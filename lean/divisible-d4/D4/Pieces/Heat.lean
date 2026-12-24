-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The statements for §5 (the equation with a measure as source, l.761-892)
and for §6.1 (the problem on a finite set, l.892-948).  Each is a `Prop`; none is
proved here.
-/
import D4.PieceDefs

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Potentials of a good measure (l.771-785) -/

/-- H01. Lebesgue almost every point and `μ`-almost every point has finite
potentials (eq:finiteheat). -/
def H01_finitePoints : Prop := ∀ μ : Measure E4, GoodMeasure μ →
  (∀ᵐ x : E4, FinitePot μ x) ∧ (∀ᵐ x ∂μ, FinitePot μ x)

/-- H02. At a point of finite potentials a solution with a polynomially bounded
source is finite at every time and continuous in time. -/
def H02_finiteContinuous : Prop := ∀ μ : Measure E4, GoodMeasure μ →
  ∀ g : E4 → ℝ → ℝ, IsSource g → ∀ v : ℝ → E4 → ℝ≥0∞, Solves μ g v →
  ∀ x, FinitePot μ x → (∀ t, v t x ≠ ∞) ∧ Continuous fun t => (v t x).toReal

/-! ### Lemma lem:heat (l.786-885) -/

/-- `Solves` up to the horizon `T`: the formula only for `t ≤ T`. -/
def SolvesUpTo (T : ℝ) (μ : Measure E4) (g : E4 → ℝ → ℝ) (v : ℝ → E4 → ℝ≥0∞) : Prop :=
  Measurable (Function.uncurry v) ∧
  ∀ t ≤ T, ∀ x, v t x = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * srcVal g y (v r y) ∂μ

theorem solves_iff_upTo (μ : Measure E4) (g : E4 → ℝ → ℝ) (v : ℝ → E4 → ℝ≥0∞) :
    Solves μ g v ↔ ∀ T, SolvesUpTo T μ g v :=
  ⟨fun h _ => ⟨h.1, fun t _ x => h.2 t x⟩,
    fun h => ⟨(h 0).1, fun t x => (h t).2 t le_rfl x⟩⟩

/-- H03. Comparison (l.815-885) on a horizon, with a constant `c ≥ 0` in the unknown:
this gives the ordering in the data, the monotonicity in `b` and the decrease in `A`. -/
def H03_comparison : Prop := ∀ μ1 μ2 : Measure E4, GoodMeasure μ1 → GoodMeasure μ2 → μ1 ≤ μ2 →
  ∀ g1 g2 : E4 → ℝ → ℝ, IsSource g1 → IsSource g2 →
  ∀ c : ℝ, 0 ≤ c → (∀ y v, 0 ≤ v → g1 y (v + c) ≤ g2 y v) →
  ∀ (T : ℝ) (v1 v2 : ℝ → E4 → ℝ≥0∞), SolvesUpTo T μ1 g1 v1 → SolvesUpTo T μ2 g2 v2 →
  ∀ t ≤ T, ∀ x, FinitePot μ2 x → v1 t x ≤ v2 t x + ENNReal.ofReal c

/-- H04. Uniqueness, at every point (the formula determines all points from the
values `μ`-almost everywhere). -/
def H04_unique : Prop := ∀ μ : Measure E4, GoodMeasure μ → ∀ g : E4 → ℝ → ℝ, IsSource g →
  ∀ v v' : ℝ → E4 → ℝ≥0∞, Solves μ g v → Solves μ g v' → v = v'

/-- H08. Uniqueness on a finite horizon: the formula up to time `T` determines the
values up to time `T` (l.1316, where the source is known only on `[0, T]`). -/
def H08_uniqueUpTo : Prop := ∀ μ : Measure E4, GoodMeasure μ → ∀ g : E4 → ℝ → ℝ, IsSource g →
  ∀ (T : ℝ) (v v' : ℝ → E4 → ℝ≥0∞), Solves μ g v → SolvesUpTo T μ g v' →
    ∀ t ≤ T, ∀ x, v' t x = v t x

/-- H05. Existence (l.800-813): the formulas with the last `ε` omitted, and a
weak-* limit of the sources. -/
def H05_exists : Prop := ∀ μ : Measure E4, GoodMeasure μ → ∀ g : E4 → ℝ → ℝ, IsSource g →
  ∃ v : ℝ → E4 → ℝ≥0∞, Solves μ g v

/-- H06. Stability (l.787-794, l.813-815). -/
def H06_stable : Prop := ∀ μ : Measure E4, GoodMeasure μ →
  ∀ (g : ℕ → E4 → ℝ → ℝ) (gl : E4 → ℝ → ℝ), (∀ j, IsSource (g j)) → IsSource gl →
  (∃ (C : ℝ) (k : ℕ), ∀ j y v, 0 ≤ v → g j y v ≤ C * (1 + ‖y‖) ^ k) →
  (∀ᵐ y ∂μ, ∀ V : ℝ, TendstoUniformlyOn (fun j v => g j y v) (gl y) atTop (Set.Icc 0 V)) →
  ∀ (v : ℕ → ℝ → E4 → ℝ≥0∞) (vl : ℝ → E4 → ℝ≥0∞), (∀ j, Solves μ (g j) (v j)) → Solves μ gl vl →
  ∀ t x, FinitePot μ x →
    Tendsto (fun j => (v j t x).toReal) atTop (𝓝 (vl t x).toReal)

/-- H07. Measurable dependence on the data (l.887-891). -/
def H07_measurable : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (μ : Ω → Measure E4) (g : Ω → E4 → ℝ → ℝ),
  Measurable μ → Measurable (fun q : Ω × E4 × ℝ => g q.1 q.2.1 q.2.2) →
  (∀ᵐ ω ∂P, GoodMeasure (μ ω) ∧ IsSource (g ω)) →
  ∃ v : Ω → ℝ → E4 → ℝ≥0∞, Measurable (fun q : Ω × ℝ × E4 => v q.1 q.2.1 q.2.2) ∧
    ∀ᵐ ω ∂P, Solves (μ ω) (g ω) (v ω)

/-! ### The problem on a finite set (l.894-948) -/

/-- C01. `G_Q ≥ I/2`, and (eq:lcp) has exactly one solution. -/
def C01_charge : Prop := ∀ (Q : Finset Z4) (H : Z4 → ℝ),
  (∀ q : Z4 → ℝ, (∑ x ∈ Q, q x ^ 2) / 2 ≤ ∑ x ∈ Q, q x * greenOn Q q x) ∧
  IsCharge Q H (charge Q H) ∧ ∀ q, IsCharge Q H q → q = charge Q H

/-- C02. eq:qbounds (l.910-914), and measurability in the demand. -/
def C02_bounds : Prop := ∀ Q : Finset Z4,
  (∀ H : Z4 → ℝ, ∀ x ∈ Q, 0 ≤ charge Q H x ∧ charge Q H x ≤ max (H x) 0) ∧
  (∀ H H' : Z4 → ℝ, ∑ x ∈ Q, (charge Q H x - charge Q H' x) ^ 2 ≤
    4 * ∑ x ∈ Q, (H x - H' x) ^ 2) ∧
  Measurable fun H : Z4 → ℝ => fun x => charge Q H x

/-- C03. The total charge (l.920-938): positive part, monotone, subadditive,
Lipschitz in `ℓ¹`. -/
def C03_total : Prop := ∀ Q : Finset Z4,
  (∀ H, total Q (fun x => max (H x) 0) = total Q H) ∧
  (∀ H H', (∀ x ∈ Q, H x ≤ H' x) → total Q H ≤ total Q H') ∧
  (∀ H H', total Q (fun x => max (H x) 0 + max (H' x) 0) ≤ total Q H + total Q H') ∧
  (∀ H H', |total Q H - total Q H'| ≤ ∑ x ∈ Q, |H x - H' x|)

/-- C04. eq:total, second part, and the potential ordering (l.940-948). -/
def C04_partition : Prop :=
  (∀ (I : Finset ℕ) (Q : ℕ → Finset Z4), (I : Set ℕ).PairwiseDisjoint Q →
    ∀ H : Z4 → ℝ, total (I.biUnion Q) H ≤ ∑ i ∈ I, total (Q i) H) ∧
  ∀ (Q : Finset Z4) (q q' : Z4 → ℝ), (∀ x ∈ Q, greenOn Q q x ≤ greenOn Q q' x) →
    ∑ x ∈ Q, q x ≤ ∑ x ∈ Q, q' x

end D4
