/-
The driven odometer in dimension one: the spatial limit.

This file has definitions and statements. The only proofs in it are the ones needed to build the
objects (continuity, closure under sums).

The model enters through a family of probability spaces, one for each `n`, and a function
`u n ω i`, the number of jumps from site `i`. The sites are `1, ..., n` and `L = n + 1`.

Contents
* `interp`, `Yproc`: the linear interpolation of `(u i - i (L - i)) / n ^ (3/2)` at the nodes
  `i / L`;
* `LittleHolder γ`: the little Hoelder space on `[0,1]`;
* `Driver`, `Driver.limit`: two independent Brownian motions and the limit process built from them;
* `ConvUniform`, `ConvHolder`, `LimitVariance`, `LimitRough`, `SpatialLimit`: the statements.
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal unitInterval

namespace ArwInterface

/-! ### The interpolated odometer -/

/-- The piecewise linear function on `[0,1]` with value `y i` at `i / (n + 1)`, `0 ≤ i ≤ n + 1`.
It is written as a sum of hat functions; `InterpIsLinear` says that this is the interpolation. -/
noncomputable def interp (n : ℕ) (y : ℕ → ℝ) : C(I, ℝ) :=
  ⟨fun x => ∑ i ∈ Finset.range (n + 2), y i * max 0 (1 - |((n : ℝ) + 1) * (x : ℝ) - i|),
    by fun_prop⟩

/-- `interp` is affine between two consecutive nodes and takes the given values at them. -/
def InterpIsLinear : Prop :=
  ∀ (n : ℕ) (y : ℕ → ℝ) (k : ℕ), k ≤ n → ∀ x : I,
    (k : ℝ) ≤ ((n : ℝ) + 1) * x → ((n : ℝ) + 1) * x ≤ k + 1 →
      interp n y x = y k + (((n : ℝ) + 1) * x - k) * (y (k + 1) - y k)

/-- The centred and rescaled values at the nodes. At the two ends, `i = 0` and `i = n + 1`, the
value is `0`, whatever `u` is there. -/
noncomputable def scaled (n : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ n then (u i - (i : ℝ) * ((n : ℝ) + 1 - i)) / (n : ℝ) ^ ((3 : ℝ) / 2) else 0

/-- The rescaled odometer as a continuous function on `[0,1]`. For `n = 0` it is `0`. -/
noncomputable def Yproc (n : ℕ) (u : ℕ → ℝ) : C(I, ℝ) := interp n (scaled n u)

/-! ### The little Hoelder space -/

/-- The Hoelder difference quotient. On the diagonal it is `0`, since division by `0` is `0`. -/
noncomputable def holderQuot (γ : ℝ) (f : I → ℝ) (p : I × I) : ℝ :=
  (f p.1 - f p.2) / |(p.1 : ℝ) - p.2| ^ γ

/-- `f` is little Hoelder of exponent `γ`: the difference quotient is continuous, the diagonal
included, that is, it tends to `0` there. -/
def IsLittleHolder (γ : ℝ) (f : C(I, ℝ)) : Prop := Continuous (holderQuot γ f)

/-- Pairs of a function and its difference quotient. The norm inherited from the product is the
maximum of the uniform norm and the `γ`-Hoelder seminorm, equivalent to the `γ`-Hoelder norm. -/
def littleHolder (γ : ℝ) : Submodule ℝ (C(I, ℝ) × C(I × I, ℝ)) where
  carrier := {p | ∀ z, p.2 z = holderQuot γ p.1 z}
  add_mem' {a b} ha hb z := by
    simp only [Prod.snd_add, Prod.fst_add, ContinuousMap.add_apply, ha z, hb z, holderQuot]
    ring
  zero_mem' z := by simp [holderQuot]
  smul_mem' c a ha z := by
    simp only [Prod.smul_snd, Prod.smul_fst, ContinuousMap.smul_apply, ha z, holderQuot, smul_eq_mul]
    ring

/-- The little Hoelder space as a normed space, with its Borel sets. -/
abbrev LittleHolder (γ : ℝ) : Type := littleHolder γ

open Classical in
/-- `f` as an element of the little Hoelder space, and `0` if `f` is not one. The statements below
say separately that the functions they use are in the space. -/
noncomputable def toLittleHolder (γ : ℝ) (f : C(I, ℝ)) : LittleHolder γ :=
  if h : IsLittleHolder γ f then ⟨(f, ⟨holderQuot γ f, h⟩), fun _ => rfl⟩ else 0

/-- The space above is the closure of the smooth functions in the Hoelder norm, for `0 < γ < 1`:
smooth functions belong to it and they are dense in it. -/
def LittleHolderIsClosure : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    (∀ g : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g → ∀ f : C(I, ℝ), (∀ x : I, f x = g x) →
      IsLittleHolder γ f) ∧
    Dense {h : LittleHolder γ | ∃ g : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ ∀ x : I, h.1.1 x = g x}

/-- Interpolations are little Hoelder of every exponent below one. -/
def InterpLittleHolder : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ (n : ℕ) (y : ℕ → ℝ), IsLittleHolder γ (interp n y)

/-! ### The limit process -/

/-- The operator `f ↦ (x ↦ f x - x f 1)`. -/
noncomputable def pinEnd (f : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun x => f x - (x : ℝ) * f 1, by fun_prop⟩

/-- A probability space with two independent real Brownian motions, all paths continuous. -/
structure Driver where
  Ω : Type
  [measurableSpace : MeasurableSpace Ω]
  P : Measure Ω
  [isProbabilityMeasure : IsProbabilityMeasure P]
  W₁ : ℝ≥0 → Ω → ℝ
  W₂ : ℝ≥0 → Ω → ℝ
  measurable₁ : ∀ t, Measurable (W₁ t)
  measurable₂ : ∀ t, Measurable (W₂ t)
  continuous₁ : ∀ ω, Continuous fun t => W₁ t ω
  continuous₂ : ∀ ω, Continuous fun t => W₂ t ω
  brownian₁ : IsBrownianReal W₁ P
  brownian₂ : IsBrownianReal W₂ P
  indep : IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P

attribute [instance] Driver.measurableSpace Driver.isProbabilityMeasure

/-- Such a space exists. -/
def DriverExists : Prop := Nonempty Driver

/-- The time change `x ↦ ∫_0^x t (1 - t) dt`. It is nonnegative on `[0,1]`, so `toNNReal` does not
change it. -/
noncomputable def clock (x : I) : ℝ≥0 := ((x : ℝ) ^ 2 / 2 - (x : ℝ) ^ 3 / 3).toNNReal

/-- The Brownian bridge `t ↦ W₂ t - t W₂ 1`. It is used for `t` in `[0,1]` only. -/
noncomputable def Driver.bridge (D : Driver) (t : ℝ) (ω : D.Ω) : ℝ :=
  D.W₂ t.toNNReal ω - t * D.W₂ 1 ω

/-- The limit process `2 P (G - ∫_0^· B)`, where `B` is the bridge and `G x = W₁ (clock x)`.

`G` stands for the Wiener integral `∫_0^x √(t (1 - t)) dW t`: both are centred Gaussian processes
with continuous paths and covariance `clock (min x y)`, so they have the same law. The statements
below depend only on the law of the limit. -/
noncomputable def Driver.limit (D : Driver) (ω : D.Ω) : C(I, ℝ) :=
  (2 : ℝ) • pinEnd
    ⟨fun x : I => D.W₁ (clock x) ω - ∫ t in (0 : ℝ)..(x : ℝ), D.bridge t ω, by
      have h₁ := D.continuous₁ ω
      have h₂ := D.continuous₂ ω
      have hb : Continuous fun t : ℝ => D.bridge t ω := by
        unfold Driver.bridge
        exact (h₂.comp continuous_real_toNNReal).sub (continuous_id.mul continuous_const)
      have hc : Continuous clock := by
        unfold clock
        exact continuous_real_toNNReal.comp (by fun_prop)
      exact (h₁.comp hc).sub
        ((intervalIntegral.continuous_primitive (fun a b => hb.intervalIntegrable a b) 0).comp
          continuous_subtype_val)⟩

/-! ### The statements -/

section Model

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]

/-- Convergence in law in the uniform topology. -/
def ConvUniform (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (u : ∀ n, Ω n → ℕ → ℝ) : Prop :=
  ∀ D : Driver,
    TendstoInDistribution (fun n ω => Yproc n (u n ω)) atTop (fun ω => D.limit ω) μ D.P

/-- Convergence in law in the little Hoelder space of every exponent below one half. The limit is
almost surely in that space. -/
def ConvHolder (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (u : ∀ n, Ω n → ℕ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ D : Driver,
    (∀ᵐ ω ∂D.P, IsLittleHolder γ (D.limit ω)) ∧
    TendstoInDistribution (fun n ω => toLittleHolder γ (Yproc n (u n ω))) atTop
      (fun ω => toLittleHolder γ (D.limit ω)) μ D.P

end Model

/-- The limit at `x` is centred with variance `3 x² (1 - x)²`. -/
def LimitVariance : Prop :=
  ∀ (D : Driver) (x : I),
    MemLp (fun ω => D.limit ω x) 2 D.P ∧ ∫ ω, D.limit ω x ∂D.P = 0 ∧
      Var[fun ω => D.limit ω x; D.P] = 3 * (x : ℝ) ^ 2 * (1 - x) ^ 2

/-- Almost surely there is no nontrivial interval on which the limit is `1/2`-Hoelder. -/
def LimitRough : Prop :=
  ∀ D : Driver, ∀ᵐ ω ∂D.P, ∀ a b : I, a < b → ∀ C : ℝ≥0,
    ¬ HolderOnWith C (1 / 2) (D.limit ω) (Set.Icc a b)

/-- The spatial part of the limit theorem for a model. The first item makes the items which speak
of every `Driver` not empty. The second and third say that the interpolations lie in the little
Hoelder space and that this space is the one defined by closure of the smooth functions. -/
def SpatialLimit {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (u : ∀ n, Ω n → ℕ → ℝ) : Prop :=
  DriverExists ∧ InterpLittleHolder ∧ LittleHolderIsClosure ∧ ConvUniform μ u ∧ ConvHolder μ u ∧
    LimitVariance ∧ LimitRough

end ArwInterface
