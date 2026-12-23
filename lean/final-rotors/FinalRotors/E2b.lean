/-
Symmetry in final rotors: the weighted spatial means and the covariance identity. Only definitions and
`def ... : Prop`; nothing is proved here.
-/
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped ENNReal

/-- `m_s`, the second moment of `K_s`. -/
noncomputable def mSec (Cst σ : ℝ) (s : Scale) : ℝ := ∫ u : ℂ, ‖u‖ ^ 2 * kern Cst σ s u

/-- The weighted mean of `ζ - k`. -/
noncomputable def meanK (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) : ℂ :=
  ∑' a : Z2 × Z2, (wt_a Cst σ s one ζ a.1 a.2 : ℂ) * (ζ - toC a.1)

/-- The weighted mean of `ℓ - ζ`; the index `ℓ` of the text is `ℓ + (1+i)/2` here. -/
noncomputable def meanL (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) : ℂ :=
  ∑' a : Z2 × Z2, (wt_a Cst σ s one ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ)

/-- The dot product `(ζ - k) · (ℓ - ζ)`. -/
noncomputable def offDot (ζ : ℂ) (a : Z2 × Z2) : ℝ :=
  (ζ - toC a.1).re * (toC a.2 + hhalf - ζ).re + (ζ - toC a.1).im * (toC a.2 + hhalf - ζ).im

/-- One of the two means is identically zero, and each coordinate of the other is a
one-periodic function of the same coordinate of `ζ`, of integral zero. `one = true` is case I. The one
function `φ` serves both cases and both coordinates; "smooth" is used only as continuity (the primitive
`G` of the trial potential lemma is then `C¹`), and `|φ| ≤ 1/2` is the bounded rounding error. The sums are
stated as `HasSum`, so none of them is a junk value. -/
def weightMeans : Prop :=
  ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 → ∀ s : Scale,
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Periodic φ 1 ∧ (∫ t in (0 : ℝ)..1, φ t) = 0 ∧
      (∀ t, |φ t| ≤ 1 / 2) ∧
      ∀ ζ : ℂ,
        HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s true ζ a.1 a.2 : ℂ) * (ζ - toC a.1))
          ((φ ζ.re : ℂ) + (φ ζ.im : ℂ) * I) ∧
        HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s true ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ)) 0 ∧
        HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s false ζ a.1 a.2 : ℂ) * (ζ - toC a.1)) 0 ∧
        HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s false ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ))
          (-(φ (ζ.re + 1 / 2) : ℂ) - (φ (ζ.im + 1 / 2) : ℂ) * I)

/-- The covariance identity, over the half-open unit square. The right side is negative, so the equation
cannot hold by a junk integral. -/
def eqCov : Prop :=
  ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 → ∀ (s : Scale) (one : Bool),
    (∀ ζ : ℂ, Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * offDot ζ a) ∧
    ∫ ζ in {ζ : ℂ | ζ.re ∈ Set.Ico (0 : ℝ) 1 ∧ ζ.im ∈ Set.Ico (0 : ℝ) 1},
        ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * offDot ζ a
      = -mSec Cst σ s

/-- At fixed `ζ` the spatial means of the weighted means of the reference fields, multiplied
by `q̄`, are the weighted means of `ζ - k` and of `ℓ - ζ`. The sums over `a` converge since `E0 k` and
`al0 ℓ` grow at most linearly in the index, by `TorusFields.half` on compatible pairs. The same sentence
for `ρ̃` needs no statement: `ρ_a` is the gradient of the periodic `V k ℓ` plus the linear part of mean
`(ℓ - ζ)/q̄` (`RotorFields`). -/
def fieldMeans : Prop :=
  ∀ (q m : Z2), q ≠ 0 → ∀ T : TorusFields q m,
  ∀ Cst σ : ℝ, 0 ≤ Cst → 0 < σ → σ ≤ 1 → Cst * σ ^ 2 ≤ 1 / 2 → ∀ (s : Scale) (one : Bool) (ζ : ℂ),
    (∀ i x, Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * T.E ζ a.1 i x) ∧
    (∀ i x, Summable fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * T.al ζ a.2 i x) ∧
    mean q (fun i x => ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * T.E ζ a.1 i x)
      = meanK Cst σ s one ζ / (starRingEnd ℂ) (toC q) ∧
    mean q (fun i x => ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * T.al ζ a.2 i x)
      = meanL Cst σ s one ζ / (starRingEnd ℂ) (toC q)

/-- The covariance identity. -/
def covIdentity : Prop := weightMeans ∧ eqCov ∧ fieldMeans

end FinalRotors
