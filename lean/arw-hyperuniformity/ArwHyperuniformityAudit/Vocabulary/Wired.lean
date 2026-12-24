/-
Definitions copied from `ArwDensity/Defs.lean`, for the comparator audit.
-/
import ArwHyperuniformityAudit.Vocabulary.Network

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- Probability under `p` of the pattern `σ` on `W`, sites of `W` outside `V` read as vacant. -/
noncomputable def cylP (d : ℕ) (V W : Finset (Site d)) (p : (V → Bool) → ℝ) (σ : W → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : V → Bool =>
      ∀ w : W, (if h : (w : Site d) ∈ V then x ⟨w, h⟩ else false) = σ w), p x

/-- `μ` is the translation-invariant local limit of the laws `p V` as `V` grows. -/
def IsLocalLimit (d : ℕ) (p : (V : Finset (Site d)) → (V → Bool) → ℝ)
    (μ : Measure (Site d → Bool)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) ∧
    ∀ (W : Finset (Site d)) (σ : W → Bool),
      Tendsto (fun V : Finset (Site d) => cylP d V W (p V) σ) atTop
        (𝓝 (μ.real {ω | ∀ w : W, ω w = σ w}))

/-- `μ` is the infinite-volume limit of the wired laws. -/
def IsWiredLimit (d : ℕ) (lam : ℝ) (μ : Measure (Site d → Bool)) : Prop :=
  IsLocalLimit d (wired d lam) μ

end ArwDensity
