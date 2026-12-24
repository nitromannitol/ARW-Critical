/-
The bit law of one site and the density, the only two things in which activated random walk and the
stochastic sandpile differ for the stacks on the line.
-/
import ArwDensity.Defs
import ArwStacks.Sampler

open MeasureTheory ArwStacks ArwDensity

namespace ArwHyper

/-- The law of the bits `b (k)`, `k ∈ ℤ`, at one site and the density at which counts are centred,
with what the common proofs use of them: one probability law that does not change under a shift of
the index, a density between `0` and `1`, and a bit that is not almost surely `false`
(`1 / (1 + lam)` for the walk, `1 / 2` for the sandpile), so that an empty half has exponentially
small probability. Nothing is said about different indices at one site.

What holds for one of the two models only (an empty half, the first bound centred at the density,
the coupling across gaps) is not a field: the common statements take a set `𝓜` of models, and these
facts are premises on `𝓜`. -/
structure Model where
  bits : Measure (ℤ → Bool)
  rho : ℝ
  prob : IsProbabilityMeasure bits
  shift : ∀ n : ℤ, MeasurePreserving (fun (s : ℤ → Bool) k => s (n + k)) bits bits
  nonneg : 0 ≤ rho
  le_one : rho ≤ 1
  hole : bits {s | s 0 = false} < 1

instance (M : Model) : IsProbabilityMeasure M.bits := M.prob

/-- Independent sites, each with the bits of the model. -/
noncomputable def Model.all (M : Model) (V : Type) : Measure (Bits V) :=
  Measure.infinitePi fun _ : V => M.bits

/-- Activated random walk with sleep rate `lam`: independent bits. -/
noncomputable def walkRow (lam : ℝ) : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ => (coin (lam / (1 + lam))).toMeasure

/-- The stochastic sandpile: one fair phase, then alternating bits, `b (k) = k + h` modulo two. -/
noncomputable def parityRow : Measure (ℤ → Bool) :=
  Measure.map (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k))) (coin (1 / 2)).toMeasure

/-- The models of activated random walk, one for each positive sleep rate. -/
def walkModels : Set Model := {M | ∃ lam : ℝ, 0 < lam ∧ M.bits = walkRow lam ∧ M.rho = rhoC 1 lam}

/-- The stochastic sandpile, centred at the density `ρ`. -/
def pileModels (ρ : ℝ) : Set Model := {M | M.bits = parityRow ∧ M.rho = ρ}

/-- Both kinds of models exist, and on finitely many sites they are the bit laws of the shared
part. -/
def ModelsExist : Prop :=
  (∀ lam : ℝ, 0 < lam → ∃ M : Model, M.bits = walkRow lam ∧ M.rho = rhoC 1 lam) ∧
    (∀ ρ ∈ Set.Icc (0 : ℝ) 1, (pileModels ρ).Nonempty) ∧
    ∀ (V : Type) [Fintype V] (M : Model),
      (∀ lam : ℝ, 0 < lam → M.bits = walkRow lam → M.all V = iidBits fun _ => lam / (1 + lam)) ∧
        (M.bits = parityRow → M.all V = parityBits)

end ArwHyper
