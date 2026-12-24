/-
The definitions of the modules `ArwPoint/PointStatements.lean` and `ArwPoint/PointSource.lean` of arw-point-source that
the statements use.
-/
import CriticalDensitiesAudit.Vocabulary.Thermo

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable (d : ℕ) (lam : ℝ)

/-! ### The ball profile

No statement here uses these. They stand before the sandpile in their modules of the library, whose auxiliary proofs take
their names from them; the comparison of definitions is by name. -/

/-- Euclidean space of dimension `d`. -/
abbrev E := EuclideanSpace ℝ (Fin d)

/-- The volume of the unit ball. -/
noncomputable def ballVol : ℝ := (volume (Metric.ball (0 : E d) 1)).toReal

/-- `rad = (ω_d ρ)^(-1/d)`. It is `0` for `ρ = 0`; the statements assert `0 < ρ`. -/
noncomputable def critRad (ρ : ℝ) : ℝ := (ballVol d * ρ) ^ (-(d : ℝ)⁻¹)

/-- `F`. The value at `x = 0` has no meaning: the integral diverges there. It is used only on
compact sets which do not contain `0`. -/
noncomputable def profile (ρ : ℝ) (x : E d) : ℝ :=
  if ‖x‖ < critRad d ρ then
    2 / ballVol d *
      ∫ t in ‖x‖..critRad d ρ, (t ^ ((1 : ℤ) - d) - t * (critRad d ρ ^ d)⁻¹)
  else 0

section
variable [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits V))

/-- The density under `π` of large cubes is near `ρ`, up to an error exponential in the volume. -/
def Concentrates (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    (gridNet d (cube d n)).stat (ν (cube d n))
        {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))

end

/-! ### The stochastic sandpile: stacks, odometer, fixation threshold -/

/-- Particles at every site and, at every site, a sequence of jump directions. -/
abbrev SStacks := (Site d → ℕ) × (Site d → ℕ → Fin d × Bool)

/-- A uniform direction. -/
noncomputable def arrowLaw : Measure (Fin d × Bool) :=
  ∑ p : Fin d × Bool, ENNReal.ofReal (1 / (2 * d)) • Measure.dirac p

/-- Independent uniform directions at every site. -/
noncomputable def arrowMeasure : Measure (Site d → ℕ → Fin d × Bool) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => arrowLaw d

/-- Topple `x`: two particles leave along its next two directions. The state is the configuration
and the number of jumps made from each site. -/
def sTopple (ins : Site d → ℕ → Fin d × Bool) (s : (Site d → ℕ) × (Site d → ℕ)) (x : Site d) :
    (Site d → ℕ) × (Site d → ℕ) :=
  let a := nbr x (ins x (s.2 x))
  let b := nbr x (ins x (s.2 x + 1))
  let η₁ := Function.update s.1 x (s.1 x - 2)
  let η₂ := Function.update η₁ a (η₁ a + 1)
  (Function.update η₂ b (η₂ b + 1), Function.update s.2 x (s.2 x + 2))

/-- Topple the sites of `l` in order. -/
def sRun (ω : SStacks d) (l : List (Site d)) : (Site d → ℕ) × (Site d → ℕ) :=
  l.foldl (sTopple d ω.2) (ω.1, fun _ => 0)

/-- Every site of `l` is in `V` and holds two particles when its turn comes. -/
def SLegal (V : Finset (Site d)) (ω : SStacks d) (l : List (Site d)) : Prop :=
  ∀ (k : ℕ) (h : k < l.length), l[k] ∈ V ∧ 2 ≤ (sRun d ω (l.take k)).1 l[k]

/-- Jumps made from `x` when `V` is stabilized. -/
noncomputable def sOdoV (V : Finset (Site d)) (ω : SStacks d) (x : Site d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : SLegal d V ω l), 2 * (l.count x : ℕ∞)

/-- The jump odometer of `ℤ^d`. -/
noncomputable def sOdometer (ω : SStacks d) (x : Site d) : ℕ∞ :=
  ⨆ V : Finset (Site d), sOdoV d V ω x

/-- Fixation at Poisson mean `r`. -/
def SFixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂((Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d)),
    sOdometer d ω 0 ≠ ⊤

/-- `ρ_c` of the sandpile. It is `0` if the set is unbounded. -/
noncomputable def rhoCS : ℝ≥0 := sSup {r | SFixates d r}

end ArwPoint
