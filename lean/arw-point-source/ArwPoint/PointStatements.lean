/-
The shape of the point source, `d ≥ 2`, for activated random walk and the stochastic sandpile.
Definitions and statements only. `MainARW` is proved in `Main.lean`; `MainSSM`, for the sandpile, is not proved.

Line numbers "l." are those of results/06-point-source-shape/source.tex at commit 3a349ca743da.

Differences from the text:
* Continuous time is not formalised: the odometer is that of the instruction stacks, as in
  `ArwMonotonicity` and `ArwDensity`. The text defines its stack representation the same way.
* For activated random walk `ρ_c` is `ArwDensity.rhoC`: the supremum of the Poisson means at which
  the odometer at the origin of the boxes is tight.
* For the sandpile `ρ_c` is `rhoCS` below, the supremum of the Poisson means at which the odometer
  at the origin is almost surely finite. Its positivity is the literature input `CFTPositive`.
* The bad events are bounded from above in outer measure; no measurability is claimed.
* `π_V` is `Net.stat`, the law of the terminal bits under the conditioned environment. For
  activated random walk `ArwStacks.TerminalLawARW` joins it to the invariant law of the finite
  chain. For the sandpile this file has no second definition of `π_V` to join it to.
-/
import ArwPoint.PointSource
import ArwStacks.Thermo

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable (d : ℕ) (lam : ℝ)

/-! ### Ball, radius and profile (l.55-66) -/

/-- The lattice Euclidean ball of radius `s` (l.55). -/
def latticeBall (s : ℝ) : Set (Site d) := {y | ‖toE d y‖ ≤ s}

/-- `rad = (ω_d ρ)^(-1/d)`. It is `0` for `ρ = 0`; the statements assert `0 < ρ`. -/
noncomputable def critRad (ρ : ℝ) : ℝ := (ballVol d * ρ) ^ (-(d : ℝ)⁻¹)

/-- `F`. The value at `x = 0` has no meaning: the integral diverges there. It is used only on
compact sets which do not contain `0`. -/
noncomputable def profile (ρ : ℝ) (x : E d) : ℝ :=
  if ‖x‖ < critRad d ρ then
    2 / ballVol d *
      ∫ t in ‖x‖..critRad d ρ, (t ^ ((1 : ℤ) - d) - t * (critRad d ρ ^ d)⁻¹)
  else 0

/-- `⌊n^(1/d) x⌋`, coordinate by coordinate. -/
noncomputable def latticePt (n : ℕ) (x : E d) : Site d := fun i => ⌊(n : ℝ) ^ ((d : ℝ)⁻¹) * x i⌋

/-! ### The theorem for one model (l.67-84) -/

/-- The statement for a model with instruction law `μ`, visited set `V n`, jump odometer `u n`
and critical density `ρ`. The first part is "stabilizes with finite range". The odometer is read
as a natural number; by the first part the value `⊤` has probability zero. -/
def MainFor {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (V : ℕ → Ω → Set (Site d))
    (u : ℕ → Ω → Site d → ℕ∞) (ρ : ℝ) : Prop :=
  (∀ n : ℕ, ∀ᵐ ω ∂μ, (V n ω).Finite ∧ ∀ x, u n ω x ≠ ⊤) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    μ {ω | ¬ (latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 - ε) ^ ((d : ℝ)⁻¹)) ⊆ V n ω ∧
        V n ω ⊆ latticeBall d ((n : ℝ) ^ ((d : ℝ)⁻¹) * critRad d ρ * (1 + ε) ^ ((d : ℝ)⁻¹)))}
      ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹)))) ∧
  (∀ K : Set (E d), IsCompact K → (0 : E d) ∉ K → ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      μ {ω | ∃ x ∈ K, δ < |((u n ω (latticePt d n x)).toNat : ℝ) / (n : ℝ) ^ ((2 : ℝ) / d)
          - profile d ρ x|}
        ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ ((d : ℝ)⁻¹))))

/-! ### Activated random walk -/

/-- `u_n` of the text: the number of jumps made from `x`, not counting sleep instructions. -/
noncomputable def jumps (n : ℕ) (ins : Site d → ℕ → Instr d) (x : Site d) : ℕ∞ :=
  if odometer d (source d n ins) x = ⊤ then ⊤
  else (jumpsOut d (source d n ins) x (odometer d (source d n ins) x).toNat : ℕ∞)

/-- Theorem `main` for activated random walk. -/
def MainARW : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      MainFor d (instrMeasure d lam) (visited d) (jumps d) (rhoC d lam)

/-! ### The stochastic sandpile (l.49, and from l.275) -/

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

/-- `n` particles at the origin. -/
def sSource (n : ℕ) (ins : Site d → ℕ → Fin d × Bool) : SStacks d := (Pi.single 0 n, ins)

/-- The origin and every site to which a particle jumps. -/
def sVisited (n : ℕ) (ins : Site d → ℕ → Fin d × Bool) : Set (Site d) :=
  {x | x = 0 ∨ ∃ y, ∃ k : ℕ, (k : ℕ∞) < sOdometer d (sSource d n ins) y ∧ nbr y (ins y k) = x}

/-- Fixation at Poisson mean `r`. -/
def SFixates (r : ℝ≥0) : Prop :=
  ∀ᵐ ω ∂((Measure.infinitePi fun _ : Site d => poissonMeasure r).prod (arrowMeasure d)),
    sOdometer d ω 0 ≠ ⊤

/-- `ρ_c` of the sandpile. It is `0` if the set is unbounded. -/
noncomputable def rhoCS : ℝ≥0 := sSup {r | SFixates d r}

/-- The literature input (l.129): Campailla, Forien and Taggi, Theorem 1.1. -/
def CFTPositive : Prop := ∀ d : ℕ, 2 ≤ d → 0 < rhoCS d

/-- Theorem `main` for the stochastic sandpile. -/
def MainSSM : Prop :=
  CFTPositive → ∀ d : ℕ, 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) (rhoCS d)

/-! ### The stationary density (l.617-622, l.574-580, l.930-934) -/

section
variable [NeZero d] (ν : ∀ V : Finset (Site d), Measure (Bits V))

/-- The density under `π` of large cubes is near `ρ`, up to an error exponential in the volume. -/
def Concentrates (ρ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
    (gridNet d (cube d n)).stat (ν (cube d n))
        {η | δ < |(∑ x, bitReal (η x)) / (n : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ d))

/-- Theorem `thermo`. -/
def ThermoFor : Prop := ∃! ρ : ℝ, ρ ∈ Set.Icc (0 : ℝ) 1 ∧ Concentrates d ν ρ

/-- Proposition `first`: the hypothesis of `ArwStacks.ThermoFrom`. -/
def FirstFor : Prop :=
  ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun j => (gridNet d (cube d (r j))).stat (ν (cube d (r j)))
      {η | ε < meanPot d (r j) ρ η}) atTop (𝓝 0)

end

def ThermoBoth : Prop :=
  (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam →
    ThermoFor d (fun _ => iidBits fun _ => lam / (1 + lam))) ∧
  (∀ (d : ℕ) [NeZero d], 2 ≤ d → ThermoFor d (fun _ => parityBits))

/-- Proposition `rho_eq` for activated random walk. -/
def RhoEqARW : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => iidBits fun _ => lam / (1 + lam)) ρ → ρ = rhoC d lam

/-- Proposition `rho_eq` for the sandpile. -/
def RhoEqSSM : Prop :=
  CFTPositive → ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → ρ = rhoCS d

end ArwPoint
