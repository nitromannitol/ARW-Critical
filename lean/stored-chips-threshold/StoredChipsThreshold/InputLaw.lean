import StoredChipsThreshold.Claims

/-! The claims of the threshold theorem that name the law of the input, for independent identically
distributed inputs instead of Poisson ones (Proposition 5.2 of the paper). The other claims do not
name the law. The statements are those of `Claims` with the law of one input as a variable `ν`; the
Poisson statements are read off in `StoredChipsThreshold.ThresholdFromInputClaims`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Heights Concentration centred)

namespace HeightStacks.Threshold

/-- Independent numbers of particles at the sites, each with the law `ν`. For the Poisson law this
is `StoredChips.poissonInput`. -/
noncomputable def iidInput (d : ℕ) (ν : Measure ℕ) : Measure (Site d → ℕ) :=
  Measure.infinitePi fun _ : Site d => ν

/-- What the paper asks of the law of one input, besides full support: it is a probability, its mean
is `p`, and some exponential moment is finite. -/
structure InputLaw (ν : Measure ℕ) (p : ℝ≥0) : Prop where
  prob : IsProbabilityMeasure ν
  mean : ∫ n : ℕ, (n : ℝ) ∂ν = p
  expMoment : ∃ a : ℝ, 0 < a ∧ Integrable (fun n : ℕ => Real.exp (a * n)) ν

/-- Inputs with the law `ν`, directions, and chains from the height `0`, all independent. -/
noncomputable def iidLaw (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) :
    Measure ((Site d → ℕ) × DirSt d × HtSt R d) :=
  (iidInput d ν).prod (stackLaw R d fun _ => 0)

/-- Fixation for the input law `ν`: `StoredChips.Fixates` with `ν` for the Poisson law. -/
def FixatesFor (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) : Prop :=
  ∀ᵐ ω ∂(iidInput d ν).prod (StoredChips.stacksLaw R d),
    ∃ M : ℕ, ∀ n : ℕ, StoredChips.jumps (centred 0 n) ω.1 ω.2 0 ≤ M

/-- **Proposition 5.2** in the form that the threshold theorem uses: with independent inputs of the
law `ν` and mean `p` fixation holds almost surely for `p < ρ_c`, and for `p > ρ_c`, if `ν` has full
support, it does not hold almost surely. The paper says for `p > ρ_c` that fixation fails almost
surely, which is more. -/
def FixationThreshold : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
    ((p : ℝ) < StoredChips.rhoc R d → FixatesFor R d ν) ∧
    ((∀ n, ν {n} ≠ 0) → StoredChips.rhoc R d < p → ¬ FixatesFor R d ν)

/-! ### Two facts for reading off the Poisson statements -/

/-- The Poisson law of mean `p` is such a law. -/
def PoissonLaw : Prop := ∀ p : ℝ≥0, InputLaw (poissonMeasure p) p

/-- A number at which the average height concentrates is not negative. -/
def ConcNonneg : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ → 0 ≤ ρ

/-! ### The claims -/

namespace Iid

/-- `ArrivalsAsStacks` for every law of the input: only its last part names the law. -/
def ArrivalsAsStacks : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    MeasurePreserving (fun σ : StoredChips.Stacks R d => (σ.2, StoredChips.heightAfter σ))
      (StoredChips.stacksLaw R d) (stackLaw R d fun _ => 0) ∧
    (∀ᵐ ω ∂stackLaw R d fun _ => 0, FromZero ω.2) ∧
    (∀ σ : StoredChips.Stacks R d, FromZero (StoredChips.heightAfter σ) →
      ∀ (V : Finset (Site d)) (t : Site d → ℕ) (x : Site d),
        StoredChips.jumps V t σ x = jumps V t σ.2 (StoredChips.heightAfter σ) x) ∧
    ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν], FixatesFor R d ν ↔
      ∀ᵐ ω ∂iidLaw R d ν, ∃ M : ℕ, ∀ n : ℕ, jumps (centred 0 n) ω.1 ω.2.1 ω.2.2 0 ≤ M

/-- `InputVisitDeviation` for an input law with an exponential moment; `c` depends on the law. This
is the only claim in which a property of the Poisson law was used below the density. -/
def InputVisitDeviation : Prop :=
  ∀ (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∀ z : Site d,
    let Q := shift d z (cube d m)
    ∀ (h bd : Site d → ℕ), ∀ x ∈ Q, ∀ s : ℝ, 0 < s →
      let w := gpot Q (fun y => (h y : ℝ) + p + enterMean Q (fun u => (bd u : ℝ)) y) x
      ((iidInput d ν).prod (dirLaw d))
          {ω | ¬ ∃ r : ℕ, walkVisits Q (testInput Q (fun y => h y + ω.1 y) bd ω.2) ω.2 x = r ∧
            |(r : ℝ) - w| ≤ s}
        ≤ ENNReal.ofReal (2 * Real.exp (-(c * s ^ 2 / (gBound d m * (w + s)))))

/-- `RawEstimate` (raw) for a general input law of mean `p`. -/
def RawEstimate : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p →
  ∀ (C₀ δ : ℝ) (N : ℕ), 0 < δ →
  ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ (x : Site d) (bd : Site d → ℕ),
    (∀ y ∈ outerBd (centred x L), (bd y : ℝ) ≤ C₀ * (L : ℝ) ^ 2) →
      iidLaw R d ν {ω | ∃ z ∈ centred x L, ¬ ∃ r : ℕ,
          testJumps (centred x L) ω.1 bd ω.2.1 ω.2.2 z = r ∧
          |(r : ℝ) - (harm (centred x L) (fun y => (bd y : ℝ)) z + p * gpot (centred x L) 1 z
            - gpot (centred x L) (testEta (centred x L) bd ω) z)| ≤ δ * (L : ℝ) ^ 2}
        ≤ ENNReal.ofReal (C / (L : ℝ) ^ N)

/-- `ResponseEstimate` (response) for a general input law of mean `p`; `C₁` depends on `d` and `B`
only. -/
def ResponseEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (B : ℕ), ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ R : Rule, R.B = B →
  ∀ ρ : ℝ, Concentration R d ρ →
  ∀ (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p → ∀ (C₀ δ : ℝ) (N : ℕ), 0 < δ →
  ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ (x : Site d) (bd : Site d → ℕ),
    (∀ y ∈ outerBd (centred x L),
      C₁ * (L : ℝ) ^ 2 ≤ (bd y : ℝ) ∧ (bd y : ℝ) ≤ C₀ * (L : ℝ) ^ 2) →
      iidLaw R d ν {ω | ∃ z ∈ centred x L, ¬ ∃ r : ℕ,
          testJumps (centred x L) ω.1 bd ω.2.1 ω.2.2 z = r ∧
          |(r : ℝ) - (harm (centred x L) (fun y => (bd y : ℝ)) z
            + (p - ρ) * gpot (centred x L) 1 z)| ≤ δ * (L : ℝ) ^ 2}
        ≤ ENNReal.ofReal (C / (L : ℝ) ^ N)

/-- `GrowthEstimate` (grow) for a general input law of mean `p < ρ`. -/
def GrowthEstimate : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
  ∀ (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p → (p : ℝ) < ρ →
  ∃ κ : ℝ, 0 < κ ∧ ∀ N : ℕ, ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ x : Site d,
    iidLaw R d ν {ω | ∃ (W : Finset (Site d)) (t : Site d → ℕ),
        (∀ y, (supNorm (y - x) : ℝ) < Real.sqrt M → t y ≤ ω.1 y) ∧ madeJumps W t ω.2 x = M ∧
        ∀ y, (supNorm (y - x) : ℝ) ≤ Real.sqrt M → (madeJumps W t ω.2 y : ℝ) < (1 + κ) * M}
      ≤ ENNReal.ofReal (C / (M : ℝ) ^ N)

/-- `FixationBelow`: fixation for every input law of mean below the density. Full support is not
needed. -/
def FixationBelow : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
    ∀ (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p → (p : ℝ) < ρ → FixatesFor R d ν

/-- `LimitsUnderFixation` for every input law with full support, which gives the absolute continuity
after finite additions. -/
def LimitsUnderFixation : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d],
    (∀ (ν : Measure ℕ) [IsProbabilityMeasure ν], (∀ n, ν {n} ≠ 0) → FixatesFor R d ν →
      ∀ᵐ ω ∂iidLaw R d ν,
      ∀ s : Site d → ℕ, (Function.support s).Finite → ∀ x, limJumps (ω.1 + s) ω.2 x ≠ ⊤) ∧
    ∀ (x : Site d) (L : ℕ) (t t' bd : Site d → ℕ) (ω : DirSt d × HtSt R d),
      (∀ y ∈ centred x L, t y ≤ t' y) →
      (∀ y ∈ outerBd (centred x L), (bd y : ℕ∞) ≤ limJumps t' ω y) →
      ∀ y ∈ centred x L, testJumps (centred x L) t bd ω.1 ω.2 y ≤ limJumps t' ω y

/-- `InnerExpansion` for a general input law of mean `p`. -/
def InnerExpansion : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
  ∀ (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p → ρ < p →
  ∀ (β : ℝ) (N : ℕ), 0 < β → β < 1 → ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∀ x : Site d,
    normSq x ≤ ((1 - β) * r) ^ 2 →
      iidLaw R d ν (expandFail (((p : ℝ) - ρ) / 2) r x) ≤ ENNReal.ofReal (C / (r : ℝ) ^ N)

/-- `ExpansionEverywhere` for a general input law of mean `p`. -/
def ExpansionEverywhere : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
  ∀ (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p → ρ < p →
  ∀ N : ℕ, ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r →
    iidLaw R d ν (⋃ x : Site d, expandFail (((p : ℝ) - ρ) / 2) r x)
      ≤ ENNReal.ofReal (C / (r : ℝ) ^ N)

/-- `FixationFailsAbove`: for an input law with full support and mean above the density, fixation
does not hold almost surely. -/
def FixationFailsAbove : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), Concentration R d ρ →
    ∀ (ν : Measure ℕ) (p : ℝ≥0), InputLaw ν p → (∀ n, ν {n} ≠ 0) → ρ < p →
      ¬ FixatesFor R d ν

end Iid

end HeightStacks.Threshold
