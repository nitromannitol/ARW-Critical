/-
The definitions of the module `LongRange/Statements.lean` of this folder that the third and fourth
statements of the challenge use, beyond those of the two files before, restated under their library
names. The code is copied from that module, and the comparator rejects the solution if a definition
used by the statement differs.
-/
import LongRangeAudit.Vocabulary.RootExpansionStatements

open MeasureTheory Filter ArwMonotonicity
open scoped ENNReal Topology

namespace ArwLongrange

variable {d : ℕ}

/-- `P^{*2}(0)`. -/
noncomputable def returnTwo (d : ℕ) (α : ℝ) : ℝ := ∑' x : Site d, stepP α x * stepP α (-x)

/-- The number of jumps in the topplings `l`. -/
def jumpCount (ins : Site d → ℕ → Step d) (l : List (Site d)) : ℕ :=
  ∑ x ∈ l.toFinset, ((Finset.range (l.count x)).filter fun j => ins x j ≠ none).card

/-- The total number of jumps from the configuration `η`. -/
noncomputable def jumps (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) : ℕ∞ :=
  ⨆ (l : List (Site d)) (_ : Legal η ins l), (jumpCount ins l : ℕ∞)

/-- `β x` active particles added at `x`; a sleeper at a site which receives one is reactivated. -/
def addInit (β : Site d →₀ ℕ) (a : Site d → Bool) : Site d → Option ℕ :=
  fun x => if β x = 0 then (if a x then none else some 0) else some (β x + if a x then 1 else 0)

/-- The total number `J` of jumps from the single seed. -/
noncomputable def J (ω : Env d) : ℕ∞ := jumps (seedInit ω.1) ω.2

/-- The threshold is within `O(ε^q)` of the critical density of the branching process. -/
def LocalizationStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rhoStar d lam α - rCrit d lam α h| ≤ C * eps d α ^ q

/-- `ρ_⋆ = s + s u P^{*2}(0) + O(ε^3)`. -/
def SecondOrderStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rhoStar d lam α - (sOf lam + sOf lam * uOf lam * returnTwo d α)| ≤ C * eps d α ^ 3

/-- The threshold has an asymptotic expansion in powers of `α` to every order. -/
def AllOrdersStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∃ c : ℕ → ℝ, ∀ N : ℕ,
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rhoStar d lam α - ∑ k ∈ Finset.range N, c k * α ^ k| ≤ C * α ^ N

/-- The bound for the mean range below the critical density, for any added active particles. -/
def SusceptibilityStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      ∀ β : Site d →₀ ℕ, β ≠ 0 → ∀ r : ℝ, |r - sOf lam| ≤ 2 * eps d α →
        r < rCrit d lam α h - C * eps d α ^ q →
          ENNReal.ofReal (rCrit d lam α h - C * eps d α ^ q - r)
              * ∫⁻ ω, (range (addInit β ω.1) ω.2 : ℝ≥0∞) ∂law d lam α r
            ≤ ENNReal.ofReal ((1 + C * eps d α) * ((β.sum fun _ n => n : ℕ) : ℝ))

/-- The first theorem. -/
def MainStatement : Prop :=
  LocalizationStatement ∧ SecondOrderStatement ∧ AllOrdersStatement ∧ BelowOneStatement ∧
    SusceptibilityStatement

/-- `θ_α(ρ_⋆ + δ) ∼ δ / s` whenever `δ` tends to zero with `δ ≥ ε^k`. -/
def MeanFieldStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℝ, 0 < k →
    ∀ α δ : ℕ → ℝ, Tendsto α atTop (𝓝[>] 0) → Tendsto δ atTop (𝓝 0) →
      (∀ m, 0 < δ m) → (∀ m, eps d (α m) ^ k ≤ δ m) →
      Tendsto (fun m => theta d lam (α m) (rhoStar d lam (α m) + δ m) / (δ m / sOf lam))
        atTop (𝓝 1)

/-- The limit of `√n P(X ≥ x n)`. -/
noncomputable def tailLimit (lam a x : ℝ) : ℝ :=
  max a 0 / sOf lam
    + Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi)
      * ∫ t in Set.Ioi x, t ^ (-(3 / 2) : ℝ) * Real.exp (-(a ^ 2 * t) / (4 * sOf lam * uOf lam))

/-- The near-critical tails of the number of jumps and of the range. -/
def TailStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℝ, 0 < k →
    ∀ (α : ℕ → ℝ) (n : ℕ → ℕ) (r : ℕ → ℝ) (a : ℝ),
      Tendsto α atTop (𝓝[>] 0) → Tendsto n atTop atTop →
      (∀ m, (n m : ℝ) ≤ eps d (α m) ^ (-(2 * k))) → (∀ m, r m ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun m => Real.sqrt (n m) * (r m - rhoStar d lam (α m))) atTop (𝓝 a) →
      ∀ x : ℝ, 0 < x →
        Tendsto (fun m => Real.sqrt (n m) *
            (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (J ω : ℝ≥0∞)})
          atTop (𝓝 (tailLimit lam a x)) ∧
        Tendsto (fun m => Real.sqrt (n m) *
            (law d lam (α m) (r m)).real {ω | ENNReal.ofReal (x * n m) ≤ (R ω : ℝ≥0∞)})
          atTop (𝓝 (tailLimit lam a x))

/-- At the threshold, `√n P(J ≥ n)` tends to `(π λ)^{-1/2}`. -/
def CriticalTailStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ k : ℝ, 0 < k →
    ∀ (α : ℕ → ℝ) (n : ℕ → ℕ), Tendsto α atTop (𝓝[>] 0) → Tendsto n atTop atTop →
      (∀ m, (n m : ℝ) ≤ eps d (α m) ^ (-(2 * k))) →
      Tendsto (fun m => Real.sqrt (n m) *
          (law d lam (α m) (rhoStar d lam (α m))).real {ω | (n m : ℕ∞) ≤ J ω})
        atTop (𝓝 (Real.sqrt (Real.pi * lam))⁻¹)

/-- At the threshold, the survival probability is smaller than every power of `α`. -/
def CriticalSurvivalStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ j : ℝ, 0 < j →
    Tendsto (fun α => theta d lam α (rhoStar d lam α) / α ^ j) (𝓝[>] 0) (𝓝 0)

/-- The second theorem. -/
def ScaleStatement : Prop :=
  MeanFieldStatement ∧ TailStatement ∧ CriticalTailStatement ∧ CriticalSurvivalStatement

end ArwLongrange
