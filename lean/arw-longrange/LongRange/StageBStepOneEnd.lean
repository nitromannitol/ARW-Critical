/-
Long-range activated random walk, Step 1 of the proposition on the exploration: what the rest of the
argument takes from it (lines 200-211 of the text), in the quantities `Z_jx`. On the torus `Z` is `Release.bigZsum`.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved. That they follow from the
statements of `StageBStepOne` (and, on the torus, of the walk and of the bridge) is compiled in
`StageBStepOneEndRoot`.
-/
import LongRange.StageBStepOne
import LongRange.StageBBridge
import LongRange.StageBModelPieces
import LongRange.StageBReleaseModel

open ArwMonotonicity

/-! ## On a finite network -/

namespace ArwLongrange.StepOne

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `E η̂_j`, the stored bit at `j` when the release of `j` is truncated at depth `D`: hold one
particle at `j` and stabilize; if it is there, it sleeps, or it jumps, is kept and is released down
to depth `D`, and the bit at `j` is read; if it is not there, `j` keeps what it has. -/
noncomputable def hatAsleep (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (j : V) (η : Conf V) : ℝ :=
  let s := lam / (1 + lam)
  let N := chain P p lam
  stabAt N (two {j}) Finset.univ
    (fun ζ => if actives (ζ j) = 1 then
      s + (1 - s) * p * val P s p D wAll (fun a _ => if a j then 1 else 0) (2 ^ D - 1)
        (Function.update (bitsHeld ∅ ζ) j false) [(j, 1)]
      else if (ζ j).isNone then 1 else 0) η

/-- Line 205, "off such a hit": holding `j` changes the probability of a sleeper only if `j` is
never reached. -/
def OffHit : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) →
    ∀ (η : Conf V),
    asleep (chain P p lam) j η = heldAsleep (chain P p lam) j η +
      (if (η j).isNone then 1 - visAt (chain P p lam) (fun _ => 1) j η else 0)

/-- Lines 205-209, the claim (b): `(s - C δ) Z_jj ≤ E [I_j (ξ_j - η̂_j)] ≤ Z_jj`, where `δ` bounds
the step law. -/
def FirstError : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam δ : ℝ) (D : ℕ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p < 1 → 0 < lam →
    Admissible (chain P p lam) → (∀ x y, P x y ≤ δ) →
    ∀ (η : Conf V),
    let s := lam / (1 + lam)
    let Z := zHeld P p lam D j ∅ j η
    let E := asleep (chain P p lam) j η - hatAsleep P p lam D j η
    0 ≤ Z ∧ (s - ((2 ^ D - 1 : ℕ) : ℝ) * cOne s p D * δ) * Z ≤ E ∧ E ≤ Z

/-- `eq:late` (lines 209-210). -/
def LateNearby : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ) (D : ℕ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → (∀ x y, P x y = P y x) →
    0 < p → p < 1 → 0 < lam → Admissible (chain P p lam) →
    ∀ (η : Conf V),
    ∑ x ∈ Finset.univ.erase j, P j x * zHeld P p lam D j ∅ x η ≤
      (1 + 1 / ((1 - lam / (1 + lam)) * p)) * zHeld P p lam D j ∅ j η

/-- Line 211, strong killing: `Z_jj` is at most `sup P^{*m}` times the probability that `j` is
reached, for any `m` up to the depth. -/
def LateSmall : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam β : ℝ) (D m : ℕ) (j : V),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → 0 < p → p ≤ 1 / 8 → 0 < lam →
    Admissible (chain P p lam) → m ≤ D → (∀ y, (Matrix.of P ^ m) y j ≤ β) →
    ∀ (η : Conf V),
    zHeld P p lam D j ∅ j η ≤ β * visAt (chain P p lam) (fun _ => 1) j η

end ArwLongrange.StepOne

/-! ## On the torus -/

namespace ArwLongrange.StageB

/-- What the pointwise statements ask of the step law, on large odd tori with small `α`. -/
def TorusStepFacts : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
    1 < N ∧ eps d α ≤ torusEps d N α ∧ torusEps d N α ≤ 2 * eps d α ∧
    let P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x)
    (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) ∧ (∀ x y, P x y = P y x) ∧
    (∀ x y, P x y ≤ torusEps d N α) ∧
    ∀ p lam : ℝ, 0 < p → p < 1 → 0 < lam → Admissible (torusChain d N α p lam)

/-- The claim (b) for small `α`: `(s / 2) Z_jj ≤ E [I_j (ξ_j - η̂_j)] ≤ Z_jj`. The lower bound is
what the first release step alone uses, `FirstReleaseEnd`; both are what `ReleaseEnd` uses. -/
def FirstErrorTorus : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ D : ℕ, ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ (j : Torus d N) (η : Conf (Torus d N)),
        let P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x)
        let Z := StepOne.zHeld P p lam D j ∅ j η
        let E := StepOne.asleep (torusChain d N α p lam) j η - StepOne.hatAsleep P p lam D j η
        0 ≤ Z ∧ sOf lam / 2 * Z ≤ E ∧ E ≤ Z

/-- `eq:late` with a constant which does not depend on `p ∈ [1/16, 1)`. -/
def LateNearbyTorus : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ D : ℕ,
    ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ (j : Torus d N) (η : Conf (Torus d N)),
        let P : Torus d N → Torus d N → ℝ := fun x y => torusStep α (y - x)
        ∑ x ∈ Finset.univ.erase j, torusStep α (x - j) * StepOne.zHeld P p lam D j ∅ x η ≤
          (1 + 16 * (1 + lam)) * StepOne.zHeld P p lam D j ∅ j η

/-- `Z = ∑_j Z_jj` (`Release.bigZsum`) at depth `b_1 = 2 q`: it is not negative, and at strong killing it is at most
`C ε^q T`. This is the number `Z` of `ReleaseEnd` and what that statement says of it at
`p ≤ 1/8`. -/
def LateSumSmall : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q →
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      Odd N → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ β : Torus d N → ℕ,
        (∀ p ∈ Set.Ico (1 / 16 : ℝ) 1,
          0 ≤ Release.bigZsum (fun x y => torusStep α (y - x)) p lam (2 * q) r β) ∧
        ∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8),
          Release.bigZsum (fun x y => torusStep α (y - x)) p lam (2 * q) r β ≤
            C * torusEps d N α ^ q * reachMean d N lam α r p β

end ArwLongrange.StageB
