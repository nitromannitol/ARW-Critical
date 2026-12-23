import ArwDensity.OneSite
import ArwDensity.Means
/-
The statements from which `FixBelow` and `LossBelow` follow. Types only; the proofs are in the
following files.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- Sum of `g` over the particles of a state. -/
noncomputable def psi {V : Type} [Fintype V] (g : V → ℝ) (η : Conf V) : ℝ :=
  ∑ y, (count (η y) : ℝ) * g y

/-- The quadratic function `H_j`, with `q = 1 - sleepProb N o`. -/
noncomputable def quad {V : Type} [Fintype V] (N : Data V) (o : V) (g : V → ℝ) (j : ℕ)
    (η : Conf V) : ℝ :=
  ((1 - sleepProb N o) * j + psi g η) ^ 2 + psi (fun y => g y * (2 * ∑ z, g z - g y)) η

/-- `g` is nonnegative and `(1 - P) g` is the indicator of `o`. -/
def IsGreen {V : Type} [Fintype V] [DecidableEq V] (N : Data V) (o : V) (g : V → ℝ) : Prop :=
  (∀ z, 0 ≤ g z) ∧ ∀ z, g z - ∑ y, N.P z y * g y = if z = o then 1 else 0

/-- The bound for the lost Green mass by the number of instructions used at `o`. -/
def KeyBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (o : V) (g : V → ℝ), IsGreen N o g → ∀ K : ℕ, 1 ≤ K → ∀ η : Conf V,
      psi g η - stab N Finset.univ (psi g) η ≤
        (1 - sleepProb N o) *
            ∑ k ∈ Finset.range K, reachX N o (Finset.univ.erase o) (k + 1) η +
          quad N o g 0 η / (4 * (1 - sleepProb N o) * K)

/-- The Green function of the box with pole at the origin, and the lower bound for its sum. -/
def GreenBox : Prop :=
  ∀ (d : ℕ) (lam : ℝ) (n : ℕ), 1 ≤ d → 0 < lam →
    ∃ g : box d n → ℝ, IsGreen (grid d lam (box d n)) (origin d n) g ∧
      ((n : ℝ) + 1) ^ 2 ≤ ∑ y, g y

/-- One number bounds every one-site mean, and the averages over boxes tend to it. -/
def MuDensity : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0,
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ ≤ r ∧
      (∀ (V : Finset (Site d)) (x : V), oneSite d (fun V => mu d lam V r) V x ≤ ρ) ∧
      Tendsto (fun n => meanCount (mu d lam (box d n) r) / ((box d n).card : ℝ)) atTop (𝓝 ρ)

/-- More particles at the start, more instructions at `x`. -/
def ReachMono : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (x : V) (K : ℕ) (h h' : V → ℕ), (∀ v, h v ≤ h' v) →
      reachX N x (Finset.univ.erase x) K (fun v => some (h v)) ≤
        reachX N x (Finset.univ.erase x) K (fun v => some (h' v))

/-- A fixating mean loses no mass per site in the limit, and is at most one.

This is a known fact: L. T. Rolla, Activated random walks on `ℤ^d`, Probab. Surv. 17 (2020), arXiv:1906.05037,
Theorem 2.11 (contrapositive) and Corollary 10.2; L. T. Rolla and L. Tournier, Non-fixation for biased activated
random walks, arXiv:1507.04732, Proposition 3. -/
def LossOfFixates : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ r : ℝ≥0, Fixates d lam r →
    r ≤ 1 ∧ Tendsto (fun n => lossM d lam (box d n) r / ((box d n).card : ℝ)) atTop (𝓝 0)

/-- `LossBelow` from `FixBelow` and `LossOfFixates`. -/
theorem lossBelow_of (h : LossOfFixates) {d : ℕ} {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam)
    (hf : FixBelow d lam) : LossBelow d lam :=
  fun r hr => (h d lam hd hlam r (hf r hr)).2

end ArwDensity
