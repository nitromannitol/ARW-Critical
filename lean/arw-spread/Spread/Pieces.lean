/-
The pieces of the proof of `spread.tex`, activated random walk, as `def ... : Prop`. Each is proved
in `Spread/P*.lean`; `ArwPoint.TupleBalance` and `ArwPoint.SubStab`, which two of them assume, are
proved in `arw-point-source`.
-/
import Spread.StatementsInner
import ArwPoint.TupleFacts

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- P1, l.363: from the cubes `{0..n-1}^d`, all large `n`, to the boxes `B_R`, all `R ≥ 1`. -/
def BallTransfer : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ m δ : ℝ,
    (∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∑ x ∈ Finset.univ.filter (fun x : cube d n → Bool => δ < |(occ x : ℝ) / (n : ℝ) ^ d - m|),
          wired d lam (cube d n) x
        ≤ Real.exp (-c * (n : ℝ) ^ d)) →
    ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      boxFluct d lam R m δ ≤ C * Real.exp (-c * ((box d R).card : ℝ))

/-- P2, l.52: almost surely the instruction lists are tame. -/
def TameAE : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ᵐ ins ∂instrMeasure d lam, Tame d ins

/-- P3, l.52: monotonicity of `u_V` in the domain and in the input. -/
def JumpsMono : Prop :=
  ∀ (d : ℕ) (V W : Finset (Site d)) (h h' : Site d → ℕ) (ins : Site d → ℕ → Instr d),
    V ⊆ W → (∀ y ∈ V, h y ≤ h' y) → ∀ x,
      odoV d V (h, ins) x ≤ odoV d W (h', ins) x ∧
        jumpsV d V (h, ins) x ≤ jumpsV d W (h', ins) x

/-- P4: translating the data and the domain translates `u_V`, and preserves the law. -/
def ShiftCov : Prop :=
  (∀ (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (z x : Site d),
    jumpsV d (ArwDensity.shift d (-z) V) (shiftStacks z ω) x = jumpsV d V ω (x + z)) ∧
  ∀ (d : ℕ) (lam : ℝ) (p : ℝ≥0) (z : Site d), 1 ≤ d → 0 < lam →
    MeasurePreserving (shiftStacks z) (stackMeasure d lam p) (stackMeasure d lam p)

/-- P7, l.355: the iteration over the scales `2^j R0`. -/
def Doubling : Prop :=
  ∀ (d : ℕ) (u : Site d → ℕ), {x | u x ≠ 0}.Finite → ∀ A R0 : ℕ, 1 ≤ R0 → R0 ^ 2 ≤ u 0 →
    ∃ j : ℕ, ∃ x ∈ box d ((A + 1) * (2 ^ j * R0)), (2 ^ j * R0) ^ 2 ≤ u x ∧
      ∀ y ∈ nbox x (A * (2 ^ j * R0) + 1), u y ≤ 4 * (2 ^ j * R0) ^ 2

/-- P8, l.357: the sum over the scales. -/
def ScaleSum : Prop :=
  ∀ (d K : ℕ) (c : ℝ), 0 < c → ∃ C' c' : ℝ, 0 < c' ∧ ∀ R0 : ℕ, 1 ≤ R0 →
    Summable (fun j : ℕ => ((2 * (K * (2 ^ j * R0)) + 1 : ℕ) : ℝ) ^ d
        * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))) ∧
      ∑' j : ℕ, ((2 * (K * (2 ^ j * R0)) + 1 : ℕ) : ℝ) ^ d
          * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ))
        ≤ C' * Real.exp (-c' * (R0 : ℝ))

/-- P9, l.355-358: the tail of `u_V`, uniformly in the cube and the site. -/
def BoxTail : Prop :=
  GrowAtRhoC → TameAE → ShiftCov → TupleBalance → SubStab → Doubling → ScaleSum →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → BoxTailAt d lam

/-- P10, l.359, and part (ii): from the cubes to `ℤ^d`. -/
def TailZd : Prop :=
  TameAE → JumpsMono → ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → BoxTailAt d lam →
    OdometerTail d lam

/-- P11, l.71: the moments. -/
def Moments : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → OdometerTail d lam → OdometerMoments d lam

/-- P12, l.403, first sentence: if no instruction is used in `B_{3R} \ B_{2R}`, then `ℤ^d` uses
none outside `B_{2R}`. -/
def StableVolume : Prop :=
  ∀ (d : ℕ) (ω : Stacks d) (R : ℕ), 1 ≤ R → (∀ x ∉ box d R, ω.1 x = 0) →
    (∀ x ∈ box d (3 * R), x ∉ box d (2 * R) → odoV d (box d (3 * R)) ω x = 0) →
    ∀ x ∉ box d (2 * R), odometer d ω x = 0

/-- P13, l.403, "tracing its trajectory": a site which had no particle and uses an instruction has
a neighbour reached by a path of sites with jumps from a site which had a particle. -/
def PathBack : Prop :=
  ∀ (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (x : Site d), ω.1 x = 0 → odoV d V ω x ≠ 0 →
    ∃ (Γ : List (Site d)) (z w : Site d), Γ.IsChain Adj ∧ Γ.head? = some z ∧
      Γ.getLast? = some w ∧ ω.1 z ≠ 0 ∧ Adj w x ∧ ∀ y ∈ Γ, 1 ≤ jumpsV d V ω y

/-- P14, l.403: the part of a path which crosses from sup norm `a` to sup norm `b`. -/
def Segment : Prop :=
  ∀ (d : ℕ) (Γ : List (Site d)) (z w : Site d) (a b : ℕ), 1 ≤ a → a < b → Γ.IsChain Adj →
    Γ.head? = some z → Γ.getLast? = some w → z ∈ box d (a - 1) → w ∉ box d (b - 1) →
    ∃ (Δ : List (Site d)) (x0 xe : Site d), Δ.IsChain Adj ∧ Δ.head? = some x0 ∧
      Δ.getLast? = some xe ∧ (∀ y ∈ Δ, y ∈ Γ ∧ y ∈ box d b ∧ y ∉ box d (a - 1)) ∧
      x0 ∈ box d a ∧ ∃ i, ((b - a : ℕ) : ℤ) ≤ |xe i - x0 i|

/-- P15, l.402-404: part (iii). -/
def ConfinementAssembly : Prop :=
  EmptyAtRhoC → TameAE → JumpsMono → ShiftCov → StableVolume → PathBack → Segment →
    ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → BoxTailAt d lam → Confinement d lam

end ArwSpread
