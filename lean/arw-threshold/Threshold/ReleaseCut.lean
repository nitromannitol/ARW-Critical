/-
The statements from which `ReleasePiece` is proved in `Threshold.Release`. Their proofs are in
other files.
-/
import Threshold.WeakRun

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-! ## Notions -/

/-- The particle sent to a neighbour in the state `o` comes back in the direction `q`, read on the
unused instructions `a` of the neighbour. An empty neighbour must send it back at once. A sleeper
first does nothing until its first jump, which goes back, or is followed by one that does. -/
def releaseBack (q : Fin d × Bool) (o : Option ℕ) (a : ℕ → Instr d) : Prop :=
  (o = some 0 ∧ a 0 = some q) ∨
    (o = none ∧ ∃ n, (∀ i < n, a i = none) ∧
      (a n = some q ∨ ∃ r, r ≠ q ∧ a n = some r ∧ a (n + 1) = some q))

/-- The particle at `v` is visited, jumps in the direction `p` and comes back. -/
def releaseReturnSet (K : Finset (Site d)) (v : Site d) (p : Fin d × Bool) : Set (Env d) :=
  {ω | v ∈ visK K ω ∧ ω.2 v ((stabList (thr K {v}) ω).count v) = some p ∧
    releaseBack (p.1, !p.2) (final (thr K {v}) ω (nbr v p))
      fun j => ω.2 (nbr v p) ((stabList (thr K {v}) ω).count (nbr v p) + j)}

/-- Heights given on `K`, zero outside. -/
def relHeights (K : Finset (Site d)) (g : K → ℕ) : Site d → ℕ :=
  fun x => if h : x ∈ K then g ⟨x, h⟩ else 0

/-! ## The statements -/

/-- The first unused letter at `v` after the run which topples `v` only with two particles: a
sleep leaves a sleeper at `v`, a jump out of `K` is counted. -/
def ReleaseRun : Prop :=
  LeastActionPiece → BoxStablePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (ω : Env d) (v : Site d), Good ω → v ∈ K →
      v ∈ visK K ω →
        (ω.2 v ((stabList (thr K {v}) ω).count v) = none → final (thr K ∅) ω v = none) ∧
        ∀ p, ω.2 v ((stabList (thr K {v}) ω).count v) = some p → nbr v p ∉ K → 1 ≤ outK K ω v

/-- After the particle has come back, the run can be taken up to new heights `g`. The events `B g`
read only the instructions below `g`, they split the event of the return, and a sleep at height
`g v` leaves a sleeper at `v`. -/
def ReleaseSecond : Prop :=
  MeasurePiece → LeastActionPiece → BoxStablePiece →
    ∀ (d : ℕ), 1 ≤ d → ∀ (K : Finset (Site d)) (v : Site d) (p : Fin d × Bool) (hv : v ∈ K),
      nbr v p ∈ K → ∃ B : (K → ℕ) → Set (Env d),
        (∀ g, MeasurableSet (B g)) ∧
        (∀ g (ω ω' : Env d), ω.1 = ω'.1 →
          (∀ x j, j < relHeights K g x → ω.2 x j = ω'.2 x j) → (ω ∈ B g ↔ ω' ∈ B g)) ∧
        (∀ g g' (ω : Env d), Good ω → ω ∈ B g → ω ∈ B g' → g = g') ∧
        (∀ ω : Env d, Good ω → ω ∈ releaseReturnSet K v p → ∃ g, ω ∈ B g) ∧
        ∀ g (ω : Env d), Good ω → ω ∈ B g → ω ∈ releaseReturnSet K v p ∧
          (ω.2 v (g ⟨v, hv⟩) = none → final (thr K ∅) ω v = none)

/-- The probabilities of the letters on one unused stack. -/
def ReleaseStack : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ q : Fin d × Bool,
    MeasurableSet {a : ℕ → Instr d | releaseBack q none a} ∧
    (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | a 0 = none} = sOf lam ∧
    (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | a 0 = some q}
      = uOf lam / (2 * d) ∧
    (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {a | releaseBack q none a}
      = 1 / (2 * d) + (1 - 1 / (2 * d)) * (uOf lam / (2 * d))

end ArwThreshold
