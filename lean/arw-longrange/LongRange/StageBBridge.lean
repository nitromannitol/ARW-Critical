/-
The bridge between the random stacks on the torus (`reachProb`, `excess`) and the threshold
stabilization `stabAt` of the release expansion (lines 254-290 of the text).

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.

Only threshold one occurs: held particles live inside `stabAt`, and the quantities on the torus
(`reachProb`, `reachMean`, `excess`) use no thresholds.
-/
import LongRange.StageBFaces
import LongRange.StageBStepOne

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB

/-- The chain of the release on the torus: a jump follows the torus step law and is kept with
probability `p`, otherwise the particle goes to the sink. -/
noncomputable abbrev torusChain (d N : ℕ) [NeZero N] (α p lam : ℝ) : Data (Torus d N) :=
  StepOne.chain (fun x y => torusStep α (y - x)) p lam

/-- The weight of the initial pattern `a`: independent sleepers of density `r`. -/
def patWeight {V : Type} [Fintype V] (r : ℝ) (a : V → Bool) : ℝ :=
  ∏ x, if a x then r else 1 - r

/-- `1` if no site of `E` has an active particle. -/
def noneActive {V : Type} (E : Finset V) (ζ : Conf V) : ℝ :=
  if ∀ i ∈ E, actives (ζ i) = 0 then 1 else 0

/-- `1` if there is a sleeper at `v`. -/
def asleepAt {V : Type} (v : V) (ζ : Conf V) : ℝ :=
  if ζ v = none then 1 else 0

/-- The mean over the initial pattern of the mean of `f` after `W` is stabilized. -/
noncomputable def patMean (d N : ℕ) [NeZero N] (lam α r p : ℝ) (β : Torus d N → ℕ)
    (W : Finset (Torus d N)) (f : Conf (Torus d N) → ℝ) : ℝ :=
  ∑ a : Torus d N → Bool,
    patWeight r a * StepOne.stabAt (torusChain d N α p lam) (fun _ => 1) W f (initConf β a)

/-- The bridge. First: the probability that no site of `E` is reached is the mean for the
dynamics which never topples `E`. Second: `excess` is the sum over the sites of the change of
the probability of a sleeper. -/
def BridgeEnd : Prop :=
  ∀ (d N : ℕ) [NeZero N] (lam α r p : ℝ), 0 < lam → 0 ≤ r → r ≤ 1 → 0 ≤ p → p < 1 →
    (∑ x : Torus d N, torusStep α x) = 1 →
    ∀ β : Torus d N → ℕ,
      (∀ E : Finset (Torus d N),
        (torusLaw d N lam α r p).real
            {ω | ∀ v ∈ E, v ∉ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)}
          = patMean d N lam α r p β (Finset.univ \ E) (noneActive E)) ∧
      excess d N lam α r p β
        = (∑ v : Torus d N, ∑ a : Torus d N → Bool, patWeight r a *
            (StepOne.stabAt (torusChain d N α p lam) (fun _ => 1) Finset.univ (asleepAt v)
              (initConf β a) - r))

end StageB
end ArwLongrange
