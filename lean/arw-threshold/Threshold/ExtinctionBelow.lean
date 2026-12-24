/-
Extinction below the lower bound on the threshold: for every sleep rate `lam > 0` there are a
constant `C` and a dimension `d₀` such that, for `d ≥ d₀`, the survival probability is zero at every
density below `sOf lam + sOf lam * uOf lam / (2 * d) - C * sqrt (log d) / d ^ (3 / 2)`.
All hypotheses of `extinction_below` are proved in the imported files.
-/
import Threshold.SurvivalUpper
import Threshold.Gap
import Threshold.GapStack
import Threshold.Disable
import Threshold.WeakRunProof
import Threshold.WeakRunMeas
import Threshold.NoSleep
import Threshold.NearVisit
import Threshold.EmptyMean
import Threshold.Release
import Threshold.ReleaseRun
import Threshold.ReleaseSecond
import Threshold.ReleaseStack
import Threshold.RetentionStep

namespace ArwThreshold

theorem retention_holds : Retention where
  gap := GapPiece_holds
  disable := DisablePiece_of_parts DisableStep_holds DisableBit_holds WeakMeasurablePiece_holds
    NoSleepMeasurable_holds
  nearVisit := NearVisitPiece_holds
  emptyMean := EmptyMeanPiece_holds
  release := ReleasePiece_of_parts ReleaseRun_holds ReleaseSecond_holds ReleaseStack_holds
    WeakRunPiece_holds WeakMeasurablePiece_holds
  retentionStep := RetentionStep_holds

/-- In high dimension there is no survival at densities below
`sOf lam + sOf lam * uOf lam / (2 * d) - C * sqrt (log d) / d ^ (3 / 2)`. -/
theorem extinctionBelow_holds : ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      ρ < sOf lam + sOf lam * uOf lam / (2 * d)
            - C * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) →
        theta d lam ρ = 0 :=
  extinction_below basic_holds below_holds retention_holds

end ArwThreshold
