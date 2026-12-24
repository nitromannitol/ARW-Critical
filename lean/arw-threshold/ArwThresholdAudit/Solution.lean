import Threshold.Main

/-!
The statements of `Challenge.lean`, proved by the library.
-/

open ArwThreshold

namespace ArwThresholdAudit

/-- For every sleep rate `lam > 0` and all large `d`: the survival threshold lies between
`s + s u / (2d) - C' sqrt (log d) / d ^ (3/2)` and `s + C / d < 1`, where `s = lam / (1 + lam)` and `u = 1 - s`; and
for `rho` in `[s + C / d, 1]` the survival probability is between `c (rho - s)` and `C' (rho - s)`. -/
theorem threshold_arw :
    ThresholdStatement := by
  exact ArwThreshold.threshold_holds

/-- For every `lam > 0` and `A, B > 0`, all large `d`, `rho` in `[s, s + B / d]` and `1 ≤ n ≤ A d²`: the probability that
at least `n` sites are visited, and the probability of at least `n` jumps, are between `c n ^ (-1/2)` and
`C n ^ (-1/2)`. -/
theorem critical_arw :
    CriticalStatement := by
  exact ArwThreshold.critical_holds

/-- For every `lam > 0` and all large `d`: `rho_star + C / d < 1`, and for `rho` in `[rho_star + C / d, 1]` the
survival probability is between `c (rho - rho_star)` and `C' (rho - rho_star)`. -/
theorem thetaNearThreshold_arw :
    ThetaNearThresholdStatement := by
  exact ArwThreshold.thetaNearThreshold_holds

/-- The two tails of `critical_arw` at the density `rho = rho_star` itself. -/
theorem criticalAtThreshold_arw :
    CriticalAtThresholdStatement := by
  exact ArwThreshold.criticalAtThreshold_holds

end ArwThresholdAudit
