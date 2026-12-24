/-
The definitions of the module `ArwPoint/PointSource.lean` of arw-point-source that the statement of the challenge
uses, restated under their library names. The code is copied from that module. It is a file of its own, as in the
library: the comparator compares definitions with the proofs that Lean takes out of them, and which proofs are shared
depends on the division into files.

Line numbers "l." are those of results/06-point-source-shape/source.tex.
-/
import SandpileSpreadAudit.Vocabulary.Grid

open MeasureTheory ArwMonotonicity

namespace ArwPoint

variable (d : ℕ)

/-- Euclidean space of dimension `d`. -/
abbrev E := EuclideanSpace ℝ (Fin d)

/-- A lattice site as a point of Euclidean space. -/
def toE (x : Site d) : E d := WithLp.toLp 2 fun i => (x i : ℝ)

/-- The volume of the unit ball. -/
noncomputable def ballVol : ℝ := (volume (Metric.ball (0 : E d) 1)).toReal

end ArwPoint
