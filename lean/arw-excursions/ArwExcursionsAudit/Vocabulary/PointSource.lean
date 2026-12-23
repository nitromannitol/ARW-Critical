/-
The definitions of the point source that the statements of the challenge use, restated under their library names. The
code is copied from `PointSource.lean`. They have a file of their own, as in the library: within one file Lean shares
auxiliary proofs between definitions, and the comparator would see a difference.
-/
import ArwExcursionsAudit.Vocabulary.Density

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwPoint

variable (d : ℕ) (lam : ℝ)

/-- Independent instructions at every site: the second factor of `ArwDensity.stackMeasure`.
A probability for `1 ≤ d`, `0 < lam`. -/
noncomputable def instrMeasure : Measure (Site d → ℕ → Instr d) :=
  Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam

/-- `n` active particles at the origin, with the instructions `ins`. -/
def source (n : ℕ) (ins : Site d → ℕ → Instr d) : Stacks d := (Pi.single 0 n, ins)

/-- The sites at which at least one instruction is used. For `1 ≤ n` and a finite odometer these
are the sites visited by a particle: an active particle does not rest at a site without using an
instruction there. -/
def visited (n : ℕ) (ins : Site d → ℕ → Instr d) : Set (Site d) :=
  {x | odometer d (source d n ins) x ≠ 0}

/-- Euclidean space of dimension `d`. -/
abbrev E := EuclideanSpace ℝ (Fin d)

/-- A lattice site as a point of Euclidean space. -/
def toE (x : Site d) : E d := WithLp.toLp 2 fun i => (x i : ℝ)

/-- The volume of the unit ball. -/
noncomputable def ballVol : ℝ := (volume (Metric.ball (0 : E d) 1)).toReal

end ArwPoint
