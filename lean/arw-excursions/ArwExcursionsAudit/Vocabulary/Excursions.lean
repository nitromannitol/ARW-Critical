/-
The definitions of the point source and of this library that the statements of the challenge use, restated under their
library names. The code is copied from `PointSource.lean` and `ArwExcursions/Statements.lean`, and the comparator
rejects the solution if a definition used by a statement differs. "l." is a line of the written proof.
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

open ArwPoint
open scoped Topology NNReal

namespace ArwExcursions

variable (d : ℕ) (lam : ℝ)

/-- `F`: `D` together with the finite components of its complement (l.208-212). -/
def filled (D : Set (Site d)) : Set (Site d) :=
  {x | x ∈ D ∨ {y | Relation.ReflTransGen (fun a b => Adj a b ∧ b ∉ D) x y}.Finite}

/-- `R(D) = max |x|` over `D` (l.42). It is `0` for an infinite `D`, so every use asks `D.Finite`. -/
noncomputable def outRad (D : Set (Site d)) : ℝ := sSup ((fun x => ‖toE d x‖) '' D)

/-- `I(D) = min |x|` over the complement of `D` (l.42). -/
noncomputable def inRad (D : Set (Site d)) : ℝ := sInf ((fun x => ‖toE d x‖) '' Dᶜ)

/-- `v(D) = (#D / ω_d)^(1/d)` (l.43). It is `0` for an infinite `D`. -/
noncomputable def volRad (D : Set (Site d)) : ℝ := ((D.ncard : ℝ) / ballVol d) ^ ((d : ℝ)⁻¹)

/-! ### The rate (l.51-59) -/

/-- `a(u)`: the positive root of `(1/d) ∑ cosh (a u_i) = 1 + lam` (equation `rate`), as an infimum. For a unit
vector the set is a closed half line; for `u = 0` it is empty and the value is `0`. -/
noncomputable def rateRoot (u : E d) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ 1 + lam ≤ (∑ i, Real.cosh (a * u i)) / d}

/-- `b(u) = 1 / a(u)`. -/
noncomputable def bRate (u : E d) : ℝ := (rateRoot d lam u)⁻¹

/-- `b_* = 1 / arcosh (1 + d lam)`, the value of `b` at the coordinate vectors (`RateLipschitzStatement`). The text
also says that it is the maximum of `b`; that is not used and not stated here. -/
noncomputable def bStar : ℝ := (Real.arcosh (1 + d * lam))⁻¹

/-- The spherical average of `b`. -/
noncomputable def bBar : ℝ :=
  ⨍ u : Metric.sphere (0 : E d) 1, bRate d lam u ∂(volume : Measure (E d)).toSphere

/-- The event of Theorem `main`, with `r` as in l.48. -/
def Good (C : ℝ) (n : ℕ) (ins : Site d → ℕ → Instr d) : Prop :=
  let A := visited d n ins
  let F := filled d A
  let r : ℝ := ((n : ℝ) / ((rhoC d lam : ℝ) * ballVol d)) ^ ((d : ℝ)⁻¹)
  let R := outRad d A
  A.Finite ∧ F.Finite ∧
  R - inRad d F ≤ R - inRad d A ∧ R - volRad d F ≤ R - volRad d A ∧
  (d - 1) * bStar d lam * Real.log r - C * Real.log (Real.log r) ≤ R - inRad d F ∧
  (d - 1) * bBar d lam * Real.log r - C * Real.log (Real.log r) ≤ R - volRad d F ∧
  (d - 1) * bStar d lam * Real.log R - C * Real.log (Real.log R) ≤ R - inRad d F ∧
  (d - 1) * bBar d lam * Real.log R - C * Real.log (Real.log R) ≤ R - volRad d F

end ArwExcursions
