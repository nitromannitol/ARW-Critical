import Mathlib

/-
The lattice `ℤ^d`, the divisible sandpile and the mass laws.
Declarations copied word for word from
`Sandpile/Basic.lean`,
`Sandpile/Law.lean` and
`Sandpile/Support/Kernel.lean`
of nitromannitol/Divisible-Sandpile-Percolation at commit
db2d3018c68e7c44d4ea83af0bf7c9ab1ca0da3c,
and from
`LatticeProb/Lattice/Site.lean` and
`LatticeProb/Prob/ProductMeasuresAndResampling/IID.lean`
of nitromannitol/Lattice-Probability at commit
4813e841be22ce80bb1ad2d24ba606a63eb98b8a.
The only change is the outer namespace `D4Audit`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace D4Audit

namespace LatticeProb

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The unit vector in direction `i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1

/-- The sum of `u` over the neighbours of `x`, direction by direction. -/
def nbrSum {d : ℕ} (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ i : Fin d, (u (x + unit i) + u (x - unit i))

/-- The law of an i.i.d. field on `ℤ^d` with one-site law `μ`. -/
noncomputable def iidLaw (d : ℕ) {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Measure (Site d → α) :=
  Measure.infinitePi fun _ : Site d => μ

end LatticeProb

namespace Sandpile

export LatticeProb (Site unit nbrSum)

/-- One step of the recursion `eq:intro-recursion`. -/
noncomputable def relax {d : ℕ} (σ u : Site d → ℝ) (x : Site d) : ℝ :=
  max 0 ((σ x - 1 + nbrSum u x) / (2 * d))

/-- The finite-time odometer `u_t`, starting from `u_0 = 0`. -/
noncomputable def odometer {d : ℕ} (σ : Site d → ℝ) : ℕ → Site d → ℝ
  | 0 => fun _ => 0
  | t + 1 => relax σ (odometer σ t)

/-- The law of an i.i.d. mass field with one-site law `μ`. -/
noncomputable def massLaw (d : ℕ) (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.Measure (Site d → ℝ) :=
  LatticeProb.iidLaw d μ

/-- The centred field `ζ` scaled into a mass field: `σ = 1 + 2d ζ`. -/
noncomputable def centeredMassLaw (d : ℕ) (ν : Measure ℝ) : Measure (Site d → ℝ) :=
  massLaw d (ν.map fun z => 1 + 2 * (d : ℝ) * z)

/-- `massLaw d μ`, the i.i.d. law of a mass field with one-site law `μ`, is a probability measure
whenever `μ` is. -/
instance {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (massLaw d μ) := by
  unfold massLaw LatticeProb.iidLaw; infer_instance

/-- `centeredMassLaw d ν` is a probability measure whenever the scenery law `ν` is, since it is
the pushforward of `massLaw d` along an affine map of a probability measure. -/
instance {d : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (centeredMassLaw d ν) := by
  unfold centeredMassLaw
  have : IsProbabilityMeasure (ν.map fun z => 1 + 2 * (d : ℝ) * z) :=
    inferInstance
  infer_instance

/-- `E u_t(0)`, the mean odometer at the origin after `t` steps. -/
noncomputable def meanOdometer {d : ℕ} (P : Measure (Site d → ℝ)) (t : ℕ) : ℝ :=
  ∫ σ, odometer σ t 0 ∂P

variable {d : ℕ}

/-- The box distance `max_i |x_i - y_i|`, the metric in which the boxes `Q(x, L)`
are balls. -/
def boxDist (x y : Site d) : ℕ := Finset.univ.sup fun i => (x i - y i).natAbs

/-- The box of radius `r` about `x`, as a finset. -/
noncomputable def boxFinset (x : Site d) (r : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Finset.Icc (x i - r) (x i + r)

/-- If `y` is within box distance `r` of `x`, then `y` belongs to `boxFinset x r`. -/
theorem mem_boxFinset {x y : Site d} {r : ℕ} (h : boxDist x y ≤ r) : y ∈ boxFinset x r := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have : (x i - y i).natAbs ≤ r :=
    le_trans (Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ i)) h
  omega

end Sandpile

end D4Audit
