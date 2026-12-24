/-
Part B of the theorem in dimension one: under the terminal law of the stacks with alternating bits,
the density of a long interval concentrates at one number.
-/
import ArwPoint.PointStatements
import Thermodynamic.Sandpile.Root

open ArwMonotonicity ArwDensity ArwStacks ArwPoint

theorem partB_closed : ∃ ρ ∈ Set.Icc (0 : ℝ) 1, Concentrates 1 (fun _ => parityBits) ρ :=
  ArwThermodynamic.Sandpile.sandpile_line_concentrates
