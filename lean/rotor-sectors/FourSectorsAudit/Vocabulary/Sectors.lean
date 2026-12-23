import FourSectorsAudit.Vocabulary.Growth

/-!
# The process, the first entry and the sectors

The definitions of the two libraries, restated under their names, and the statements.

`released n`: `n` particles are released at the origin, one after another; each walks until it stands at a site that was
empty before its release. All rotors point north at first and turn clockwise before every step, so the departures from every
site go east, south, west, north, and again.
-/

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-- The departures from every site go east, south, west, north, and again. -/
def alignedStack : Stacks (zd 2) := fun _ j =>
  (![0, 3, 2, 1] : Fin 4 → Fin 4) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

/-- A new particle at the origin, on top of the state `s`: the state and its site after `t` steps. -/
def newWalk (s : StackState (Fin 2 → ℤ)) (t : ℕ) : StackState (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  stackWalk alignedStack ⟨s.σ + Pi.single 0 1, s.used⟩ 0 t

/-- The first time at which the new particle stands at a site that was empty before its release. -/
noncomputable def stopTime (s : StackState (Fin 2 → ℤ)) : ℕ := sInf {t | s.σ (newWalk s t).2 = 0}

/-- The state after `n` particles have been released and have stopped. -/
noncomputable def released : ℕ → StackState (Fin 2 → ℤ)
  | 0 => StackState.init 0
  | n + 1 => (newWalk (released n) (stopTime (released n))).1

/-- Every particle stops, and the released particles form the aggregate. -/
def alignedRelease : Prop :=
  (∀ n : ℕ, ∃ t, (released n).σ (newWalk (released n) t).2 = 0) ∧
  ∀ n : ℕ, ∃ A : Set (Fin 2 → ℤ), (released n).σ = A.indicator 1 ∧
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A (released n).used

/-- The lattice sites. -/
abbrev Z2 := Fin 2 → ℤ

/-- The four unit steps: 0 east, 1 north, 2 west, 3 south. -/
def step (d : Fin 4) : Z2 := (![![1, 0], ![0, 1], ![-1, 0], ![0, -1]] : Fin 4 → Z2) d

/-- A lattice site as a complex number. -/
def toC (x : Z2) : ℂ := ⟨x 0, x 1⟩

namespace FourSectors

/-- Some particle after the first one stops at `z`, and its last step was `step d`. -/
def FirstEntry (z : Z2) (d : Fin 4) : Prop := ∃ n : ℕ, 1 ≤ n ∧
  (newWalk (released n) (stopTime (released n))).2 = z ∧
  (newWalk (released n) (stopTime (released n) - 1)).2 = z - step d

/-- The angle of `z` in `(-π, π]`. -/
noncomputable def angle (z : Z2) : ℝ := Complex.arg (toC z)

/-- The angle `θ` is in the sector of the direction with margin `ε`. -/
def InSector (ε θ : ℝ) : Fin 4 → Prop :=
  ![|θ| < Real.pi / 2 - ε,
    Real.pi / 2 + ε < θ ∧ θ < 3 * Real.pi / 4 - ε,
    3 * Real.pi / 4 + ε < |θ|,
    -(3 * Real.pi / 4) + ε < θ ∧ θ < -(Real.pi / 2) - ε]

/-- The distance from the angle `θ` to the nearest of `±π/2`, `±3π/4`. -/
noncomputable def beta (θ : ℝ) : ℝ :=
  min (min |θ - Real.pi / 2| |θ + Real.pi / 2|) (min |θ - 3 * Real.pi / 4| |θ + 3 * Real.pi / 4|)

/-- Every site other than the origin has exactly one direction of first entry. -/
def FirstEntryUnique : Prop := ∀ z : Z2, z ≠ 0 → ∃! d : Fin 4, FirstEntry z d

/-- The four sectors: far from the origin, a site in the sector of `σ` is first entered by `step σ`. -/
def Theorem1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : Z2, R ≤ zdNorm z → ∀ σ : Fin 4, InSector ε (angle z) σ → FirstEntry z σ

/-- The angular error: a site in the open sector of `σ` that is not first entered by `step σ` has an angle close to a ray. -/
def RateTheorem : Prop :=
  ∃ C R : ℝ, ∀ z : Z2, R ≤ zdNorm z → ∀ σ : Fin 4, InSector 0 (angle z) σ → ¬ FirstEntry z σ →
    beta (angle z) ≤ C * Real.sqrt (Real.log (zdNorm z) / zdNorm z)

/-- The proportions of the four directions among the occupied sites other than the origin. -/
def LimitingProportions : Prop :=
  ∀ d : Fin 4, Filter.Tendsto
    (fun n : ℕ => (({z : Z2 | (released n).σ z = 1 ∧ z ≠ 0 ∧ FirstEntry z d}.ncard : ℝ)) / ((n : ℝ) - 1))
    Filter.atTop (nhds (![1 / 2, 1 / 8, 1 / 4, 1 / 8] d))

end FourSectors

end AlignedRotor
