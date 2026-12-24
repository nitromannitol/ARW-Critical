/-
The objects of the proof of `localization.tex` (SHA256 3d5cf250b5cdba45) for activated random
walk. Definitions only.

A measure on states of a finite network is a positive linear functional `μ : (Conf V → ℝ) → ℝ`,
as in the library on monotonicity; `μ 1` is its mass.
-/
import Localization.Statements
import ArwMonotonicity.Avoid

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwLocalization

variable (d : ℕ) (lam : ℝ) (V : Finset (Site d))

/-- Functionals on the states of the box network. -/
abbrev Fn := (Conf V → ℝ) → ℝ

/-- The network of `V`: jumps to each of the `2d` neighbours, outside `V` to the sink. -/
noncomputable abbrev net : Data V := grid d lam V

/-- `μ` of l.450 and l.541: the law of the final state from independent Poisson active counts
with means `q`. -/
noncomputable def muP (q : V → ℝ≥0) : Fn d V := fun g =>
  ∫ h, stab (net d lam V) Finset.univ g (fun i => some (h i))
    ∂Measure.pi (fun i => poissonMeasure (q i))

/-- `A_i μ` (l.455): add one active particle at `i` and stabilize. -/
noncomputable def addOp (i : V) (μ : Fn d V) : Fn d V := fun g =>
  μ (fun η => stab (net d lam V) Finset.univ g (addParticle η i))

/-- One more active particle at every site of `D`. -/
def addOn (D : Finset (Site d)) (η : Conf V) : Conf V := fun i =>
  if (i : Site d) ∈ D then arrive (η i) else η i

/-- `T_D μ` (l.541): add a particle at every site of `D` and stabilize. -/
noncomputable def addAll (D : Finset (Site d)) (μ : Fn d V) : Fn d V := fun g =>
  μ (fun η => stab (net d lam V) Finset.univ g (addOn d V D η))

/-- `‖Q_i μ‖` (l.474), the mass of the projection. -/
noncomputable def qMass (i : V) (μ : Fn d V) : ℝ :=
  μ (proj (net d lam V) Finset.univ ∅ i (fun _ => 1))

/-- `M_i μ = μ - s Q_i μ` (l.474). -/
noncomputable def mOp (i : V) (μ : Fn d V) : Fn d V := keep (net d lam V) Finset.univ i μ

/-- The indicator of a sleeper at `x`. -/
noncomputable def occAt (x : V) : Conf V → ℝ := fun η => if η x = none then 1 else 0

/-- `N_D` (l.546): the number of sleepers in `D`. -/
noncomputable def occIn (D : Finset (Site d)) : Conf V → ℝ := fun η =>
  ((Finset.univ.filter fun x : V => (x : Site d) ∈ D ∧ η x = none).card : ℝ)

/-- `s = λ / (1 + λ)`. -/
noncomputable def sP : ℝ := lam / (1 + lam)

/-- `e:visits` (l.514) cut at time `n`: the weighted killed walk from `i`. -/
noncomputable def walkH (x : V) : ℕ → Site d → Fn d V → ℝ
  | 0, _, _ => 0
  | n + 1, i, μ =>
    if h : i ∈ V then
      (if i = (x : Site d) then mOp d lam V ⟨i, h⟩ μ (fun _ => 1) else 0)
        + (∑ e : Fin d × Bool, walkH x n (nbr i e) (mOp d lam V ⟨i, h⟩ μ)) / (2 * d)
    else 0

/-- `e:loss` (l.509) cut at time `n`. -/
noncomputable def walkD (x : V) : ℕ → Site d → Fn d V → ℝ
  | 0, _, _ => 0
  | n + 1, i, μ =>
    if h : i ∈ V then
      (if i = (x : Site d) then sP lam * qMass d lam V ⟨i, h⟩ μ else 0)
        + (∑ e : Fin d × Bool, walkD x n (nbr i e) (mOp d lam V ⟨i, h⟩ μ)) / (2 * d)
    else 0

/-- `H_i(x, μ)`: the expected number of jumps from `x` after a particle is added at `i`. -/
noncomputable def hJumps (i x : V) (μ : Fn d V) : ℝ := ⨆ n, walkH d lam V x n (i : Site d) μ

/-- `G_V(i, j)`: the expected number of visits to `j` of the walk from `i` killed outside `V`. -/
noncomputable def green (i j : V) : ℝ := ∑' n : ℕ, ((net d lam V).P ^ n) i j

/-- The cube of side `r` with lower corner `z`. -/
def cubeAt (z : Site d) (r : ℕ) : Finset (Site d) := ArwDensity.shift d z (cube d r)

/-- The sites within distance `L` of `z` in every coordinate. -/
def ballAt (z : Site d) (L : ℕ) : Finset (Site d) := ArwDensity.shift d z (box d L)

/-- Probability that the simple walk from `x` visits `j` within `n` steps. -/
noncomputable def hitP (j : Site d) : ℕ → Site d → ℝ
  | 0, x => if x = j then 1 else 0
  | n + 1, x => if x = j then 1 else (∑ e : Fin d × Bool, hitP j n (nbr x e)) / (2 * d)

/-- Independent Poisson counts with means depending on the site, and the instructions. -/
noncomputable def stackP (q : Site d → ℝ≥0) : Measure (Stacks d) :=
  (Measure.infinitePi fun x : Site d => poissonMeasure (q x)).prod
    (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)

/-- `u_V(x)` as a real number. -/
noncomputable def uV (W : Finset (Site d)) (ω : Stacks d) (x : Site d) : ℝ :=
  ((ArwSpread.jumpsV d W ω x).toNat : ℝ)

end ArwLocalization
