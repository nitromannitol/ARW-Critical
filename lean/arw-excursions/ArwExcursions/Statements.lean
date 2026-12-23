/-
The radial gap of point-source activated random walk: statements. DEFINITIONS AND `Prop`s ONLY.
Text: excursions.tex (frozen copy, sha256 1ed0a1e00d10); "l." is its line number.
Built over `ArwDensity` (instructions, odometer, `rhoC`) and the shared point-source definitions of `ArwPoint`.
-/
import PointSource
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal

namespace ArwExcursions

variable (d : ℕ) (lam : ℝ)

/-! ### The point source (l.41-49)

`ArwPoint.instrMeasure`, `ArwPoint.source` and `ArwPoint.visited` (the set `A` of l.125-126). The continuous-time
system is not formalised: the text takes its set of visited sites to be the support of the odometer, and so does
this. -/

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

/-! ### The shell (l.146-149) -/

/-- `S(m, t)`. -/
def shell (m t : ℝ) : Set (Site d) :=
  {x | x ≠ 0 ∧ m - t * bRate d lam (‖toE d x‖⁻¹ • toE d x) ≤ ‖toE d x‖ ∧ ‖toE d x‖ ≤ m}

/-! ### Intermediate claims: the run, least action, the rate -/

/-- A run whose next site is chosen by a state: `pick a` is the site toppled in the state `a` (`none`: the run
has stopped) and `next a i` is the state after the instruction `i`. The result is the state and the number of
instructions used at each site. -/
def runState {α : Type} (pick : α → Option (Site d)) (next : α → Instr d → α) (a0 : α)
    (ins : Site d → ℕ → Instr d) : ℕ → α × (Site d → ℕ)
  | 0 => (a0, fun _ => 0)
  | k + 1 =>
    let s := runState pick next a0 ins k
    match pick s.1 with
    | none => s
    | some x => (next s.1 (ins x (s.2 x)), Function.update s.2 x (s.2 x + 1))

/-- The mean of `Φ` after one step from the state `a` with a fresh instruction. -/
noncomputable def stepMean {α : Type} (pick : α → Option (Site d)) (next : α → Instr d → α) (Φ : α → ENNReal)
    (a : α) : ENNReal :=
  match pick a with
  | none => Φ a
  | some _ => ∫⁻ i, Φ (next a i) ∂instrLaw d lam

/-- Independence of the next unused instruction under an adapted choice of the site (l.116-119, 158-166), and
measurability of every function of the state after `k` steps. -/
def RunStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ (α : Type) (pick : α → Option (Site d)) (next : α → Instr d → α)
    (a0 : α) (Φ : α → ENNReal) (k : ℕ),
    Measurable (fun ins => Φ (runState d pick next a0 ins k).1) ∧
    ∫⁻ ins, Φ (runState d pick next a0 ins (k + 1)).1 ∂instrMeasure d lam
      = ∫⁻ ins, stepMean d lam pick next Φ (runState d pick next a0 ins k).1 ∂instrMeasure d lam

/-- The run and the lists of topplings (l.116-126), for every state type. `conf a` is the configuration that
belongs to the state `a`. If the run starts from the active particles `eta0`, topples only sites with an active
particle and changes the configuration by the instruction it uses, then the sites of its first `k` steps form a
legal list `l`: the configuration and the numbers of instructions used are those of `runList` after `l`, and `l`
has `k` entries as long as the run has not stopped. If moreover the run stops only when no particle is active, then
no particle is active after `l` once it has stopped. -/
def RunLinkStatement : Prop :=
  ∀ (d : ℕ) (α : Type) (pick : α → Option (Site d)) (next : α → Instr d → α) (a0 : α)
    (conf : α → Site d → Option ℕ) (eta0 : Site d → ℕ),
    conf a0 = (fun x => some (eta0 x)) →
    (∀ a x, pick a = some x → 0 < actives (conf a x)) →
    (∀ a x i, pick a = some x → conf (next a i) = useInstr d x i (conf a)) →
    ∀ (ins : Site d → ℕ → Instr d) (k : ℕ), ∃ l : List (Site d),
      l.length ≤ k ∧ (pick (runState d pick next a0 ins k).1 ≠ none → l.length = k) ∧
      (∀ V : Finset (Site d), (∀ x ∈ l, x ∈ V) → Legal d V (eta0, ins) l) ∧
      runList d (eta0, ins) l
        = (conf (runState d pick next a0 ins k).1, (runState d pick next a0 ins k).2) ∧
      ((∀ a, pick a = none → ∀ x, actives (conf a x) = 0) → pick (runState d pick next a0 ins k).1 = none →
        ∀ x, actives ((runList d (eta0, ins) l).1 x) = 0)

/-- Least action on `ℤ^d` (l.121-126; the text cites Rolla, lemmas 2.1 and 2.4): a legal list after which no site
has an active particle contains every site as often as the odometer says. -/
def LeastActionStatement : Prop :=
  ∀ (d : ℕ) (ω : Stacks d) (V : Finset (Site d)) (l : List (Site d)), Legal d V ω l →
    (∀ x, actives ((runList d ω l).1 x) = 0) → ∀ x, odometer d ω x = l.count x

/-- The rate on the unit sphere (l.51-59): `a(u)` is positive, bounded and satisfies the defining inequality,
and `b` is integrable on the sphere, so that `bBar` is an average. -/
def RateRootStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (∃ amax : ℝ, ∀ u : E d, ‖u‖ = 1 →
      0 < rateRoot d lam u ∧ rateRoot d lam u ≤ amax ∧
        1 + lam ≤ (∑ i, Real.cosh (rateRoot d lam u * u i)) / d) ∧
    Integrable (fun u : Metric.sphere (0 : E d) 1 => bRate d lam u) (volume : Measure (E d)).toSphere

/-- What the geometry uses of the rate besides `RateRootStatement` (l.51-59): `b` is Lipschitz on the unit sphere,
and its value at each coordinate vector is `b_*`. -/
def RateLipschitzStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (∃ K : ℝ, ∀ u v : E d, ‖u‖ = 1 → ‖v‖ = 1 → |bRate d lam u - bRate d lam v| ≤ K * ‖u - v‖) ∧
    ∀ i : Fin d, bRate d lam (EuclideanSpace.single i (1 : ℝ)) = bStar d lam

/-! ### The statements -/

/-- Finitely many particles stabilise (l.119-121; the text cites Rolla, section 11.2). Also carries the mass
count of l.202: the `n` sleepers occupy distinct visited sites. -/
def StabilizesStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∀ n : ℕ,
    ∀ᵐ ins ∂instrMeasure d lam,
      (visited d n ins).Finite ∧ (∀ x, odometer d (source d n ins) x ≠ ⊤) ∧ n ≤ (visited d n ins).ncard

/-- Lemma `shell` (l.151-156). `A.Finite` is part of the event: the text's `R ≤ m` includes it. More than the
text: every real `m` (for `m ≤ 0` the shell is empty) and `d = 1`. -/
def ShellStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → ∃ c0 : ℝ, 0 < c0 ∧
    ∀ (n : ℕ) (m t : ℝ), 0 ≤ t → ∀ k : ℕ,
      instrMeasure d lam
          {ins | (visited d n ins).Finite ∧ outRad d (visited d n ins) ≤ m ∧
            k ≤ (visited d n ins ∩ shell d lam m t).ncard}
        ≤ ENNReal.ofReal (Real.exp (-c0 * k * Real.exp (-t)))

/-- The deterministic part of the proof (l.208-249): few sites of `A` in the shell give the two bounds, with
`m` in place of `R`. -/
def GeometryStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam → ∃ (C : ℝ) (m0 : ℕ), ∀ m : ℕ, m0 ≤ m → ∀ A : Set (Site d),
    A.Finite → outRad d A ≤ m →
    ((A ∩ shell d lam m ((d - 1) * Real.log m - (d + 4) * Real.log (Real.log m))).ncard : ℝ)
      < (m : ℝ) ^ (d - 1) * (Real.log m) ^ (-(d : ℝ) - 1) →
    (filled d A).Finite ∧
    (d - 1) * bStar d lam * Real.log m - C * Real.log (Real.log m) ≤ m - inRad d (filled d A) ∧
    (d - 1) * bBar d lam * Real.log m - C * Real.log (Real.log m) ≤ m - volRad d (filled d A)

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

/-- Theorem `main` (l.61-69). The bound is on the outer measure of the bad set, so no measurability is claimed
and none is needed. The first two conjuncts keep `r` from being read through a division by zero. -/
def PointSourceGapStatement : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∃ (C : ℝ) (n0 : ℕ), ∀ n : ℕ, n0 ≤ n →
      instrMeasure d lam {ins | ¬ Good d lam C n ins}
        ≤ ENNReal.ofReal (Real.exp (-c * (Real.log n) ^ 3))

end ArwExcursions
