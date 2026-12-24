-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The statements for §4 (rewards seen by a walk, l.527-759).  Each is a
`Prop`; none is proved here.  `B` is the height of the curve.
-/
import D4.PieceDefs

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- The joint law of the walk from `x0` and the field. -/
noncomputable def jointLaw (x0 : Z4) (P : Measure Ω) : Measure ((ℕ → Z4) × Ω) :=
  (Sandpile.walkLaw 4 x0).prod P

/-- The cube of side `ℓ` with index `q`. -/
def boxAt (ℓ : ℕ) (q : Z4) : Set Z4 := {x | ∀ i, (ℓ : ℤ) * q i ≤ x i ∧ x i < (ℓ : ℤ) * q i + ℓ}

/-- `ℓ = max(1, ⌈N e^{-k}⌉)` (l.579). -/
noncomputable def side (N : ℝ) (k : ℕ) : ℕ := max 1 ⌈N * Real.exp (-(k : ℝ))⌉₊

/-- `v = exp(2(s - k'))` (l.607). -/
noncomputable def clockv (k' s : ℝ) : ℝ := Real.exp (2 * (s - k'))

/-- `Z`, the oscillation in a cube and on the next interval (l.589-591). -/
noncomputable def oscZ (h : ℝ → Z4 → Ω → ℝ) (ℓ : ℕ) (q y : Z4) (k k' : ℝ) (ω : Ω) : ℝ≥0∞ :=
  (⨆ x ∈ boxAt ℓ q, ⨆ s ∈ Set.Icc 0 k', ENNReal.ofReal |h s x ω - h s y ω|) +
    ⨆ s ∈ Set.Icc k k', ENNReal.ofReal |h s y ω - h k y ω|

/-! ### Brownian barrier bounds (l.547-575) -/

/-- W01. The crude bound (l.553-554), then (l.551-563) the bound without the
logarithm.  `d ≥ 0`. -/
def W01_curveSurvival : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
  (∃ C : ℝ, ∀ (d : ℝ) (t : ℝ≥0), 0 ≤ d →
    P {ω | ∀ s ≤ t, B s ω ≤ d + 4 * Real.log (1 + s)} ≤
      ENNReal.ofReal (C * (d + 1 + Real.log (1 + t)) * (1 + (t : ℝ)) ^ (-(1 : ℝ) / 2)))

/-- W02. l.551-563. -/
def W02_curveSurvivalSharp : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
  ∃ C : ℝ, ∀ (d : ℝ) (t : ℝ≥0), 0 ≤ d →
    P {ω | ∀ s ≤ t, B s ω ≤ d + 4 * Real.log (1 + s)} ≤
      ENNReal.ofReal (C * (1 + d) * (1 + (t : ℝ)) ^ (-(1 : ℝ) / 2))

/-- W03. eq:curve (l.565-575): on `[s, t]`, starting `d` below the curve and
staying below it, the gap `r` at time `t` has density at most
`C(1+d)(1+r)(1+t-s)^{-3/2}`.  The constant does not depend on `n`, `B`. -/
def W03_curveDensity : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
  [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
  ∃ C : ℝ, ∀ (n B d : ℝ) (s t : ℝ≥0), (s : ℝ) + 1 ≤ t → (t : ℝ) ≤ n → 0 ≤ d →
    ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ ω in {ω | ∀ u ≤ t - s, curve n B s - d + W u ω ≤ curve n B (s + u)},
          g (curve n B t - (curve n B s - d + W (t - s) ω)) ∂P ≤
        ∫⁻ r in Set.Ioi 0,
          ENNReal.ofReal (C * (1 + d) * (1 + r) * (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2)) * g r

/-! ### Crossing in a cube (l.577-649) -/

/-- W04. The variance and covariance bounds behind eq:edge (l.612-629), for a
difference of a spatial and a time change.  `k' = min(k+1, n)`; on the last
interval `k = ⌊n⌋`. -/
def W04_edge : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ k : ℕ, (k : ℝ) ≤ Vsc χ N → ∀ q : Z4, ∀ x ∈ boxAt (side N k) q, ∀ x' ∈ boxAt (side N k) q,
  ∀ y ∈ boxAt (side N k) q,
    let k' := min ((k : ℝ) + 1) (Vsc χ N)
    ∀ s ∈ Set.Icc 0 k', ∀ s' ∈ Set.Icc 0 k',
      let Y : Ω → ℝ := fun ω => (h s x ω - h s y ω) - (h s' x' ω - h s' y ω)
      let δ := ‖toE x - toE x'‖ / side N k
      ∫ ω, Y ω ^ 2 ∂P ≤ C * (δ ^ 2 + |clockv k' s - clockv k' s'|) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) k, |∫ ω, Y ω * h r y ω ∂P| ≤ C * (δ + |clockv k' s - clockv k' s'|)

/-- W05. eq:jointosc (l.593-647), written without the change of measure. -/
def W05_jointosc : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ C0 : ℝ, ∃ C c : ℝ, ∃ p : ℕ, 0 < c ∧
  ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ B : ℝ, 0 ≤ B → ∀ k : ℕ, (k : ℝ) ≤ Vsc χ N → ∀ q : Z4, ∀ y ∈ boxAt (side N k) q, ∀ z : ℕ,
    let n := Vsc χ N
    let a := slope n
    let k' := min ((k : ℝ) + 1) n
    ∫⁻ ω in {ω | (∀ s ∈ Set.Icc (0 : ℝ) k, h s y ω - a * s ≤ curve n B s + z + 1) ∧
          |h k y ω - a * k - curve n B k| ≤ z + C0 ∧
          (z : ℝ≥0∞) ≤ oscZ h (side N k) q y k k' ω},
        ENNReal.ofReal (Real.exp (a * h k y ω - a ^ 2 * k / 2)) ∂P ≤
      ENNReal.ofReal (C * (1 + B + z) ^ p * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-c * (z : ℝ) ^ 2))

/-- W06. eq:cube (l.578-584, l.647-649). -/
def W06_cube : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∃ C : ℝ, ∃ p : ℕ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ B : ℝ, 1 ≤ B → ∀ k : ℕ, (k : ℝ) ≤ Vsc χ N → ∀ q : Z4,
    let n := Vsc χ N
    let a := slope n
    let k' := min ((k : ℝ) + 1) n
    P {ω | ∃ x ∈ boxAt (side N k) q, ∃ s ∈ Set.Icc (k : ℝ) k', curve n B s < h s x ω - a * s ∧
          ∀ u ∈ Set.Ico (0 : ℝ) k, h u x ω - a * u ≤ curve n B u} ≤
      ENNReal.ofReal (C * (1 + B) ^ p * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) *
        Real.exp (-a ^ 2 * k / 2 - a * curve n B k))

/-! ### The walk (l.650-688) -/

/-- W07. eq:curvecross and eq:walkmax (l.650-664). -/
def W07_walkmax : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T →
  ∃ C c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ x0 : Z4, ∀ B : ℝ, 1 ≤ B →
    let n := Vsc χ N
    jointLaw x0 P {p | ∃ i ≤ ⌊T * N ^ 2⌋₊, ∃ s ∈ Set.Icc 0 n,
        curve n B s < h s (p.1 i) p.2 - slope n * s} ≤ ENNReal.ofReal (C * Real.exp (-c * B)) ∧
    jointLaw x0 P {p | ∃ i ≤ ⌊T * N ^ 2⌋₊, B < h n (p.1 i) p.2 - mlat n} ≤
      ENNReal.ofReal (C * Real.exp (-c * B))

/-- W08. eq:return (l.666-682), for `1 ≤ k ≤ n - 2` only, written without the change
of measure; and the reason why the two end intervals do not matter when `b` is
large: the curve exceeds `b` only far from both ends. -/
def W08_return : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ B L : ℝ, 1 ≤ B → 0 ≤ L →
  (∃ C : ℝ, ∃ p : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    ∀ x : Z4, ∀ b : ℝ, B < b → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ Vsc χ N - 2 →
      let n := Vsc χ N
      let a := slope n
      ∫⁻ ω in {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ curve n B s) ∧ -L ≤ h n x ω - a * n ∧
            ∃ s ∈ Set.Icc (k : ℝ) (k + 1), b < h s x ω - a * s},
          ENNReal.ofReal (Real.exp (a * h n x ω - a ^ 2 * n / 2)) ∂P ≤
        ENNReal.ofReal (C * (1 + Real.log (1 + min (k : ℝ) (n - k))) ^ p /
          ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2)))) ∧
  ∀ n b : ℝ, B < b → ∀ s ∈ Set.Icc 0 n, b < curve n B s → Real.exp ((b - B) / 4) - 1 ≤ min s (n - s)

/-- W09. eq:walkcut (l.539-541, l.683-687). -/
def W09_walkcut : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T L : ℝ, 0 < T → 0 ≤ L →
  ∀ η : ℝ, 0 < η → ∃ b0 : ℝ, ∀ b : ℝ, b0 ≤ b → ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
  ∀ x0 : Z4,
    let n := Vsc χ N
    jointLaw x0 P {p | ∃ i ≤ ⌊T * N ^ 2⌋₊, mlat n - L ≤ h n (p.1 i) p.2 ∧
      ¬ Below n b h p.2 (p.1 i)} ≤ ENNReal.ofReal η

/-! ### The lower bound (lem:lower, l.690-759) -/

/-- L01. A good site is visited with probability bounded below (l.703-711). -/
def L01_hit : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x0 : Z4,
    let n := Vsc χ N
    ENNReal.ofReal c ≤ jointLaw x0 P {p | ∃ i ≤ ⌊T * N ^ 2⌋₊,
      Below n 1 h p.2 (p.1 i) ∧ mlat n + 1 / 2 ≤ h n (p.1 i) p.2}

/-- L02. The stopping rule (l.713-752).  It may depend on the whole field. -/
def L02_rule : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T : ℝ, 0 < T →
  ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ x0 : Z4,
  ∃ σ : Ω → (ℕ → Z4) → ℕ, Measurable (Function.uncurry σ) ∧
    (∀ ω, Sandpile.IsWalkStopping (σ ω)) ∧ (∀ ω X, σ ω X ≤ ⌊T * N ^ 2⌋₊) ∧
    ∫⁻ p, ENNReal.ofReal
      (max (mlat (Vsc χ N) - h (Vsc χ N) (p.1 (σ p.2 p.1)) p.2) 0 ^ 2) ∂jointLaw x0 P
      ≤ ENNReal.ofReal C

/-- L03. eq:moments (l.695-699, l.754-758). -/
def L03_moments : Prop := ∀ χ : 𝓢(ℝ, ℝ), Admissible χ → ∀ T C0 : ℝ, 0 < T → 0 < C0 →
  ∃ C : ℝ, ∀ᶠ N : ℝ in atTop,
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
    ∀ x : Z4, ‖toE x‖ ≤ C0 * N →
      MemLp (fun ω => Sval (YN χ N h Fl ω) ⌊T * N ^ 2⌋₊ x - mlat (Vsc χ N)) 2 P ∧
      ∫ ω, (Sval (YN χ N h Fl ω) ⌊T * N ^ 2⌋₊ x - mlat (Vsc χ N)) ^ 2 ∂P ≤ C) ∧
  |Sandpile.meanOdometer (massesLaw nuStar) ⌊T * N ^ 2⌋₊ - mlat (Vsc χ N)| ≤ C

end D4
