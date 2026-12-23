import FourSectors.Statements

/-!
The intermediate statements for the angular error `RateTheorem`, which is itself in `Statements`. Only definitions; the
proofs are in the other files.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-- Far from the origin and within distance `R` of a site without departures, the unit differences of the odometer are at
most `C R`. -/
def LocalGradient : Prop := ∃ C r₀ R₁ : ℝ, 0 < C ∧ 6 ≤ R₁ ∧ ∀ G : Agg, r₀ ≤ G.r → ∀ (a y : Z2) (R : ℝ), R₁ ≤ R →
  G.v a = 0 → zdNorm (y - a) ≤ R → 20 * R + 20 ≤ zdNorm y → ∀ d, |G.U (y + step d) - G.U y| ≤ C * R

/-- In an annulus the increments of the odometer are those of the radial profile up to `O(1 + |x - y| log r)`, and its values
up to `O(1 + ((r - |x|)⁺ + log r) log r)`. -/
def FineGradient : Prop := ∃ C r₀ : ℝ, 0 < C ∧ ∀ G : Agg, r₀ ≤ G.r →
  (∀ x y : Z2, G.r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * G.r → G.r / 3 ≤ zdNorm y → zdNorm y ≤ 2 * G.r →
    |G.U x - G.U y - (prof G.r (zdNorm x) - prof G.r (zdNorm y))| ≤ C * (1 + zdNorm (x - y) * Real.log G.r)) ∧
  (∀ x : Z2, G.r / 3 ≤ zdNorm x → zdNorm x ≤ 2 * G.r →
    |G.U x - prof G.r (zdNorm x)| ≤ C * (1 + (max (G.r - zdNorm x) 0 + Real.log G.r) * Real.log G.r))

/-! ### Currents and the dual function. `k` turns the axes: `e₁ = step k`, `e₂ = step (k+1)`. -/

def axis (k : Fin 4) (i : Fin 2) : Z2 := ![step k, step (k + 1)] i

def zdot (x y : Z2) : ℤ := x 0 * y 0 + x 1 * y 1

/-- Net current from `x` to `x + step d`. -/
noncomputable def netJ (G : Agg) (d : Fin 4) (x : Z2) : ℤ := dep d (G.v x) - dep (d + 2) (G.v (x + step d))

noncomputable def charge (G : Agg) (x : Z2) : ℤ :=
  G.A.indicator (fun _ => (1 : ℤ)) x - 1 - (if x = 0 then (G.n : ℤ) else 0)

noncomputable def psiAt (G : Agg) (k : Fin 4) (j : Fin 2) (x : Z2) : ℤ :=
  ![zdot x (axis k 1) + netJ G (k + 1) x, - zdot x (axis k 0) - netJ G k x] j

/-- The word `l` lists the unit steps of `v` in the chosen order (`0` is `e₁`, `1` is `e₂`). -/
noncomputable def PsiSum (G : Agg) (k : Fin 4) : List (Fin 2) → Z2 → ℤ
  | [], _ => 0
  | j :: l, x => psiAt G k j x + PsiSum G k l (x - axis k j)

def partialD (k : Fin 4) (i : Fin 2) (f : Z2 → ℤ) (x : Z2) : ℤ :=
  ![f (x - axis k 1) - f x, f x - f (x - axis k 0)] i

def Prefixes (G : Agg) (k : Fin 4) (l : List (Fin 2)) (x : Z2) : Prop :=
  ∀ m < l.length, x - ((l.take m).map (axis k)).sum ∈ G.A ∧ x - ((l.take m).map (axis k)).sum ≠ 0

/-- The sign of the differences of `PsiSum` across the boundary of `Dset`. -/
def SignLemma : Prop := ∀ (G : Agg) (k : Fin 4) (l : List (Fin 2)) (i : Fin 2) (x : Z2),
  (x ∈ Dset G ((l.map (axis k)).sum) → x + axis k i ∉ Dset G ((l.map (axis k)).sum) → Prefixes G k l x →
      0 ≤ partialD k i (PsiSum G k l) x) ∧
  (x ∉ Dset G ((l.map (axis k)).sum) → x + axis k i ∈ Dset G ((l.map (axis k)).sum) →
      partialD k i (PsiSum G k l) x ≤ 0)

/-! ### Closed walks of dual edges. A dual edge `(p, δ)` goes from the label `p` to `p + step (k+δ)`. -/

/-- The four primal corners around the dual vertex with label `p` are `p + corner k δ`. -/
def corner (k : Fin 4) : Fin 4 → Z2 := ![step k, step k + step (k + 1), step (k + 1), 0]

/-- The dual edge separates `C` (on its right) from the complement. -/
def IsSep (k : Fin 4) (C : Finset Z2) (f : Z2 × Fin 4) : Prop :=
  f.1 + corner k f.2 ∈ C ∧ f.1 + corner k (f.2 + 1) ∉ C

def Connected4 (C : Finset Z2) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Relation.ReflTransGen (fun a b => b ∈ C ∧ ∃ d, b = a + step d) x y

/-- A finite connected set has a closed walk of separating dual edges through its two extreme outward edges. -/
def CycleLemma : Prop := ∀ (k : Fin 4) (C : Finset Z2), Connected4 C →
  ∀ (t : Z2 →+ ℝ) (p : Fin 4), p = k ∨ p = k + 1 → 0 < t (step p) →
  ∀ xmax ∈ C, ∀ xmin ∈ C, (∀ y ∈ C, t xmin ≤ t y ∧ t y ≤ t xmax) →
  ∃ (n : ℕ) (w : ℕ → Z2 × Fin 4), 0 < n ∧ (∀ i, w (i + n) = w i) ∧ (∀ i, IsSep k C (w i)) ∧
    (∀ i, (w (i + 1)).1 = (w i).1 + step (k + (w i).2)) ∧
    (∃ i, (w i).1 + corner k (w i).2 = xmax ∧ (w i).1 + corner k ((w i).2 + 1) = xmax + step p) ∧
    (∃ i, (w i).1 + corner k (w i).2 = xmin ∧ (w i).1 + corner k ((w i).2 + 1) = xmin - step p)

/-! ### The comparison of visits with a rate -/

/-- The comparison of visits along `v` with a rate: a violation at a site `x` with `|x| ≥ r / 2` forces `x` to be almost
orthogonal to `v`, or to point away from it. -/
def DirectionRateAt (v : Z2) : Prop := ∃ C r₀ : ℝ, 0 < C ∧ ∀ G : Agg, r₀ ≤ G.r → ∀ x : Z2,
  G.r / 2 ≤ zdNorm x → x ∈ Dset G v →
    Inner.inner ℝ (toC x) (toC v) / zdNorm x ≤ C * Real.sqrt (Real.log G.r / G.r)

/-- The coordinate of `x` along `v`. -/
noncomputable def along (v x : Z2) : ℝ := (zdot x v : ℝ) / zdNorm v

/-- The coordinate of `x` across `v`: `det(v, x) / |v|`. -/
noncomputable def across (v x : Z2) : ℝ := ((v 0 * x 1 - v 1 * x 0 : ℤ) : ℝ) / zdNorm v

/-- Given the comparison with a rate for all shorter vectors, a violation too far in the direction of `v` gives a connected
set of violations that crosses a slab, with an order of the unit steps of `v` for which the partial shifts stay in the
aggregate. -/
def CrossingPortion : Prop := ∀ (k : Fin 4) (a b : ℕ), 1 ≤ a + b →
  (∀ a' b' : ℕ, a' ≤ a → b' ≤ b → a' + b' < a + b → 1 ≤ a' + b' →
    DirectionRateAt ((a' : ℤ) • axis k 0 + (b' : ℤ) • axis k 1)) →
  ∀ v : Z2, v = (a : ℤ) • axis k 0 + (b : ℤ) • axis k 1 →
  ∃ lam C₁ r₀ : ℝ, 0 < C₁ ∧ ∀ G : Agg, r₀ ≤ G.r → ∀ x₀ ∈ Dset G v, G.r / 2 ≤ zdNorm x₀ →
    lam * Real.sqrt (G.r * Real.log G.r) ≤ along v x₀ →
    ∀ T : ℝ, T = Real.sqrt (along v x₀ * Real.sqrt (G.r * Real.log G.r)) →
    ∃ (C : Finset Z2) (sig : ℝ) (l : List (Fin 2)), (sig = 1 ∨ sig = -1) ∧ l.count 0 = a ∧ l.count 1 = b ∧
      (↑C : Set Z2) ⊆ Dset G v ∧ Connected4 C ∧
      (∀ x ∈ C, T ≤ along v x ∧ along v x ≤ 4 * T ∧ -(C₁ * Real.log G.r) ≤ G.r - zdNorm x ∧
        G.r - zdNorm x ≤ C₁ * G.r * Real.log G.r / T ∧ G.r / 2 ≤ sig * across v x ∧ Prefixes G k l x) ∧
      (∃ x ∈ C, 4 * T - 1 ≤ along v x) ∧ (∃ x ∈ C, along v x ≤ T + 1) ∧
      (∀ x ∈ C, ∀ d, x + step d ∉ C → T ≤ along v (x + step d) → along v (x + step d) ≤ 4 * T →
        x + step d ∉ Dset G v)

/-- The comparison with a rate, for every nonzero vector. -/
def DirectionRate : Prop := ∀ v : Z2, v ≠ 0 → DirectionRateAt v

end AlignedRotor.FourSectors
