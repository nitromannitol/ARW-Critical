/-
The intermediate statements of the proofs. Only definitions and `def ... : Prop`.
-/
module

public import DimRed.Later.Statements

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

/-! ### Shared pieces -/

/-- The fold at the centre: the inward neighbour of a site with `x i = 1` is the site itself for
an even side and the outward neighbour for an odd side. -/
def FoldNeighbor : Prop :=
  ∀ (d N : ℕ) (c : ℤ) (t : ℕ) (x : Site d) (i : Fin d), x i = 1 →
    odo d N (fun _ => c) t (x - unit i)
      = odo d N (fun _ => c) t (if Even N then x else x + unit i)

/-- Counts do not increase outwards, both parities, constant data. -/
def AxisAntitone : Prop :=
  ∀ (d N : ℕ) (c : ℤ) (t : ℕ) (x : Site d) (i : Fin d), 1 ≤ x i →
    odo d N (fun _ => c) t (x + unit i) ≤ odo d N (fun _ => c) t x

/-- Theorem 1.1 of the paper for any central coordinate and every time. -/
def CentralAll : Prop :=
  ∀ (d N t : ℕ), 1 ≤ d → 1 ≤ N → ∀ (x : Site (d + 1)) (j : Fin (d + 1)), Folded N x → x j = 1 →
    odoUnif (d + 1) N t x = odoUnif d N t (fun i => x (j.succAbove i))

/-- The neighbour sum of a real function. -/
def nbrSumR (g : Site d → ℝ) (x : Site d) : ℝ := ∑ i : Fin d, (g (x + unit i) + g (x - unit i))

/-- The discrete minimum principle on a finite set. -/
def MinPrinciple : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (V : Finset (Site d)) (g : Site d → ℝ),
    (∀ x ∈ V, nbrSumR g x ≤ 2 * (d : ℝ) * g x) →
    (∀ x ∈ V, ∀ i : Fin d,
      (x + unit i ∉ V → 0 ≤ g (x + unit i)) ∧ (x - unit i ∉ V → 0 ≤ g (x - unit i))) →
    ∀ x ∈ V, 0 ≤ g x

/-! ### Self-similarity -/

/-- Before time `τ_j`, the count at `a` exceeds the count one round later at `a + e_i` by at most
`a_i - 1`. -/
def LagInequality : Prop :=
  ∀ d k j : ℕ, 1 ≤ j → ∀ s : ℕ, (s : ℕ∞) < tau d j k →
    ∀ a : Site d, (∀ i, 1 ≤ a i ∧ a i ≤ (j : ℤ)) → ∀ i : Fin d,
      odo d (2 * j) (chips d k) s a - odo d (2 * j) (chips d k) (s + 1) (a + unit i) ≤ a i - 1

/-- The comparison of the two processes, restricted to the block. -/
def UpperComparison : Prop :=
  ∀ d k N j : ℕ, 1 ≤ j → j < sideHalf N → ∀ t : ℕ, (t : ℕ∞) ≤ tau d j k →
    ∀ x : Site d, Folded N x → (∀ i, (sideHalf N : ℤ) - (j : ℤ) < x i) →
      odo d N (chips d k) t x
        ≤ odo d (2 * j) (chips d k) t (fun i => x i - ((sideHalf N : ℤ) - (j : ℤ)))

/-- The self-similarity of the counts up to time `τ_j`. -/
def LowerComparison : Prop :=
  ∀ d k N j : ℕ, 1 ≤ j → j < sideHalf N → ∀ t : ℕ,
    ∀ x : Site d, Folded N x → (∀ i, (sideHalf N : ℤ) - (j : ℤ) < x i) →
      odo d (2 * j) (chips d k) t (fun i => x i - ((sideHalf N : ℤ) - (j : ℤ)))
        ≤ odo d N (chips d k) t x

/-- The process of side `2 j`, continued after `τ_j` by one firing per round. -/
noncomputable def contP (d j k t : ℕ) (a : Site d) : ℤ :=
  if (t : ℕ∞) ≤ tau d j k then odo d (2 * j) (chips d k) t a
  else odo d (2 * j) (chips d k) (tau d j k).toNat a + ((t - (tau d j k).toNat : ℕ) : ℤ)

/-- The delay `π(x)`, with `h = M - j`. -/
def projSite (h : ℤ) (x : Site d) : Site d := fun i => max 1 (x i - h)

/-- The sum over the coordinates of `(h + 1 - x_i)_+`. -/
def projDelay (h : ℤ) (x : Site d) : ℕ := ∑ i : Fin d, (h + 1 - x i).toNat

/-- `V ≤ W` at every time and every folded site. -/
def WeightedUpper : Prop :=
  ∀ d k N j : ℕ, 1 ≤ j → j < sideHalf N → ∀ t : ℕ, ∀ x : Site d, Folded N x →
    odo d N (chips d k) t x
      ≤ contP d j k (t + projDelay ((sideHalf N : ℤ) - j) x) (projSite ((sideHalf N : ℤ) - j) x)

/-! ### Bounded data -/

/-- Reflection in one coordinate. -/
def ReflectInvariant : Prop :=
  ∀ (d N : ℕ) (s₀ : Site d → ℤ) (i : Fin d),
    (∀ p : Site d, s₀ (Function.update p i (loCoord N + hiCoord N - p i)) = s₀ p) →
    ∀ (t : ℕ) (p : Site d),
      odo d N s₀ t (Function.update p i (loCoord N + hiCoord N - p i)) = odo d N s₀ t p

/-- The parallel dynamics stop, and the final heights are between `0` and `3`. -/
def CornerStabilizes : Prop :=
  ∀ L b : ℕ, 2 ≤ L → ∃ T : ℕ,
    (∀ t : ℕ, T ≤ t → odo 2 (2 * L - 1) (cornerData b) t = odo 2 (2 * L - 1) (cornerData b) T) ∧
    ∀ p : Site 2, inCube 2 (2 * L - 1) p →
      0 ≤ sandp 2 (2 * L - 1) (cornerData b) T p ∧ sandp 2 (2 * L - 1) (cornerData b) T p ≤ 3

/-- The barrier `F`, in centred coordinates; it is `0` at the origin. -/
noncomputable def barF (L : ℕ) (z : Site 2) : ℝ :=
  (((z 0) ^ 2 - (z 1) ^ 2 : ℤ) : ℝ) *
    Real.log ((L : ℝ) / Real.sqrt (((z 0) ^ 2 + (z 1) ^ 2 : ℤ) : ℝ))

/-- The discrete Laplacian of the barrier is at least `-16` on `|z₂| < z₁`. -/
def BarrierLap : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ z : Site 2, |z 1| < z 0 → -16 ≤ nbrSumR (barF L) z - 4 * barF L z

/-- The bound away from the one site next to the centre. -/
def BarrierFar : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∀ z : Site 2, |z 1| < z 0 → 2 ≤ z 0 → -16 ≤ nbrSumR (barF L) z - 4 * barF L z

/-! ### Terminal reduction near a face -/

/-- The one-dimensional profile is an upper bound in every dimension. -/
def UpperBarrier : Prop :=
  ∀ (n N t : ℕ) (x : Site (n + 1)), Folded N x →
    odoUnif (n + 1) N t x ≤ tri (sideHalf N) - tri (x 0 - 1)

/-- The difference of the odometer between a folded site and its outward neighbour in direction
`i` is at most `x_i`. -/
def EdgeBound : Prop :=
  ∀ (d N t : ℕ) (x : Site d) (i : Fin d), Folded N x →
    odoUnif d N t x - odoUnif d N t (x + unit i) ≤ x i

/-- If every distance to the exterior is at least `s`, the terminal odometer of the constant `2 d`
is at least `s² / (2 d)`. -/
def SquareLower : Prop :=
  ∀ d N : ℕ, 1 ≤ d → ∀ x : Site d, Folded N x → ∀ s : ℤ, 0 ≤ s →
    (∀ i, s ≤ extDist N x i) →
    (s : ℝ) ^ 2 / (2 * (d : ℝ)) ≤ (termOdo d N (fun _ => 2 * (d : ℤ)) x : ℝ)

/-- The tilted maximum lemma. `j` is the tilted coordinate. -/
def TiltLemma : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (K : ℕ) (D : Site d → ℤ),
    (∀ a : Site d, (∀ i, 0 < a i) → ∑ i, a i < (K : ℤ) → 2 * (d : ℤ) * D a ≤ nbrSum D a) →
    (∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (K : ℤ) → (∃ i, a i = 0) → D a = 0) →
    ∀ α : ℝ, 0 < α → α ≤ 1 / 2 → ∀ j : Fin d, ∀ k : ℕ, k ≤ K →
    ∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i = (k : ℤ) → 0 < (D a : ℝ) - α * (a j : ℝ) →
    ∃ a' : Site d, (∀ i, 0 ≤ a' i) ∧ ∑ i, a' i = (K : ℤ) ∧
      α / (d : ℝ) * (((K : ℝ) - k) * ((K : ℝ) - k + 1)) ≤ (D a' : ℝ) - α * (a' j : ℝ)

/-- The second difference of the tilted maximum, at a positive maximum `a` of the diagonal `k`.
`P` and `Q` are any bounds on the two neighbouring diagonals. -/
def TiltStep : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (K : ℕ) (D : Site d → ℤ),
    (∀ a : Site d, (∀ i, 0 < a i) → ∑ i, a i < (K : ℤ) → 2 * (d : ℤ) * D a ≤ nbrSum D a) →
    (∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (K : ℤ) → (∃ i, a i = 0) → D a = 0) →
    ∀ α : ℝ, 0 < α → α ≤ 1 / 2 → ∀ j : Fin d, ∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i < (K : ℤ) →
    (∀ b : Site d, (∀ i, 0 ≤ b i) → ∑ i, b i = ∑ i, a i →
      (D b : ℝ) - α * (b j : ℝ) ≤ (D a : ℝ) - α * (a j : ℝ)) →
    0 < (D a : ℝ) - α * (a j : ℝ) → ∀ P Q : ℝ,
    (∀ b : Site d, (∀ i, 0 ≤ b i) → ∑ i, b i = ∑ i, a i + 1 → (D b : ℝ) - α * (b j : ℝ) ≤ P) →
    (∀ b : Site d, (∀ i, 0 ≤ b i) → ∑ i, b i = ∑ i, a i - 1 → (D b : ℝ) - α * (b j : ℝ) ≤ Q) →
    2 * α ≤ (d : ℝ) * (P - 2 * ((D a : ℝ) - α * (a j : ℝ)) + Q)

/-! Coordinates near the face: `a 0 = s = M + 1 - x 0` and `a i = x i - 1` for `i ≠ 0`. -/

/-- The site with coordinates `a` near the face. -/
def cornerPoint (M : ℕ) {n : ℕ} (a : Site (n + 1)) : Site (n + 1) :=
  fun i => if i = 0 then (M : ℤ) + 1 - a 0 else a i + 1

/-- The difference `D = P - U`, in the coordinates `a`. -/
noncomputable def cornerDiff (n N : ℕ) (a : Site (n + 1)) : ℤ :=
  tri (sideHalf N) - tri ((sideHalf N : ℤ) - a 0)
    - termOdo (n + 1) N (fun _ => 2 * ((n + 1 : ℕ) : ℤ)) (cornerPoint (sideHalf N) a)

/-- Subharmonic in the open simplex of size `K`. -/
def SubharmOn (K : ℕ) (D : Site d → ℤ) : Prop :=
  ∀ a : Site d, (∀ i, 0 < a i) → ∑ i, a i < (K : ℤ) → 2 * (d : ℤ) * D a ≤ nbrSum D a

/-- Zero on the faces of the simplex of size `K`. -/
def FaceZeroOn (K : ℕ) (D : Site d → ℤ) : Prop :=
  ∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (K : ℤ) → (∃ i, a i = 0) → D a = 0

/-- What is known about `D`, once it vanishes on the faces. -/
def CornerDiffFacts : Prop :=
  ∀ n N K : ℕ, 1 ≤ n → K ≤ sideHalf N → FaceZeroOn K (cornerDiff n N) →
    SubharmOn K (cornerDiff n N) ∧
    (∀ a : Site (n + 1), (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (K : ℤ) → 0 ≤ cornerDiff n N a) ∧
    (∀ a : Site (n + 1), (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (K : ℤ) → ∀ i : Fin (n + 1), i ≠ 0 →
      cornerDiff n N a ≤ tri (a i)) ∧
    (n = 1 → ∀ a : Site (n + 1), (∀ i, 0 ≤ a i) → ∑ i, a i = (sideHalf N : ℤ) →
      (cornerDiff n N a : ℝ)
        ≤ (tri (sideHalf N) - tri ((sideHalf N : ℤ) - a 0) : ℤ) - ((a 0 : ℤ) : ℝ) ^ 2 / 4)

/-- The case `d = 2`, for any integer function with these properties. -/
def TiltHalfTwo : Prop :=
  ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ D : Site 2 → ℤ, SubharmOn K D → FaceZeroOn K D →
    (∀ s : ℤ, 0 ≤ s → s ≤ (K : ℤ) → D ![s, (K : ℤ) - s] ≤ tri ((K : ℤ) - s) ∧
      (D ![s, (K : ℤ) - s] : ℝ)
        ≤ (tri (K : ℤ) - tri ((K : ℤ) - s) : ℤ) - (s : ℝ) ^ 2 / 4) →
    ∀ a : Site 2, (∀ i, 0 ≤ a i) → 64 * ∑ i, a i ≤ (K : ℤ) → (D a : ℝ) ≤ (a 1 : ℝ) / 2

/-- The case `d ≥ 3` (here `d = m + 2` with `1 ≤ m`, tilted coordinate `1`). -/
def TiltHalfStep : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K → ∀ D : Site (m + 2) → ℤ,
    SubharmOn K D → FaceZeroOn K D →
    (∀ a : Site (m + 2), (∀ i, 0 ≤ a i) → ∑ i, a i = (K : ℤ) → ∀ i : Fin (m + 2), i ≠ 0 →
      D a ≤ tri (a i)) →
    ∀ a : Site (m + 2), (∀ i, 0 ≤ a i) → 64 * ∑ i, a i ≤ (K : ℤ) → (D a : ℝ) ≤ (a 1 : ℝ) / 2

/-- The second use of the tilt, and integrality. -/
def TiltZero : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ D : Site d → ℤ,
    SubharmOn L D → FaceZeroOn L D →
    (∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (L : ℤ) → 0 ≤ D a) →
    ∀ j : Fin d, (∀ a : Site d, (∀ i, 0 ≤ a i) → ∑ i, a i ≤ (L : ℤ) → (D a : ℝ) ≤ (a j : ℝ) / 2) →
    ∀ a : Site d, (∀ i, 0 ≤ a i) → 2 * (d : ℤ) * ∑ i, a i ≤ (L : ℤ) → D a = 0

/-- The difference vanishes near the face. -/
def CornerZero : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∀ x : Site (n + 1), Region n N b x →
      termOdo (n + 1) N (fun _ => 2 * ((n + 1 : ℕ) : ℤ)) x = tri (sideHalf N) - tri (x 0 - 1)

/-! ### Dynamics -/

/-- `P_j(i) = j i - i (i - 1) / 2`. -/
def linP (j i : ℤ) : ℤ := j * i - i * (i - 1) / 2

/-- The right side of the line formula. -/
def lineFormula (M t : ℕ) (i : ℤ) : ℤ :=
  if M ^ 2 ≤ t then linP M i
  else
    let j : ℤ := Nat.sqrt t
    let n : ℤ := (t : ℤ) - (Nat.sqrt t : ℤ) ^ 2
    if i ≤ j then linP j i + min i (max 0 ((n + i - j) / 2))
    else min (t : ℤ) (((t : ℤ) + i) / 2)

/-- The value beyond the far end: the fold at the centre. -/
def farValue (N : ℕ) (f : ℤ → ℤ) : ℤ :=
  if Even N then f (sideHalf N) else f ((sideHalf N : ℤ) - 1)

/-- One parallel round on the line, in distance coordinates, at the site `i`. -/
def LineStepAt (N : ℕ) (f g : ℤ → ℤ) (i : ℤ) : Prop :=
  g i = f i + if 2 * f i ≤ f (i - 1) + (if i = (sideHalf N : ℤ) then farValue N f else f (i + 1))
    then 1 else 0

/-- The recursion for `V_M`, and `V_M(0, t) = 0`. -/
def LineRec : Prop :=
  ∀ (N t : ℕ), lineOdo N t 0 = 0 ∧ ∀ i : ℤ, 1 ≤ i → i ≤ (sideHalf N : ℤ) →
    LineStepAt N (lineOdo N t) (lineOdo N (t + 1)) i

/-- After time `M²` the line formula satisfies one parallel round. -/
def FormulaStepStable : Prop :=
  ∀ (N t : ℕ) (i : ℤ), (sideHalf N) ^ 2 ≤ t → 1 ≤ i → i ≤ (sideHalf N : ℤ) →
    LineStepAt N (lineFormula (sideHalf N) t) (lineFormula (sideHalf N) (t + 1)) i

/-- One parallel round of the line formula at the sites `i ≤ ⌊√t⌋`. -/
def FormulaStepInner : Prop :=
  ∀ (N t : ℕ) (i : ℤ), t < (sideHalf N) ^ 2 → 1 ≤ i → i ≤ (sideHalf N : ℤ) →
    i ≤ (Nat.sqrt t : ℤ) →
    LineStepAt N (lineFormula (sideHalf N) t) (lineFormula (sideHalf N) (t + 1)) i

/-- One parallel round of the line formula at the sites `i > ⌊√t⌋`. -/
def FormulaStepOuter : Prop :=
  ∀ (N t : ℕ) (i : ℤ), t < (sideHalf N) ^ 2 → 1 ≤ i → i ≤ (sideHalf N : ℤ) →
    (Nat.sqrt t : ℤ) < i →
    LineStepAt N (lineFormula (sideHalf N) t) (lineFormula (sideHalf N) (t + 1)) i

/-- The one-dimensional odometer is given by the line formula at every time. -/
def LineDynamic : Prop :=
  ∀ (N t : ℕ) (i : ℤ), 1 ≤ i → i ≤ (sideHalf N : ℤ) → lineOdo N t i = lineFormula (sideHalf N) t i

/-- Deleting a coordinate does not decrease the odometer from above: the count in the higher
dimension is at most the count after the deletion. -/
def DeleteUpper : Prop :=
  ∀ (d N t : ℕ) (x : Site (d + 1)) (j : Fin (d + 1)), Folded N x →
    odoUnif (d + 1) N t x ≤ odoUnif d N t (fun i => x (j.succAbove i))

/-- The two extremes of the sandwich. -/
def LineCompare : Prop :=
  ∀ N r : ℕ, r < sideHalf N → ∀ s : ℤ, 1 ≤ s → s ≤ (r : ℤ) →
    let tstar : ℕ := ((r : ℤ) ^ 2 + r - s + 2).toNat
    (∀ t : ℕ, t < tstar → lineOdo (2 * r) t s = lineOdo N t s) ∧
    lineOdo (2 * r) tstar s = linP r s ∧ lineOdo N tstar s = linP r s + 1

/-- The term of the square at `t_*`. Distances `(s, r)` are the coordinates
`(M + 1 - s, M + 1 - r)`. -/
def SquareTerm : Prop :=
  ∀ N r : ℕ, r < sideHalf N → ∀ s : ℤ, 1 ≤ s → s ≤ (r : ℤ) →
    odoUnif 2 N ((r : ℤ) ^ 2 + r - s + 2).toNat
      ![(sideHalf N : ℤ) + 1 - s, (sideHalf N : ℤ) + 1 - r] ≤ linP r s

/-! ### The point source in the plane -/

/-- The terminal odometer of `2 + n δ₀` on `ℤ²`. -/
noncomputable def pv (n : ℕ) : Site 2 → ℤ :=
  Sandpile.podo (source 2 n)
    (Classical.epsilon fun T : ℕ => ∀ t : ℕ, T ≤ t →
      Sandpile.podo (source 2 n) t = Sandpile.podo (source 2 n) T)

/-- `u(s, z) = v(R - s, z)`. -/
noncomputable def pu (n : ℕ) (s z : ℤ) : ℤ := pv n ![(rad 2 n : ℤ) - s, z]

/-- Signed permutations and monotonicity in the absolute coordinates. -/
def SourceMonotone : Prop :=
  ∀ (n t : ℕ) (x y : Site 2) (σ : Equiv.Perm (Fin 2)), (∀ i, |x i| ≤ |y (σ i)|) →
    Sandpile.podo (source 2 n) t y ≤ Sandpile.podo (source 2 n) t x

/-- Final heights are at most `3`, toppled sites lie strictly inside the square of radius `rad`,
and `u(1, 0) = 1`. -/
def RadFacts : Prop :=
  ∀ n : ℕ, (∀ x : Site 2, sig 2 n x ≤ 3) ∧
    (∀ x : Site 2, 0 < pv n x → ∀ i, |x i| < (rad 2 n : ℤ)) ∧
    (1 ≤ rad 2 n → pu n 1 0 = 1)

/-- The lower bound `u(s, 0) ≥ T_{s-1} + 1` on the axis. -/
def LowBound : Prop :=
  ∀ n s : ℕ, 1 ≤ s → s ≤ rad 2 n → tri ((s : ℤ) - 1) + 1 ≤ pu n s 0

/-- One step of the simple random walk on `ℤ²`. -/
noncomputable def walkStep (f : Site 2 → ℝ) : Site 2 → ℝ := fun x => nbrSumR f x / 4

/-- The law of the walk as two independent walks in `s + z` and `s - z`. -/
def PlanarWalk : Prop :=
  ∀ (f : Site 2 → ℝ) (t : ℕ),
    (walkStep^[t] f) 0 = ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1),
      (t.choose a : ℝ) * (t.choose b : ℝ) / 4 ^ t * f ![(a : ℤ) + b - t, (a : ℤ) - b]

/-- A lower bound of order `1 / L` for binomial probabilities near the centre, at times near
`64 L²`. -/
def BinomLower : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ∀ t : ℕ, 64 * L ^ 2 ≤ t → t ≤ 64 * L ^ 2 + 1 →
    ∀ k : ℕ, |2 * (k : ℤ) - (t : ℤ)| ≤ 2 * (L : ℤ) → c / (L : ℝ) ≤ (t.choose k : ℝ) / 2 ^ t

/-- The mass bound, for any function with these three properties. -/
def MassBound : Prop :=
  ∃ C : ℝ, ∀ u : Site 2 → ℤ, (∀ x, 0 ≤ u x) → u 0 = 0 → (∀ x, DimRed.lap u x ≤ 1) →
    ∀ L : ℕ, 1 ≤ L →
      ((∑ x ∈ Finset.Icc (fun _ : Fin 2 => -(L : ℤ)) (fun _ => (L : ℤ)), u x : ℤ) : ℝ)
        ≤ C * (L : ℝ) ^ 4

/-- The five-point Laplacian of a function of two integers. -/
def lap2 (K : ℤ → ℤ → ℝ) (s z : ℤ) : ℝ :=
  K (s + 1) z + K (s - 1) z + K s (z + 1) + K s (z - 1) - 4 * K s z

/-- The kernel `s z / (s² + z²)²`. -/
noncomputable def kern (s z : ℤ) : ℝ :=
  (s : ℝ) * z / ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 2

/-- The cut-off: `1` up to `L`, `0` from `2 L`, a quintic in between. -/
noncomputable def chi (L : ℕ) (r : ℝ) : ℝ :=
  let τ : ℝ := max 0 (min 1 ((r - L) / L))
  1 - (10 * τ ^ 3 - 15 * τ ^ 4 + 6 * τ ^ 5)

/-- The cut-off kernel `K_L`; zero on both axes. -/
noncomputable def cutK (L : ℕ) (s z : ℤ) : ℝ :=
  chi L (Real.sqrt ((s : ℝ) ^ 2 + (z : ℝ) ^ 2)) * kern s z

/-- The bound inside, for `K` itself (all sites of the open quadrant). -/
def KernelLap : Prop :=
  ∃ C : ℝ, ∀ s z : ℤ, 1 ≤ s → 1 ≤ z → |lap2 kern s z| ≤ C / ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 3

/-- The cut-off and its first two derivatives. -/
def CutoffFacts : Prop :=
  ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → (∀ r, 0 ≤ chi L r ∧ chi L r ≤ 1) ∧
    (∀ r, r ≤ (L : ℝ) → chi L r = 1) ∧ (∀ r, 2 * (L : ℝ) ≤ r → chi L r = 0) ∧
    ∃ χ' χ'' : ℝ → ℝ, (∀ r, HasDerivAt (chi L) (χ' r) r) ∧ (∀ r, HasDerivAt χ' (χ'' r) r) ∧
      ∀ r, |χ' r| ≤ C / L ∧ |χ'' r| ≤ C / (L : ℝ) ^ 2

/-- A second difference is bounded by the second derivative. -/
def SecondDiffBound : Prop :=
  ∀ (f f' f'' : ℝ → ℝ) (B : ℝ), (∀ t, |t| ≤ 1 → HasDerivAt f (f' t) t) →
    (∀ t, |t| ≤ 1 → HasDerivAt f' (f'' t) t) → (∀ t, |t| ≤ 1 → |f'' t| ≤ B) →
    |f 1 + f (-1) - 2 * f 0| ≤ B

/-- The bound outside: each of the two second differences of `K_L`. The second variable gives the
other one, by symmetry. -/
def CutSecond : Prop :=
  ∃ C : ℝ, ∀ L : ℕ, 4 ≤ L → ∀ s z : ℤ, 1 ≤ s → 1 ≤ z →
    ((L : ℝ) - 1) ^ 2 < (s : ℝ) ^ 2 + (z : ℝ) ^ 2 →
    |cutK L (s + 1) z + cutK L (s - 1) z - 2 * cutK L s z| ≤ C / (L : ℝ) ^ 4

/-- A cut-off of `sz / (s² + z²)²` with the two bounds of its Laplacian. -/
def CutKernel : Prop :=
  ∃ C : ℝ, ∀ L : ℕ, 4 ≤ L → ∃ K : ℤ → ℤ → ℝ,
    (∀ s z : ℤ, 0 ≤ s → 0 ≤ z → 0 ≤ K s z) ∧ (∀ s, K s 0 = 0) ∧ (∀ z, K 0 z = 0) ∧
    ∀ s z : ℤ, 1 ≤ s → 1 ≤ z →
      let r2 : ℝ := (s : ℝ) ^ 2 + (z : ℝ) ^ 2
      K s z ≤ (s : ℝ) * z / r2 ^ 2 ∧
      (r2 ≤ (L : ℝ) ^ 2 → K s z = (s : ℝ) * z / r2 ^ 2) ∧
      ((2 * (L : ℝ)) ^ 2 ≤ r2 → K s z = 0) ∧
      (r2 ≤ ((L : ℝ) - 1) ^ 2 → |lap2 K s z| ≤ C / r2 ^ 3) ∧
      (((L : ℝ) - 1) ^ 2 < r2 → |lap2 K s z| ≤ C / (L : ℝ) ^ 4)

/-- The mass of `|e|`, `e = T_s - u`. -/
def AxisMass : Prop :=
  ∃ C : ℝ, ∀ n b : ℕ, 1 ≤ b →
    ∑ s ∈ Finset.Icc 1 b, ∑ z ∈ Finset.Icc 1 b, |((tri s - pu n s z : ℤ) : ℝ)|
      ≤ C * (b : ℝ) ^ 4

/-- The sum over dyadic rings, for any `e` and `K` with the stated bounds. -/
def RingSum : Prop :=
  ∀ Ck : ℝ, ∃ C : ℝ, ∀ (L : ℕ), 4 ≤ L → ∀ (A : ℝ) (e : ℕ → ℕ → ℝ) (K : ℤ → ℤ → ℝ),
    (∀ b : ℕ, 1 ≤ b → ∑ s ∈ Finset.Icc 1 b, ∑ z ∈ Finset.Icc 1 b, |e s z| ≤ A * (b : ℝ) ^ 4) →
    (∀ s z : ℤ, 1 ≤ s → 1 ≤ z → (s : ℝ) ^ 2 + (z : ℝ) ^ 2 ≤ ((L : ℝ) - 1) ^ 2 →
      |lap2 K s z| ≤ Ck / ((s : ℝ) ^ 2 + (z : ℝ) ^ 2) ^ 3) →
    (∀ s z : ℤ, 1 ≤ s → 1 ≤ z → ((L : ℝ) - 1) ^ 2 < (s : ℝ) ^ 2 + (z : ℝ) ^ 2 →
      |lap2 K s z| ≤ Ck / (L : ℝ) ^ 4) →
    ∑ s ∈ Finset.Icc 1 (2 * L + 1), ∑ z ∈ Finset.Icc 1 (2 * L + 1),
      |e s z * lap2 K s z| ≤ C * A

/-- Summation by parts on the quadrant. -/
def PartsIdentity : Prop :=
  ∀ (B : ℕ) (K e : ℤ → ℤ → ℝ), (∀ s, K s 0 = 0) → (∀ z, K 0 z = 0) →
    (∀ s z : ℤ, (B : ℤ) ≤ s ∨ (B : ℤ) ≤ z → K s z = 0) → (∀ z, e 0 z = 0) →
    ∑ s ∈ Finset.Icc (1 : ℤ) B, ∑ z ∈ Finset.Icc (1 : ℤ) B, K s z * lap2 e s z
      = (∑ s ∈ Finset.Icc (1 : ℤ) B, ∑ z ∈ Finset.Icc (1 : ℤ) B, e s z * lap2 K s z)
        + ∑ s ∈ Finset.Icc (1 : ℤ) B, e s 0 * K s 1

/-- The logarithmic estimate on the axis. -/
def LogEstimate : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    ∑ s ∈ Finset.Icc 1 (rad 2 n / 3), max ((pu n s 0 - tri s : ℤ) : ℝ) 0 / (s : ℝ) ^ 3 ≤ C

/-- The doubling bound `u(2 s, 0) ≤ C s²`. -/
def DoubleBound : Prop :=
  ∃ C : ℝ, ∀ n s : ℕ, 1 ≤ s → 12 * s ≤ rad 2 n → (pu n (2 * s) 0 : ℝ) ≤ C * (s : ℝ) ^ 2

/-- The growth lemma. -/
def Growth : Prop :=
  ∀ n a b p q : ℕ, 1 ≤ a → a < b → b ≤ rad 2 n → p ≤ q →
    0 < pu n a p + tri p - pu n a q - tri q →
    ∃ p' q' : ℕ, p' ≤ q' ∧ tri ((b : ℤ) - a) < pu n b p' + tri p' - pu n b q' - tri q'

/-- The gradient bound in the transverse direction. -/
def Gradient : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ n s p q : ℕ, 1 ≤ s → 12 * s ≤ rad 2 n → p < q →
    ((pu n s p - pu n s q : ℤ) : ℝ) ≤ C * s * ((q : ℝ) - p)

/-- The transverse bound on a fixed proportion of the radius. -/
def Transverse : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n s p q : ℕ, (s : ℝ) ≤ c * rad 2 n → p ≤ q →
    pu n s p + tri p ≤ pu n s q + tri q

/-- `V_s` is nondecreasing up to `S`. -/
def Ascending (n S : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ S → ∀ j : ℕ, pu n s j + tri j ≤ pu n s (j + 1) + tri (j + 1)

/-- The formula `A_s = T_s - (s - a)_+` on `[0, J]`. -/
def Formula (n J a : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ J → pu n s 0 = tri s - max ((s : ℤ) - a) 0

/-- For ascending heights, the axis values satisfy the formula. -/
def AxisFormula : Prop :=
  ∀ n S : ℕ, 2 ≤ S → S < rad 2 n → Ascending n S → ∃ a : ℕ, 1 ≤ a ∧ a ≤ S / 2 ∧ Formula n (S / 2) a

/-- A gap at `s0` spreads to all of `[a, J]`. -/
def GapPropagates : Prop :=
  ∀ n S a : ℕ, S < rad 2 n → Ascending n S → 1 ≤ a → a ≤ S / 2 → Formula n (S / 2) a →
    ∀ s0 : ℕ, s0 < S / 2 → pu n s0 0 ≠ pu n s0 1 →
      a ≤ s0 ∧ ∀ s : ℕ, a ≤ s → s ≤ S / 2 → pu n s 0 = pu n s 1 + 1

/-- The growth of `G`, stated at its last value `J`. -/
def GapGrowth : Prop :=
  ∀ n J a : ℕ, J < rad 2 n → 1 ≤ a → 2 * a + 1 ≤ J → Formula n J a →
    (∀ s : ℕ, a ≤ s → s ≤ J → pu n s 0 = pu n s 1 + 1) →
    ∃ s : ℕ, s ≤ J ∧ ((J : ℝ) - 2 * a - 1) * ((J : ℝ) - 2 * a) / 4
      ≤ ((tri s - pu n s ((J : ℤ) - s) : ℤ) : ℝ) - (s : ℝ) / 2

/-- For large `S` the gap between `u(s, 0)` and `u(s, 1)` vanishes on an initial part. -/
def GapVanishes : Prop :=
  ∃ J0 : ℕ, ∀ n S a : ℕ, S < rad 2 n → J0 ≤ S / 2 → Ascending n S → 1 ≤ a → a ≤ S / 2 →
    Formula n (S / 2) a → ∀ s : ℕ, s ≤ S / 2 / 20 → pu n s 0 = pu n s 1

/-- `2r` grains on the line leave one grain at each `1 ≤ |x| ≤ r`. -/
def LineSource : Prop :=
  ∀ (r : ℕ) (x : Site 1), sig 1 (2 * r) x = if 1 ≤ |x 0| ∧ |x 0| ≤ (r : ℤ) then 1 else 0

/-- The final configuration has the symmetries of the square. -/
def SigInvariant : Prop :=
  ∀ (n : ℕ) (x y : Site 2) (σ : Equiv.Perm (Fin 2)), (∀ i, |x i| = |y (σ i)|) →
    sig 2 n x = sig 2 n y

/-- The heights on the outer part of the axis, where the gap vanishes. -/
def AxisHeight : Prop :=
  ∀ n J a s : ℕ, 1 ≤ rad 2 n → s < J → s < rad 2 n → Formula n J a →
    (1 ≤ s → pu n s 0 = pu n s 1) →
    sig 2 n ![(rad 2 n : ℤ) - s, 0] = if s = a ∧ 1 ≤ s then 2 else 3

end DimRed.Later
