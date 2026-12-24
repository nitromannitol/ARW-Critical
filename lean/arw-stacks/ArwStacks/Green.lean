import ArwDensity.Defs
import ArwStacks.Sides
/-
Green function and potentials of the simple random walk killed on leaving a finite set of `ℤ^d`.

Definitions and the statements C1 to C8. `Site` and `Adj` are those of
`ArwMonotonicity`; `box d n = {-n, ..., n}^d`, `cube d w = {0, ..., w-1}^d` and `shift` are those of
`ArwDensity`. All norms of lattice points are maximum norms; where a text means another norm the
statement is the same up to the constants.
-/

open ArwMonotonicity ArwDensity

namespace ArwStacks

variable {d : ℕ}

/-- Transition matrix of the simple random walk killed on leaving `V` (the matrix `P` of
`ArwMonotonicity.grid`). -/
noncomputable def walk (d : ℕ) (V : Finset (Site d)) : Matrix V V ℝ :=
  Matrix.of fun i j => if Adj (i : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0

/-- The killed Green matrix `(I - P_V)⁻¹`. -/
noncomputable def greenMat (d : ℕ) (V : Finset (Site d)) : Matrix V V ℝ := (1 - walk d V)⁻¹

/-- The potential `G_V v`. -/
noncomputable def pot (d : ℕ) (V : Finset (Site d)) (v : V → ℝ) : V → ℝ := (greenMat d V).mulVec v

/-- `G_V (x, y)` for lattice points, `0` if one of them is outside `V`. -/
noncomputable def greenAt (d : ℕ) (V : Finset (Site d)) (x y : Site d) : ℝ :=
  if h : x ∈ V ∧ y ∈ V then greenMat d V ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

/-- Extension by zero off `V`. -/
noncomputable def ext0 (V : Finset (Site d)) (f : V → ℝ) (x : Site d) : ℝ :=
  if h : x ∈ V then f ⟨x, h⟩ else 0

/-- Maximum norm of a lattice point. -/
def supNorm (x : Site d) : ℕ := Finset.univ.sup fun k => (x k).natAbs

/-- Average over the `2d` neighbours. -/
noncomputable def nbrAvg (f : Site d → ℝ) (x : Site d) : ℝ :=
  (∑ p : Fin d × Bool, f (nbr x p)) / (2 * (d : ℝ))

/-- `h` equals `g` off `A` and is harmonic on `A`. -/
def IsHarmExt (A : Finset (Site d)) (g h : Site d → ℝ) : Prop :=
  (∀ x ∉ A, h x = g x) ∧ ∀ x ∈ A, h x = nbrAvg h x

/-- C1. Global bounds for a set inside a cube of side `m`. -/
def GreenBasic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (V : Finset (Site d)),
    V ⊆ shift d z (cube d m) →
      (∀ i : V, pot d V (fun _ => 1) i ≤ C * (m : ℝ) ^ 2) ∧
      ∀ i j : V, 0 ≤ greenMat d V i j ∧ greenMat d V i j ≤ greenMat d V j j ∧
        greenMat d V j j ≤ C * Real.log (2 * (m : ℝ))

/-- `GreenBasic` in every dimension, with `gBound` in place of the logarithm. -/
def GreenBasicAll : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (V : Finset (Site d)),
    V ⊆ shift d z (cube d m) →
      (∀ i : V, pot d V (fun _ => 1) i ≤ C * (m : ℝ) ^ 2) ∧
      ∀ i j : V, 0 ≤ greenMat d V i j ∧ greenMat d V i j ≤ greenMat d V j j ∧
        greenMat d V j j ≤ C * gBound d m

/-- C2. Bounds for `G (0, i)` in a centred box. -/
def GreenPointwise : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ L : ℕ, 2 ≤ L →
    (∀ i ∈ box d L,
      (d = 2 → greenAt d (box d L) 0 i ≤
        C * (1 + max (Real.log ((L : ℝ) / (1 + (supNorm i : ℝ)))) 0)) ∧
      (2 < d → greenAt d (box d L) 0 i ≤ C * (1 + (supNorm i : ℝ)) ^ ((2 : ℤ) - d))) ∧
    ∀ i ∈ box d (L / 2), c * (L : ℝ) ^ ((2 : ℤ) - d) ≤ greenAt d (box d L) 0 i

/-- Mixed forward difference in the listed directions. -/
noncomputable def fdiff : List (Fin d) → (Site d → ℝ) → Site d → ℝ
  | [], f => f
  | k :: ks, f => fdiff ks fun x => f (x + Pi.single k 1) - f x

/-- The points of the cube `x0 + {0, ..., s-1}^d` within `s / 2^(j+1)` of its midpoint in every
coordinate. -/
def innerCube (x0 : Site d) (s j : ℕ) : Set (Site d) :=
  {x | x ∈ shift d x0 (cube d s) ∧ ∀ k, 2 ^ j * |2 * (x k - x0 k) - ((s : ℤ) - 1)| ≤ (s : ℤ)}

/-- C3. Differences of order `j` of a function harmonic on a cube. The whole stencil of the
difference lies in the inner cube. -/
def HarmDiff : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 4 * 2 ^ (j - 1) ≤ s →
    ∀ (x0 : Site d) (H : ℝ), 0 ≤ H → ∀ f : Site d → ℝ,
      (∀ x ∈ shift d x0 (cube d s), f x = nbrAvg f x) →
      (∀ x ∈ shift d x0 (cube d s), |f x| ≤ H ∧ ∀ p, |f (nbr x p)| ≤ H) →
      ∀ ks : List (Fin d), ks.length = j → ∀ x ∈ innerCube x0 s j,
        (x + fun k => (ks.count k : ℤ)) ∈ innerCube x0 s j →
          |fdiff ks f x| ≤ C * H / (s : ℝ) ^ j

/-- C4. The potential on a subset is the potential minus its harmonic extension. -/
def Restriction : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (U A : Finset (Site d)) (hAU : A ⊆ U) (v : U → ℝ),
    let f := ext0 U (pot d U v)
    let vA : A → ℝ := fun x => v ⟨x, hAU x.2⟩
    (∃ h, IsHarmExt A f h) ∧
    (∀ h, IsHarmExt A f h → ∀ x : A, pot d A vA x = f x - h x) ∧
    ∀ M : ℝ, (∀ x, |f x| ≤ M) → ∀ x : A, |pot d A vA x| ≤ 2 * M

/-- A bit as a number. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

/-- C5. A small list of configurations approximates every potential on a cube of side `R`. -/
def PotentialNet : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ r0 : ℕ, 1 ≤ r0 ∧
    ∀ r R : ℕ, r0 ≤ r → r ≤ R → ∀ z : Site d,
      ∃ Xi : Finset (shift d z (cube d R) → Bool),
        Real.log (Xi.card : ℝ) ≤ C * ((R : ℝ) / r) ^ d ∧
        ∀ η : shift d z (cube d R) → Bool, ∃ ξ ∈ Xi, ∀ x,
          |pot d (shift d z (cube d R)) (fun y => bitReal (η y) - bitReal (ξ y)) x| ≤ ε * (r : ℝ) ^ 2

/-- C6. A positive mean of `v` on a cube of side `r` forces a positive part of the potential of
order `r^2` on average. -/
def Detect : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, 0 < γ → ∃ c : ℝ, 0 < c ∧ ∃ r1 : ℕ, 1 ≤ r1 ∧
    ∀ r : ℕ, r1 ≤ r → ∀ (z : Site d) (v : shift d z (cube d r) → ℝ),
      (∀ x, |v x| ≤ 1) → γ * (r : ℝ) ^ d ≤ ∑ x, v x →
        c * (r : ℝ) ^ (d + 2) ≤ ∑ x, max (pot d (shift d z (cube d r)) v x) 0

/-- C7. The diagonal is at most `2d` times the `ℓ¹` distance to the complement. -/
def DiagDist : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (D : Finset (Site d)) (x : D) (y : Site d), y ∉ D →
    greenMat d D x x ≤ 2 * (d : ℝ) * ∑ k, |((x : Site d) k : ℝ) - (y k : ℝ)|

/-- The Green function of the whole lattice, as the supremum over boxes. -/
noncomputable def freeGreen (d : ℕ) (x y : Site d) : ℝ := ⨆ n : ℕ, greenAt d (box d n) x y

/-- C8. Dimension at least three: the free Green function and a lower bound in large sets. -/
def GreenFree : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ x y : Site d, c * (1 + (supNorm (x - y) : ℝ)) ^ ((2 : ℤ) - d) ≤ freeGreen d x y ∧
      freeGreen d x y ≤ C * (1 + (supNorm (x - y) : ℝ)) ^ ((2 : ℤ) - d)) ∧
    (∀ (V : Finset (Site d)) (x y : Site d), greenAt d V x y ≤ freeGreen d x y) ∧
    ∃ M : ℕ, 1 ≤ M ∧ ∀ L : ℕ, 2 ≤ L → ∀ V : Finset (Site d), box d (M * L) ⊆ V →
      ∀ x y : Site d, supNorm x ≤ 5 * L → supNorm y ≤ 5 * L →
        c * (L : ℝ) ^ ((2 : ℤ) - d) ≤ greenAt d V x y

end ArwStacks
