/-
The power-law step law on `ℤ^d` and on the torus: the normalizing constant as the exponent tends to
zero, and bounds for the convolution powers which are uniform in the exponent. Definitions and the
statements of the pieces.
-/
import LongRange.Statements

open ArwMonotonicity

namespace ArwLongrange

variable {d : ℕ}

/-! ## Convolution powers -/

/-- The `l`-th convolution power of `P`, the unit mass at `0` for `l = 0`. -/
noncomputable def convPow {G : Type*} [AddCommGroup G] [DecidableEq G] (P : G → ℝ) : ℕ → G → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | l + 1 => fun x => ∑' y : G, P y * convPow P l (x - y)

/-! ## The torus -/

/-- The torus of side `N`. -/
abbrev Torus (d N : ℕ) := Fin d → ZMod N

/-- The shortest representative in `ℤ^d` of a point of the torus. -/
def torusLift {N : ℕ} (x : Torus d N) : Site d := fun i => (x i).valMinAbs

/-- `|x| ^ (-d - α)` for the shortest displacement `x`, and `0` at the origin. -/
noncomputable def torusWeight {N : ℕ} (α : ℝ) (x : Torus d N) : ℝ := weight α (torusLift x)

/-- The normalizing constant on the torus. -/
noncomputable def torusEps (d N : ℕ) [NeZero N] (α : ℝ) : ℝ :=
  (∑ x : Torus d N, torusWeight α x)⁻¹

/-- The step distribution on the torus. -/
noncomputable def torusStep {N : ℕ} [NeZero N] (α : ℝ) (x : Torus d N) : ℝ :=
  torusEps d N α * torusWeight α x

/-! ## The scales of the survival argument -/

/-- The exponent `B = 100 (d + 1) (b_0 + k + 10)` with `b_0 = 4 k + 10`. -/
def seedB (d k : ℕ) : ℕ := 100 * (d + 1) * ((4 * k + 10) + k + 10)

/-- The number `L = ⌈ε^(-B)⌉` of processed vertices through which the walk and the tree are
coupled. -/
noncomputable def seedL (d k : ℕ) (α : ℝ) : ℕ := ⌈(eps d α)⁻¹ ^ seedB d k⌉₊

/-- The number `m_* = ⌈ε^(-B/2)⌉` of long jumps kept for each box. -/
noncomputable def seedEmit (d k : ℕ) (α : ℝ) : ℕ := ⌈(eps d α)⁻¹ ^ (seedB d k / 2)⌉₊

/-! ## The pieces -/

/-- Lemma 1(a),(b). The weights are summable for every positive exponent; `ε` is comparable to `α`,
uniformly for `α ≤ 1/4`; the step law is a symmetric probability with largest mass at most `ε`.

Route: the number of sites whose largest coordinate has absolute value `n ≥ 1` is between constant
multiples of `n^(d-1)`, and the Euclidean norm lies between `n` and `√d n`. So the sum of the weights
is between constant multiples of the sum of `n^(-1-α)`, which is between constant multiples of `1/α`.
Summability also follows from the sup norm and `ZLattice.summable_norm_rpow`, or from
`sum_piFinset_Icc_rpow_le`, both in Mathlib.

Size 220. -/
def WalkMassPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ α : ℝ, 0 < α → Summable fun x : Site d => weight α x) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      c * α ≤ eps d α ∧ eps d α ≤ C * α ∧
      (∀ x : Site d, 0 ≤ stepP α x ∧ stepP α x ≤ eps d α ∧ stepP α (-x) = stepP α x) ∧
      HasSum (fun x : Site d => stepP α x) 1

/-- Moving the starting point of a step by a bounded distance costs at
most a constant factor, on `ℤ^d` and on the torus.

Route: `1 ≤ |y - x|` unless the left side is `0`, so `|y - w| ≤ (1 + A) |y - x|`; hence
`c = (1 + A)^(-(d + 1/4))`. On the torus the norm of the shortest displacement obeys the triangle
inequality, by `ZMod.natAbs_valMinAbs_add_le` in each coordinate, and the normalizing constant
cancels.

Size 90. -/
def WalkShiftPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
    (∀ x y w : Site d, euclNorm (w - x) ≤ A → w ≠ y → c * stepP α (y - x) ≤ stepP α (y - w)) ∧
    ∀ (N : ℕ) [NeZero N], ∀ x y w : Torus d N, euclNorm (torusLift (w - x)) ≤ A → w ≠ y →
      c * torusStep α (y - x) ≤ torusStep α (y - w)

/-- On `ℤ^d`: the `l`-th convolution power of the step law is at most `C ε^l`
everywhere and at most `C P` away from the origin, uniformly for `α ≤ 1/4`.

Route, first bound (`l = 1` is `WalkMassPiece`): with `q = l / (l - 1)` the sum of `P^q` is at most
`C ε^q`, since the exponent `(d + α) q` is at least `d q > d`. The `l`-th power at `x` is the sum
over the first `l - 1` steps of the product of the `l` values; write the product as the product over
`j` of `(∏_{i ≠ j} P (y_i))^(1/(l-1))` and use Hölder's inequality with `l` exponents equal to `l`;
each factor is at most the `q`-norm of `P`. Second bound: one of the `l` steps has length at least
`|x| / l`, where `P` is at most `l^(d+α) P x`; the sum over the other steps is `1`.

Size 260. -/
def WalkBoundPiece : Prop :=
  WalkMassPiece →
  ∀ d : ℕ, 1 ≤ d → ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
    HasSum (convPow (fun x : Site d => stepP α x) l) 1 ∧
    (∀ x : Site d,
      Summable fun y : Site d => stepP α y * convPow (fun z : Site d => stepP α z) l (x - y)) ∧
    (∀ x : Site d, 0 ≤ convPow (fun z : Site d => stepP α z) l x ∧
      convPow (fun z : Site d => stepP α z) l x ≤ C * eps d α ^ l) ∧
    ∀ x : Site d, x ≠ 0 → convPow (fun z : Site d => stepP α z) l x ≤ C * stepP α x

/-- On a large odd torus the normalizing constant lies in `[ε, 2ε]`, and the bounds
of `WalkBoundPiece` hold there with constants which do not depend on the side. The bounds are stated
for every odd side whose normalizing constant is at most `2ε`, which is what "large enough" gives.

Route: the lift is a bijection from the torus of odd side onto the box of side `N` in `ℤ^d`, so the
torus sum of the weights is a partial sum of the lattice sum and tends to it as `N → ∞`. The bounds
are proved as on `ℤ^d`: `P_N ≤ 2 ε weight`, and the norm of the shortest displacement obeys the
triangle inequality.

Size 280. -/
def WalkTorusPiece : Prop :=
  WalkMassPiece →
  ∀ d : ℕ, 1 ≤ d →
    (∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      eps d α ≤ torusEps d N α ∧ torusEps d N α ≤ 2 * eps d α ∧
      ∑ x : Torus d N, torusStep α x = 1) ∧
    ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
      ∀ (N : ℕ) [NeZero N], Odd N → torusEps d N α ≤ 2 * eps d α →
        (∀ x : Torus d N, 0 ≤ convPow (fun z : Torus d N => torusStep α z) l x ∧
          convPow (fun z : Torus d N => torusStep α z) l x ≤ C * eps d α ^ l) ∧
        ∀ x : Torus d N, x ≠ 0 →
          convPow (fun z : Torus d N => torusStep α z) l x ≤ C * torusStep α x

end ArwLongrange
