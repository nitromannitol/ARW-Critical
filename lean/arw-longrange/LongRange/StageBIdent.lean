/-
The identification of the constants (lines 294-303), split in two. Definitions and statements
only; no step is proved here.

* `SecondOrderRoot` and `DepthEnd`, the second and third clause of `IdentBound`, come from the tree
  alone: `RootEnd`.
* `IdentTorus`, the first clause, needs the torus model, and what links it with the tree for one
  seed: `StrongLinkPiece`. It is the conclusion of `SeedIdentEnd`.

Line numbers are those of the text. `r_h` is `rCrit d lam α h`, `ε` is `eps d α`, `ε_N` is
`torusEps d N α`.

Two facts are used inside the proofs and are not premises, because they are not statements about
the model:

* the real and the complex `A_h` agree at real parameters. The first clause of `DerivativePiece`
  does not say this: its left side elaborates to its right side. The equality is a lemma to be
  proved from `OperatorPiece` and `SystemPiece`;
* `Forest.InterpolatePiece` (`StageBEnd`), which carries a bound from `p ∈ [1/16, 1/8]` to `p = 1`.
-/
import LongRange.StageBLimitPieces

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-! ## The tree alone -/

/-- **The expected number of vertices at depth `j` is `ν M ^ j 1`.** Companion of `TreeNewPiece`,
with all visits counted. The text uses the emission count of the root (line 294) to get `E J`; a
state does not record that count, and the total number of vertices gives the same number, since
`E S = 1 + p E J`. So Lean counts vertices where the text counts emissions.

At `p = 0` or for the trivial group both sides are `1` at `j = 0`; no division and no infinite sum
in `j`. -/
def TreeAllPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (P : G → ℝ) (δ : ℝ), IsStepLaw P δ →
    ∀ (𝕜 : Type) [RCLike 𝕜] (s : ℝ) (r p : 𝕜) (h : ℕ), 1 ≤ h → ∀ j : ℕ,
      nu (h := h) P s r p ((meanOp P s r p)^[j] fun _ => 1) = depthMean P s r p h j

/-- **Two lookbacks give nearly the same mean tree at strong killing** (line 294, "coupling ...
through the first coincidence outside relative depth `h`"). `κ` bounds the masses of `P^{*(h+1)}`.
The tree at depth below `n` with a lookback `h' ≥ n` is the tree with the full history, so this
compares the lookback `h` with the full history. The third bound makes all these series converge.

The text has `O(ε^q)`; Lean has the explicit `6 κ`. `h = 0` is allowed: every visit is then fresh,
and `κ` bounds the masses of `P` itself. No symmetry of `P` is needed, since a coincidence which the
lookback misses has one branch of length at least `h + 1`. For `p = 0` the tree is the root and both
differences are `0`. -/
def WindowPiece : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Countable G] (P : G → ℝ) (δ : ℝ),
    IsStepLaw P δ → ∀ (h h' : ℕ) (κ : ℝ), h ≤ h' → (∀ x, convPow P (h + 1) x ≤ κ) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ n : ℕ,
        |∑ m ∈ Finset.range n, newDepthMean P s r p h m
            - ∑ m ∈ Finset.range n, newDepthMean P s r p h' m| ≤ 6 * κ ∧
        |∑ m ∈ Finset.range n, depthMean P s r p h m
            - ∑ m ∈ Finset.range n, depthMean P s r p h' m| ≤ 6 * κ ∧
        ∑ m ∈ Finset.range n, depthMean P s r p h m ≤ 4 / 3

/-- **The mean number of new visits to second order at `r = s`** (lines 301-303). With `T = 𝒯_h` and
`π = P^{*2}(0)`,

`1 / T = (1 - p) (1 + (1 + s u) p² π) + s u p³ π + O(κ + π δ)`,

where `κ` bounds the masses of `P^{*3}` and `δ` those of `P`. Since `A_h = 1 / 𝒯_h` at strong
killing, this is `A_h` to second order there; at `p = 1` the right side is `s u π`.

The text takes this value from the formula for `A_0` (lines 190 and 301); Lean computes it on the
tree, so that the second clause needs no torus. `h ≥ 2` is needed for a coincidence at distance two
to be seen. `T ≥ 1`, so there is no division by zero; `T` exists as `2 p ≤ 1/4`. For the trivial
group `P 0 = 0` and `HasSum P 1` cannot both hold. -/
def TreeSecondPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Countable G] (P : G → ℝ) (δ κ : ℝ),
      IsStepLaw P δ → (∀ x, P (-x) = P x) → P 0 = 0 → (∀ x, convPow P 3 x ≤ κ) →
      δ ≤ 1 → κ ≤ 1 → ∀ h : ℕ, 2 ≤ h → ∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8), ∀ T : ℝ,
        HasSum (fun m => newDepthMean P (sOf lam) (sOf lam) p h m) T →
          |1 / T - ((1 - p) * (1 + (1 + sOf lam * uOf lam) * p ^ 2 * convPow P 2 0)
              + sOf lam * uOf lam * p ^ 3 * convPow P 2 0)|
            ≤ C * (κ + convPow P 2 0 * δ)

/-! ## The torus model and the tree for one seed -/

/-- **One added particle: the model is the tree with the full history** (line 294, "coupling actual
ARW with the depth-`h` truncated-history tree"). The mean number of sites reached is the mean number
of new visits, and `1 + p E J` is the mean number of vertices. Lookback `m` at depth `m` is the full
history.

An exact identity on every torus of odd side `N > 1`; the text only states the approximation. The
side `N = 1` is excluded, where the step law is `0`. At `p = 0` both series are `1`. The sums are of
nonnegative terms, and `HasSum` asserts convergence.

From the statements on the forest: `TorusLawPiece`, `Forest.LinkBound`,
`Forest.MarkovPiece`, `Forest.MeasurablePiece` and `RunPiece`. -/
def StrongLinkPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4), ∀ (N : ℕ) [NeZero N],
    Odd N → 1 < N → ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (0 : ℝ) (1 / 8),
      HasSum (fun m => newDepthMean (torusStep (d := d) (N := N) α) (sOf lam) r p m m)
        (reachMean d N lam α r p (Pi.single (0 : Torus d N) 1)) ∧
      HasSum (fun m => depthMean (torusStep (d := d) (N := N) α) (sOf lam) r p m m)
        (1 + p * ∫ ω, (torusJumps (Pi.single (0 : Torus d N) 1) ω : ℝ)
          ∂(torusLaw d N lam α r p))

/-- **`T = 𝒯_h + O(ε^q)` and `E J = L_h + O(ε^q)`** (line 294), with `L_h` replaced by the number of
vertices and the error `ε_N^{h+1}`. A step inside `SeedIdentEnd`, typed so that the piece can be cut
here; it is not a premise of the root. It follows from `TreeNewPiece`, `TreeAllPiece`,
`WindowPiece`, `WalkTorusPiece` and `StrongLinkPiece`. The two series in `j` converge as
`2 p ≤ 1/4`. -/
def StrongSeedEnd : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ h : ℕ, 1 ≤ h → ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8),
        |reachMean d N lam α r p (Pi.single (0 : Torus d N) 1)
            - ∑' j, nu (h := h) (torusStep (d := d) (N := N) α) (sOf lam) r p
                ((meanOp (torusStep (d := d) (N := N) α) (sOf lam) r p)^[j] Ffun)|
          ≤ C * torusEps d N α ^ (h + 1) ∧
        |1 + p * ∫ ω, (torusJumps (Pi.single (0 : Torus d N) 1) ω : ℝ)
              ∂(torusLaw d N lam α r p)
            - ∑' j, nu (h := h) (torusStep (d := d) (N := N) α) (sOf lam) r p
                ((meanOp (torusStep (d := d) (N := N) α) (sOf lam) r p)^[j] fun _ => 1)|
          ≤ C * torusEps d N α ^ (h + 1)

/-! ## The two end statements -/

/-- **The first clause of `IdentBound`, word for word** (lines 294-299, `eq:ident`, with the lower
bound of `eq:combined`). -/
def IdentTorus : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ (C α₀ : ℝ) (K : ℕ), 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - sOf lam| ≤ C₀ * torusEps d N α ^ 2 →
          ∃ Astar : ℝ → ℝ,
            (∃ (Q : Polynomial ℝ) (M : ℕ), Q.natDegree ≤ K ∧ M ≤ K ∧
              ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
                |Astar p - Q.eval p / p ^ M| ≤ C * torusEps d N α ^ q) ∧
            (∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ β : Torus d N → ℕ, β ≠ 0 →
              (Astar p - C * torusEps d N α ^ q) * reachMean d N lam α r p β
                ≤ excess d N lam α r p β) ∧
            |Astar 1 - branchA (torusStep (d := d) (N := N) α) (sOf lam) r 1 h|
              ≤ C * torusEps d N α ^ q

/-- **The second and third clause of `IdentBound`, from the tree alone** (lines 301-303).

Third clause: at strong killing `A_h = 1 / 𝒯_h` (`StrongKillingPiece`, `TreeNewPiece`), so by
`WindowPiece` two lookbacks give `A_h` up to `C ε^{h+1}` on `[1/16, 1/8]`; `LaurentPiece` and
interpolation carry this to `p = 1`, and `DerivativePiece` and `CritPiece` to the roots.
Second clause: the same with `TreeSecondPiece` at `r = s` in place of the second lookback.

The equality of the real and the complex `A_h` (see the head of the file) is used where the bound
of `LaurentPiece`, which is on complex solutions, is applied to the real `A_h`. The walk facts on
the lattice come from `WalkBoundPiece`. The text passes through `A_*` on the tori instead. -/
def RootEnd : Prop :=
  AugEnd → AhEnd → TreeNewPiece → WindowPiece → TreeSecondPiece →
    WalkMassPiece → WalkBoundPiece → SecondOrderRoot ∧ DepthEnd

/-- **The first clause of `IdentBound`, from the forest and the tree for one seed** (lines 294-299).

`A_*` is that of `CombinedEnd`. With `a₁` the solution of `eq:aug` for `f = 1`, `c = 0`, the
function `A_* - A_h + ((1 - p) / p) (a₁ - A_h)` is `O(ε_N^q)` on `[1/16, 1/8]` by the two bounds of
`CombinedEnd` for one added particle and `StrongSeedEnd`, and close to a Laurent polynomial of
bounded degree on `[1/16, 1]` by `CombinedEnd` and `LaurentPiece`; at `p = 1` it is `A_* - A_h`.
The text uses `a_J`, the solution for the emission count, in place of `((1 - p) / p) (a₁ - A_h)`.

As for `A_h`, the real `a₁` is the real part of the complex solution; `OperatorPiece` and
`SystemPiece` give this. -/
def SeedIdentEnd : Prop :=
  AugEnd → AhEnd → CombinedEnd → TreeNewPiece → TreeAllPiece → WindowPiece → StrongLinkPiece →
    WalkMassPiece → WalkTorusPiece → IdentTorus

end StageB
end ArwLongrange
