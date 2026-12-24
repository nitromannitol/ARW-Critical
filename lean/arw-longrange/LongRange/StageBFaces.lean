/-
The interfaces between the parts of the proof: what one part hands to another. Definitions and statements
only.

* The end statements of the part on the tree are in `LongRange.StageBTreeEnds`, imported here.
* The types of the model on the torus are in `LongRange.StageBModel`.
* The release expansion is not proved here: `ReleaseEnd` and `FirstReleaseEnd` are its
  statements, used as premises.
* `ForestEnd` is what the part on the forest hands to the end of the argument.

Line numbers are those of the text.
-/
import LongRange.StageBTreeEnds
import LongRange.StageBModel

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-! ## The quantities on the torus (lines 178-183) -/

/-- `Q(A)`: the probability that every site of `A` holds an active particle at some time, from the
particles `β` added to the sleepers. -/
noncomputable def reachProb (d N : ℕ) [NeZero N] (lam α r p : ℝ) (β : Torus d N → ℕ)
    (A : Finset (Torus d N)) : ℝ :=
  (torusLaw d N lam α r p).real
    {ω | ∀ v ∈ A, v ∈ visitedSites (fun _ => 1) (torusMoves ω) (initConf β ω.1)}

/-- `T`: the mean number of sites reached. -/
noncomputable def reachMean (d N : ℕ) [NeZero N] (lam α r p : ℝ) (β : Torus d N → ℕ) : ℝ :=
  ∑ v : Torus d N, reachProb d N lam α r p β {v}

/-- `J`: the number of jumps, the discarded ones included. It reads `0` at a site whose odometer is
infinite; for `p < 1` this has probability zero. -/
noncomputable def torusJumps {d N : ℕ} [NeZero N] (β : Torus d N → ℕ) (ω : TorusEnv d N) : ℕ :=
  ∑ x : Torus d N, departures (torusMoves ω) x
    (odometer (fun _ => 1) (torusMoves ω) (initConf β ω.1) x).toNat

/-- `U = |β| - (1 - p) E J`, the right side of `eq:mass` (lines 180-182): the mean number of
particles at the end minus the mean number of sleepers at the start. -/
noncomputable def excess (d N : ℕ) [NeZero N] (lam α r p : ℝ) (β : Torus d N → ℕ) : ℝ :=
  (∑ x : Torus d N, (β x : ℝ)) -
    (1 - p) * ∫ ω, (torusJumps β ω : ℝ) ∂(torusLaw d N lam α r p)

/-- A polynomial in `p` and `r` with both degrees at most `deg`. -/
def polyTwo (a : ℕ → ℕ → ℝ) (deg : ℕ) (p r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1), a i j * p ^ i * r ^ j

/-- The explicit part `s - r + s u p^2 (u + r) P^{*2}(0)` of `A_0`; `P` is symmetric, so
`P^{*2}(0)` is the sum of the squares. -/
noncomputable def aZero {G : Type*} [Fintype G] (lam p r : ℝ) (P : G → ℝ) : ℝ :=
  sOf lam - r + sOf lam * uOf lam * p ^ 2 * (uOf lam + r) * ∑ x, P x ^ 2

/-- `b_* = s r u^2 p^3` (line 190). -/
noncomputable def bStar (lam p r : ℝ) : ℝ := sOf lam * r * uOf lam ^ 2 * p ^ 3

/-! ## The release expansion, a premise (lines 184-198) -/

open Classical in
/-- **`p:exp`** with `eq:exp` and the pair error.

`a` are the coefficients of the scalar `A_0` and `γ A` those of `c_A`, as polynomials in `p` and
`r`; they do not depend on `p`, `r` or `β`. `Z` stands for the sum of the late return
probabilities: the statement only asks for some nonnegative number, which is small at strong
killing. The last clause is the error bound for the sets through two given sites, in the form
`C ε^2 P (P + ε^2)`, which implies `eq:pairerr`; the leading term `2 b_* P^3` of a two-point set
accounts for the two orders of the pair in `eq:pair`. -/
def ReleaseEnd : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ (c C α₀ B : ℝ) (card deg : ℕ), 0 < c ∧ 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∃ (a : ℕ → ℕ → ℝ) (γ : Finset (Torus d N) → ℕ → ℕ → ℝ),
          (∀ (A : Finset (Torus d N)) (z : Torus d N) (i j : ℕ),
            γ (A.image (· + z)) i j = γ A i j) ∧
          (∀ A i j, γ A i j ≠ 0 → 2 ≤ A.card ∧ A.card ≤ card) ∧
          (∀ v : Torus d N, ∑ A ∈ Finset.univ.filter (fun A => v ∈ A),
            ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1), |γ A i j| ≤ B) ∧
          ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
            |r - sOf lam| ≤ 2 * torusEps d N α →
              |polyTwo a deg p r - aZero lam p r (torusStep (d := d) (N := N) α)|
                  ≤ C * torusEps d N α ^ 3 ∧
              (∀ β : Torus d N → ℕ, β ≠ 0 → ∃ Z : ℝ, 0 ≤ Z ∧
                let T := reachMean d N lam α r p β
                let X := excess d N lam α r p β - polyTwo a deg p r * T
                  - ∑ A : Finset (Torus d N), polyTwo (γ A) deg p r * reachProb d N lam α r p β A
                c * Z - C * torusEps d N α ^ q * T ≤ X ∧
                  X ≤ C * Z + C * torusEps d N α ^ q * T ∧
                  (p ≤ 1 / 8 → Z ≤ C * torusEps d N α ^ q * T)) ∧
              (|r - sOf lam| ≤ C₀ * torusEps d N α ^ 2 → ∀ v w : Torus d N, v ≠ w →
                ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
                  |polyTwo (γ A) deg p r -
                    (if A = {v, w} then 2 * bStar lam p r * torusStep α (v - w) ^ 3 else 0)|
                  ≤ C * torusEps d N α ^ 2 * torusStep α (v - w) *
                    (torusStep α (v - w) + torusEps d N α ^ 2))

/-- **The first release step alone**, a premise for densities further below `s` (lines 307-313 of
the text): at every reached site it already gives the leading part of `A_0`. -/
def FirstReleaseEnd : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
          sOf lam - 2 * torusEps d N α ≤ r → r ≤ sOf lam →
            ∀ β : Torus d N → ℕ, β ≠ 0 →
              (aZero lam p r (torusStep (d := d) (N := N) α) - C * torusEps d N α ^ 3)
                  * reachMean d N lam α r p β
                ≤ excess d N lam α r p β

/-! ## What the forest hands to the end of the argument -/

/-- **`eq:combined`** (lines 286-289) as far as the end of the argument uses it, with
`A_* = A_0 + a_f`.

The nonnegative terms `c Z + c B_3` of the text give the lower bound `-C ε^q T`; for one particle
added to the sleepers at strong killing they are themselves at most `C ε^q T`, which gives the two
sided bound. `A_*` is close to `A_0` and, uniformly in `p`, to a Laurent polynomial of bounded
degree. -/
def CombinedEnd : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ (C α₀ : ℝ) (K : ℕ), 0 < C ∧ 0 < α₀ ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - sOf lam| ≤ C₀ * torusEps d N α ^ 2 →
          ∃ Astar : ℝ → ℝ,
            (∃ (Q : Polynomial ℝ) (M : ℕ), Q.natDegree ≤ K ∧ M ≤ K ∧
              ∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
                |Astar p - Q.eval p / p ^ M| ≤ C * torusEps d N α ^ q) ∧
            (∀ p ∈ Set.Icc (1 / 16 : ℝ) 1,
              |Astar p - aZero lam p r (torusStep (d := d) (N := N) α)|
                ≤ C * torusEps d N α ^ 3) ∧
            ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ β : Torus d N → ℕ, β ≠ 0 →
              let T := reachMean d N lam α r p β
              let X := excess d N lam α r p β - Astar p * T
              X ≥ -(C * torusEps d N α ^ q * T) ∧
                (β = Pi.single 0 1 → p ≤ 1 / 8 → X ≤ C * torusEps d N α ^ q * T)

/-- **The end statement of the part on the forest**: from the rank identities, the linear system
and the release expansion. -/
def ForestEnd : Prop := RankEnd → AugEnd → ReleaseEnd → CombinedEnd

/-! ## The identification of the constants (lines 290-303) -/

/-- What the calibration gives: `eq:ident`, the expansion of `r_h` to second order, and the
independence of the lookback depth.

First clause: on large tori the scalar `A_*` of the forest, which may be taken at `p = 1` since it
is close to a Laurent polynomial on `[1/16, 1]`, agrees there with `A_h` up to `C ε^q`. It carries
the lower bound of `eq:combined` and the Laurent approximation of the same `A_*`, which the reverse
bound needs for `p` tending to `1`.

Second clause: `r_h = s + s u P^{*2}(0) + O(ε^3)`.

Third clause: two depths at least `q` give the same `r_h` up to `C ε^q`; the constant may depend
on both depths. -/
def IdentBound : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h → ∀ C₀ : ℝ, 0 < C₀ →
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
              ≤ C * torusEps d N α ^ q) ∧
  (∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h : ℕ, 4 ≤ q → q ≤ h →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h - (sOf lam + sOf lam * uOf lam * returnTwo d α)| ≤ C * eps d α ^ 3) ∧
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q h h' : ℕ, 4 ≤ q → q ≤ h → q ≤ h' →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |rCrit d lam α h' - rCrit d lam α h| ≤ C * eps d α ^ q

/-- The torus normalizing constant and `P^{*2}(0)` tend to those of the lattice. -/
def WalkLimit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ α ∈ Set.Ioc (0 : ℝ) (1 / 4),
    Tendsto (fun m : ℕ => torusEps d (2 * m + 1) α) atTop (𝓝 (eps d α)) ∧
    Tendsto (fun m : ℕ => ∑ x : Torus d (2 * m + 1), torusStep α x ^ 2) atTop
      (𝓝 (returnTwo d α)) ∧
    ∀ᶠ m : ℕ in atTop, eps d α ≤ torusEps d (2 * m + 1) α

end StageB
end ArwLongrange
