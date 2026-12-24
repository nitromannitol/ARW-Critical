/-
The release expansion (lines 213-221 of the text): the rows which take the properties of the step law,
and the end of the other rows, from which `ReleaseEnd` and `FirstReleaseEnd` follow. The definitions
and the rows which take nothing from the step law are in `StageBReleaseBasic`.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved. That the rows give
`ReleaseBlock` is compiled in `StageBReleaseRoot`.
-/
import LongRange.StageBRoot
import LongRange.StageBReleaseBasic

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-- What the bounds use of the step law: `ε` bounds its atoms, its second convolution power is at most
`c P` off the diagonal and `c ε^2` everywhere (`eq:walk`, lines 97 and 99), and with one factor
squared it is at most `c ε^2 P` off the diagonal (one of the two steps is at least half the
displacement, and the weights at half a distance are comparable). -/
structure Kernel {V : Type} [Fintype V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  shift : ∀ x y z, P (x + z) (y + z) = P x y
  symm : ∀ x y, P x y = P y x
  sum : ∀ x, ∑ y, P x y = 1
  diag : ∀ x, P x x = 0
  le : ∀ x y, P x y ≤ ε
  conv : ∀ x y, x ≠ y → ∑ z, P x z * P z y ≤ c * P x y
  sup : ∀ x y, ∑ z, P x z * P z y ≤ c * ε ^ 2
  sq : ∀ x y, x ≠ y → ∑ z, P x z ^ 2 * P z y ≤ c * ε ^ 2 * P x y

/-! ## R3: the identities and the errors -/

/-- What one release step misses is at most a sum of late return probabilities between sites of the
term (line 215). -/
def ErrBound : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ S F C : Finset V, F ⊆ S → Disjoint S C → S.card < q → C.card ≤ 1 + q * 2 ^ (2 * q) →
      |err P p lam r (2 * q) β (S, F, C)| ≤
        K * ∑ j, ∑ x,
          if Has (S, F, C) j ∧ Has (S, F, C) x then bigZ P p lam (2 * q) r β j ∅ x else 0

/-- The three rules together.

-/
def ErrPiece : Prop :=
  InterpPiece → RelOnePiece → RelGainPiece → RuleThreePiece → StepOne.HeldLe.{0} → ErrBound

/-! ## R4: the coefficients -/

/-- The torus step law is a `Kernel` with a constant which depends on `d` only, and `ε` is small for
small `α`.

-/
def KernelPiece : Prop :=
  WalkMassPiece → WalkTorusPiece → ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 1 ≤ c ∧ ∀ ε₀ : ℝ, 0 < ε₀ →
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 / 4 ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
        torusEps d N α ≤ ε₀ ∧ (∑ x : Torus d N, torusStep α x) = 1 ∧
        Kernel (fun x y : Torus d N => torusStep α (y - x)) (torusEps d N α) c ∧
        ∀ p lam : ℝ, 0 < p → p < 1 → 0 < lam → Admissible (torusChain d N α p lam)

/-! ## R4: the bounds of line 215 and `eq:many`, cut into rows

The measure after `a` releases is bounded, term by term, by one nonnegative weight on tuples of
labelled sites which covers the sites of the term. The weight is controlled by what it gives when one
or two labels are put at given sites. A release adds `2^D` labels: the landing sites of all addresses
of the truncated release. -/

section Classes

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The sites of a term. -/
def sites (τ : Term V) : Finset V := τ.1 ∪ τ.2.1 ∪ τ.2.2

/-- The terms which occur: flags on held sites, centred bits elsewhere, bounded size. -/
def Valid (q D : ℕ) (τ : Term V) : Prop :=
  τ.2.1 ⊆ τ.1 ∧ Disjoint τ.1 τ.2.2 ∧ τ.1.card < q ∧ τ.2.2.card ≤ 1 + q * 2 ^ D

/-- The class of a weight on tuples of labelled sites: with one label at a given site it has mass at
most `a`; with two labels at two given distinct sites at most `b P + e P^2`. -/
structure Slots (P : V → V → ℝ) (a b e : ℝ) {n : ℕ} (m : (Fin n → V) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ m x
  one : ∀ (i : Fin n) (z : V), ∑ x ∈ Finset.univ.filter (fun x => x i = z), m x ≤ a
  two : ∀ (i k : Fin n) (z w : V), i ≠ k → z ≠ w →
    ∑ x ∈ Finset.univ.filter (fun x => x i = z ∧ x k = w), m x ≤ b * P z w + e * P z w ^ 2

/-- `f` is bounded by a weight of the class `(a, b, e)` on `n` labels whose sites cover the term. -/
def Dom (P : V → V → ℝ) (n : ℕ) (a b e : ℝ) (f : Term V → ℝ) : Prop :=
  ∃ m : (Fin n → V) → ℝ, Slots P a b e m ∧
    ∀ τ : Term V, |f τ| ≤ ∑ x : Fin n → V, if sites τ ⊆ Finset.univ.image x then m x else 0

end Classes

/-- **A new label joined by a step** (the grafting of line 215): the weight stays in its class.

-/
def GrowPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c : ℝ),
    Kernel P ε c → 1 ≤ c → ∀ (n : ℕ) (m : (Fin n → V) → ℝ) (a b e : ℝ),
    0 ≤ a → 0 ≤ b → 0 ≤ e → Slots P a b e m → ∀ i : Fin n,
      Slots P a (a + c * b + c * ε ^ 2 * e) e
        (fun x : Fin (n + 1) → V => m (x ∘ Fin.castSucc) * P (x i.castSucc) (x (Fin.last n)))

/-- **The weight of a closed path** of `n + 2` steps (lines 217-221).

-/
def CyclePiece : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε : ℝ),
    Kernel P ε c →
      Slots P (c * ε ^ 2) (C * ε ^ 2) 1 (fun x : Fin (n + 2) → V => ∏ k, P (x k) (x (k + 1)))

/-- The bound for one entry of the release step: either no landing site is a site of the term, and
then rule (1) moves one centred bit to the flags with the factor `s - r`; or a site of the term is
hit, and the new term is covered by the old sites and the landing sites. -/
def StepBound : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q D : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (p r : ℝ),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → (∀ x y z, P (x + z) (y + z) = P x y) →
    p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ τ : Term V, Valid q D τ → ∀ τ' : Term V,
      |step P (sOf lam) p r D τ τ'| ≤
        (if ∃ j ∈ τ.2.2, τ' = (insert j τ.1, insert j τ.2.1, τ.2.2.erase j)
          then |sOf lam - r| else 0) +
        K * ∑ j ∈ sites τ, ∑ Y : Fin (2 ^ D) → V, pathW P D Y *
          (open Classical in
            if (∃ y ∈ sites τ, Visits D (posY D j Y) y) ∧
                sites τ' ⊆ sites τ ∪ (Finset.range (2 ^ D)).image (posY D j Y) then 1 else 0)

/-- The coefficients are polynomials in `p` and `r` of bounded degree, translation invariant, with
bounded norm per site (lines 184-186).

-/
def PolyPiece : Prop :=
  SupportPiece → StepBound → GrowPiece → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q → ∀ c : ℝ, 1 ≤ c →
    ∃ (deg : ℕ) (B ε₀ : ℝ), 0 < ε₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε : ℝ),
    Kernel P ε c → ε ≤ ε₀ → ∃ γ : Finset V → ℕ → ℕ → ℝ,
      (∀ (A : Finset V) (p r : ℝ),
        coef q P (sOf lam) p r (2 * q) A = polyTwo (γ A) deg p r) ∧
      (∀ (A : Finset V) (z : V) (i j : ℕ), γ (A.image (· + z)) i j = γ A i j) ∧
      ∀ v : V, ∑ A ∈ Finset.univ.filter (fun A => v ∈ A),
        ∑ i ∈ Finset.range (deg + 1), ∑ j ∈ Finset.range (deg + 1), |γ A i j| ≤ B

def StepRowPiece : Prop :=
  TreeQueuePiece → TreeFubiniPiece → TreeReadsPiece → TreeNoHitPiece → CubeCoefPiece →
    CubeMonoPiece → StepBound

/-- The bounds of line 215 and `eq:many` (lines 217-221): sums of the coefficient measure over the
terms through one and through two given sites. It follows from the rows above by `SlotAsmPiece`. -/
def SlotBound : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 1 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → ε ≤ ε₀ → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ 2 * ε → ∀ a ∈ Finset.Icc 1 q,
      (∀ j : V, (∑ τ : Term V, if Has τ j then |mu P (sOf lam) p r (2 * q) a τ| else 0)
          ≤ C * ε ^ a ∧
        (2 ≤ a → (∑ τ : Term V, if Has τ j then |mu P (sOf lam) p r (2 * q) a τ| else 0)
          ≤ C * ε ^ (a + 1))) ∧
      ∀ j x : V, j ≠ x →
        (∑ τ : Term V, if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0)
          ≤ C * ε ^ a * P j x ∧
        (2 ≤ a →
          (∑ τ : Term V, if Has τ j ∧ Has τ x then |mu P (sOf lam) p r (2 * q) a τ| else 0)
            ≤ C * ε ^ (a - 1) * P j x * (P j x + ε ^ 2))

/-- One release maps the class `(a, b, e)` into `(C ε a, C ε (a + b + ε^2 e), C ε e)`. -/
def MassStep : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (q D n : ℕ) (c : ℝ), 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ 2 * ε → ∀ a b e : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ e → ∀ f : Term V → ℝ,
      Dom P n a b e f → (∀ τ, f τ ≠ 0 → Valid q D τ) →
      Dom P (n + 2 ^ D) (C * ε * a) (C * ε * (a + b + ε ^ 2 * e)) (C * ε * e)
        (fun τ' => ∑ τ : Term V, f τ * step P (sOf lam) p r D τ τ')

def StepDomPiece : Prop := GrowPiece → StepBound → MassStep

/-- After the first release, the terms which release again are bounded by a weight in which a closed
path returns to the root. -/
def FirstDom : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ (D : ℕ) (c : ℝ), 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → ε ≤ 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ 2 * ε →
      Dom P (2 ^ D) (C * ε ^ 2) (C * ε ^ 2) C
        (fun τ => if ∃ v : V, τ = ({v}, {v}, ∅) then 0 else mu P (sOf lam) p r D 1 τ)

def FirstDomPiece : Prop := GrowPiece → CyclePiece → StepBound → FirstDom

/-- **`SlotBound` from the classes**: induction on the number of releases. The term
`({v}, {v}, ∅)` releases nothing further.

-/
def SlotAsmPiece : Prop := GrowPiece → MassStep → FirstDom → SupportPiece → SlotBound

/-! ## Rows of the first and the second release (R5, R7: given out later) -/

/-- `eq:first` (line 227): the first release gives the leading part of `A_0`. -/
def FirstCoefPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        |r - sOf lam| ≤ 2 * torusEps d N α →
        |(∑ S : Finset (Torus d N),
              mu (fun x y => torusStep α (y - x)) (sOf lam) p r (2 * q) 1 (S, {0}, ∅)) -
            aZero lam p r (torusStep (d := d) (N := N) α)| ≤ C * torusEps d N α ^ 3

/-- `eq:pair` and `eq:pairerr` (lines 190-198) for the first two releases. -/
def PairPiece : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ C₀ : ℝ, 0 < C₀ →
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      ∀ p ∈ Set.Ico (1 / 16 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        |r - sOf lam| ≤ C₀ * torusEps d N α ^ 2 → ∀ v w : Torus d N, v ≠ w →
        ∑ A ∈ Finset.univ.filter (fun A => v ∈ A ∧ w ∈ A),
          |coef 3 (fun x y => torusStep α (y - x)) (sOf lam) p r (2 * q) A -
              (if A = {v, w} then 2 * bStar lam p r * torusStep α (v - w) ^ 3 else 0)|
          ≤ C * torusEps d N α ^ 2 * torusStep α (v - w) *
              (torusStep α (v - w) + torusEps d N α ^ 2)

/-- The first release alone (lines 305-313). -/
def FirstReleasePiece : Prop :=
  BridgeEnd → WalkMassPiece → WalkTorusPiece → FirstReleaseEnd

end

end Release
end StageB
end ArwLongrange
