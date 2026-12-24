/-
The first release sharply (`eq:first`, `A_0`) and the second release (`b_*`, `eq:pair`, `eq:pairerr`):
the rows from which `FirstCoefPiece`, `PairPiece` and `FirstReleasePiece` of `StageBRelease` follow.

A truncated release is written as a finite tree on the addresses of a binary heap: the step of
address `k` leads from the position of address `k / 2`. All probabilities of paths are finite sums
over the steps.

STATEMENTS ONLY: definitions and `def ... : Prop`. No row is proved here. The theorems at the end
only apply the rows to each other.
-/
import LongRange.StageBRelease
import LongRange.WalkMassPiece
import LongRange.Model.WalkTorusPiece

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-! ## Late returns and probabilities of paths

The tree of addresses (`TrSt`, `treeVal`, `endProd`, `Visits`, `posY`, `pathW`) is in
`StageBReleaseBasic`. -/

section Tree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The first release from `j` returns to `j` twice at depth two, or once later. -/
def LateHit (D : ℕ) (X : ℕ → V) (j : V) : Prop :=
  (X 2 = j ∧ X 3 = j) ∨ ∃ k ∈ Finset.Ico 4 (2 ^ D), X k = j

end Tree

section Path

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

open Classical in
/-- The weight of the choices of steps with the property `E`. -/
def pathProb (P : V → V → ℝ) (D : ℕ) (E : (Fin (2 ^ D) → V) → Prop) : ℝ :=
  ∑ Y : Fin (2 ^ D) → V, pathW P D Y * if E Y then 1 else 0

end Path

/-! ## The coefficients of the first and of the second release -/

section Coef

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The leading coefficient of the first release from `v` (`eq:first`): `B = ∅` gives the scalar,
`B = {i}` the coefficient of the centred bit of `i`. -/
def lead (s p r : ℝ) (P : V → V → ℝ) (v : V) (B : Finset V) : ℝ :=
  (if B = ∅ then s - r + s * (1 - s) * p ^ 2 * (1 - s + r) * ∑ i, P v i ^ 2 else 0) +
    ∑ i, if B = {i} then s * (1 - s) * p ^ 2 * P v i ^ 2 else 0

/-- The value of the first release along given positions, up to the late hits. -/
def mPath (s p r : ℝ) (X : ℕ → V) (j : V) (x : V → Bool) : ℝ :=
  s - r + s * (1 - s) * p ^ 2 *
    ((if X 2 = j then (1 - s) + s * (if x (X 1) then 1 else 0) else 0) +
      (if X 3 = j then (1 - s) * (if x (X 1) then 1 else 0) else 0))

/-- The second release, of `w` with `v` held: the coefficient of the flag of `v`. -/
def val2 (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v w : V) (C : Finset V) : ℝ :=
  cf (rho {v} r) (phiOne P s p r D {v} {v} C w) {v}

/-- The same along given positions. -/
def tval2 (s p r : ℝ) (D : ℕ) (v : V) (X : ℕ → V) (w : V) (C : Finset V) : ℝ :=
  cf (rho {v} r) (fun x => treeVal s p r D {v} X w x (endProd r {v} C)) {v}

/-- The part of the pair coefficient in which `v` is released first and `w` second. -/
def pairT (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v w : V) : ℝ :=
  ∑ C ∈ Finset.univ.filter (fun C : Finset V => w ∈ C ∧ v ∉ C),
    (C.card : ℝ)⁻¹ * mu P s p r D 1 ({v}, {v}, C) * val2 P s p r D v w C

end Coef

/-- The third convolution power of the step law is at most `c ε^3` (`eq:walk`). `Kernel` has the
second power only. -/
def Sup3 {V : Type} [Fintype V] (P : V → V → ℝ) (ε c : ℝ) : Prop :=
  ∀ x y, ∑ a, ∑ b, P x a * P a b * P b y ≤ c * ε ^ 3

/-! ## Rows: the first release (lines 223-229) -/

/-- The coefficient measure after one release.

-/
def LevelOnePiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ),
    (∀ (v : V) (B : Finset V), v ∉ B →
      mu P s p r D 1 ({v}, {v}, B) = cf (fun _ => r) (phiOne P s p r D ∅ ∅ {v} v) B) ∧
    ∀ τ : Term V, mu P s p r D 1 τ ≠ 0 → ∃ v, τ.1 = {v} ∧ τ.2.1 = {v} ∧ v ∉ τ.2.2

/-- Without a late hit the value along a path is the leading one: only the two returns at depth two
count.

-/
def FirstPathPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ), 2 ≤ D →
    ∀ (X : ℕ → V) (j : V), X 1 ≠ j → ¬LateHit D X j →
    ∀ x : V → Bool, treeVal s p r D ∅ X j x (endProd r ∅ {j}) = mPath s p r X j x

/-- The mean over the steps of the coefficients of the leading value is `eq:first`.

-/
def MeanLeadPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε c s p r : ℝ)
    (D : ℕ), Kernel P ε c → 2 ≤ D → ∀ (v : V) (B : Finset V),
    ∑ Y : Fin (2 ^ D) → V, pathW P D Y * cf (fun _ => r) (mPath s p r (posY D v Y) v) B =
      lead s p r P v B

/-- A late hit has probability `O(ε^3)` (line 229).

-/
def PathOnePiece : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε : ℝ),
    Kernel P ε c → Sup3 P ε c → ∀ v : V,
      pathProb P (2 * q) (fun Y => LateHit (2 * q) (posY (2 * q) v Y) v) ≤ C * ε ^ 3

/-- A late hit together with a visit to a given site `w`.

-/
def PathTwoPiece : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε : ℝ),
    Kernel P ε c → Sup3 P ε c → ∀ v w : V, v ≠ w →
      pathProb P (2 * q) (fun Y => LateHit (2 * q) (posY (2 * q) v Y) v ∧
        Visits (2 * q) (posY (2 * q) v Y) w) ≤ C * ε ^ 2 * P v w

/-- The error of `eq:first` in coefficient norm (line 229). -/
def FactOne : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → Sup3 P ε c → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ 2 * ε → ∀ v : V,
      ∑ B : Finset V, |mu P (sOf lam) p r (2 * q) 1 ({v}, {v}, B) - lead (sOf lam) p r P v B|
        ≤ C * ε ^ 3

/-- The same error on the coefficients which contain a given other site `w` (lines 231-233). -/
def FactTwo : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → Sup3 P ε c → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    |r - sOf lam| ≤ 2 * ε → ∀ v w : V, v ≠ w →
      ∑ B ∈ Finset.univ.filter (fun B : Finset V => w ∈ B),
        |mu P (sOf lam) p r (2 * q) 1 ({v}, {v}, B) - lead (sOf lam) p r P v B|
        ≤ C * ε ^ 2 * P v w

/-- The two facts on the first release from the tree.

-/
def FirstFactsPiece : Prop :=
  LevelOnePiece → TreeQueuePiece → TreeFubiniPiece → CubeCoefPiece → TreeReadsPiece →
    FirstPathPiece → MeanLeadPiece → PathOnePiece → PathTwoPiece → FactOne ∧ FactTwo

/-- The torus step law satisfies `Sup3`.

-/
def Sup3TorusPiece : Prop :=
  WalkMassPiece → WalkTorusPiece → ∀ d : ℕ, 1 ≤ d → ∃ c α₀ : ℝ, 1 ≤ c ∧ 0 < α₀ ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Odd N →
      Sup3 (fun x y : Torus d N => torusStep α (y - x)) (torusEps d N α) c

/-- `FirstCoefPiece` from the error of the first release.

-/
def FirstCoefAsmPiece : Prop :=
  FactOne → LevelOnePiece → KernelPiece → Sup3TorusPiece → WalkMassPiece → WalkTorusPiece →
    FirstCoefPiece

/-! ## Rows: the second release (line 235) -/

/-- Along a path which never comes back to `w`: nothing happens at `v`, or the first jump goes to
`v`.

-/
def SecondLeadPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ), 1 ≤ D →
    ∀ (X : ℕ → V) (v w : V), v ≠ w → ¬Visits D X w →
      (¬Visits D X v → tval2 s p r D v X w {w} = s - r) ∧
      (X 1 = v → tval2 s p r D v X w {w} = s - r + r * (1 - s) * p)

/-- With a further centred bit: an unvisited site gives zero, and one visit to it gives a second
factor `s - r`.

-/
def SecondZeroPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ),
    s ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (X : ℕ → V) (v w : V) (C : Finset V), v ≠ w → w ∈ C → v ∉ C →
      ((∃ y ∈ C, y ≠ w ∧ ¬Visits D X y) → tval2 s p r D v X w C = 0) ∧
      ∀ y : V, C = {w, y} → y ≠ w → ¬Visits D X v → ¬Visits D X w →
        (∃! k, k ∈ Finset.Ico 1 (2 ^ D) ∧ X k = y) → |tval2 s p r D v X w C| ≤ |s - r|

/-- Probabilities that given addresses are at given sites, with `j` the released site.

-/
def SitePiece : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε : ℝ),
    Kernel P ε c → ∀ j : V,
      (∀ k ∈ Finset.Ico 1 (2 ^ (2 * q)), ∀ a : V,
        pathProb P (2 * q) (fun Y => posY (2 * q) j Y k = a) ≤ C * ε ∧
          (a ≠ j → pathProb P (2 * q) (fun Y => posY (2 * q) j Y k = a) ≤ C * P j a)) ∧
      (∀ k ∈ Finset.Ico 2 (2 ^ (2 * q)), ∀ a : V,
        pathProb P (2 * q) (fun Y => posY (2 * q) j Y k = a) ≤ C * ε ^ 2) ∧
      ∀ k ∈ Finset.Ico 1 (2 ^ (2 * q)), ∀ l ∈ Finset.Ico 1 (2 ^ (2 * q)), k ≠ l → ∀ a b : V,
        pathProb P (2 * q) (fun Y => posY (2 * q) j Y k = a ∧ posY (2 * q) j Y l = b)
          ≤ C * ε ^ 2

/-- The second release when `w` is the only centred bit. -/
def FactThree : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 → ∀ v w : V, v ≠ w →
      |val2 P (sOf lam) p r (2 * q) v w {w} - (sOf lam - r) - r * (1 - sOf lam) * p * P v w|
        ≤ C * ε ^ 2

/-- The second release with further centred bits. -/
def FactFour : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ),
    Kernel P ε c → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 → |r - sOf lam| ≤ 2 * ε →
    ∀ (v w : V) (C' : Finset V), v ≠ w → w ∈ C' → v ∉ C' → 2 ≤ C'.card →
      |val2 P (sOf lam) p r (2 * q) v w C'| ≤ C * ε ^ 2

/-- The two facts on the second release from the tree.

-/
def SecondFactsPiece : Prop :=
  TreeQueuePiece → TreeFubiniPiece → TreeReadsPiece → SecondLeadPiece → SecondZeroPiece →
    SitePiece → FactThree ∧ FactFour

/-- The coefficient of a set through `v` and `w` after at most two releases (lines 190-192).

-/
def LevelTwoPiece : Prop :=
  LevelOnePiece →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (v w : V), v ≠ w →
    mu P s p r D 2 ({v, w}, {v, w}, ∅) = pairT P s p r D v w + pairT P s p r D w v ∧
    ∀ A : Finset V, v ∈ A → w ∈ A →
      coef 3 P s p r D A = if A = {v, w} then mu P s p r D 2 ({v, w}, {v, w}, ∅) else 0

/-- `PairPiece` from the four facts: the leading term is `2 b_* P^3`.

-/
def PairAsmPiece : Prop :=
  FactTwo → FactThree → FactFour → LevelOnePiece → LevelTwoPiece → KernelPiece → Sup3TorusPiece →
    WalkMassPiece → WalkTorusPiece → PairPiece

/-! ## Rows: the first release alone (lines 305-313) -/

/-- Along a path the flag of the held site `v` times the centred bit of `i` is nonnegative for
`r ≤ s`, unless the release of `i` visits `v` or `i`.

-/
def LowPathPiece : Prop :=
  TreeReadsPiece →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ),
    s ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 → r ≤ s →
    ∀ (X : ℕ → V) (v i : V), v ≠ i → ∀ x : V → Bool,
      open Classical in
      -(if Visits D X v ∨ Visits D X i then (1 : ℝ) else 0)
        ≤ treeVal s p r D {v} X i x (endProd r {v} {i})

/-- `E[I_v η_i^{v}] - r Q(v)` is at least minus the probability of a new visit and the late
returns (line 309). -/
def LowBound : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, 4 ≤ q → ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (ε p r : ℝ)
      (β : V → ℕ),
    Kernel P ε c → Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    r ≤ sOf lam → ∀ v i : V, v ≠ i →
      -(C * ((P v i + ε ^ 2) * reach (StepOne.chain P p lam) r β {i} +
          bigZ P p lam (2 * q) r β i {v} v + bigZ P p lam (2 * q) r β i {v} i))
        ≤ bigD (StepOne.chain P p lam) r β {v} {v} {i}

/-- `LowBound` from the release of `i` with `v` held.

-/
def LowAsmPiece : Prop :=
  RelOnePiece → DBoundPiece → TreeQueuePiece → TreeFubiniPiece → TreeReadsPiece → LowPathPiece →
    SitePiece → StepOne.StabMonoAt.{0} → LowBound

/-- `FirstReleasePiece`: the leading part from `eq:first`, the other terms from `LowBound`, and the
errors absorbed by the signed first-release error.

-/
def FirstReleaseAsmPiece : Prop :=
  LowBound → FactOne → LevelOnePiece → InterpPiece → FirstErrPiece → DBoundPiece →
    RuleThreePiece → StepOne.HeldLe.{0} → FirstErrorTorus → LateNearbyTorus → ReleaseModelEnd →
    KernelPiece → Sup3TorusPiece → FirstReleasePiece

/-! ## The rows give the three ends -/

theorem firstCoef_of_rows (hA : FirstCoefAsmPiece) (hF : FirstFactsPiece) (h1 : LevelOnePiece)
    (hq : TreeQueuePiece) (hfu : TreeFubiniPiece) (hc : CubeCoefPiece) (hr : TreeReadsPiece)
    (hp : FirstPathPiece) (hm : MeanLeadPiece) (ho : PathOnePiece) (ht : PathTwoPiece)
    (hk : KernelPiece) (h3 : Sup3TorusPiece) : FirstCoefPiece :=
  hA (hF h1 hq hfu hc hr hp hm ho ht).1 h1 hk h3 WalkMassPiece_holds WalkTorusPiece_holds

theorem pair_of_rows (hA : PairAsmPiece) (hF : FirstFactsPiece) (hS : SecondFactsPiece)
    (h1 : LevelOnePiece) (h2 : LevelTwoPiece) (hq : TreeQueuePiece) (hfu : TreeFubiniPiece)
    (hc : CubeCoefPiece) (hr : TreeReadsPiece) (hp : FirstPathPiece) (hm : MeanLeadPiece)
    (ho : PathOnePiece) (ht : PathTwoPiece) (hsl : SecondLeadPiece) (hsz : SecondZeroPiece)
    (hsi : SitePiece) (hk : KernelPiece) (h3 : Sup3TorusPiece) : PairPiece :=
  hA (hF h1 hq hfu hc hr hp hm ho ht).2 (hS hq hfu hr hsl hsz hsi).1 (hS hq hfu hr hsl hsz hsi).2
    h1 h2 hk h3 WalkMassPiece_holds WalkTorusPiece_holds

theorem firstRelease_of_rows (hA : FirstReleaseAsmPiece) (hL : LowAsmPiece)
    (hF : FirstFactsPiece) (h1 : LevelOnePiece) (hq : TreeQueuePiece) (hfu : TreeFubiniPiece)
    (hc : CubeCoefPiece) (hr : TreeReadsPiece) (hp : FirstPathPiece) (hm : MeanLeadPiece)
    (ho : PathOnePiece) (ht : PathTwoPiece) (hlp : LowPathPiece) (hsi : SitePiece)
    (hk : KernelPiece) (h3 : Sup3TorusPiece) (hi : InterpPiece) (hre : RelOnePiece)
    (hfe : FirstErrPiece) (hdb : DBoundPiece) (h33 : RuleThreePiece)
    (hmono : StepOne.StabMonoAt.{0}) (hheld : StepOne.HeldLe.{0}) (herr : FirstErrorTorus)
    (hlate : LateNearbyTorus) (hmod : ReleaseModelEnd) : FirstReleasePiece :=
  hA (hL hre hdb hq hfu hr hlp hsi hmono) (hF h1 hq hfu hc hr hp hm ho ht).1 h1 hi hfe hdb h33
    hheld herr hlate hmod hk h3

end

end Release
end StageB
end ArwLongrange
