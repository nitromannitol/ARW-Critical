/-
The release expansion (lines 213-221 of the text), the part which takes nothing from the step law but
that it is a probability: the three rules as a linear step on terms `(S, F, C)`, the coefficient
measure after `a` releases, the truncated release as a tree of addresses, and thirteen rows.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.
-/
import LongRange.StageBReleaseModel
import LongRange.StageBStepOneEnd

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-! ## The coefficient measure -/

section Defs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A term `(S, F, C)`: the held sites, the flags and the centred bits. -/
abbrev Term (V : Type) := Finset V × Finset V × Finset V

/-- The centres: flags of held sites are expanded around `0`, bits of other sites around `r`. -/
def rho (H : Finset V) (r : ℝ) : V → ℝ := fun i => if i ∈ H then 0 else r

/-- The coefficient of `∏ i ∈ B, (x i - ρ i)` in the function `f` on the cube. -/
def cf (ρ : V → ℝ) (f : (V → Bool) → ℝ) (B : Finset V) : ℝ :=
  ∑ x : V → Bool, f x * ∏ i,
    if i ∈ B then (if x i then 1 else -1) else (if x i then ρ i else 1 - ρ i)

/-- The stored bits read off the coordinates `x` (flags on `H`, bits elsewhere): a held site holds
the bit one if it was reached or was asleep at the start (`z`). -/
def heldBits (H : Finset V) (x z : V → Bool) : V → Bool :=
  fun i => if i ∈ H then x i || z i else x i

/-- The coordinates of a state with held particles on `H`. -/
def coordOf (H : Finset V) (ζ : Conf V) : V → Bool :=
  fun i => if i ∈ H then decide (actives (ζ i) = 1) else decide (ζ i = none)

/-- The mean, over the truncated release of `j`, of the product of the flags of `F` after the
release and of `g`, as a function of the coordinates before it. The initial bits of the held sites
which were not reached are averaged out; the flags after the release come by inclusion and
exclusion over the sites to which no delivery goes. -/
def phiRel (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (H F : Finset V) (j : V) (g : (V → Bool) → ℝ)
    (x : V → Bool) : ℝ :=
  ∑ z : V → Bool, patWeight r z * ∑ E ∈ F.powerset,
    (-1 : ℝ) ^ E.card * (∏ i ∈ E, if x i then (0 : ℝ) else 1) *
      relTrunc P s p D H E j g (heldBits H x z)

/-- The centred bits of `C`, as a function of the stored bits. -/
def bitsProd (r : ℝ) (C : Finset V) : (V → Bool) → ℝ :=
  fun b => ∏ c ∈ C, ((if b c then (1 : ℝ) else 0) - r)

/-- The function of rule (1): release `j` from `(S, F, C)`. -/
def phiOne (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (S F C : Finset V) (j : V) :
    (V → Bool) → ℝ :=
  phiRel P s p r D S F j (bitsProd r C)

/-- The function of a gain: how much the product of the flags of `F` grows when `j ∈ E` is
released with `E.erase j` held. -/
def phiGain (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (E : Finset V) (j : V) (F : Finset V) :
    (V → Bool) → ℝ :=
  fun x => phiRel P s p r D (E.erase j) F j (fun _ => 1) x -
    ∏ i ∈ F, if x i then (1 : ℝ) else 0

/-- The terms produced by releasing `j` with `H` held, for the function `f` of the coordinates. -/
def put (r : ℝ) (H : Finset V) (j : V) (f : (V → Bool) → ℝ) (τ' : Term V) : ℝ :=
  ∑ B : Finset V,
    if τ' = (insert j H, insert j (B ∩ H), B \ insert j H) then cf (rho H r) f B else 0

/-- The mean of `f` of the coordinates over the states with `H` and `j` held in which `j` is
reached. -/
def relMean (N : Data V) (r : ℝ) (β : V → ℕ) (H : Finset V) (j : V) (f : (V → Bool) → ℝ) : ℝ :=
  pmean N r β (StepOne.two (insert j H)) Finset.univ
    (fun ζ => if actives (ζ j) = 1 then f (coordOf H ζ) else 0)

/-- Rule (1): `j` uniform in `C`. -/
def stepOne (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (S F C : Finset V) (τ' : Term V) : ℝ :=
  (C.card : ℝ)⁻¹ * ∑ j ∈ C, put r S j (phiOne P s p r D S F C j) τ'

/-- The terms of the gain `G(E, j, F)`. -/
def gain (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (E : Finset V) (j : V) (F : Finset V)
    (τ' : Term V) : ℝ :=
  put r (E.erase j) j (phiGain P s p r D E j F) τ'

/-- `gammaN n E F` with `n = |E \ F|`: the sites of `E \ F` are deleted one at a time in a uniform
order. -/
def gammaN (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) : ℕ → Finset V → Finset V → Term V → ℝ
  | 0, _, _, _ => 0
  | n + 1, E, F, τ' =>
    ((E \ F).card : ℝ)⁻¹ * ∑ j ∈ E \ F,
      (gain P s p r D E j F τ' + gammaN P s p r D n (E.erase j) F τ')

/-- The terms of `D(F, F, ∅) - D(E, F, ∅)`. -/
def gamma (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (E F : Finset V) (τ' : Term V) : ℝ :=
  gammaN P s p r D (E \ F).card E F τ'

/-- One release step: rule (1) if there is a centred bit, else rules (2) and (3). -/
def step (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (τ τ' : Term V) : ℝ :=
  if τ.2.2 = ∅ then
    -gamma P s p r D τ.1 τ.2.1 τ' +
      ∑ E ∈ τ.2.1.powerset, ∑ E' ∈ E.ssubsets.erase ∅,
        (-1 : ℝ) ^ (E.card + E'.card) * gamma P s p r D E E' τ'
  else stepOne P s p r D τ.1 τ.2.1 τ.2.2 τ'

/-- The coefficient measure after `a` releases, summed over the roots. -/
def mu (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) : ℕ → Term V → ℝ
  | 0, τ => if ∃ v : V, τ = (∅, ∅, {v}) then 1 else 0
  | a + 1, τ' => ∑ τ : Term V, mu P s p r D a τ * step P s p r D τ τ'

/-- The coefficient of the set `A` after at most `q - 1` releases. -/
def coef (q : ℕ) (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (A : Finset V) : ℝ :=
  ∑ a ∈ Finset.Ico 1 q, ∑ S : Finset V, mu P s p r D a (S, A, ∅)

/-- What is kept of a term: `Q(F)` when no centred bit is left. -/
def kept (N : Data V) (r : ℝ) (β : V → ℕ) (τ : Term V) : ℝ :=
  if τ.2.2 = ∅ then reach N r β τ.2.1 else 0

/-- The value of a term. -/
def dval (N : Data V) (r : ℝ) (β : V → ℕ) (τ : Term V) : ℝ :=
  bigD N r β τ.1 τ.2.1 τ.2.2

/-- What one release step misses. All the content of the rules is in the bounds on this. -/
def err (P : V → V → ℝ) (p lam r : ℝ) (D : ℕ) (β : V → ℕ) (τ : Term V) : ℝ :=
  dval (StepOne.chain P p lam) r β τ - kept (StepOne.chain P p lam) r β τ -
    ∑ τ' : Term V, step P (sOf lam) p r D τ τ' * dval (StepOne.chain P p lam) r β τ'

/-- `j` occurs in the term. -/
def Has (τ : Term V) (j : V) : Prop := j ∈ τ.1 ∨ j ∈ τ.2.1 ∨ j ∈ τ.2.2

instance (τ : Term V) (j : V) : Decidable (Has τ j) := by unfold Has; infer_instance

/-- A network with step law `P`. -/
def Net (P : V → V → ℝ) (p lam : ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) ∧ (∀ x y, P x y = P y x) ∧
    Admissible (StepOne.chain P p lam)

end Defs

/-! ## The identities and the errors -/

/-- **Interpolation and freshness** (line 215): the mean over the states with `j` held of a function
of the coordinates which does not read `j` is the sum of the values of the terms `put`.

-/
def InterpPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam r : ℝ) (β : V → ℕ),
    Net P p lam → 0 < p → p < 1 → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (H : Finset V) (j : V), j ∉ H → ∀ f : (V → Bool) → ℝ,
      (∀ x b, f (Function.update x j b) = f x) →
      relMean (StepOne.chain P p lam) r β H j f =
        ∑ τ' : Term V, put r H j f τ' * dval (StepOne.chain P p lam) r β τ'

/-- **Rule (1) with the truncated release** (lines 213 and 215): releasing `j ∈ C`, up to the
deliveries after the truncation.

-/
def RelOnePiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ S F C : Finset V, F ⊆ S → Disjoint S C → S.card < q → C.card ≤ 1 + q * 2 ^ (2 * q) →
    ∀ j ∈ C,
      |bigD (StepOne.chain P p lam) r β S F C -
          relMean (StepOne.chain P p lam) r β S j (phiOne P (sOf lam) p r (2 * q) S F C j)|
        ≤ K * ∑ x ∈ insert j (F ∪ C), bigZ P p lam (2 * q) r β j S x

/-- **Rule (2) with the truncated release** (line 213): the gain upon releasing `j ∈ E`.

-/
def RelGainPiece : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ q : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → p ∈ Set.Ico (1 / 16 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (E F : Finset V) (j : V), j ∈ E → F ⊆ E.erase j → E.card < q →
      |bigD (StepOne.chain P p lam) r β (E.erase j) F ∅ - bigD (StepOne.chain P p lam) r β E F ∅ -
          relMean (StepOne.chain P p lam) r β (E.erase j) j (phiGain P (sOf lam) p r (2 * q) E j F)|
        ≤ K * ∑ x ∈ insert j F, bigZ P p lam (2 * q) r β j (E.erase j) x

/-- **Rule (3)** (line 213): inclusion and exclusion for the union of the hits of `F`.

-/
def RuleThreePiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam r : ℝ) (β : V → ℕ),
    Net P p lam → 0 < p → p < 1 → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ F : Finset V, F.Nonempty →
      bigD (StepOne.chain P p lam) r β F F ∅ = reach (StepOne.chain P p lam) r β F +
        ∑ E ∈ F.powerset, ∑ E' ∈ E.ssubsets.erase ∅, (-1 : ℝ) ^ (E.card + E'.card) *
          (bigD (StepOne.chain P p lam) r β E' E' ∅ - bigD (StepOne.chain P p lam) r β E E' ∅)

/-- The first release from the root `v` misses exactly `E (ξ_v - η̂_v)` (lines 207-209), the
quantity which Step 1 bounds from both sides.

-/
def FirstErrPiece : Prop :=
  InterpPiece → ∀ (lam : ℝ), 0 < lam → ∀ (D : ℕ)
    (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p r : ℝ) (β : V → ℕ),
    Net P p lam → 0 < p → p < 1 → r ∈ Set.Icc (0 : ℝ) 1 → ∀ v : V,
      err P p lam r D β (∅, ∅, {v}) =
        ∑ a : V → Bool, patWeight r a *
          (StepOne.asleep (StepOne.chain P p lam) v (initConf β a) -
            StepOne.hatAsleep P p lam D v (initConf β a))

/-- A term with a flag at `j` is at most the probability that `j` is reached (line 221, the last
release).

-/
def DBoundPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam r : ℝ) (β : V → ℕ),
    Net P p lam → 0 < p → p < 1 → 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    ∀ S F C : Finset V, F ⊆ S → Disjoint S C → ∀ j ∈ F,
      |bigD (StepOne.chain P p lam) r β S F C| ≤ reach (StepOne.chain P p lam) r β {j}

/-! ## The terms which occur -/

/-- The terms after `a` releases have held sites with flags, centred bits elsewhere, and bounded
size.

-/
def SupportPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D a : ℕ) (τ : Term V),
    mu P s p r D a τ ≠ 0 →
      τ.2.1 ⊆ τ.1 ∧ Disjoint τ.1 τ.2.2 ∧ τ.1.card ≤ a ∧ (1 ≤ a → τ.2.1.Nonempty) ∧
        τ.2.2.card ≤ 1 + a * 2 ^ D

/-! ## The truncated release as a tree of addresses

A truncated release is a finite tree on the addresses of a binary heap: the step of address `k`
leads from the position of address `k / 2`. -/

/-- A coin which shows `true` with weight `t`. -/
def bw (t : ℝ) (b : Bool) : ℝ := if b then t else 1 - t

/-- What a truncated release has done so far: the stored bits, the flags and the occupied
addresses. -/
structure TrSt (V : Type) where
  bit : V → Bool
  flag : V → Bool
  occ : Finset ℕ

section Tree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of particles emitted by a delivery to `y`: the new bit is `b`; `z` says whether a
held site which was not reached held a sleeper. -/
def trEmit (H : Finset V) (y : V) (b z : Bool) (σ : TrSt V) : ℕ :=
  if y ∈ H then (if σ.flag y then 1 else z.toNat) else 1 + (σ.bit y).toNat - b.toNat

/-- The delivery of address `k` to `y`; the jumps of the two children are kept if `r₁`, `r₂`. -/
def trNext (H : Finset V) (y : V) (k : ℕ) (b z r₁ r₂ : Bool) (σ : TrSt V) : TrSt V where
  bit := if y ∈ H then σ.bit else Function.update σ.bit y b
  flag := Function.update σ.flag y true
  occ := σ.occ ∪ (if 1 ≤ trEmit H y b z σ ∧ r₁ then {2 * k} else ∅)
    ∪ (if 2 ≤ trEmit H y b z σ ∧ r₂ then {2 * k + 1} else ∅)

/-- The mean of `f` after the delivery of address `k` to `y`. -/
def trStep (s p r : ℝ) (H : Finset V) (y : V) (k : ℕ) (f : TrSt V → ℝ) (σ : TrSt V) : ℝ :=
  ∑ b : Bool, ∑ z : Bool, ∑ r₁ : Bool, ∑ r₂ : Bool,
    bw s b * bw r z * bw p r₁ * bw p r₂ * f (trNext H y k b z r₁ r₂ σ)

/-- The mean of `g` after the addresses `k, ..., k + n - 1`, when address `l` delivers to `X l`. -/
def treeRun (s p r : ℝ) (H : Finset V) (X : ℕ → V) (g : TrSt V → ℝ) : ℕ → ℕ → TrSt V → ℝ
  | 0, _, σ => g σ
  | n + 1, k, σ =>
    if k ∈ σ.occ then trStep s p r H (X k) k (treeRun s p r H X g n (k + 1)) σ
    else treeRun s p r H X g n (k + 1) σ

/-- The same with the step of an address drawn when the address is processed; `src l` is the site
which the jump of address `l` leaves. -/
def seqRun (P : V → V → ℝ) (s p r : ℝ) (H : Finset V) (g : TrSt V → ℝ) :
    ℕ → ℕ → (ℕ → V) → TrSt V → ℝ
  | 0, _, _, σ => g σ
  | n + 1, k, src, σ =>
    if k ∈ σ.occ then
      ∑ y, P (src k) y * trStep s p r H y k
        (seqRun P s p r H g n (k + 1)
          (Function.update (Function.update src (2 * k) y) (2 * k + 1) y)) σ
    else seqRun P s p r H g n (k + 1) src σ

/-- The first bit of the released site `j`: it stays, or its jump is kept and address `1` is
occupied. The coordinates `x` are the bits, and on the held set the flags. -/
def trStart (s p : ℝ) (j : V) (x : V → Bool) (f : TrSt V → ℝ) : ℝ :=
  ∑ b : Bool, ∑ r₁ : Bool, bw s b * bw p r₁ *
    f ⟨Function.update x j b, Function.update x j true, if !b && r₁ then {1} else ∅⟩

/-- The release of `j` truncated at depth `D`, steps drawn on the way. -/
def seqVal (P : V → V → ℝ) (s p r : ℝ) (D : ℕ) (H : Finset V) (j : V) (x : V → Bool)
    (g : TrSt V → ℝ) : ℝ :=
  trStart s p j x (seqRun P s p r H g (2 ^ D - 1) 1 (fun _ => j))

/-- The release of `j` truncated at depth `D`, along given positions. -/
def treeVal (s p r : ℝ) (D : ℕ) (H : Finset V) (X : ℕ → V) (j : V) (x : V → Bool)
    (g : TrSt V → ℝ) : ℝ :=
  trStart s p j x (treeRun s p r H X g (2 ^ D - 1) 1)

/-- The product of the flags of `F` and of the centred bits of `C`. -/
def endProd (r : ℝ) (F C : Finset V) (σ : TrSt V) : ℝ :=
  (∏ i ∈ F, if σ.flag i then (1 : ℝ) else 0) * ∏ c ∈ C, ((if σ.bit c then (1 : ℝ) else 0) - r)

/-- Some address of depth below the truncation is at `y`, whether it is occupied or not. -/
def Visits (D : ℕ) (X : ℕ → V) (y : V) : Prop := ∃ k ∈ Finset.Ico 1 (2 ^ D), X k = y

end Tree

section Path

variable {V : Type} [Fintype V] [DecidableEq V] [AddCommGroup V]

/-- The positions of the addresses: `X 0 = j` and `X k = X (k / 2) + Y k`. -/
def heapPos (j : V) (Y : ℕ → V) : ℕ → V
  | 0 => j
  | k + 1 => heapPos j Y ((k + 1) / 2) + Y (k + 1)
termination_by k => k
decreasing_by omega

/-- The positions for the finitely many steps above the truncation. -/
def posY (D : ℕ) (j : V) (Y : Fin (2 ^ D) → V) : ℕ → V :=
  heapPos j (fun k => if h : k < 2 ^ D then Y ⟨k, h⟩ else 0)

/-- The weight of a choice of steps. -/
def pathW (P : V → V → ℝ) (D : ℕ) (Y : Fin (2 ^ D) → V) : ℝ := ∏ k, P 0 (Y k)

end Path

/-- **The release one delivery at a time is the tree** (line 215): the pending list of `val` in
breadth-first order is the list of the occupied addresses, and "no delivery to `E`" with inclusion
and exclusion gives the flags.

-/
def TreeQueuePiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (H F C : Finset V) (j : V), s ≠ 0 → F ⊆ H → j ∉ H → Disjoint H C →
    ∀ x : V → Bool, phiRel P s p r D H F j (bitsProd r C) x =
      seqVal P s p r D H j x (endProd r F C)

/-- **The steps can be drawn first** (independence of the steps of different addresses).

-/
def TreeFubiniPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [AddCommGroup V] (P : V → V → ℝ) (s p r : ℝ) (D : ℕ)
    (H : Finset V) (j : V) (x : V → Bool) (g : TrSt V → ℝ),
    (∀ a b z, P (a + z) (b + z) = P a b) → (∀ a, ∑ b, P a b = 1) →
    seqVal P s p r D H j x g =
      ∑ Y : Fin (2 ^ D) → V, pathW P D Y * treeVal s p r D H (posY D j Y) j x g

/-- **Bounded multilinear interpolation** (line 215): a function on the cube which reads the sites
of `T` only has coefficients on subsets of `T` only, with a bounded sum.

-/
def CubeCoefPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ρ : V → ℝ) (f : (V → Bool) → ℝ) (T : Finset V) (M : ℝ),
    (∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) → (∀ x x', (∀ i ∈ T, x i = x' i) → f x = f x') →
    (∀ x, |f x| ≤ M) →
    (∀ B, ¬B ⊆ T → cf ρ f B = 0) ∧ ∑ B : Finset V, |cf ρ f B| ≤ 3 ^ T.card * M

/-- The tree release is bounded and reads the flags of `F`, the bits of `C` and the visited sites.

-/
def TreeReadsPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ) (H F C : Finset V) (X : ℕ → V)
    (j : V), s ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
    (∀ x, |treeVal s p r D H X j x (endProd r F C)| ≤ 1) ∧
      ∀ x x' : V → Bool, (∀ i, i ∈ F ∨ (i ∈ C ∧ i ≠ j) ∨ Visits D X i → x i = x' i) →
        treeVal s p r D H X j x (endProd r F C) = treeVal s p r D H X j x' (endProd r F C)

/-- **A release which visits no site of the term** (line 213): the flags of `F` are unchanged, the
bit at `j`, if it is a centred bit of the term, is replaced by a fresh one, with mean `s - r`, and
the other centred bits are unchanged.

-/
def TreeNoHitPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (s p r : ℝ) (D : ℕ) (H F C : Finset V) (X : ℕ → V)
    (j : V), j ∉ F → (∀ y ∈ F ∪ C, ¬Visits D X y) → ∀ x : V → Bool,
    treeVal s p r D H X j x (endProd r F C) =
      (∏ i ∈ F, if x i then (1 : ℝ) else 0) *
        ((if j ∈ C then s - r else 1) * ∏ c ∈ C.erase j, ((if x c then (1 : ℝ) else 0) - r))

/-- **One monomial**: the coefficients of a product of the flags of `F` and the centred bits of `C`,
with the centres of `F` zero.

-/
def CubeMonoPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ρ : V → ℝ) (t : ℝ) (F C : Finset V), Disjoint F C →
    (∀ i ∈ F, ρ i = 0) → ∀ B,
      cf ρ (fun x => t * (∏ i ∈ F, if x i then (1 : ℝ) else 0) *
        ∏ c ∈ C, ((if x c then (1 : ℝ) else 0) - ρ c)) B = if B = F ∪ C then t else 0

end

end Release
end StageB
end ArwLongrange
