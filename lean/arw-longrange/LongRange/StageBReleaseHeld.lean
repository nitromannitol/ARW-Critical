/-
The two identities with the truncated release (line 213), `RelOnePiece` and `RelGainPiece`, cut
into six rows: the release is the stabilization with threshold two on the held sites; the means with
held sites and the fresh bits at unreached held sites; what a pending jump can still change; the
comparison at one configuration; and the two assemblies.

STATEMENTS ONLY, except `relOne_of_rows` and `relGain_of_rows`, which close the two statements from
the rows. No row is proved here.
-/
import LongRange.StageBReleaseBasic

open ArwMonotonicity ArwLongrange.StepOne

namespace ArwLongrange
namespace StageB
namespace Release

noncomputable section

/-! ## Definitions -/

section Defs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One if no particle stands on `E`, times the centred sleeper bits on `C`. -/
def obsE (r : ℝ) (E C : Finset V) (ζ : Conf V) : ℝ :=
  (if ∀ i ∈ E, actives (ζ i) = 0 then 1 else 0) *
    ∏ x ∈ C, ((if ζ x = none then (1 : ℝ) else 0) - r)

/-- `H` vanishes where a particle stands on `E`. -/
def HeldZero (E : Finset V) (H : Conf V → ℝ) : Prop :=
  ∀ η : Conf V, ∀ i ∈ E, 0 < actives (η i) → H η = 0

/-- At a held site outside `E`, `H` does not tell a sleeper from a held particle. -/
def HeldSame (S E : Finset V) (H : Conf V → ℝ) : Prop :=
  ∀ η : Conf V, ∀ i ∈ S, i ∉ E →
    H (Function.update η i none) = H (Function.update η i (some 1))

/-- The mean of `f` over fresh sleeper bits at the unoccupied sites of `T`. -/
def refreshSet (r : ℝ) (T : Finset V) (f : Conf V → ℝ) : Conf V → ℝ := fun ζ =>
  ∑ z : V → Bool, patWeight r z *
    f (fun i => if i ∈ T ∧ actives (ζ i) = 0 then (if z i then none else some 0) else ζ i)

/-- The truncated release of the particle held at `j`, with the flags of `F` expanded by
inclusion and exclusion, read off the configuration `ζ`. -/
def relSum (P : V → V → ℝ) (s p : ℝ) (D : ℕ) (S F : Finset V) (j : V) (g : (V → Bool) → ℝ)
    (ζ : Conf V) : ℝ :=
  ∑ E ∈ F.powerset, (-1 : ℝ) ^ E.card * (∏ i ∈ E, if actives (ζ i) = 1 then (0 : ℝ) else 1) *
    relTrunc P s p D S E j g (bitsHeld S ζ)

/-- The facts on the chain which the identities with held sites use. -/
def HeldChain (P : V → V → ℝ) (p lam : ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ (∀ x, ∑ y, P x y = 1) ∧ 0 < p ∧ p < 1 ∧ 0 < lam ∧
    Admissible (chain P p lam)

end Defs

/-! ## Row 1 -/

/-- **The release is the stabilization with threshold two on the held sites** (lines 213 and 215).
Landings keep the two properties at held sites; and for a harmonic `H` with these properties, the
mean over the landing sites of the pending jumps is the release, to any depth, with the deliveries
to `E` killed. For threshold one and nothing killed this is `Link` with its consequence for the
depth.

-/
def HeldLinkPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ), HeldChain P p lam →
    ∀ (S E : Finset V) (H : Conf V → ℝ),
    (∀ q : List (V × ℕ), (HeldZero E H → HeldZero E (landing P H q)) ∧
      (HeldSame S E H → HeldSame S E (landing P H q))) ∧
    (HarmonicAt (chain P p lam) (two S) Finset.univ H → HeldZero E H → HeldSame S E H →
      ∀ (D n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
      landing P H q (ofPattern a) =
        val P (sOf lam) p D (wKill (sOf lam) S E)
          (fun a q => landing P H q (ofPattern a)) n a q)

/-! ## Row 2 -/

/-- **The means with held sites, and fresh bits** (line 213). The mean with nothing on `E` vanishes
where `E` is occupied and does not tell a sleeper from a held particle elsewhere on `S`; the bit of
an unreached held site is fresh; and missing the site `j ∈ C` gives zero.

-/
def HeldMeanPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    (∀ (r : ℝ) (S E C : Finset V), E ⊆ S →
      HeldZero E (stabAt N (two S) Finset.univ (obsE r E C))) ∧
    (∀ (r : ℝ) (S E C : Finset V), E ⊆ S → Disjoint S C →
      HeldSame S E (stabAt N (two S) Finset.univ (obsE r E C))) ∧
    (∀ (r : ℝ) (β : V → ℕ) (T T' : Finset V) (f : Conf V → ℝ), T ⊆ T' →
      pmean N r β (two T') Finset.univ f =
        pmean N r β (two T') Finset.univ (refreshSet r T f)) ∧
    (∀ (r : ℝ) (β : V → ℕ) (S F C : Finset V) (j : V), F ⊆ S → j ∈ C → j ∉ S →
      pmean N r β (two (insert j S)) Finset.univ
        (fun ζ => if actives (ζ j) = 0 then obs r F C ζ else 0) = 0)

/-! ## Row 3 -/

/-- **What a pending jump can still change** (line 215): the release with the deliveries to `E`
killed, stopped at depth `D`, with the exact mean at its end against the centred bits on `C`,
differs from it by at most twice the probability that a pending jump reaches `E ∪ C`.

-/
def ReleaseErrPiece : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ), HeldChain P p lam →
    ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ (S E C : Finset V), E ⊆ S → Disjoint S C →
    ∀ (D n : ℕ) (a : V → Bool) (q : List (V × ℕ)),
    |val P (sOf lam) p D (wKill (sOf lam) S E)
          (fun a q => landing P (stabAt (chain P p lam) (two S) Finset.univ (obsE r E C)) q
            (ofPattern a)) n a q -
        val P (sOf lam) p D (wKill (sOf lam) S E) (fun b _ => bitsProd r C b) n a q| ≤
      2 * ∑ x ∈ E ∪ C, val P (sOf lam) p D (wHeld (sOf lam) S)
        (gAt (chain P p lam) (two S) P x) n a q

/-! ## Row 4 -/

/-- At a configuration with a particle held at `j`: the exact mean against the truncated release
(lines 213 and 215). -/
def CoreBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : V → V → ℝ) (p lam : ℝ), HeldChain P p lam →
    ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ (S F C : Finset V) (j : V), j ∉ S → F ⊆ S → Disjoint S C →
    ∀ ζ : Conf V, StableAt (two (insert j S)) Finset.univ ζ → actives (ζ j) = 1 →
    ∀ D : ℕ,
    |stabAt (chain P p lam) (two S) Finset.univ (obs r F C) ζ -
        relSum P (sOf lam) p D S F j (bitsProd r C) ζ| ≤
      2 ^ (F.card + 1) * ∑ x ∈ F ∪ C,
        (1 - sOf lam) * p * val P (sOf lam) p D (wHeld (sOf lam) S)
          (gAt (chain P p lam) (two S) P x) (2 ^ D - 1)
          (Function.update (bitsHeld S ζ) j false) [(j, 1)]

/-- **The first instruction at `j` and the release** (lines 213 and 215).

-/
def ReleaseCorePiece : Prop :=
  HeldLinkPiece → HeldMeanPiece → ReleaseErrPiece → CoreBound

/-! ## Rows 5 and 6 -/

/-- **Rule (1)** (lines 213 and 215): the mean over the patterns of the comparison at one
configuration, and zero where `j` is missed.

-/
def RelOneAsmPiece : Prop := HeldMeanPiece → CoreBound → RelOnePiece

/-- **Rule (2)** (line 213): the same with `C = ∅`. It uses the lemmas of the row of rule (1) on
means over the patterns and on `relMean`.

-/
def RelGainAsmPiece : Prop := HeldMeanPiece → CoreBound → RelGainPiece

end

/-! ## The two statements from the rows -/

theorem relOne_of_rows (hLink : HeldLinkPiece) (hMean : HeldMeanPiece) (hErr : ReleaseErrPiece)
    (hCore : ReleaseCorePiece) (hAsm : RelOneAsmPiece) : RelOnePiece :=
  hAsm hMean (hCore hLink hMean hErr)

theorem relGain_of_rows (hLink : HeldLinkPiece) (hMean : HeldMeanPiece) (hErr : ReleaseErrPiece)
    (hCore : ReleaseCorePiece) (hAsm : RelGainAsmPiece) : RelGainPiece :=
  hAsm hMean (hCore hLink hMean hErr)

end Release
end StageB
end ArwLongrange

#print axioms ArwLongrange.StageB.Release.relOne_of_rows
#print axioms ArwLongrange.StageB.Release.relGain_of_rows
