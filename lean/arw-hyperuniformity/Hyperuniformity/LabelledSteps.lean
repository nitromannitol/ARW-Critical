/-
The intermediate statements for `LabelledRealizes` (L1, L3a, L3b, L4) and for `le:undo` (U1-U7).
Definitions and statements; the only proofs are the two short theorems which show that they give the
statements of Inner.lean.
-/
import Hyperuniformity.Inner
import ArwStacks.RestCut
import ArwStacks.ChainLaw

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwStacks

namespace ArwLower
namespace Sys

variable (S : Sys)

/-! ## The run of the weighted chain on the unread letters and bits -/

/-- The weight of the letter which the next instruction reads: one if it reads a bit and sleeps. -/
noncomputable def letterW (r : ∀ i, S.A i → ℝ≥0∞) (c : Conf S.V × Chain.Fwd S.A) : ℝ≥0∞ :=
  if h : ∃ i, 0 < actives (c.1 i) then
    if actives (c.1 h.choose) = 1 ∧ c.2.2 h.choose 0 = true then 1
    else r h.choose (c.2.1 h.choose 0)
  else 1

/-- The product of the weights of the letters read in the first `n` instructions. -/
noncomputable def runW (r : ∀ i, S.A i → ℝ≥0∞) (n : ℕ) (c : Conf S.V × Chain.Fwd S.A) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range n, S.letterW r ((Chain.next S.net)^[k] c)

/-! ## The push, inverse to the reverse step at `i` (l.453-459) -/

/-- The counts on `V \ {i}` after the sleeper at `i` is forced to jump by `e_i(1)`. -/
noncomputable def fz (i : S.V) (ω : Env S.A) : S.V → ℤ := S.net.forward i (ω.1 i 1) ω

/-- Shift by those counts, move the direction origin at `i` on by one and empty `i`. -/
noncomputable def push (i : S.V) (ω : Env S.A) : Env S.A :=
  flipBit i (shift (Pi.single i 1) 0 (T ω (S.fz i ω)))

/-- A sleeper at `i`, and the forced experiment has no return to `i`. -/
def NoRet (i : S.V) (ω : Env S.A) : Prop :=
  ω.2 i 0 = true ∧ ∀ k a, S.net.head k a = some i → outCount ω (S.fz i ω) k a = 0

/-- The images of the push, described by the reverse step. -/
def Pushed (i : S.V) : Set (Env S.A) :=
  {ω | ω.2 i 0 = false ∧ S.NoRet i (S.net.act i ω) ∧ S.push i (S.net.act i ω) = ω}

end Sys

open Sys

/-! ## Steps for `LabelledRealizes` -/

/-- L1. `wlaw` is at most one, is the indicator at a stable state, and solves the one-step equation
at the site which `wstep` chooses. -/
def WlawBasic : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) →
  ∀ (η : Conf S.V) (y : S.V → Bool),
    S.wlaw r η y ≤ 1 ∧
    (Stable η → S.wlaw r η y = if pattern η = y then 1 else 0) ∧
    ∀ h : ∃ i, 0 < actives (η i),
      S.wlaw r η y =
        if actives (η h.choose) = 1 then
          ENNReal.ofReal (S.s h.choose) * S.wlaw r (attempt η h.choose) y
            + ENNReal.ofReal (1 - S.s h.choose) *
              ∑ a, S.net.p h.choose a * r h.choose a *
                S.wlaw r (Chain.moveTo η h.choose (S.net.head h.choose a)) y
        else
          ∑ a, S.net.p h.choose a * r h.choose a *
            S.wlaw r (Chain.moveTo η h.choose (S.net.head h.choose a)) y

/-- L3a. On the stacks the run ends, in the bits after the drive, and the letters which it has read
are those counted by `outCount`. -/
def RunReads : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞) (t : S.V → ℕ) (ω : Env S.A), ω ∈ S.net.Gev →
    (∃ z, IsLeast {z | S.int t ≤ S.net.H ω z} z) →
    ∀ᶠ n in atTop,
      Stable (Rest.runAt S.net t ω n) ∧
      pattern (Rest.runAt S.net t ω n) = S.finalBits t ω ∧
      S.runW r n (S.start (bits0 ω) t, Rest.fwdAt t ω)
        = ∏ i, ∏ a, r i a ^ (outCount ω (S.arrivals t ω) i a).toNat

/-- L3b. Along the run the weight so far times `wlaw` of the present state keeps its mean. -/
def RunMean : Prop :=
  ∀ (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞), (∀ i a, r i a ≤ 1) →
  ∀ (η : Conf S.V) (y : S.V → Bool) (n : ℕ),
    ∫⁻ ω, S.runW r n (η, ω) * S.wlaw r ((Chain.next S.net)^[n] (η, ω)).1 y
        ∂Chain.fwdLaw S.net S.s
      = S.wlaw r η y

def PieceL1 : Prop := WlawBasic
def PieceL3a : Prop := RunReads
def PieceL3b : Prop := WlawBasic → RunMean
def PieceL4 : Prop := WlawBasic → RunReads → RunMean → PieceLink

theorem link_of_cuts (l1 : PieceL1) (l3a : PieceL3a) (l3b : PieceL3b) (l4 : PieceL4) :
    PieceLink :=
  l4 l1 l3a (l3b l1)

/-! ## Steps for `le:undo` -/

/-- U1. The first part of `le:undo` (l.451): the reverse response does not return to `i`. -/
def NoReturn : Prop :=
  ∀ (S : Sys) (i : S.V), ∀ᵐ ω ∂S.law, ω.2 i 0 = false →
    ∀ k a, S.net.head k a = some i → outCount ω (S.net.backward i ω) k a = 0

/-- U2. From a sleeper at `i`, the reverse step undoes the push (l.455, l.459). -/
def PushInverse : Prop :=
  ∀ (S : Sys) (i : S.V), ∀ᵐ ω ∂S.law, ω.2 i 0 = true →
    S.net.backward i (S.push i ω) = -S.fz i ω ∧
    S.net.act i (S.push i ω) = ω ∧
    (∀ mark, Net.marked mark (S.push i ω) (-S.fz i ω) = -Net.marked mark ω (S.fz i ω)) ∧
    bits0 (S.push i ω) = Function.update (fun k => ω.2 k (S.fz i ω k)) i false ∧
    (S.push i ω).1 i 0 = ω.1 i 1

/-- U3. The image passes `G_V` (l.457). -/
def PushSelected : Prop :=
  ∀ (S : Sys) (i : S.V), ∀ᵐ ω ∂S.law, S.NoRet i ω → S.push i ω ∈ S.net.Gev

/-- U4. The change of variables (l.459). -/
def PushMeasure : Prop :=
  ∀ (S : Sys) (i : S.V) (F : Env S.A → ℝ≥0∞), Measurable F →
    ENNReal.ofReal ((1 - S.s i) / S.s i) *
        ∫⁻ ω, {ω | S.NoRet i ω}.indicator (fun ω => F (S.push i ω)) ω ∂S.law
      = ∫⁻ ω in S.Pushed i, F ω ∂S.law

/-- U5. The image is everything with `i` empty (l.459-463). -/
def PushOnto : Prop :=
  ∀ (S : Sys) (i : S.V), ∀ᵐ ω ∂S.law, ω.2 i 0 = false → ω ∈ S.Pushed i

/-- U6. Given the current bits, the past is independent of the forced experiment (l.465). -/
def ForcedPast : Prop :=
  ∀ (S : Sys) (mark : ∀ i, Finset (S.A i)) (i : S.V) (ξ η : S.V → Bool) (l : ℤ)
    (E : Set ((∀ i, ℕ → S.A i) × (S.V → ℕ → Bool))), MeasurableSet E →
    S.law {ω | past ω ∈ E ∧ bits0 ω = ξ ∧ S.net.Forced mark i η l ω} * S.law {ω | bits0 ω = ξ}
      = S.law {ω | past ω ∈ E ∧ bits0 ω = ξ} *
          S.law {ω | bits0 ω = ξ ∧ S.net.Forced mark i η l ω}

def PieceU1 : Prop := SharedUsed → RestUsed → NoReturn
def PieceU2 : Prop := SharedUsed → RestUsed → PushInverse
def PieceU3 : Prop := SharedUsed → RestUsed → PushInverse → PushSelected
def PieceU4 : Prop := SharedUsed → RestUsed → PushInverse → PushSelected → PushMeasure
def PieceU5 : Prop := SharedUsed → RestUsed → PushInverse → PushMeasure → ForcedIdentity → PushOnto
def PieceU6 : Prop := SharedUsed → RestUsed → ForcedPast
def PieceU7 : Prop :=
  SharedUsed → RestUsed → NoReturn → PushInverse → PushSelected → PushMeasure → PushOnto →
    ForcedPast → UndoAll

theorem undo_of_cuts (u1 : PieceU1) (u2 : PieceU2) (u3 : PieceU3) (u4 : PieceU4) (u5 : PieceU5)
    (u6 : PieceU6) (u7 : PieceU7) : PieceUndo := fun sh re fo =>
  have inv := u2 sh re
  have sel := u3 sh re inv
  have mea := u4 sh re inv sel
  u7 sh re (u1 sh re) inv sel mea (u5 sh re inv mea fo) (u6 sh re)

end ArwLower
