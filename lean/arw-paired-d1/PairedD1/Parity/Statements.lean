/-
`le:parity`, l.1807-1866, and its passage to the avalanche. Line numbers "l." are those of `paired.tex`. The objects and the
single statements are those of `Parity/Departures.lean`; this file says which follows from which,
and adds the passage to the walks on lists.

The lemma. `ParityDomination` follows from
* `WalkBranching` (l.1819-1823): the parity law is a sum over paths of the branching process;
* `ParityUpper` (l.1823): from any start, prescribed parities have probability at most `2^(1-s)`;
* `ParityLower` (l.1825): from `k = 1, 2` they have probability at least `c s^(-C) 2^(1-s)`;
by `ParityLemmaPiece` (l.1823-1825 and 1866: split at the extinction time `s ≤ r`; the parities of
the states before `s` are determined by the start modulo 2 and the departure parities).

The lower bound. `ParityLower` follows by `ParityLowerPiece` (l.1825-1829, and `s = 1`) from
`ExtinctionTime`, `RoundedPath` and `LogCost`:
* `IterateOne` (l.1838-1849);
* `ExtinctionPiece`: `IterateOne → ExtinctionTime` (l.1842);
* `RoundedPath` (l.1826-1829), `TiltMean` (l.1851-1854);
* `InverseMeanPiece`: `IterateOne → ExtinctionTime → InverseMean` (l.1857-1865);
* `LogCostPiece`: `IterateOne → TiltMean → InverseMean → LogCost` (l.1831-1865).

The passage. `ParityComparison` of the avalanche counts walks that read the lists one after another,
from the left end of the interval; `le:parity` counts independent walks from the right end.
`ListLaw` is the identity of the two laws, and `BridgePiece` asks for it from `WalkFresh`.
-/
import PairedD1.Avalanche.Statements
import PairedD1.Parity.Departures

open MeasureTheory
open scoped ENNReal

namespace ArwPaired

open Av Parity

/-! ### The steps of the lemma that are implications -/

/-- l.1842. -/
def ExtinctionPiece : Prop := IterateOne → ExtinctionTime

/-- l.1857-1865. -/
def InverseMeanPiece : Prop := IterateOne → ExtinctionTime → InverseMean

/-- l.1831-1865. -/
def LogCostPiece : Prop := IterateOne → TiltMean → InverseMean → LogCost

/-- l.1825-1829. -/
def ParityLowerPiece : Prop := ExtinctionTime → RoundedPath → LogCost → ParityLower

/-- l.1823-1825 and 1866. -/
def ParityLemmaPiece : Prop := WalkBranching → ParityUpper → ParityLower → ParityDomination

/-! ### The passage to the avalanche -/

/-- The parities of the avalanche, indexed from the left end `a`, as those of `le:parity`, indexed from the
right end `v - 1`. -/
def revPar {r : ℕ} (σ : Fin r → Bool) : Fin r → ZMod 2 := fun i => if σ i.rev then 1 else 0

/-- l.1809-1810: `Λ_t` computed on the lists is `Λ_t` computed with independent walks. -/
def ListLaw : Prop :=
  ∀ (a v : ℤ) (t : ℕ) (σ : Fin (v - a).toNat → Bool), a < v →
    Lam a v t σ = (parityLaw (v - a).toNat t (revPar σ)).toReal

def BridgePiece : Prop := WalkFresh → ListLaw

end ArwPaired
