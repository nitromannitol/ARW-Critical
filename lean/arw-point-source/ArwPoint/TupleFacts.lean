/-
Two facts on the stabilization of a finite set by activated random walk, used by the shape of the
point source and by the tail of the odometer. Statements only.
`jumps` and `occ` are those of `arwModel`; `arrivals`, `divE`, `lap` are those of the point source.
-/
import ArwPoint.StatementsInner2
import ArwDensity.Defs

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped NNReal ENNReal Classical

namespace ArwPoint

/-- The balance equation: initial particles, final occupation and the flux of the jumps. -/
def TupleBalance : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ) (V : Finset (Site d)) (h : Site d → ℕ)
    (ins : Site d → ℕ → Instr d), (∀ x, odoV d V (h, ins) x ≠ ⊤) →
    let u := fun x => ((arwModel d lam).jumps V h ins x).toNat
    ∀ x ∈ V, lap u x = (h x : ℝ) - (if (arwModel d lam).occ V h ins x then 1 else 0)
      + divE ((arwModel d lam).arrow ins) u x

/-- The abelian property with particles arriving from outside. -/
def SubStab : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ) (V Q : Finset (Site d)), Q ⊆ V →
    ∀ (h : Site d → ℕ) (ins : Site d → ℕ → Instr d), (∀ x, odoV d V (h, ins) x ≠ ⊤) →
    let u := fun x => ((arwModel d lam).jumps V h ins x).toNat
    let h' := fun z => h z + arrivals ((arwModel d lam).arrow ins) u
      ((Finset.univ.image (nbr z)).filter fun y => y ∉ Q) z
    ∀ x ∈ Q, (arwModel d lam).jumps Q h' ins x = (arwModel d lam).jumps V h ins x ∧
      (arwModel d lam).occ Q h' ins x = (arwModel d lam).occ V h ins x

end ArwPoint
