/-
`th:unif`, first display (l.2019-2040, 2042): every event on an interval of length `m` under the
stationary law on `1, ..., n` is bounded by the same event on the interval on its own.

The comparison is made for the laws of the terminal bits; this file passes to the stationary laws of
the driven chain.
-/
import PairedD1.Uniform.Statements

open MeasureTheory ArwStacks ArwPoint ArwHyper ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

/-- A window of a stationary law of the chain is a window of the terminal bits. -/
lemma UnifTheorem_window (law : PileLaw) (n m : ℕ) (x : ℤ) (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hxm : x + m ≤ n + 1) (p : (seg 1 n → Bool) → ℝ) (hp : IsStationary p)
    (E : Set (Fin m → Bool)) : probP n p x m E = pat n (x.toNat - 1) m E := by
  have hn : 1 ≤ n := by omega
  have e : ∀ y : seg 1 n → Bool,
      window n x m y = part (x.toNat - 1) m (fun i => y (segSite n i)) := by
    intro y
    funext i
    have hi := i.2
    have hmem : (fun _ => x + (i.1 : ℤ)) ∈ seg 1 n :=
      Finset.mem_map.2 ⟨x + (i.1 : ℤ), Finset.mem_Ico.2 ⟨by omega, by omega⟩, rfl⟩
    have hlt : x.toNat - 1 + i.1 < n := by omega
    unfold window part
    rw [dite_eq_left hmem, dite_eq_left hlt]
    refine congrArg y (Subtype.ext (funext fun _ => ?_))
    show x + (i.1 : ℤ) = 1 + ((x.toNat - 1 + i.1 : ℕ) : ℤ)
    omega
  have h := law n hn p hp {z | part (x.toNat - 1) m z ∈ E}
  unfold probP pat
  rw [← h]
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [e y]
  rfl

theorem UnifTheorem_holds : PileChain → PileLaw → Comparison → FullTheorem → UnifTheorem := by
  intro _ law comp _
  obtain ⟨α, C, hα, hC, h⟩ := comp
  refine ⟨α, C, hα, hC, fun n m x hm hx hxm p q hp hq E => ?_⟩
  rw [UnifTheorem_window law n m x hm hx hxm p hp E,
    UnifTheorem_window law m m 1 hm le_rfl (by omega) q hq E]
  exact h n m x.toNat hm (by omega) (by omega) E

end ArwPaired

#print axioms ArwPaired.UnifTheorem_holds
