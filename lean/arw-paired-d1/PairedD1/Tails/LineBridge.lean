/-
`LineBridge`: the product law `PileLaw`, read for `lineStat`. The tail of the common part is then
the tail of the headline statements for every model with the bits of the sandpile.
-/
import PairedD1.Tails.Statements

open MeasureTheory ArwStacks ArwMonotonicity ArwDensity ArwHyper ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

private lemma LineBridge_surj (n : ℕ) (v : seg 1 n) : ∃ i : Fin n, segSite n i = v := by
  obtain ⟨z, hz, e⟩ := Finset.mem_map.1 v.2
  rw [Finset.mem_Ico] at hz
  have e0 : z = (v : Site 1) 0 := congrFun e 0
  refine ⟨⟨((v : Site 1) 0 - 1).toNat, by omega⟩, Subtype.ext (funext fun j => ?_)⟩
  rw [Subsingleton.elim j 0]
  change 1 + ((((v : Site 1) 0 - 1).toNat : ℕ) : ℤ) = (v : Site 1) 0
  omega

theorem LineBridge_holds : LineBridge := by
  intro models law lam hbits n hn p hp I m a
  have hall : lam.all (Fin n) = parityBits := (models.2.2 (Fin n) lam).2 hbits
  unfold tailS tailP
  refine Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun y _ => ?_
  unfold lineStat
  rw [hall, ← law n hn p hp {x : Fin n → Bool | x = fun i => y (segSite n i)}]
  refine (Finset.sum_congr (s₂ := {y}) ?_ fun _ _ => rfl).trans (Finset.sum_singleton p y)
  ext y'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_singleton]
  refine ⟨fun h => funext fun v => ?_, fun h => h ▸ rfl⟩
  obtain ⟨i, rfl⟩ := LineBridge_surj n v
  exact congrFun h i

end ArwPaired

#print axioms ArwPaired.LineBridge_holds
