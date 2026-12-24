/-
`TailWindow`: the tail of the count in the interval `{x, ..., x + m - 1}` is the probability of
an event on the pattern of that interval.
-/
import PairedD1.Tails.Statements

open ArwMonotonicity ArwDensity ArwHyper ArwThermodynamic.Sandpile
open scoped Classical

namespace ArwPaired

lemma TailWindow_mem_seg (x : ℤ) (n : ℕ) (v : Site 1) : v ∈ seg x n ↔ x ≤ v 0 ∧ v 0 < x + n := by
  unfold seg
  simp only [Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro h
    exact ⟨v 0, h, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

/-- The count in an interval inside `1, ..., n` is the number of ones of its pattern. -/
lemma TailWindow_countIn (n m : ℕ) (x : ℤ) (hx : 1 ≤ x) (hxm : x + m ≤ n + 1)
    (y : seg 1 n → Bool) : countIn (seg 1 n) (seg x m) y = cnt (window n x m y) := by
  have hmem : ∀ i : Fin m, (fun _ => x + (i.1 : ℤ) : Site 1) ∈ seg 1 n := fun i => by
    refine (TailWindow_mem_seg _ _ _).2 ?_
    have := i.2
    change 1 ≤ x + (i.1 : ℤ) ∧ x + (i.1 : ℤ) < 1 + n
    omega
  have hw : ∀ i : Fin m, window n x m y i = y ⟨_, hmem i⟩ := fun i => by
    unfold window
    rw [dite_eq_left (hmem i)]
  unfold countIn cnt
  symm
  refine Finset.card_bij (fun i _ => ⟨_, hmem i⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw] at hi ⊢
    refine ⟨(TailWindow_mem_seg _ _ _).2 ?_, hi⟩
    have := i.2
    change x ≤ x + (i.1 : ℤ) ∧ x + (i.1 : ℤ) < x + m
    omega
  · intro i _ j _ hij
    have := congrArg (fun v : seg 1 n => (v : Site 1) 0) hij
    change x + (i.1 : ℤ) = x + (j.1 : ℤ) at this
    exact Fin.ext (by omega)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvI, hvy⟩ := hv
    rw [TailWindow_mem_seg] at hvI
    have hb : ((v : Site 1) 0 - x).toNat < m := by omega
    have e : (⟨_, hmem ⟨_, hb⟩⟩ : seg 1 n) = v := by
      apply Subtype.ext
      funext j
      rw [Subsingleton.elim j 0]
      change x + ((((v : Site 1) 0 - x).toNat : ℕ) : ℤ) = (v : Site 1) 0
      omega
    refine ⟨⟨_, hb⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e⟩
    rw [hw, e]
    exact hvy

theorem TailWindow_holds : TailWindow := by
  intro n m x hx hxm p μ a
  unfold tailP probP
  refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
  rw [TailWindow_countIn n m x hx hxm y]
  rfl

end ArwPaired

#print axioms ArwPaired.TailWindow_holds
