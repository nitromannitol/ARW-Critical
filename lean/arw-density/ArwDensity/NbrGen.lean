import ArwDensity.MissPieces
/-
`ℤ^d` is connected: a nonempty set closed under passing to a neighbour is everything.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal ENNReal

namespace ArwDensity

theorem nbrGen_holds : NbrGen := by
  intro d S ⟨a, ha⟩ hS
  have hup : ∀ (x : Site d) (i : Fin d), nbr x (i, true) = x + Pi.single i 1 := by
    intro x i
    funext j
    rcases eq_or_ne j i with h | h
    · subst h; simp [nbr]
    · simp [nbr, h]
  have hdown : ∀ (x : Site d) (i : Fin d), nbr x (i, false) = x - Pi.single i 1 := by
    intro x i
    funext j
    rcases eq_or_ne j i with h | h
    · subst h; simp [nbr, sub_eq_add_neg]
    · simp [nbr, h]
  have hline : ∀ (i : Fin d) (n : ℤ), ∀ x ∈ S, x + Pi.single i n ∈ S := by
    intro i n x hx
    induction n using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      have h := hS _ ih (i, true)
      rwa [hup, add_assoc, ← Pi.single_add] at h
    | pred n ih =>
      have h := hS _ ih (i, false)
      rwa [hdown, add_sub_assoc, ← Pi.single_sub] at h
  have hsum : ∀ (c : Site d) (t : Finset (Fin d)), a + ∑ i ∈ t, Pi.single i (c i) ∈ S := by
    intro c t
    induction t using Finset.induction_on with
    | empty => simpa using ha
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, add_comm (Pi.single i (c i) : Site d), ← add_assoc]
      exact hline i (c i) _ ih
  refine Set.eq_univ_of_forall fun b => ?_
  have h := hsum (b - a) Finset.univ
  rwa [Finset.univ_sum_single (b - a), add_sub_cancel] at h

end ArwDensity

#print axioms ArwDensity.nbrGen_holds
