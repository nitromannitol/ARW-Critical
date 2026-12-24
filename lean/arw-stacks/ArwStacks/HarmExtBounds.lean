/-
The maximum principle for a function which is harmonic in a finite set and given outside it.
-/
import ArwStacks.GreenFreeCut
import ArwStacks.Restriction

open ArwMonotonicity ArwDensity
open scoped Matrix Classical

namespace ArwStacks

variable {d : ℕ}

/-- A function harmonic in `A` and nonnegative outside `A` is nonnegative on `A`. -/
private lemma nonneg_of_harm (hd : 1 ≤ d) (A : Finset (Site d)) (w : Site d → ℝ)
    (hharm : ∀ x ∈ A, w x = nbrAvg w x) (hout : ∀ x ∉ A, 0 ≤ w x) : ∀ x, 0 ≤ w x := by
  have : NeZero d := ⟨by omega⟩
  set f : Site d → ℝ := fun x => if x ∈ A then w x else 0 with hf
  have hf0 : ∀ x ∉ A, f x = 0 := fun x hx => ite_eq_right hx
  have hfw : ∀ x, f x ≤ w x := by
    intro x
    by_cases hx : x ∈ A
    · exact (ite_eq_left hx).le
    · rw [hf0 x hx]; exact hout x hx
  have hA : ∀ i : A, 0 ≤ f i := by
    refine Restrict.nonneg_of_super A (fun i : A => f i) fun i => ?_
    rw [Restrict.walk_mulVec A f hf0]
    have h1 : nbrAvg f i ≤ nbrAvg w i := by
      unfold nbrAvg
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hfw _) (by positivity)
    refine h1.trans_eq ?_
    rw [← hharm i i.2]
    exact (ite_eq_left i.2).symm
  intro x
  by_cases hx : x ∈ A
  · exact (hA ⟨x, hx⟩).trans (hfw x)
  · exact hout x hx

/-- A function harmonic in a finite set and equal to `g` outside takes its values between any
lower and upper bound of `g` outside the set. -/
theorem HarmExtBounds_of : HarmExtBounds := by
  intro d hd A g h m M hh hg x
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : 0 < d := hd
    positivity
  have hconst : ∀ (c : ℝ), (∑ _p : Fin d × Bool, c) / (2 * (d : ℝ)) = c := by
    intro c
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, div_eq_iff hd0]
    push_cast
    ring
  have h1 := nonneg_of_harm hd A (fun z => h z - m) (fun z hz => by
    have e : nbrAvg (fun z => h z - m) z = nbrAvg h z - m := by
      simp only [nbrAvg, Finset.sum_sub_distrib, sub_div, hconst]
    rw [e, ← hh.2 z hz]) (fun z hz => by
    rw [hh.1 z hz]
    exact sub_nonneg.2 (hg z hz).1) x
  have h2 := nonneg_of_harm hd A (fun z => M - h z) (fun z hz => by
    have e : nbrAvg (fun z => M - h z) z = M - nbrAvg h z := by
      simp only [nbrAvg, Finset.sum_sub_distrib, sub_div, hconst]
    rw [e, ← hh.2 z hz]) (fun z hz => by
    rw [hh.1 z hz]
    exact sub_nonneg.2 (hg z hz).2) x
  exact ⟨sub_nonneg.1 h1, sub_nonneg.1 h2⟩

end ArwStacks
