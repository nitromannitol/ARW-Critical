/-
Harmonic comparison on one cube: the harmonic extension of `F` is `F` minus the potential of the
discrete Laplacian of `F` on the cube, and a potential of a function bounded by one is at most a
constant times the square of the side.
-/
import ArwStacks.PotentialNetCut
import ArwStacks.Restriction
import ArwStacks.GreenBasic

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open PotentialNetCut

private lemma abs_pot_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ (z : Site d) (v : ArwDensity.shift d z (cube d m) → ℝ),
      (∀ i, |v i| ≤ 1) → ∀ i, |pot d (ArwDensity.shift d z (cube d m)) v i| ≤ C * (m : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := GreenBasicAll_holds d hd
  refine ⟨C, hC, fun m hm z v hv i => ?_⟩
  obtain ⟨hpot, hgreen⟩ := h m hm z _ subset_rfl
  refine le_trans ?_ (hpot i)
  unfold pot Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hgreen i j).1]
  exact mul_le_mul_of_nonneg_left (hv j) (hgreen i j).1

private lemma nbrAvg_sub' {d : ℕ} (f g : Site d → ℝ) (x : Site d) :
    nbrAvg (fun y => f y - g y) x = nbrAvg f x - nbrAvg g x := by
  unfold nbrAvg
  rw [Finset.sum_sub_distrib, sub_div]

theorem NetCompare_of : NetCompare := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, h⟩ := abs_pot_le d hd
  refine ⟨C, hC, fun F hF z m hm => ?_⟩
  set A := ArwDensity.shift d z (cube d m) with hA
  set v : A → ℝ := fun i => lap F i with hv
  set u : Site d → ℝ := ext0 A (pot d A v) with hu
  have hu0 : ∀ x ∉ A, u x = 0 := fun x hx => by rw [hu]; exact dite_eq_right hx
  have huA : ∀ i : A, u i = pot d A v i := fun i => by rw [hu]; exact dite_eq_left i.2
  refine ⟨fun x => F x - u x, ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · simp only [hu0 x hx, sub_zero]
  · have h1 := Restrict.pot_eq A v ⟨x, hx⟩
    have h2 : (fun j : A => u j) = pot d A v := funext huA
    rw [← h2, Restrict.walk_mulVec A u hu0] at h1
    rw [nbrAvg_sub']
    have h3 : v ⟨x, hx⟩ = F x - nbrAvg F x := rfl
    simp only at h1
    linarith
  · have h1 := h m hm z v (fun i => hF i) ⟨x, hx⟩
    rw [sub_sub_cancel, huA ⟨x, hx⟩]
    exact h1

end ArwStacks
