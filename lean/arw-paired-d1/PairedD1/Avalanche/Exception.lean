/-
The exception at a site `v` of the block with `t` excursions: `ExceptionPiece`.
`t` walks from `v - 1` use fresh directions of the sites of `[a, v - 1]`. What is left of the true
departures after them is a vector on the sites before `v`, read on the unused directions, which
sends nothing to `v` and leaves at most one particle per site. The unused directions are fresh and
independent of the walks.
-/
import PairedD1.Avalanche.ExcShared

open MeasureTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av Xc

theorem ExceptionPiece_holds : ExceptionPiece := by
  intro h1 h2 n m a v t η ha ham hav hvm ht
  have hm : 2 ≤ m := by omega
  have hvn : v ≤ (n : ℤ) := by omega
  filter_upwards [ae_splice a _ ((h1 n (by omega)).2.1 η)] with L hL
  -- the exception is inside the union over the parities
  have hincl : ∀ᵐ r ∂fair, Exc n a v t η (splice a L r) →
      ∃ σ, r ∈ both a v t ⁻¹' (setA a v t σ ×ˢ setB a v η L σ) := by
    filter_upwards [hL] with r hr hE
    set l : Lists := splice a L r with hl
    set d : ℤ → ℕ := dep a v t r with hd
    set u : ℤ → ℕ := av n η l with hu
    unfold Exc at hE
    have hwalks : walks (a - 1) l (List.replicate t (v - 1, v)) (fun _ => 0)
        = walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0 := walks_splice a v t L r
    have hd' : (walks (a - 1) r (List.replicate t (v - 1, v)) fun _ => 0).2 = d := rfl
    simp only [hwalks, hd', ← hu] at hE
    obtain ⟨hex, hdu, hlt, hrt⟩ := hE
    have hd0 : ∀ y, ¬ (a - 1 < y ∧ y < v) → d y = 0 := fun y hy => dep_supp a v t r y hy
    have heven : ∀ y, Even (u y) := hr.1.2.1
    set w : ℤ → ℕ := fun y => if 1 ≤ y ∧ y < v then u y - d y else 0 with hw
    have hwv : ∀ y, 1 ≤ y → y < v → w y = u y - d y := fun y h1y h2y => by
      simp only [hw, ite_eq_left (And.intro h1y h2y)]
    have hsum : ∀ y, 1 ≤ y → y < v → u y = d y + w y := by
      intro y h1y h2y
      rw [hwv y h1y h2y]
      have := hdu y
      omega
    refine ⟨fun j => decide (Odd (d (a + j.1))), (mem_setA a v t r _).2 ⟨hex, fun j => rfl⟩, ?_⟩
    change EventE a v η (splice a L (unused r d)) _
    rw [hd, unused_splice a v t L r, ← hd, ← hl]
    refine ⟨w, fun y hy => by simp only [hw, ite_eq_right hy], ?_, ?_, ?_, ?_⟩
    · intro y h1y h2y
      rw [hwv y h1y (by omega), hd0 y (by omega), Nat.sub_zero]
      exact heven y
    · intro j
      have hj := j.2
      rw [hwv (a + j.1) (by omega) (by omega)]
      have hu2 := Nat.even_iff.mp (heven (a + j.1))
      have hle := hdu (a + j.1)
      refine decide_eq_decide.mpr ?_
      rw [Nat.odd_iff, Nat.odd_iff]
      omega
    · have h := right_exit a v t L r u w hav hex (hsum (v - 1) (by omega) (by omega))
      rw [← hl, ← hd] at h
      omega
    · intro x h1x h2x
      have htrue := hr.1.2.2 x h1x (by omega)
      have h := final_eq a v t η L r u w ha hav hvn hex hsum x h1x h2x
      rw [← hl, ← hd] at h
      rw [h] at htrue
      split_ifs at htrue <;> omega
  calc fair.real {r | Exc n a v t η (splice a L r)}
      ≤ fair.real (⋃ σ ∈ Finset.univ, both a v t ⁻¹' (setA a v t σ ×ˢ setB a v η L σ)) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hincl] with r hr
        intro hE
        obtain ⟨σ, hσ⟩ := hr hE
        exact Set.mem_biUnion (Finset.mem_univ σ) hσ
    _ ≤ ∑ σ, fair.real (both a v t ⁻¹' (setA a v t σ ×ˢ setB a v η L σ)) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ σ, Lam a v t σ * eProb a v η L σ :=
        Finset.sum_congr rfl fun σ _ => term_eq h2 a v t hav η L σ

end ArwPaired
