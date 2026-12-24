/-
The difference of the Green function of the whole lattice and the killed Green function of a finite
set is harmonic in the set: both satisfy the same equation with the unit source at `y`.
-/
import ArwStacks.GreenFreeCut
import ArwStacks.GreenDiag
import LatticeProb.Walk.GreenAndPotential.GreenIdentity

open ArwMonotonicity ArwDensity
open scoped Matrix Classical

namespace ArwStacks

variable {d : ℕ}

/-- The Green function of the whole lattice solves `G = δ + average of G`. -/
private lemma free_step (hd : 3 ≤ d) (w : Site d) :
    LatticeProb.srwGreenInf d w
      = (if w = 0 then 1 else 0) + nbrAvg (LatticeProb.srwGreenInf d) w := by
  have hs : ∀ v : Site d, Summable fun j => LatticeProb.srwHeat d j v :=
    fun v => LatticeProb.summable_srwHeat hd v
  have h : ∀ j, LatticeProb.srwHeat d (j + 1) w = nbrAvg (LatticeProb.srwHeat d j) w :=
    fun j => GreenBound.walkOp_eq_nbrAvg (LatticeProb.srwHeat d j) w
  have htail : ∑' j, LatticeProb.srwHeat d (j + 1) w
      = nbrAvg (LatticeProb.srwGreenInf d) w := by
    simp only [h, nbrAvg, LatticeProb.srwGreenInf]
    rw [tsum_div_const, Summable.tsum_finsetSum fun p _ => hs _]
  rw [← htail]
  exact (hs w).tsum_eq_zero_add

/-- The killed Green function solves the same equation inside the set. -/
private lemma killed_step (hd : 1 ≤ d) (V : Finset (Site d)) (y x : Site d) (hx : x ∈ V) :
    greenAt d V x y = (if x = y then 1 else 0) + nbrAvg (fun z => greenAt d V z y) x := by
  have : NeZero d := ⟨by omega⟩
  have hout : ∀ z ∉ V, greenAt d V z y = 0 := fun z hz =>
    dite_eq_right fun h => hz h.1
  by_cases hy : y ∈ V
  · have hcol : (fun j : V => greenAt d V j y) = pot d V (Pi.single ⟨y, hy⟩ 1) := by
      funext j
      rw [← GreenBound.greenMat_eq_pot]
      exact dite_eq_left ⟨j.2, hy⟩
    have h1 := Restrict.pot_eq V (Pi.single (⟨y, hy⟩ : V) (1 : ℝ)) ⟨x, hx⟩
    rw [← hcol, Restrict.walk_mulVec V (fun z => greenAt d V z y) hout] at h1
    have h2 : (Pi.single (⟨y, hy⟩ : V) (1 : ℝ) : V → ℝ) ⟨x, hx⟩ = if x = y then 1 else 0 := by
      simp only [Pi.single_apply, Subtype.mk.injEq]
    rw [h2] at h1
    change greenAt d V x y - _ = _ at h1
    linarith
  · have h0 : ∀ z, greenAt d V z y = 0 := fun z => dite_eq_right fun h => hy h.2
    have hxy : x ≠ y := fun e => hy (e ▸ hx)
    simp [h0, hxy, nbrAvg]

/-- `G(x - y) - G_V(x, y)` is harmonic in `V` and equal to `G(x - y)` outside `V`. -/
theorem FreeMinusKilledHarm_of : FreeMinusKilledHarm := by
  intro d hd V y
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have h : greenAt d V x y = 0 := dite_eq_right fun h => hx h.1
    simp only [h, sub_zero]
  · have htr : nbrAvg (LatticeProb.srwGreenInf d) (x - y)
        = nbrAvg (fun z => LatticeProb.srwGreenInf d (z - y)) x := by
      unfold nbrAvg
      refine congrArg (· / (2 * (d : ℝ))) (Finset.sum_congr rfl fun p _ => ?_)
      refine congrArg (LatticeProb.srwGreenInf d) ?_
      funext k
      simp only [nbr, Function.update_apply, Pi.sub_apply]
      split_ifs <;> subst_vars <;> ring
    have hsub : nbrAvg (fun z => LatticeProb.srwGreenInf d (z - y) - greenAt d V z y) x
        = nbrAvg (fun z => LatticeProb.srwGreenInf d (z - y)) x
          - nbrAvg (fun z => greenAt d V z y) x := by
      simp only [nbrAvg, Finset.sum_sub_distrib, sub_div]
    have h1 := free_step hd (x - y)
    have h2 := killed_step (by omega) V y x hx
    simp only [sub_eq_zero] at h1
    rw [htr] at h1
    rw [hsub]
    linarith

end ArwStacks
