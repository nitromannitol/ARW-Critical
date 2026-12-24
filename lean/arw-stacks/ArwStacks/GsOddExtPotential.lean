/-
The odd periodic extension of the potential of a configuration bounded by one on the cube of side
`N` (l.520-527 and l.556-558): it is the potential on the cube, has period `2 (N + 1)`, has
Laplacian at most one everywhere and is at most a constant times `N ^ 2`.
-/
import ArwStacks.GoodScaleCut
import ArwStacks.NetExt

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwStacks

open GoodScaleCut

private lemma oddExt_eq {d : ℕ} (N : ℕ) (f : Site d → ℝ) :
    GoodScaleCut.oddExt N f = NetExt.oddExt N 0 f := by
  funext x
  have e : ∀ t : ℤ, t - 0 + 1 = t + 1 := fun t => by ring
  unfold GoodScaleCut.oddExt NetExt.oddExt NetExt.sigR NetExt.phiR
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp only [foldSign, NetExt.sgnR, NetExt.per, Pi.zero_apply, e, mul_add, mul_one]
    split_ifs <;> simp
  · congr 1
    funext k
    simp only [foldCoord, NetExt.fld, NetExt.per, Pi.zero_apply, e, mul_add, mul_one]
    split_ifs <;> omega

private lemma fold_periodic (N : ℕ) (t : ℤ) :
    foldCoord N (t + ((2 * (N + 1) : ℕ) : ℤ)) = foldCoord N t ∧
      foldSign N (t + ((2 * (N + 1) : ℕ) : ℤ)) = foldSign N t := by
  have e : (t + ((2 * (N + 1) : ℕ) : ℤ) + 1) % (2 * ((N : ℤ) + 1)) =
      (t + 1) % (2 * ((N : ℤ) + 1)) := by
    push_cast
    rw [add_right_comm, Int.add_emod_right]
  unfold foldCoord foldSign
  rw [e]
  exact ⟨rfl, rfl⟩

theorem OddExtPotential_of : OddExtPotential := by
  intro d hd
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hGB⟩ := GreenBasicAll_holds d hd
  refine ⟨C, hC, fun N hN v hv => ?_⟩
  have hs : ArwDensity.shift d 0 (cube d N) = cube d N := by
    ext y
    rw [NetExt.mem_V]
    simp [cube, Fintype.mem_piFinset]
  have hb := hGB N hN 0 (cube d N) hs.symm.subset
  set g := ext0 (cube d N) (pot d (cube d N) v) with hg
  have hg0 : ∀ y ∉ ArwDensity.shift d 0 (cube d N), g y = 0 := fun y hy => by
    rw [hs] at hy
    exact dite_eq_right hy
  have he : oddPot N v = NetExt.oddExt N 0 g := oddExt_eq N g
  refine ⟨fun x hx => ?_, fun x k => ?_, fun x => ?_, fun x => ?_⟩
  · rw [he]
    exact NetExt.oddExt_on N 0 g x (hs.symm ▸ hx)
  · have hk : ∀ l, foldCoord N ((x + Pi.single k ((2 * (N + 1) : ℕ) : ℤ) : Site d) l) =
          foldCoord N (x l) ∧
        foldSign N ((x + Pi.single k ((2 * (N + 1) : ℕ) : ℤ) : Site d) l) = foldSign N (x l) := by
      intro l
      rw [Pi.add_apply]
      by_cases h : l = k
      · subst h
        rw [Pi.single_eq_same]
        exact fold_periodic N (x l)
      · rw [Pi.single_eq_of_ne h, add_zero]
        exact ⟨rfl, rfl⟩
    unfold oddPot GoodScaleCut.oddExt
    simp only [fun l => (hk l).1, fun l => (hk l).2]
  · rw [he]
    refine NetExt.lap_oddExt N 0 g hg0 hN (fun y hy => ?_) x
    rw [hs] at hy
    rw [hg, NetExt.ext0_lap _ v y hy]
    exact hv _
  · have hgb : ∀ y, |g y| ≤ C * (N : ℝ) ^ 2 := by
      intro y
      rw [hg]
      unfold ext0
      split_ifs with h
      · exact (NetExt.pot_abs_le _ v hv (fun i j => (hb.2 i j).1) _).trans (hb.1 _)
      · rw [abs_zero]
        positivity
    rw [he, NetExt.oddExt, abs_mul, NetExt.abs_sigR, one_mul]
    exact hgb _

end ArwStacks
