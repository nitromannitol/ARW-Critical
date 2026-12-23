/-
Parallel toppling never makes a height negative: the final heights of the point source are at
least `0`.
-/
module

public import DimRed.Later.PointBasic
public import DimRed.Later.Pieces2

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

private theorem sigNonneg_pconf (n t : ℕ) (x : Site 2) :
    0 ≤ Sandpile.pconf (source 2 n) t x := by
  induction t generalizing x with
  | zero =>
    have := point_source_ge n x
    unfold Sandpile.pconf
    simp [Sandpile.lap, Sandpile.nbrSumZ]
    omega
  | succ t ih =>
    set top : Site 2 → ℤ := fun y => if 4 ≤ Sandpile.pconf (source 2 n) t y then 1 else 0
      with htop
    have hstep : Sandpile.podo (source 2 n) (t + 1)
        = fun y => Sandpile.podo (source 2 n) t y + top y := by
      funext y
      rw [Sandpile.podo_succ]
      norm_num [htop]
    have hlap : Sandpile.pconf (source 2 n) (t + 1) x
        = Sandpile.pconf (source 2 n) t x + Sandpile.lap top x := by
      unfold Sandpile.pconf
      rw [hstep]
      simp only [Sandpile.lap, Sandpile.nbrSumZ, Finset.sum_add_distrib]
      ring
    have h0 : ∀ y, 0 ≤ top y := fun y => by
      simp only [htop]
      split <;> norm_num
    have hnb : 0 ≤ Sandpile.nbrSumZ top x :=
      Finset.sum_nonneg fun i _ => add_nonneg (h0 _) (h0 _)
    have hx := ih x
    rw [hlap, Sandpile.lap]
    have : top x = if 4 ≤ Sandpile.pconf (source 2 n) t x then 1 else 0 := rfl
    rw [this]
    split_ifs <;> push_cast <;> omega

theorem sigNonneg_holds : SigNonneg := fun n x => sigNonneg_pconf n _ x

end DimRed.Later
