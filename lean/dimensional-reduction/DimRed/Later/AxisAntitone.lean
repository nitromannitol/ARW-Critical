/-
Counts do not increase along an outward step, for constant data on a cube of either parity.
-/
module

public import DimRed.Later.Pieces
public import DimRed.Support.Stabilize

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem axisAntitone_holds (hF : FoldNeighbor) : AxisAntitone := by
  intro d N c t
  induction t with
  | zero => intro x i _; simp [odo]
  | succ n ih =>
    intro x i hx
    by_cases ha : inCube d N (x + unit i)
    swap
    · rw [odo_eq_zero_outside d N _ (n + 1) _ ha]
      exact odo_nonneg d N _ (n + 1) x
    have hb : inCube d N x := by
      intro k
      have h := ha k
      by_cases hk : k = i
      · subst hk
        have hlo : loCoord N ≤ 1 := by unfold loCoord; omega
        simp [unit] at h
        omega
      · simpa [unit, hk] using h
    rcases lt_or_eq_of_le (ih x i hx) with hlt | heq
    · have h1 := (odo_succ_sub_bounds d N (fun _ => c) n (x + unit i)).2
      have h2 := odo_mono d N (fun _ => c) (show n ≤ n + 1 by omega) x
      omega
    have hnb : nbrSum (odo d N (fun _ => c) n) (x + unit i)
        ≤ nbrSum (odo d N (fun _ => c) n) x := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = i
      · subst hk
        have e : x + unit k - unit k = x := by abel
        rw [e]
        have h1 : odo d N (fun _ => c) n (x + unit k + unit k)
            ≤ odo d N (fun _ => c) n (x + unit k) :=
          ih (x + unit k) k (by simp [unit]; omega)
        have h2 : odo d N (fun _ => c) n x ≤ odo d N (fun _ => c) n (x - unit k) := by
          by_cases h2 : 2 ≤ x k
          · have key := ih (x - unit k) k (by simp [unit]; omega)
            have e2 : x - unit k + unit k = x := by abel
            rwa [e2] at key
          · have h1' : x k = 1 := by omega
            rw [hF d N c n x k h1']
            split_ifs
            · exact le_rfl
            · exact le_of_eq heq.symm
        omega
      · have e1 : x + unit i + unit k = x + unit k + unit i := by abel
        have e2 : x + unit i - unit k = x - unit k + unit i := by abel
        rw [e1, e2]
        have hik : i ≠ k := fun h => hk h.symm
        exact add_le_add (ih (x + unit k) i (by simpa [unit, hik] using hx))
          (ih (x - unit k) i (by simpa [unit, hik] using hx))
    have hs : sandp d N (fun _ => c) n (x + unit i) ≤ sandp d N (fun _ => c) n x := by
      simp only [sandp, lap, heq]
      exact add_le_add le_rfl (add_le_add le_rfl hnb)
    rw [odo_succ_eq d N (fun _ => c) n _ ha, odo_succ_eq d N (fun _ => c) n _ hb, heq]
    split_ifs <;> omega

end DimRed.Later
