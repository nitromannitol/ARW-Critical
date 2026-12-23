/-
In the square only a central coordinate can be deleted from the odometer at
every time.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem squareOnlyCentral_holds : SquareTerm → LineDynamic → CentralAll → DeleteUpper →
    LineCompare → FirstDeviation → SquareOnlyCentral := by
  intro _ hLD hC hD _ hF N x hx j
  have hxj := hx j
  have hN : 1 ≤ N := by
    have : sideHalf N = (N + 1) / 2 := rfl
    omega
  set k : Fin 2 := j.succAbove 0 with hk
  have hkj : k ≠ j := Fin.succAbove_ne j 0
  have hxk := hx k
  have edel : (fun i : Fin 1 => x (j.succAbove i)) = fun _ => x k := by
    funext i
    rw [hk, Subsingleton.elim (α := Fin 1) i 0]
  constructor
  swap
  · intro h t
    exact hC 1 N t le_rfl hN x j hx h
  intro h
  by_contra hj
  have hline : ∀ (t : ℕ) (i : Fin 2),
      odoUnif 1 N t (fun _ => x i) = lineOdo N t (extDist N x i) := by
    intro t i
    refine congrArg (odoUnif 1 N t) (funext fun _ => ?_)
    unfold extDist
    ring
  have two : ∀ a b c : Fin 2, a ≠ b → c ≠ a → c = b := by decide
  rcases le_or_gt (extDist N x k) (extDist N x j) with hle | hlt
  · have hfd := hF 2 N x hx k j hkj hle (fun i hi => by rw [two k j i hkj hi])
    have hr : extDist N x j ≠ (sideHalf N : ℤ) := by
      unfold extDist
      omega
    refine (hfd.2 hr).2 ?_
    rw [h, edel, hline]
  · set t := sideHalf N ^ 2 with ht
    have h1 := h t
    rw [edel, hline] at h1
    have h2 := hD 1 N t x k hx
    have e : (fun i : Fin 1 => x (k.succAbove i)) = fun _ => x j := by
      funext i
      rw [two k j _ hkj (Fin.succAbove_ne k i)]
    rw [e, hline, h1] at h2
    have hrj : 1 ≤ extDist N x j ∧ extDist N x j ≤ (sideHalf N : ℤ) := by
      unfold extDist
      omega
    have hrk : extDist N x k ≤ (sideHalf N : ℤ) := by
      unfold extDist
      omega
    set r := extDist N x k
    set s := extDist N x j
    have hr1 : 1 ≤ r := by omega
    rw [hLD N t r hr1 hrk, hLD N t s hrj.1 hrj.2] at h2
    unfold lineFormula at h2
    rw [ite_eq_left le_rfl, ite_eq_left le_rfl] at h2
    unfold linP at h2
    have er : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_pred_self r).two_dvd
    have es : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_pred_self s).two_dvd
    have hpos : 0 < (r - s) * (2 * (sideHalf N : ℤ) - (r + s - 1)) :=
      mul_pos (by omega) (by omega)
    nlinarith

end DimRed.Later
