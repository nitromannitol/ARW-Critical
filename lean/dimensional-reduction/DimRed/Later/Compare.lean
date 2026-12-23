/-
Comparison of the parallel odometer of the constant `2 d` with a supersolution, and its two
uses: the deletion of a coordinate and the one-dimensional barrier.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

variable {d : ℕ}

lemma odoUnif_succ (d N t : ℕ) (x : Site d) :
    odoUnif d N (t + 1) x
      = if inCube d N x then
          odoUnif d N t x
            + (if 2 * (d : ℤ) * odoUnif d N t x ≤ nbrSum (odoUnif d N t) x then 1 else 0)
        else 0 := by
  unfold odoUnif
  simp only [odo, DimRed.lap]
  refine if_congr Iff.rfl (congrArg₂ _ rfl (if_congr ?_ rfl rfl)) rfl
  have e : (fun y => odo d N (fun _ => 2 * (d : ℤ)) t y)
      = odo d N (fun _ => 2 * (d : ℤ)) t := rfl
  constructor <;> intro h <;> linarith

lemma odoUnif_succ_of {d N t : ℕ} {x : Site d} (hx : inCube d N x) :
    odoUnif d N (t + 1) x = odoUnif d N t x
      + (if 2 * (d : ℤ) * odoUnif d N t x ≤ nbrSum (odoUnif d N t) x then 1 else 0) := by
  rw [odoUnif_succ, ite_eq_left hx]

lemma odoUnif_eq_zero_of_not {d N t : ℕ} {x : Site d} (hx : ¬ inCube d N x) :
    odoUnif d N (t + 1) x = 0 := by
  rw [odoUnif_succ, ite_eq_right hx]

lemma odoUnif_nonneg (d N t : ℕ) (x : Site d) : 0 ≤ odoUnif d N t x := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [odoUnif_succ]
    split_ifs <;> linarith [ih x]

/-- The parallel odometer lies below every nonnegative supersolution of the round. -/
theorem odoUnif_le_of_super {d N : ℕ} (w : ℕ → Site d → ℤ) (hw0 : ∀ t y, 0 ≤ w t y)
    (hstep : ∀ t y, inCube d N y →
      w t y + (if 2 * (d : ℤ) * w t y ≤ nbrSum (w t) y then 1 else 0) ≤ w (t + 1) y)
    (t : ℕ) (y : Site d) : odoUnif d N t y ≤ w t y := by
  induction t generalizing y with
  | zero => exact hw0 0 y
  | succ t ih =>
    rw [odoUnif_succ]
    split_ifs with hy hfire
    · rcases lt_or_eq_of_le (ih y) with h | h
      · have h' := hstep t y hy
        have h0 : (0 : ℤ) ≤ if 2 * (d : ℤ) * w t y ≤ nbrSum (w t) y then 1 else 0 := by
          split_ifs <;> norm_num
        have h1 : w t y ≤ w (t + 1) y := by linarith
        omega
      · have hn : nbrSum (odoUnif d N t) y ≤ nbrSum (w t) y := by
          unfold DimRed.nbrSum
          exact Finset.sum_le_sum fun i _ => add_le_add (ih _) (ih _)
        have hf : 2 * (d : ℤ) * w t y ≤ nbrSum (w t) y := by
          rw [← h]; exact hfire.trans hn
        have h' := hstep t y hy
        rw [ite_eq_left hf] at h'
        omega
    · have h' := hstep t y hy
      have h0 : (0 : ℤ) ≤ if 2 * (d : ℤ) * w t y ≤ nbrSum (w t) y then 1 else 0 := by
        split_ifs <;> norm_num
      have := ih y
      omega
    · exact hw0 _ _

theorem deleteUpper_holds : DeleteUpper := by
  intro d N t x j _hx
  refine odoUnif_le_of_super (d := d + 1) (N := N)
    (fun t y => odoUnif d N t (fun i => y (j.succAbove i)))
    (fun t y => odoUnif_nonneg _ _ _ _) (fun t y hy => ?_) t x
  have hy' : inCube d N (fun i => y (j.succAbove i)) := fun i => hy _
  have hself : ∀ z : Site (d + 1), (∀ i, z (j.succAbove i) = y (j.succAbove i)) →
      odoUnif d N t (fun i => z (j.succAbove i))
        = odoUnif d N t (fun i => y (j.succAbove i)) := fun z hz => by
    congr 1; funext i; exact hz i
  have hsum : nbrSum (fun z : Site (d + 1) => odoUnif d N t (fun i => z (j.succAbove i))) y
      = nbrSum (odoUnif d N t) (fun i => y (j.succAbove i))
        + 2 * odoUnif d N t (fun i => y (j.succAbove i)) := by
    unfold DimRed.nbrSum
    rw [Fin.sum_univ_succAbove _ j, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have e : ∀ i, (unit (j.succAbove k) : Site (d + 1)) (j.succAbove i)
          = (unit k : Site d) i := by
        intro i
        simp only [unit, Pi.single_apply, Fin.succAbove_right_inj]
      have e1 : (fun i => (y + unit (j.succAbove k)) (j.succAbove i))
          = (fun i => y (j.succAbove i)) + unit k := by
        funext i; simp only [Pi.add_apply, e]
      have e2 : (fun i => (y - unit (j.succAbove k)) (j.succAbove i))
          = (fun i => y (j.succAbove i)) - unit k := by
        funext i; simp only [Pi.sub_apply, e]
      change odoUnif d N t (fun i => (y + unit (j.succAbove k)) (j.succAbove i))
        + odoUnif d N t (fun i => (y - unit (j.succAbove k)) (j.succAbove i)) = _
      rw [e1, e2]
    · have e : ∀ i, (unit j : Site (d + 1)) (j.succAbove i) = 0 := by
        intro i
        simp only [unit]
        exact Pi.single_eq_of_ne (Fin.succAbove_ne j i) _
      change odoUnif d N t (fun i => (y + unit j) (j.succAbove i))
        + odoUnif d N t (fun i => (y - unit j) (j.succAbove i)) = _
      rw [hself (y + unit j) (fun i => by simp only [Pi.add_apply, e, add_zero]),
        hself (y - unit j) (fun i => by simp only [Pi.sub_apply, e, sub_zero])]
      ring
  rw [hsum, odoUnif_succ d N t, ite_eq_left hy']
  refine add_le_add le_rfl (le_of_eq (if_congr ?_ rfl rfl))
  push_cast
  constructor <;> intro h <;> linarith

lemma tri_mul_two_aux (n : ℤ) : tri n * 2 = n * (n + 1) :=
  Int.ediv_mul_cancel (Int.even_mul_succ_self n).two_dvd

lemma barrier_step (b bp bm : ℤ)
    (h : (bp = b + 1 ∧ bm = b - 1) ∨ (bp = b - 1 ∧ bm = b + 1) ∨ (bp = b + 1 ∧ bm = b) ∨
      (bp = b ∧ bm = b + 1) ∨ (bp = b + 1 ∧ bm = b + 1)) (hb : 1 ≤ b) :
    2 * tri (b - 1) < tri (bp - 1) + tri (bm - 1) := by
  have h1 := tri_mul_two_aux (b - 1)
  have h2 := tri_mul_two_aux (bp - 1)
  have h3 := tri_mul_two_aux (bm - 1)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith

theorem upperBarrier_holds : UpperBarrier := by
  intro n N t x hx
  set M : ℤ := (sideHalf N : ℤ) with hM
  set L : ℤ := loCoord N + hiCoord N with hL
  have hL12 : L = 1 ∨ L = 2 := by
    simp only [hL, loCoord, hiCoord, sideHalf]; omega
  set fold : ℤ → ℤ := fun c => max c (L - c) with hfold
  set w : Site (n + 1) → ℤ := fun y => max 0 (tri M - tri (fold (y 0) - 1)) with hw
  have hmono : ∀ b : ℤ, 1 ≤ b → b ≤ M + 1 → 0 ≤ tri M - tri (b - 1) := by
    intro b hb1 hbM
    have h1 := tri_mul_two_aux M
    have h2 := tri_mul_two_aux (b - 1)
    have : (b - 1) * (b - 1 + 1) ≤ M * (M + 1) :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    omega
  have hmain : odoUnif (n + 1) N t x ≤ w x := by
    refine odoUnif_le_of_super (d := n + 1) (N := N) (fun _ y => w y)
      (fun _ y => le_max_left _ _) (fun _ y hy => ?_) t x
    rw [ite_eq_right, add_zero]
    rw [not_le]
    have hy0 := hy 0
    have hlo : loCoord N = L - M := by simp only [hL, hM, hiCoord]; omega
    have hhi : hiCoord N = M := rfl
    rw [hlo, hhi] at hy0
    set c : ℤ := y 0 with hc
    have hb1 : 1 ≤ fold c := by simp only [hfold]; omega
    have hbM : fold c ≤ M := by simp only [hfold]; omega
    have hp1 : 1 ≤ fold (c + 1) ∧ fold (c + 1) ≤ M + 1 := by simp only [hfold]; omega
    have hm1 : 1 ≤ fold (c - 1) ∧ fold (c - 1) ≤ M + 1 := by simp only [hfold]; omega
    have hwv : ∀ z : Site (n + 1), 1 ≤ fold (z 0) → fold (z 0) ≤ M + 1 →
        w z = tri M - tri (fold (z 0) - 1) := fun z h1 h2 =>
      max_eq_right (hmono _ h1 h2)
    have hu0 : (unit (0 : Fin (n + 1)) : Site (n + 1)) 0 = 1 := by simp [unit]
    have hplus : w (y + unit 0) = tri M - tri (fold (c + 1) - 1) := by
      have e : (y + unit (0 : Fin (n + 1))) 0 = c + 1 := by rw [Pi.add_apply, hu0]
      rw [hwv _ (by rw [e]; exact hp1.1) (by rw [e]; exact hp1.2), e]
    have hminus : w (y - unit 0) = tri M - tri (fold (c - 1) - 1) := by
      have e : (y - unit (0 : Fin (n + 1))) 0 = c - 1 := by rw [Pi.sub_apply, hu0]
      rw [hwv _ (by rw [e]; exact hm1.1) (by rw [e]; exact hm1.2), e]
    have hcur : w y = tri M - tri (fold c - 1) := hwv y hb1 (by rw [← hc]; omega)
    have htrans : ∀ i : Fin n, w (y + unit i.succ) = w y ∧ w (y - unit i.succ) = w y := by
      intro i
      have e : (unit i.succ : Site (n + 1)) 0 = 0 := by
        simp only [unit]
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
      constructor <;> simp only [hw, Pi.add_apply, Pi.sub_apply, e, add_zero, sub_zero]
    have hsum : nbrSum w y = (w (y + unit 0) + w (y - unit 0)) + (n : ℤ) * (2 * w y) := by
      unfold DimRed.nbrSum
      rw [Fin.sum_univ_succ]
      congr 1
      rw [Finset.sum_congr rfl (fun i _ => by
        rw [(htrans i).1, (htrans i).2, ← two_mul])]
      simp
    have hstrict : 2 * tri (fold c - 1) < tri (fold (c + 1) - 1) + tri (fold (c - 1) - 1) :=
      barrier_step _ _ _ (by simp only [hfold]; omega) hb1
    have hgoal : nbrSum w y < 2 * ((n + 1 : ℕ) : ℤ) * w y := by
      rw [hsum, hplus, hminus, hcur]
      push_cast
      linarith
    exact hgoal
  have hx0 := hx 0
  have hfx : fold (x 0) = x 0 := by simp only [hfold]; omega
  have hwx : w x = tri M - tri (x 0 - 1) := by
    simp only [hw, hfx]
    exact max_eq_right (hmono _ hx0.1 (by omega))
  rw [hwx] at hmain
  exact hmain

end DimRed.Later
