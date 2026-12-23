module

public import DimRed.Later.LineCompare
public import DimRed.Later.SelfSimBasic

@[expose] public section

/-!
# The count of the square at the first time of deviation
-/

namespace DimRed.Later

open LatticeProb DimRed

/-- The site of the square at distances `(a, b)` from the exterior. -/
def sqSite (M : ℕ) (a b : ℤ) : Site 2 := ![(M : ℤ) + 1 - a, (M : ℤ) + 1 - b]

theorem folded_sqSite (N : ℕ) (a b : ℤ) (ha1 : 1 ≤ a) (ha2 : a ≤ (sideHalf N : ℤ))
    (hb1 : 1 ≤ b) (hb2 : b ≤ (sideHalf N : ℤ)) : Folded N (sqSite (sideHalf N) a b) := by
  intro i
  fin_cases i <;> simp [sqSite] <;> omega

/-- Deleting either coordinate bounds the count by the line. -/
theorem sq_le_line (hU : DeleteUpper) (N t : ℕ) (a b : ℤ) (ha1 : 1 ≤ a)
    (ha2 : a ≤ (sideHalf N : ℤ)) (hb1 : 1 ≤ b) (hb2 : b ≤ (sideHalf N : ℤ)) :
    odoUnif 2 N t (sqSite (sideHalf N) a b) ≤ lineOdo N t a ∧
      odoUnif 2 N t (sqSite (sideHalf N) a b) ≤ lineOdo N t b := by
  have hf := folded_sqSite N a b ha1 ha2 hb1 hb2
  constructor
  · refine (hU 1 N t (sqSite (sideHalf N) a b) 1 hf).trans_eq ?_
    unfold lineOdo
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp [sqSite]
  · refine (hU 1 N t (sqSite (sideHalf N) a b) 0 hf).trans_eq ?_
    unfold lineOdo
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp [sqSite]

/-- On the face sink the count is zero. -/
theorem sq_sink (N t : ℕ) (b : ℤ) :
    odoUnif 2 N t (sqSite (sideHalf N) 0 b) = 0 ∧
      odoUnif 2 N t (sqSite (sideHalf N) b 0) = 0 := by
  constructor
  · exact odo_eq_zero_of_lt N _ t _ 0 (by simp [sqSite])
  · exact odo_eq_zero_of_lt N _ t _ 1 (by simp [sqSite])

/-- The line formula at a time `r² + k` before `(r + 1)²` and distance `i ≤ r`, when the
correction vanishes. The distance `0` is the sink. -/
theorem lineOdo_window (hD : LineDynamic) (N r k : ℕ) (i : ℤ) (hr : r < sideHalf N)
    (hk : k < 2 * r + 1) (hi0 : 1 ≤ i) (hi : i ≤ (r : ℤ)) (hc : (k : ℤ) + i - r ≤ 1) :
    lineOdo N (r ^ 2 + k) i = linP r i := by
  rw [hD N _ i hi0 (by omega), lineFormula_window (sideHalf N) r k i hr hk hi]
  omega

/-- A site of the square which carries `p` and whose neighbours carry less than `4 p` in all
does not fire. -/
theorem sq_wait (N t : ℕ) (r s p : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ (sideHalf N : ℤ))
    (hr1 : 1 ≤ r) (hr2 : r ≤ (sideHalf N : ℤ))
    (hle : odoUnif 2 N t (sqSite (sideHalf N) s r) ≤ p)
    (hnb : odoUnif 2 N t (sqSite (sideHalf N) s r) = p →
      odoUnif 2 N t (sqSite (sideHalf N) (s - 1) r)
        + odoUnif 2 N t (sqSite (sideHalf N) (s + 1) r)
        + odoUnif 2 N t (sqSite (sideHalf N) s (r - 1))
        + odoUnif 2 N t (sqSite (sideHalf N) s (r + 1)) < 4 * p) :
    odoUnif 2 N (t + 1) (sqSite (sideHalf N) s r) ≤ p := by
  have hf := folded_sqSite N s r hs1 hs2 hr1 hr2
  have hc := inCube_of_folded hf
  unfold odoUnif at hle hnb ⊢
  rw [odo_succ_eq 2 N _ t _ hc]
  by_cases heq : odo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t (sqSite (sideHalf N) s r) = p
  · have h4 := hnb heq
    have hsum : nbrSum (odo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t) (sqSite (sideHalf N) s r)
        = odo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t (sqSite (sideHalf N) (s - 1) r)
          + odo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t (sqSite (sideHalf N) (s + 1) r)
          + odo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t (sqSite (sideHalf N) s (r - 1))
          + odo 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t (sqSite (sideHalf N) s (r + 1)) := by
      have e0 : sqSite (sideHalf N) s r + unit (0 : Fin 2) = sqSite (sideHalf N) (s - 1) r := by
        funext i
        fin_cases i <;> simp [sqSite, unit]; ring
      have e1 : sqSite (sideHalf N) s r - unit (0 : Fin 2) = sqSite (sideHalf N) (s + 1) r := by
        funext i
        fin_cases i <;> simp [sqSite, unit]; ring
      have e2 : sqSite (sideHalf N) s r + unit (1 : Fin 2) = sqSite (sideHalf N) s (r - 1) := by
        funext i
        fin_cases i <;> simp [sqSite, unit]; ring
      have e3 : sqSite (sideHalf N) s r - unit (1 : Fin 2) = sqSite (sideHalf N) s (r + 1) := by
        funext i
        fin_cases i <;> simp [sqSite, unit]; ring
      unfold nbrSum
      rw [Fin.sum_univ_two, e0, e1, e2, e3]
      ring
    have hsand : ¬ 2 * ((2 : ℕ) : ℤ)
        ≤ sandp 2 N (fun _ => 2 * ((2 : ℕ) : ℤ)) t (sqSite (sideHalf N) s r) := by
      unfold sandp DimRed.lap
      rw [hsum, heq]
      push_cast at h4 ⊢
      omega
    rw [ite_eq_right hsand]
    omega
  · split <;> omega

theorem squareTerm_holds (hD : LineDynamic) (hU : DeleteUpper) : SquareTerm := by
  intro N r hr s hs1 hsr
  have hr1 : 1 ≤ r := by omega
  have key : ∀ d : ℕ, d < r →
      odoUnif 2 N (r ^ 2 + d + 2) (sqSite (sideHalf N) ((r : ℤ) - d) r) ≤ linP r ((r : ℤ) - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.cast_zero, sub_zero, add_zero]
      have hlr : lineOdo N (r ^ 2 + 1) (r : ℤ) = linP r r :=
        lineOdo_window hD N r 1 r hr (by omega) (by omega) le_rfl (by omega)
      refine sq_wait N (r ^ 2 + 1) r r _ (by omega) (by omega) (by omega) (by omega)
        ((sq_le_line hU N _ r r (by omega) (by omega) (by omega) (by omega)).1.trans_eq hlr)
        (fun _ => ?_)
      have h1 := (sq_le_line hU N (r ^ 2 + 1) ((r : ℤ) + 1) r (by omega) (by omega) (by omega)
        (by omega)).2.trans_eq hlr
      have h2 := (sq_le_line hU N (r ^ 2 + 1) r ((r : ℤ) + 1) (by omega) (by omega) (by omega)
        (by omega)).1.trans_eq hlr
      have hP := linP_sub_pred (r : ℤ) r
      have h3 : odoUnif 2 N (r ^ 2 + 1) (sqSite (sideHalf N) ((r : ℤ) - 1) r)
            ≤ linP r ((r : ℤ) - 1)
          ∧ odoUnif 2 N (r ^ 2 + 1) (sqSite (sideHalf N) r ((r : ℤ) - 1))
            ≤ linP r ((r : ℤ) - 1) := by
        by_cases hr2 : r = 1
        · subst hr2
          have h0 : linP ((1 : ℕ) : ℤ) (((1 : ℕ) : ℤ) - 1) = 0 := by simp [linP]
          have hz : (((1 : ℕ) : ℤ) - 1) = 0 := by simp
          rw [h0, hz, (sq_sink N _ _).1, (sq_sink N _ _).2]
          exact ⟨le_rfl, le_rfl⟩
        · have hl : lineOdo N (r ^ 2 + 1) ((r : ℤ) - 1) = linP r ((r : ℤ) - 1) :=
            lineOdo_window hD N r 1 _ hr (by omega) (by omega) (by omega) (by omega)
          exact ⟨(sq_le_line hU N _ ((r : ℤ) - 1) r (by omega) (by omega) (by omega)
              (by omega)).1.trans_eq hl,
            (sq_le_line hU N _ r ((r : ℤ) - 1) (by omega) (by omega) (by omega)
              (by omega)).2.trans_eq hl⟩
      omega
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      set q : ℤ := (r : ℤ) - ((d + 1 : ℕ) : ℤ) with hq
      have hq1 : 1 ≤ q := by omega
      have hq2 : q + 1 = (r : ℤ) - (d : ℤ) := by omega
      rw [← hq2] at ih'
      have hl : lineOdo N (r ^ 2 + d + 2) q = linP r q := by
        rw [show r ^ 2 + d + 2 = r ^ 2 + (d + 2) by ring]
        exact lineOdo_window hD N r (d + 2) q hr (by omega) hq1 (by omega) (by omega)
      rw [show r ^ 2 + (d + 1) + 2 = (r ^ 2 + d + 2) + 1 by ring]
      refine sq_wait N _ r q _ hq1 (by omega) (by omega) (by omega)
        ((sq_le_line hU N _ q r hq1 (by omega) (by omega) (by omega)).1.trans_eq hl)
        (fun _ => ?_)
      have h1 : odoUnif 2 N (r ^ 2 + d + 2) (sqSite (sideHalf N) (q - 1) r)
          ≤ linP r (q - 1) := by
        by_cases hq0 : q = 1
        · have h0 : linP (r : ℤ) (q - 1) = 0 := by simp [linP, hq0]
          rw [h0, show q - 1 = 0 by omega, (sq_sink N _ _).1]
        · refine (sq_le_line hU N _ (q - 1) r (by omega) (by omega) (by omega)
            (by omega)).1.trans_eq ?_
          rw [show r ^ 2 + d + 2 = r ^ 2 + (d + 2) by ring]
          exact lineOdo_window hD N r (d + 2) _ hr (by omega) (by omega) (by omega) (by omega)
      have h2 := (sq_le_line hU N (r ^ 2 + d + 2) q ((r : ℤ) - 1) hq1 (by omega) (by omega)
        (by omega)).1.trans_eq hl
      have h3 := (sq_le_line hU N (r ^ 2 + d + 2) q ((r : ℤ) + 1) hq1 (by omega) (by omega)
        (by omega)).1.trans_eq hl
      have hP1 := linP_sub_pred (r : ℤ) q
      have hP2 := linP_sub_pred (r : ℤ) (q + 1)
      rw [show q + 1 - 1 = q by ring] at hP2
      omega
  have hmain := key (r - s.toNat) (by omega)
  have hsn : ((r - s.toNat : ℕ) : ℤ) = (r : ℤ) - s := by omega
  rw [hsn, show (r : ℤ) - ((r : ℤ) - s) = s by ring] at hmain
  have ht : ((r : ℤ) ^ 2 + r - s + 2).toNat = r ^ 2 + (r - s.toNat) + 2 := by
    have h : (r : ℤ) ^ 2 + r - s + 2 = ((r ^ 2 + (r - s.toNat) + 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, hsn]
      push_cast
      ring
    rw [h, Int.toNat_natCast]
  rw [ht]
  exact hmain

end DimRed.Later
