-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Lemma compactness (i), `|w_n(t, x)| ≤ C₀ (t + 1)` (l. 440).
-/
import DirectedSandpile.Defs
import DirectedSandpile.Proofs.FinalBounds

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `T w_n = s_n - η` at times `≥ 0`: `w_n` is an average of its parents plus a term
bounded by `C₀`. -/
private theorem wn_bound_step (η : Config d) (n t : ℕ) (x : Site d) :
    (2 * (d : ℝ) + 1) * wn η n ((t : ℤ), x)
      = wn η n ((t : ℤ) - 1, x) + nbr (fun y => wn η n ((t : ℤ) - 1, y)) x
        - ((final η n ((t : ℤ), x) : ℝ) - (η ((t : ℤ), x) : ℝ)) := by
  have hfin : ((final η n ((t : ℤ), x) : ℝ)) = -(2 * (d : ℝ) + 1) * (odo η n ((t : ℤ), x) : ℝ)
      + (odo η n ((t : ℤ) - 1, x) : ℝ) + nbr (fun y => (odo η n ((t : ℤ) - 1, y) : ℝ)) x
      + (η ((t : ℤ), x) : ℝ) + (chips n ((t : ℤ), x) : ℝ) := by
    simp only [final, T, nbr]
    push_cast
    ring
  have hPhi : -(2 * (d : ℝ) + 1) * PhiN n ((t : ℤ), x) + PhiN n ((t : ℤ) - 1, x)
      + nbr (fun y => PhiN n ((t : ℤ) - 1, y)) x = -(chips n ((t : ℤ), x) : ℝ) := by
    have hd1 : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
    cases t with
    | zero =>
      have h1 : ∀ y : Site d, PhiN n ((0 : ℤ) - 1, y) = 0 := fun y => by
        simp [PhiN]
      have h2 : PhiN n ((0 : ℤ), x) = (n : ℝ) / (2 * (d : ℝ) + 1) * walk d 0 x := by
        simp [PhiN]
      simp only [Nat.cast_zero, h1, h2, nbr, add_zero, Finset.sum_const_zero, walk, chips,
        Prod.mk_eq_zero, true_and]
      split_ifs
      · push_cast
        field_simp
      · simp
    | succ s =>
      have e : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by push_cast; ring
      have h0 : ∀ (m : ℕ) (y : Site d),
          PhiN n ((m : ℤ), y) = (n : ℝ) / (2 * (d : ℝ) + 1) * walk d m y := fun m y => by
        rw [PhiN, ite_eq_right (not_lt.2 (Int.natCast_nonneg m))]
        rfl
      have hc : chips n (((s + 1 : ℕ) : ℤ), x) = 0 := by
        rw [chips, ite_eq_right]
        intro h
        have h1 : ((s + 1 : ℕ) : ℤ) = 0 := congrArg Prod.fst h
        omega
      have hn : nbr (fun y => (n : ℝ) / (2 * (d : ℝ) + 1) * walk d s y) x
          = (n : ℝ) / (2 * (d : ℝ) + 1) * nbr (walk d s) x := by
        simp only [nbr, Finset.mul_sum, mul_add]
      rw [hc, e]
      simp only [h0, hn]
      rw [walk]
      push_cast
      field_simp
      ring
  have hn : nbr (fun y => wn η n ((t : ℤ) - 1, y)) x
      = nbr (fun y => (odo η n ((t : ℤ) - 1, y) : ℝ)) x
        - nbr (fun y => PhiN n ((t : ℤ) - 1, y)) x := by
    simp only [nbr, wn, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hn]
  simp only [wn]
  linear_combination hfin + hPhi

theorem wn_bound (hd : 1 ≤ d) (η : Config d) (n : ℕ) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η)
    (hmax : ηmax ≤ 2 * (d : ℤ)) (z : Pt d) (hz : 0 ≤ z.1) :
    |wn η n z| ≤ Czero d ηmin * ((z.1 : ℝ) + 1) := by
  have hd1 : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  have hC : (2 * (d : ℝ) + 1) * Czero d ηmin = 2 * (d : ℝ) + |(ηmin : ℝ)| := by
    rw [Czero]; field_simp
  have hC0 : 0 ≤ Czero d ηmin := by
    rw [Czero]; positivity
  have hg : ∀ (t : ℕ) (x : Site d),
      |(final η n ((t : ℤ), x) : ℝ) - (η ((t : ℤ), x) : ℝ)| ≤ 2 * (d : ℝ) + |(ηmin : ℝ)| := by
    intro t x
    have h := DirectedSandpile.abs_final_sub_le η n ηmin ηmax hη hmax ((t : ℤ), x)
      (Int.natCast_nonneg t)
    exact_mod_cast h
  have step : ∀ (t : ℕ) (x : Site d) (b : ℝ), (∀ y, |wn η n ((t : ℤ) - 1, y)| ≤ b) →
      |wn η n ((t : ℤ), x)| ≤ b + Czero d ηmin := by
    intro t x b hb
    have h1 : |nbr (fun y => wn η n ((t : ℤ) - 1, y)) x| ≤ 2 * (d : ℝ) * b := by
      unfold nbr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans
        (add_le_add (hb (x + unit i)) (hb (x - unit i)))).trans_eq ?_
      simp
      ring
    have h2 : (2 * (d : ℝ) + 1) * |wn η n ((t : ℤ), x)|
        ≤ (2 * (d : ℝ) + 1) * (b + Czero d ηmin) := by
      rw [← abs_of_pos hd1, ← abs_mul, abs_of_pos hd1, wn_bound_step, mul_add, hC]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add ((abs_add_le _ _).trans (add_le_add (hb x) h1)) (hg t x)).trans_eq ?_
      ring
    exact le_of_mul_le_mul_left h2 hd1
  have main : ∀ (t : ℕ) (x : Site d), |wn η n ((t : ℤ), x)| ≤ Czero d ηmin * ((t : ℝ) + 1) := by
    intro t
    induction t with
    | zero =>
      intro x
      have h0 : ∀ y : Site d, |wn η n (((0 : ℕ) : ℤ) - 1, y)| ≤ 0 := fun y => by
        simp [wn, odo, PhiN]
      have h := step 0 x 0 h0
      simpa using h
    | succ s ih =>
      intro x
      have e : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by push_cast; ring
      have h := step (s + 1) x (Czero d ηmin * ((s : ℝ) + 1)) (fun y => by rw [e]; exact ih y)
      refine h.trans_eq ?_
      push_cast
      ring
  obtain ⟨t, x⟩ := z
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hz
  change t = (s : ℤ) at hs
  subst hs
  simpa using main s x

end DirectedSandpile
