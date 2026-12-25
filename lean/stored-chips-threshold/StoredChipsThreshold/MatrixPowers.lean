import StoredChipsThreshold.Claims
import StoredChipsThreshold.MatrixPeriod
import Mathlib.NumberTheory.FrobeniusNumber

/-!
The matrix of a rule with real entries, for `CyclicClasses`: its powers are the laws after
several steps, and some power is positive inside every class of the heights modulo the period.
-/

open StoredChips (Rule)
open StoredChips.MatrixPeriod
open scoped ENNReal Classical

namespace HeightStacks.Threshold.Cyclic

/-! ### The matrix of a rule -/

/-- The matrix of a rule, with real entries. -/
noncomputable def mat (R : Rule) : Matrix (Fin (R.B + 1)) (Fin (R.B + 1)) ℝ :=
  fun h k => (R.K h k).toReal

lemma sum_toReal {R : Rule} (q : PMF (Fin (R.B + 1))) : ∑ k, (q k).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun k _ => q.apply_ne_top k, h, ENNReal.toReal_one]

lemma kPow_toReal (R : Rule) (t : ℕ) (h k : Fin (R.B + 1)) :
    (kPow R t h k).toReal = (mat R ^ t) h k := by
  induction t generalizing k with
  | zero =>
    change (PMF.pure h k).toReal = _
    rw [pow_zero, PMF.pure_apply]
    rcases eq_or_ne k h with rfl | hk
    · simp
    · simp [hk, hk.symm]
  | succ t ih =>
    change (((kPow R t h).bind R.K) k).toReal = _
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun l _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_mul, ih]
    rfl

lemma pow_entry_nonneg (R : Rule) (t : ℕ) (h k : Fin (R.B + 1)) :
    0 ≤ (mat R ^ t) h k := by
  rw [← kPow_toReal]
  exact ENNReal.toReal_nonneg

lemma pow_row_sum (R : Rule) (t : ℕ) (h : Fin (R.B + 1)) :
    ∑ k, (mat R ^ t) h k = 1 := by
  simp_rw [← kPow_toReal]
  exact sum_toReal _

lemma walk_pos {R : Rule} {n : ℕ} {h k : Fin (R.B + 1)} (w : Walk R n h k) :
    0 < (mat R ^ n) h k := by
  induction w with
  | nil h => simp
  | @cons n h k l hk _ ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hk (PMF.apply_ne_top _ _)) ih)
      (Finset.single_le_sum (f := fun x => mat R h x * (mat R ^ n) x l)
        (fun x _ => mul_nonneg ENNReal.toReal_nonneg (pow_entry_nonneg R n x l))
        (Finset.mem_univ k))

lemma walk_of_ne {R : Rule} {n : ℕ} {h k : Fin (R.B + 1)}
    (h0 : (mat R ^ n) h k ≠ 0) : Walk R n h k := by
  induction n generalizing h with
  | zero =>
    have : h = k := by
      by_contra hne
      exact h0 (by rw [pow_zero, Matrix.one_apply_ne hne])
    subst this
    exact .nil _
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at h0
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact .cons (fun e => left_ne_zero_of_mul hl (by simp [mat, e])) (ih (right_ne_zero_of_mul hl))

/-! ### A power that is positive inside every class -/

/-- Every large multiple of the period is the length of a closed walk at `0`. -/
lemma loops (R : Rule) : ∃ N, ∀ m ≥ N, period R ∣ m → Walk R m 0 0 := by
  let L : AddSubmonoid ℕ :=
    { carrier := {n | Walk R n 0 0}
      zero_mem' := .nil 0
      add_mem' := fun a b => a.append b }
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge (L : Set ℕ)
  rw [AddSubmonoid.closure_eq] at hN
  have hd : Nat.setGcd (L : Set ℕ) ∣ period R := by
    refine DividesLoops.dvd_period fun n h w => ?_
    obtain ⟨a, u⟩ := exists_walk (R := R) 0 h
    obtain ⟨b, v⟩ := exists_walk (R := R) h 0
    have h1 : Nat.setGcd (L : Set ℕ) ∣ a + b := Nat.setGcd_dvd_of_mem (u.append v)
    have h2 : Nat.setGcd (L : Set ℕ) ∣ a + n + b :=
      Nat.setGcd_dvd_of_mem ((u.append w).append v)
    rw [show a + n + b = a + b + n by omega] at h2
    exact (Nat.dvd_add_right h1).1 h2
  exact ⟨N, fun m hm hp => hN m hm (hd.trans hp)⟩

lemma exists_pow_pos (R : Rule) : ∃ T : ℕ, 1 ≤ T ∧ period R ∣ T ∧ ∃ e : ℝ, 0 < e ∧
    e ≤ 1 / 2 ∧ ∀ h k : Fin (R.B + 1), (h : ℕ) % period R = (k : ℕ) % period R →
      e ≤ (mat R ^ T) h k := by
  obtain ⟨N, hN⟩ := loops R
  choose a ha using fun h => exists_walk (R := R) h 0
  obtain ⟨T, hpT, hT⟩ : ∃ T, period R ∣ T ∧ N + ∑ h, a h + R.B + 1 ≤ T :=
    ⟨period R * _, dvd_mul_right _ _, Nat.le_mul_of_pos_left _ period_pos⟩
  have hpos : ∀ h k : Fin (R.B + 1), (h : ℕ) % period R = (k : ℕ) % period R →
      0 < (mat R ^ T) h k := by
    intro h k hhk
    have h1 : a h ≤ ∑ h, a h := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h)
    have hk := k.isLt
    have h2 : period R ∣ a h + k := by
      have h3 : Nat.ModEq (period R) 0 (h + a h) := (ha h).mod_period
      have h4 : Nat.ModEq (period R) (h + a h) (k + a h) := Nat.ModEq.add_right _ hhk
      rw [add_comm]
      exact Nat.modEq_zero_iff_dvd.1 (h3.trans h4).symm
    have w := ((ha h).append (hN (T - (a h + k)) (by omega) (Nat.dvd_sub hpT h2))).append
      (walk_up 0 k (Nat.zero_le _))
    rw [show a h + (T - (a h + k)) + ((k : ℕ) - ((0 : Fin (R.B + 1)) : ℕ)) = T by
      rw [Fin.val_zero]; omega] at w
    exact walk_pos w
  obtain ⟨q, hq⟩ := Finite.exists_min fun q : Fin (R.B + 1) × Fin (R.B + 1) =>
    if (q.1 : ℕ) % period R = (q.2 : ℕ) % period R then (mat R ^ T) q.1 q.2 else 1
  refine ⟨T, by omega, hpT, min _ (1 / 2), lt_min ?_ (by norm_num), min_le_right _ _,
    fun h k hhk => (min_le_left _ _).trans ((hq (h, k)).trans (ite_eq_left hhk).le)⟩
  split_ifs with h
  · exact hpos _ _ h
  · exact one_pos

end HeightStacks.Threshold.Cyclic
