/-
At least half of the dyadic ranges up to `J` contain a contact length, up to a constant factor.
With `w x = -log (q (2 ^ (-x)) / sqrt (2 ^ (-x)))`: `w` is nonnegative, vanishes at zero and is
Lipschitz; at every `x` it equals its value at a contact exponent plus the slope times the
distance. The descent bound keeps contacts on the left at bounded distance, so on a unit step
without a contact nearby `w` decreases at the full slope.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements
import Mathlib.Analysis.Complex.ExponentialBounds

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

private noncomputable def FreqStmt_w (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.log (q ((2 : ℝ) ^ (-x))) - x * Real.log 2 / 2

private lemma FreqStmt_logdiv (x y : ℝ) :
    Real.log ((2 : ℝ) ^ (-y) / (2 : ℝ) ^ (-x)) = (x - y) * Real.log 2 := by
  rw [← Real.rpow_sub two_pos, Real.log_rpow two_pos]
  ring

private lemma FreqStmt_w_zero {dz q : ℝ → ℝ} (hq : UnitFn dz q) : FreqStmt_w q 0 = 0 := by
  simp [FreqStmt_w, hq.one]

private lemma FreqStmt_w_nonneg {dz q : ℝ → ℝ} (hq : UnitFn dz q) (x : ℝ) :
    0 ≤ FreqStmt_w q x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-x) := Real.rpow_pos_of_pos two_pos _
  have h := Real.log_le_log (hq.pos _ h2) (hq.le_sqrt _ h2)
  rw [Real.log_sqrt h2.le, Real.log_rpow two_pos] at h
  simp only [FreqStmt_w]
  linarith

private lemma FreqStmt_w_lip {dz q : ℝ → ℝ} (hq : UnitFn dz q) (a b : ℝ) :
    FreqStmt_w q b - FreqStmt_w q a ≤ Real.log 2 / 20 * |b - a| := by
  have hp : ∀ x : ℝ, (0 : ℝ) < (2 : ℝ) ^ (-x) := fun x => Real.rpow_pos_of_pos two_pos _
  have key : ∀ x y : ℝ, x ≤ y →
      -(11 / 20) * ((y - x) * Real.log 2)
          ≤ Real.log (q ((2 : ℝ) ^ (-y))) - Real.log (q ((2 : ℝ) ^ (-x))) ∧
        Real.log (q ((2 : ℝ) ^ (-y))) - Real.log (q ((2 : ℝ) ^ (-x)))
          ≤ -(9 / 20) * ((y - x) * Real.log 2) := by
    intro x y hxy
    have hst : (2 : ℝ) ^ (-y) ≤ (2 : ℝ) ^ (-x) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hxy)
    obtain ⟨h1, h2⟩ := hq.ratio _ _ (hp y) hst
    have hr : (0 : ℝ) < (2 : ℝ) ^ (-y) / (2 : ℝ) ^ (-x) := div_pos (hp y) (hp x)
    have hQ : (0 : ℝ) < q ((2 : ℝ) ^ (-y)) / q ((2 : ℝ) ^ (-x)) :=
      div_pos (hq.pos _ (hp y)) (hq.pos _ (hp x))
    have l1 := Real.log_le_log (Real.rpow_pos_of_pos hr _) h1
    have l2 := Real.log_le_log hQ h2
    rw [Real.log_rpow hr, FreqStmt_logdiv,
      Real.log_div (hq.pos _ (hp y)).ne' (hq.pos _ (hp x)).ne'] at l1 l2
    exact ⟨by linarith, by linarith⟩
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [FreqStmt_w]
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    linarith [(key a b h).1]
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    linarith [(key b a h).2]

/-- At every point `w` is its value at a contact exponent plus the slope times the distance. -/
private lemma FreqStmt_w_attain {dz q : ℝ → ℝ} (hq : UnitFn dz q) (x : ℝ) :
    ∃ y : ℝ, dz ((2 : ℝ) ^ (-y)) = q ((2 : ℝ) ^ (-y)) ∧
      FreqStmt_w q x = FreqStmt_w q y + Real.log 2 / 20 * |x - y| := by
  have hp : ∀ z : ℝ, (0 : ℝ) < (2 : ℝ) ^ (-z) := fun z => Real.rpow_pos_of_pos two_pos _
  obtain ⟨r, hr, hcon, hval⟩ := hq.attain _ (hp x)
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, r = (2 : ℝ) ^ (-y) := by
    refine ⟨-(Real.log r / Real.log 2), ?_⟩
    rw [neg_neg, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ hL.ne', Real.exp_log hr]
  refine ⟨y, hcon, ?_⟩
  have hd : (0 : ℝ) < (2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y) := div_pos (hp x) (hp y)
  have hlog : Real.log ((2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y)) = (y - x) * Real.log 2 :=
    FreqStmt_logdiv y x
  have hP : ∀ e : ℝ, Pfun ((2 : ℝ) ^ (-x)) ((2 : ℝ) ^ (-y))
        = ((2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y)) ^ e →
      Real.log (q ((2 : ℝ) ^ (-x)))
        = e * ((y - x) * Real.log 2) + Real.log (q ((2 : ℝ) ^ (-y))) := by
    intro e he
    rw [hval, he, Real.log_mul (Real.rpow_pos_of_pos hd _).ne' (hq.pos _ (hp y)).ne',
      Real.log_rpow hd, hlog]
  simp only [FreqStmt_w]
  rcases le_total y x with h | h
  · have h1 : (2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y) ≤ 1 := by
      rw [div_le_one (hp y)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
    have h2 := hP (11 / 20) (min_eq_right
      (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num)))
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    linarith
  · have h1 : 1 ≤ (2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y) := by
      rw [one_le_div (hp y)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
    have h2 := hP (9 / 20) (min_eq_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)))
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    linarith

/-- A contact exponent on the left that attains `w` is at bounded distance. -/
private lemma FreqStmt_near {dz q : ℝ → ℝ} (hq : UnitFn dz q) (hD : Descent dz q) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x y : ℝ, y ≤ x → dz ((2 : ℝ) ^ (-y)) = q ((2 : ℝ) ^ (-y)) →
      FreqStmt_w q x = FreqStmt_w q y + Real.log 2 / 20 * |x - y| → x - y ≤ D := by
  obtain ⟨c, hc, h⟩ := hD
  have h80 : (0 : ℝ) ≤ Real.log 80 := Real.log_nonneg (by norm_num)
  refine ⟨50 * (|Real.log c| + 1 + Real.log 80), ?_, ?_⟩
  · linarith [abs_nonneg (Real.log c)]
  intro x y hyx hcon hw
  have hp : ∀ z : ℝ, (0 : ℝ) < (2 : ℝ) ^ (-z) := fun z => Real.rpow_pos_of_pos two_pos _
  have hd0 : 0 ≤ x - y := sub_nonneg.2 hyx
  have h1 := h _ (hp y) hcon _ (hp x)
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hyx))
  have hrs : (0 : ℝ) < (2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y) := div_pos (hp x) (hp y)
  have hsr : (2 : ℝ) ^ (-y) / (2 : ℝ) ^ (-x) = (2 : ℝ) ^ (x - y) := by
    rw [← Real.rpow_sub two_pos]
    congr 1
    ring
  rw [hsr] at h1
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ (x - y) := Real.one_le_rpow one_le_two hd0
  have hlg : 0 < Real.log (2 + (2 : ℝ) ^ (x - y)) := Real.log_pos (by linarith)
  have hq1 := hq.pos _ (hp y)
  have hsq : 0 < Real.sqrt ((2 : ℝ) ^ (-x) / (2 : ℝ) ^ (-y)) := Real.sqrt_pos.2 hrs
  have hl := Real.log_le_log (div_pos (mul_pos (mul_pos hc hq1) hsq) hlg) h1
  rw [Real.log_div (mul_pos (mul_pos hc hq1) hsq).ne' hlg.ne',
    Real.log_mul (mul_pos hc hq1).ne' hsq.ne', Real.log_mul hc.ne' hq1.ne',
    Real.log_sqrt hrs.le, FreqStmt_logdiv y x] at hl
  have hL1 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hL2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h4 : Real.log (2 + (2 : ℝ) ^ (x - y)) ≤ 2 + (x - y) := by
    have h5 : 2 + (2 : ℝ) ^ (x - y) ≤ 3 * (2 : ℝ) ^ (x - y) := by linarith
    have h6 := Real.log_le_log (by linarith) h5
    rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow two_pos] at h6
    linarith [mul_le_of_le_one_right hd0 hL2]
  have h7 : Real.log (Real.log (2 + (2 : ℝ) ^ (x - y)))
      ≤ (2 + (x - y)) / 80 + Real.log 80 - 1 := by
    have h8 := Real.log_le_log hlg h4
    have h9 := Real.log_le_sub_one_of_pos (show 0 < (2 + (x - y)) / 80 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h9
    linarith
  rw [abs_of_nonneg hd0] at hw
  simp only [FreqStmt_w] at hw
  have h10 := neg_abs_le (Real.log c)
  have h11 : 0.69 * (x - y) ≤ Real.log 2 * (x - y) := mul_le_mul_of_nonneg_right hL1.le hd0
  linarith

theorem FreqStmt_holds : FreqStmt := by
  classical
  intro dz q hq hD
  obtain ⟨D, hD1, hnear⟩ := FreqStmt_near hq hD
  set good : ℕ → Prop := fun j => ∃ y : ℝ, dz ((2 : ℝ) ^ (-y)) = q ((2 : ℝ) ^ (-y)) ∧
    |y - j| ≤ D + 1 with hgood
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- a step without a contact nearby goes down at the full slope
  have hdown : ∀ j : ℕ, ¬ good (j + 1) →
      FreqStmt_w q ((j : ℝ) + 1) ≤ FreqStmt_w q j - Real.log 2 / 20 := by
    intro j hj
    obtain ⟨y, hcon, hw⟩ := FreqStmt_w_attain hq (j : ℝ)
    have hfar : D + 1 < |y - ((j : ℝ) + 1)| := by
      by_contra h
      exact hj ⟨y, hcon, by push_cast; exact not_lt.1 h⟩
    have hjy : D < |(j : ℝ) - y| := by
      have h1 := abs_sub_le y (j : ℝ) ((j : ℝ) + 1)
      have h2 : |(j : ℝ) - ((j : ℝ) + 1)| = 1 := by simp
      rw [abs_sub_comm y (j : ℝ), h2] at h1
      linarith
    have hy : (j : ℝ) + 1 ≤ y := by
      by_contra h
      rcases le_total y (j : ℝ) with h1 | h1
      · have h2 := hnear _ _ h1 hcon hw
        rw [abs_of_nonneg (sub_nonneg.2 h1)] at hjy
        linarith
      · rw [abs_of_nonpos (sub_nonpos.2 h1)] at hjy
        linarith [not_le.1 h]
    have h3 := FreqStmt_w_lip hq y ((j : ℝ) + 1)
    rw [abs_of_nonpos (by linarith : (j : ℝ) + 1 - y ≤ 0)] at h3
    rw [abs_of_nonpos (by linarith : (j : ℝ) - y ≤ 0)] at hw
    linarith
  have hcount : ∀ J : ℕ, FreqStmt_w q J
      ≤ Real.log 2 / 20 * (2 * ((Finset.Icc 1 J).filter good).card - J) := by
    intro J
    induction J with
    | zero => simp [FreqStmt_w_zero hq]
    | succ J ih =>
      have hI : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) :=
        (Finset.insert_Icc_right_eq_Icc_add_one (by omega)).symm
      have hni : J + 1 ∉ (Finset.Icc 1 J).filter good := by simp
      rw [hI, Finset.filter_insert]
      push_cast
      split_ifs with h
      · have h1 := FreqStmt_w_lip hq (J : ℝ) ((J : ℝ) + 1)
        rw [add_sub_cancel_left, abs_one] at h1
        rw [Finset.card_insert_of_notMem hni]
        push_cast
        linarith
      · linarith [hdown J h]
  refine ⟨(2 : ℝ) ^ (D + 1), Real.one_le_rpow one_le_two (by linarith), 0, fun J _ => ?_⟩
  refine ⟨(Finset.Icc 1 J).filter good, Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := (FreqStmt_w_nonneg hq (J : ℝ)).trans (hcount J)
    have h2 := nonneg_of_mul_nonneg_right h1 (by positivity : 0 < Real.log 2 / 20)
    linarith
  · intro j hj
    obtain ⟨y, hcon, hy⟩ := (Finset.mem_filter.1 hj).2
    have hy' := abs_le.1 hy
    have e1 : (2 : ℝ) ^ (-((j : ℤ))) = (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [← Real.rpow_intCast]
      push_cast
      rfl
    refine ⟨(2 : ℝ) ^ (-y), Real.rpow_pos_of_pos two_pos _, hcon, ?_, ?_⟩
    · rw [e1, ← Real.rpow_sub two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hy'.2])
    · rw [e1, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hy'.1])

end ArwHyper.Lengths
