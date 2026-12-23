/-
The bound for one scale interval on one dyadic square.

A point of the enlarged event is within `4 · 2^{-i-l}` of a fraction `m / conj s` with `|s| ≤ 2^i`. Distinct such
fractions are `2^{-2i}` apart, so only boundedly many of them come that close to a given square of side `2^{-2i}`.
-/
import FinalRotors.G9b

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9bCond

theorem mem_dyad (n : ℕ) (a : Z2) (lam : ℂ) : lam ∈ dyad n a ↔
    ((a 0 : ℝ) / 2 ^ n ≤ lam.re ∧ lam.re < ((a 0 : ℝ) + 1) / 2 ^ n) ∧
      ((a 1 : ℝ) / 2 ^ n ≤ lam.im ∧ lam.im < ((a 1 : ℝ) + 1) / 2 ^ n) := by
  have key : ∀ (x : ℝ) (k : ℤ), ⌊(2 : ℝ) ^ n * x⌋ = k ↔ (k : ℝ) / 2 ^ n ≤ x ∧ x < ((k : ℝ) + 1) / 2 ^ n := by
    intro x k
    rw [Int.floor_eq_iff, div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), mul_comm x]
  exact funext_iff.trans (Fin.forall_fin_two.trans (and_congr (key _ _) (key _ _)))

private theorem dyad_eq (n : ℕ) (a : Z2) : dyad n a = Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico ((a 0 : ℝ) / 2 ^ n) (((a 0 : ℝ) + 1) / 2 ^ n) ×ˢ
      Set.Ico ((a 1 : ℝ) / 2 ^ n) (((a 1 : ℝ) + 1) / 2 ^ n)) := by
  ext lam
  rw [mem_dyad]
  rfl

theorem measurableSet_dyad (n : ℕ) (a : Z2) : MeasurableSet (dyad n a) := by
  rw [dyad_eq]
  exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)

theorem volume_dyad (n : ℕ) (a : Z2) : volume (dyad n a) = ENNReal.ofReal ((1 / 2 ^ n) ^ 2) := by
  have len : ∀ x : ℝ, (x + 1) / 2 ^ n - x / 2 ^ n = 1 / 2 ^ n := fun x => by ring
  rw [dyad_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico, len, len, ← ENNReal.ofReal_mul (by positivity), sq]

/-- Two points of one dyadic square of side `2^{-n}` are close. -/
private theorem close_of_dyadOf {n : ℕ} {z w : ℂ} (h : dyadOf n z = dyadOf n w) : ‖z - w‖ ≤ 2 / 2 ^ n := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have co : ∀ x y : ℝ, ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ n * y⌋ → |x - y| ≤ 1 / 2 ^ n := by
    intro x y e
    have h := Int.abs_sub_lt_one_of_floor_eq_floor e
    rw [← mul_sub, abs_mul, abs_of_pos p] at h
    rw [le_div_iff₀ p, mul_comm]
    exact h.le
  have re := co _ _ (congrFun h 0)
  have im := co _ _ (congrFun h 1)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, show (2 : ℝ) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n by ring]
  exact add_le_add re im

/-- Distinct fractions with denominators of length at most `R` are `R^{-2}` apart. -/
private theorem separated {m s m' s' : Z2} {R : ℝ} (hs : toC s ≠ 0) (hs' : toC s' ≠ 0) (le : ‖toC s‖ ≤ R)
    (le' : ‖toC s'‖ ≤ R)
    (ne : toC m / (starRingEnd ℂ) (toC s) ≠ toC m' / (starRingEnd ℂ) (toC s')) :
    1 / R ^ 2 ≤ ‖toC m / (starRingEnd ℂ) (toC s) - toC m' / (starRingEnd ℂ) (toC s')‖ := by
  have cs : (starRingEnd ℂ) (toC s) ≠ 0 := (map_ne_zero _).2 hs
  have cs' : (starRingEnd ℂ) (toC s') ≠ 0 := (map_ne_zero _).2 hs'
  set w : ℂ := toC m * (starRingEnd ℂ) (toC s') - (starRingEnd ℂ) (toC s) * toC m' with hw
  have e : toC m / (starRingEnd ℂ) (toC s) - toC m' / (starRingEnd ℂ) (toC s')
      = w / ((starRingEnd ℂ) (toC s) * (starRingEnd ℂ) (toC s')) := by
    rw [div_sub_div _ _ cs cs']
  have w0 : w ≠ 0 := by
    intro h
    refine ne (sub_eq_zero.1 ?_)
    rw [e, h, zero_div]
  have re : ∃ k : ℤ, w.re = k :=
    ⟨m 0 * s' 0 + m 1 * s' 1 - (s 0 * m' 0 + s 1 * m' 1), by simp [hw, toC]⟩
  have im : ∃ k : ℤ, w.im = k :=
    ⟨m 1 * s' 0 - m 0 * s' 1 - (s 0 * m' 1 - s 1 * m' 0), by simp [hw, toC]; ring⟩
  have int : ∀ x : ℝ, (∃ k : ℤ, x = k) → x ≠ 0 → 1 ≤ |x| := by
    rintro x ⟨k, rfl⟩ h
    have : k ≠ 0 := by exact_mod_cast h
    exact_mod_cast Int.one_le_abs this
  have one : 1 ≤ ‖w‖ := by
    by_cases h : w.re = 0
    · refine (int _ im fun h' => w0 (Complex.ext h h')).trans (Complex.abs_im_le_norm w)
    · exact (int _ re h).trans (Complex.abs_re_le_norm w)
  have n0 : 0 < ‖toC s‖ := norm_pos_iff.2 hs
  have n0' : 0 < ‖toC s'‖ := norm_pos_iff.2 hs'
  rw [e, norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, sq]
  refine div_le_div₀ (norm_nonneg _) one (mul_pos n0 n0') ?_
  exact mul_le_mul le le' n0'.le (n0.le.trans le)

end G9bCond

open G9bCond in
theorem condProb_holds : condProb := by
  refine ⟨7744, by norm_num, fun i l hil a => ?_⟩
  set h : ℝ := 1 / 2 ^ (2 * i) with hh
  set r : ℝ := 4 / 2 ^ (i + l) with hr
  have p2 : (0 : ℝ) < 2 ^ (2 * i) := by positivity
  have h0 : 0 < h := by positivity
  have r0 : 0 ≤ r := by positivity
  have rh : r * 2 ^ (2 * i) ≤ 2 := by
    have le : (2 : ℝ) ^ (2 * i + 1) ≤ 2 ^ (i + l) := pow_le_pow_right₀ one_le_two (by omega)
    rw [pow_succ] at le
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  set T : Set ℂ := {c | (∃ m s : Z2, toC s ≠ 0 ∧ ‖toC s‖ ≤ 2 ^ i ∧ c = toC m / (starRingEnd ℂ) (toC s)) ∧
    ∃ lam ∈ dyad (2 * i) a, ‖lam - c‖ ≤ r} with hT
  -- the fractions that matter lie in few cells of side `h / 2`
  set cell : ℂ → ℤ × ℤ := fun c => (⌊2 * 2 ^ (2 * i) * c.re⌋ - 2 * a 0, ⌊2 * 2 ^ (2 * i) * c.im⌋ - 2 * a 1)
    with hcell
  set box : Finset (ℤ × ℤ) := Finset.Icc (-4) 6 ×ˢ Finset.Icc (-4) 6 with hbox
  have maps : Set.MapsTo cell T box := by
    rintro c ⟨-, lam, hlam, near⟩
    rw [mem_dyad] at hlam
    have co : ∀ (x y : ℝ) (k : ℤ), (k : ℝ) / 2 ^ (2 * i) ≤ x → x < ((k : ℝ) + 1) / 2 ^ (2 * i) → |x - y| ≤ r →
        ⌊2 * 2 ^ (2 * i) * y⌋ - 2 * k ∈ Finset.Icc (-4 : ℤ) 6 := by
      intro x y k lo hi d
      rw [div_le_iff₀ p2] at lo
      rw [lt_div_iff₀ p2] at hi
      have d' := abs_le.1 d
      have u := mul_le_mul_of_nonneg_right d'.2 p2.le
      have v := mul_le_mul_of_nonneg_right d'.1 p2.le
      have a1 : ((2 * k - 4 : ℤ) : ℝ) ≤ 2 * 2 ^ (2 * i) * y := by
        push_cast
        nlinarith
      have a2 : 2 * 2 ^ (2 * i) * y < ((2 * k + 7 : ℤ) : ℝ) := by
        push_cast
        nlinarith
      have b1 := Int.le_floor.2 a1
      have b2 := Int.floor_lt.2 a2
      rw [Finset.mem_Icc]
      omega
    have re : |lam.re - c.re| ≤ r := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans near
    have im : |lam.im - c.im| ≤ r := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans near
    exact Finset.mem_product.2 ⟨co _ _ _ hlam.1.1 hlam.1.2 re, co _ _ _ hlam.2.1 hlam.2.2 im⟩
  have inj : Set.InjOn cell T := by
    rintro c ⟨⟨m, s, s0, sle, rfl⟩, -⟩ c' ⟨⟨m', s', s0', sle', rfl⟩, -⟩ same
    by_contra ne
    have sep := separated s0 s0' sle sle' ne
    simp only [hcell, Prod.mk.injEq, sub_left_inj] at same
    have co : ∀ x y : ℝ, ⌊2 * 2 ^ (2 * i) * x⌋ = ⌊2 * 2 ^ (2 * i) * y⌋ → |x - y| < h / 2 := by
      intro x y e
      have d := Int.abs_sub_lt_one_of_floor_eq_floor e
      have q : (0 : ℝ) < 2 * 2 ^ (2 * i) := by positivity
      rw [← mul_sub, abs_mul, abs_of_pos q] at d
      have e2 : h / 2 = 1 / (2 * 2 ^ (2 * i)) := by
        rw [hh]
        ring
      rw [e2, lt_div_iff₀ q, mul_comm]
      exact d
    have re := co _ _ same.1
    have im := co _ _ same.2
    have eq : (1 : ℝ) / (2 ^ i) ^ 2 = h := by
      rw [hh, ← pow_mul, mul_comm i]
    rw [eq] at sep
    have le := Complex.norm_le_abs_re_add_abs_im
      (toC m / (starRingEnd ℂ) (toC s) - toC m' / (starRingEnd ℂ) (toC s'))
    rw [Complex.sub_re, Complex.sub_im] at le
    linarith
  have fin : T.Finite := Set.Finite.of_injOn maps inj box.finite_toSet
  have card : fin.toFinset.card ≤ 121 := by
    have le : fin.toFinset.card ≤ box.card := by
      refine Finset.card_le_card_of_injOn cell (fun c hc => ?_) (by rwa [fin.coe_toFinset])
      exact maps (fin.mem_toFinset.1 hc)
    refine le.trans (le_of_eq ?_)
    rw [hbox, Finset.card_product, Int.card_Icc]
    rfl
  have cover : dyad (2 * i) a ∩ enl (2 * l) {lam | shortEv i l lam}
      ⊆ ⋃ c ∈ fin.toFinset, Metric.closedBall c r := by
    rintro lam ⟨hlam, z, ⟨s, low, up, dist⟩, same⟩
    have s0 : toC s ≠ 0 := by
      rw [← norm_pos_iff]
      exact lt_trans (by positivity) low
    have cs : (starRingEnd ℂ) (toC s) ≠ 0 := (map_ne_zero _).2 s0
    set w : ℂ := z * (starRingEnd ℂ) (toC s) with hw
    set m : Z2 := ![round w.re, round w.im] with hm
    set c : ℂ := toC m / (starRingEnd ℂ) (toC s) with hc
    have num : ‖w - toC m‖ ≤ 1 / 2 ^ l := by
      have e : toC m = (round w.re : ℂ) + (round w.im : ℂ) * I := by
        apply Complex.ext <;> simp [toC, hm]
      rw [e, one_div, ← zpow_natCast, ← zpow_neg]
      exact dist
    have low' : (2 : ℝ) ^ i / 2 ≤ ‖toC s‖ := by
      have e : (2 : ℝ) ^ ((i : ℤ) - 1) = 2 ^ i / 2 := by
        rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
      exact e ▸ low.le
    have zc : ‖z - c‖ ≤ 2 / 2 ^ (i + l) := by
      have e : z - c = (w - toC m) / (starRingEnd ℂ) (toC s) := by
        rw [hc, hw, sub_div, mul_div_cancel_right₀ _ cs]
      rw [e, norm_div, Complex.norm_conj]
      have le : ‖w - toC m‖ / ‖toC s‖ ≤ 1 / 2 ^ l / (2 ^ i / 2) :=
        div_le_div₀ (by positivity) num (by positivity) low'
      refine le.trans (le_of_eq ?_)
      rw [pow_add]
      field_simp
    have lz : ‖lam - z‖ ≤ 2 / 2 ^ (i + l) := by
      rw [norm_sub_rev]
      refine (close_of_dyadOf same).trans ?_
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
    have near : ‖lam - c‖ ≤ r := by
      refine (norm_sub_le_norm_sub_add_norm_sub lam z c).trans ((add_le_add lz zc).trans (le_of_eq ?_))
      rw [hr]
      ring
    have cT : c ∈ T := ⟨⟨m, s, s0, up, hc⟩, lam, hlam, near⟩
    refine Set.mem_biUnion (fin.mem_toFinset.2 cT) ?_
    rwa [Metric.mem_closedBall, dist_eq_norm]
  refine (measure_mono cover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have ball : ∀ c ∈ fin.toFinset, volume (Metric.closedBall c r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
    intro c _
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow r0, mul_comm (4 : ℝ), ENNReal.ofReal_mul (sq_nonneg r)]
    refine mul_le_mul_right ?_ _
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
    exact ENNReal.ofReal_le_ofReal Real.pi_le_four
  refine (Finset.sum_le_sum ball).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, volume_dyad, ← ENNReal.ofReal_mul (by positivity)]
  have le : (fin.toFinset.card : ℝ≥0∞) ≤ ENNReal.ofReal 121 := by
    rw [ENNReal.ofReal_ofNat]
    exact_mod_cast card
  refine (mul_le_mul_left le _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, l = i + k := ⟨l - i, by omega⟩
  have z : (2 : ℝ) ^ (-(2 * ((i + k - i : ℕ) : ℤ))) = ((2 ^ k) ^ 2)⁻¹ := by
    rw [show i + k - i = k by omega, zpow_neg, mul_comm, zpow_mul, zpow_natCast, zpow_two, sq]
  rw [z, hr, two_mul i]
  simp only [pow_add]
  field_simp
  ring

end FinalRotors

#print axioms FinalRotors.condProb_holds
