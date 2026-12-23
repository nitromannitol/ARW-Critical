/-
The shift condition fails on a small set of `λ`.

Two of `(K+1)²` points fall into one of `K²` squares, which gives a short shift. A shift that is too
close to a lattice point is excluded on a small set, by covering that set by discs.
-/
import FinalRotors.Ready

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9aShift

/-- The pair of a Gaussian integer. -/
def ofG (z : GaussianInt) : Z2 := ![z.re, z.im]

theorem gi_ofG (z : GaussianInt) : gi (ofG z) = z := by
  refine Zsqrtd.ext ?_ ?_ <;> rfl

theorem toC_eq (q : Z2) : toC q = (gi q : ℂ) := by
  refine Complex.ext ?_ ?_ <;> simp [toC, gi, GaussianInt.toComplex_def]

theorem one_le_norm {z : GaussianInt} (hz : z ≠ 0) : 1 ≤ ‖(z : ℂ)‖ := by
  have h : 0 < Zsqrtd.norm z := GaussianInt.norm_pos.mpr hz
  have h1 : (1 : ℝ) ≤ Complex.normSq (z : ℂ) := by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast h
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (z : ℂ)]

theorem pigeonhole (lam : ℂ) (K : ℕ) (hK : 1 ≤ K) : ∃ q m : GaussianInt, q ≠ 0 ∧ ‖(q : ℂ)‖ ≤ 2 * K ∧
    ‖lam * (starRingEnd ℂ) (q : ℂ) - (m : ℂ)‖ ≤ 2 / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  let pt : Fin (K + 1) × Fin (K + 1) → GaussianInt := fun a => ⟨(a.1.val : ℤ), (a.2.val : ℤ)⟩
  let z : Fin (K + 1) × Fin (K + 1) → ℂ := fun a => lam * (starRingEnd ℂ) (pt a : ℂ)
  have lt : ∀ x : ℝ, ⌊(K : ℝ) * Int.fract x⌋₊ < K := by
    intro x
    rw [Nat.floor_lt (mul_nonneg hK0.le (Int.fract_nonneg x))]
    calc (K : ℝ) * Int.fract x < K * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one x) hK0
      _ = K := mul_one _
  let box : Fin (K + 1) × Fin (K + 1) → Fin K × Fin K := fun a => (⟨_, lt (z a).re⟩, ⟨_, lt (z a).im⟩)
  have card : Fintype.card (Fin K × Fin K) < Fintype.card (Fin (K + 1) × Fin (K + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_self_lt_mul_self (Nat.lt_succ_self K)
  obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt box card
  have close : ∀ x y : ℝ, ⌊(K : ℝ) * Int.fract x⌋₊ = ⌊(K : ℝ) * Int.fract y⌋₊ →
      |Int.fract x - Int.fract y| ≤ 1 / K := by
    intro x y h
    have hx0 := mul_nonneg hK0.le (Int.fract_nonneg x)
    have hy0 := mul_nonneg hK0.le (Int.fract_nonneg y)
    have x1 := Nat.floor_le hx0
    have x2 := Nat.lt_floor_add_one ((K : ℝ) * Int.fract x)
    have y1 := Nat.floor_le hy0
    have y2 := Nat.lt_floor_add_one ((K : ℝ) * Int.fract y)
    rw [h] at x1 x2
    rw [abs_le, le_div_iff₀ hK0, neg_le, le_div_iff₀ hK0]
    constructor <;> nlinarith
  have er := close _ _ (Fin.val_eq_of_eq (congrArg Prod.fst e))
  have ei := close _ _ (Fin.val_eq_of_eq (congrArg Prod.snd e))
  refine ⟨pt a - pt b, ⟨⌊(z a).re⌋ - ⌊(z b).re⌋, ⌊(z a).im⌋ - ⌊(z b).im⌋⟩, ?_, ?_, ?_⟩
  · intro h
    rw [sub_eq_zero] at h
    have h1 := congrArg Zsqrtd.re h
    have h2 := congrArg Zsqrtd.im h
    simp only [pt, Nat.cast_inj] at h1 h2
    exact hab (Prod.ext (Fin.ext h1) (Fin.ext h2))
  · have le : ∀ i j : Fin (K + 1), |((i.val : ℝ)) - (j.val : ℝ)| ≤ K := by
      intro i j
      have hi : (i.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg i.val : (0 : ℝ) ≤ _), (Nat.cast_nonneg j.val : (0 : ℝ) ≤ _)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r : ((pt a - pt b : GaussianInt) : ℂ).re = (a.1.val : ℝ) - b.1.val := by
      simp [pt, GaussianInt.toComplex_def]
    have i : ((pt a - pt b : GaussianInt) : ℂ).im = (a.2.val : ℝ) - b.2.val := by
      simp [pt, GaussianInt.toComplex_def]
    rw [r, i, two_mul]
    exact add_le_add (le _ _) (le _ _)
  · have e1 : lam * (starRingEnd ℂ) ((pt a - pt b : GaussianInt) : ℂ) = z a - z b := by
      simp only [z, map_sub, mul_sub]
    rw [e1]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r : (z a - z b - ((⟨⌊(z a).re⌋ - ⌊(z b).re⌋, ⌊(z a).im⌋ - ⌊(z b).im⌋⟩ : GaussianInt) : ℂ)).re
        = Int.fract (z a).re - Int.fract (z b).re := by
      simp [GaussianInt.toComplex_def]
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      ring
    have i : (z a - z b - ((⟨⌊(z a).re⌋ - ⌊(z b).re⌋, ⌊(z a).im⌋ - ⌊(z b).im⌋⟩ : GaussianInt) : ℂ)).im
        = Int.fract (z a).im - Int.fract (z b).im := by
      simp [GaussianInt.toComplex_def]
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      ring
    rw [r, i, show (2 : ℝ) / K = 1 / K + 1 / K by ring]
    exact add_le_add er ei

/-- The number of pairs in a square of side `2 N`. -/
theorem card_square (N : ℕ) : (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N).card
    = (2 * N + 1) * (2 * N + 1) := by
  rw [Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc]
  congr 1 <;> omega

theorem mem_square {y : Z2} {R : ℝ} (hR : 0 ≤ R) (h : ‖toC y‖ ≤ R) :
    y ∈ Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(⌊R⌋₊ : ℤ)) ⌊R⌋₊ := by
  rw [Fintype.mem_piFinset]
  intro i
  have h1 : |(y i : ℝ)| ≤ R := by
    refine le_trans ?_ h
    fin_cases i
    · exact Complex.abs_re_le_norm (toC y)
    · exact Complex.abs_im_le_norm (toC y)
  have h2 : (y i).natAbs ≤ ⌊R⌋₊ := by
    refine Nat.le_floor ?_
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h1
  rw [Finset.mem_Icc]
  omega

/-- Points of the unit square that a nonzero multiple brings near a lattice point. -/
def near (y : Z2) (ρ : ℝ) : Set ℂ :=
  {lam | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧
    ∃ g : Z2, ‖toC g - lam * (starRingEnd ℂ) (toC y)‖ < ρ}

theorem volume_near {y : Z2} (hy : 1 ≤ ‖toC y‖) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    volume (near y ρ) ≤ ENNReal.ofReal (49 * Real.pi * ρ ^ 2) := by
  set Y : ℝ := ‖toC y‖ with hY
  have Y0 : 0 < Y := lt_of_lt_of_le one_pos hy
  have c0 : (starRingEnd ℂ) (toC y) ≠ 0 := by
    rw [Ne, map_eq_zero, ← norm_eq_zero, ← hY]
    exact Y0.ne'
  set F := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(⌊3 * Y⌋₊ : ℤ)) ⌊3 * Y⌋₊ with hF
  have cover : near y ρ ⊆ ⋃ g ∈ F, Metric.ball (toC g / (starRingEnd ℂ) (toC y)) (ρ / Y) := by
    rintro lam ⟨a, b, c, d, g, hg⟩
    have nl : ‖lam‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_nonneg a, abs_of_nonneg c]
      linarith
    have gY : ‖toC g‖ ≤ 3 * Y := by
      have h1 := norm_le_norm_add_norm_sub' (toC g) (lam * (starRingEnd ℂ) (toC y))
      rw [norm_mul, RCLike.norm_conj, ← hY] at h1
      have h2 := mul_le_mul_of_nonneg_right nl Y0.le
      linarith
    refine Set.mem_biUnion (x := g) (mem_square (by positivity) gY) ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have e : lam - toC g / (starRingEnd ℂ) (toC y)
        = -(toC g - lam * (starRingEnd ℂ) (toC y)) / (starRingEnd ℂ) (toC y) := by
      field_simp
      ring
    rw [e, norm_div, norm_neg, RCLike.norm_conj, ← hY]
    exact div_lt_div_of_pos_right hg Y0
  have ball : ∀ g : Z2, volume (Metric.ball (toC g / (starRingEnd ℂ) (toC y)) (ρ / Y))
      = ENNReal.ofReal ((ρ / Y) ^ 2 * Real.pi) := by
    intro g
    rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (div_nonneg hρ Y0.le),
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  refine (measure_mono cover).trans ((measure_biUnion_finset_le F _).trans ?_)
  rw [Finset.sum_congr rfl fun g _ => ball g, Finset.sum_const, nsmul_eq_mul, hF, card_square,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have N : ((2 * ⌊3 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ 7 * Y := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Y)
    push_cast
    linarith
  have NN : (((2 * ⌊3 * Y⌋₊ + 1) * (2 * ⌊3 * Y⌋₊ + 1) : ℕ) : ℝ) ≤ (7 * Y) * (7 * Y) := by
    rw [Nat.cast_mul]
    exact mul_le_mul N N (Nat.cast_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right NN (mul_nonneg (sq_nonneg _) Real.pi_pos.le)).trans (le_of_eq ?_)
  field_simp
  ring

end G9aShift

open G9aShift

theorem shiftArea_holds : shiftArea := by
  refine ⟨1764, 64, by norm_num, fun S hS => ?_⟩
  have S0 : (0 : ℝ) < S := by linarith
  set T : ℝ := S ^ ((1 : ℝ) / 6) with hT
  have T0 : 0 < T := Real.rpow_pos_of_pos S0 _
  have T2 : 2 ≤ T := by
    have h : (64 : ℝ) ^ ((1 : ℝ) / 6) = 2 := by
      rw [show (64 : ℝ) = 2 ^ ((6 : ℕ) : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h]
    exact Real.rpow_le_rpow (by norm_num) hS (by norm_num)
  set ρ : ℝ := S ^ (-((1 : ℝ) / 4)) with hρ
  have ρ0 : 0 ≤ ρ := Real.rpow_nonneg S0.le _
  have ρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have inv : S ^ (-((1 : ℝ) / 6)) = T⁻¹ := by rw [hT, Real.rpow_neg S0.le]
  set F := (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(⌊T⌋₊ : ℤ)) ⌊T⌋₊).filter fun y => 1 ≤ ‖toC y‖
    with hF
  have cover : {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧ ¬ Shift 1764 S lam}
      ⊆ ⋃ y ∈ F, near y ρ := by
    rintro lam ⟨a, b, c, d, bad⟩
    set K : ℕ := ⌊T / 2⌋₊ with hK
    have K1 : 1 ≤ K := Nat.le_floor (by push_cast; linarith)
    have Kle : (K : ℝ) ≤ T / 2 := Nat.floor_le (by positivity)
    have Kge : T / 4 ≤ (K : ℝ) := by
      have h1 := Nat.lt_floor_add_one (T / 2)
      rw [← hK] at h1
      have h2 : (1 : ℝ) ≤ K := by exact_mod_cast K1
      linarith
    obtain ⟨q, m, q0, qle, err⟩ := pigeonhole lam K K1
    have tq : toC (ofG q) = (q : ℂ) := by rw [toC_eq, gi_ofG]
    have tm : toC (ofG m) = (m : ℂ) := by rw [toC_eq, gi_ofG]
    have q1 : 1 ≤ ‖(q : ℂ)‖ := one_le_norm q0
    have qT : ‖(q : ℂ)‖ ≤ T := by linarith
    have mem : ofG q ∈ F := by
      rw [hF, Finset.mem_filter, tq]
      exact ⟨mem_square T0.le (by rw [tq]; exact qT), q1⟩
    refine Set.mem_biUnion mem ⟨a, b, c, d, ofG m, ?_⟩
    rw [tm, tq]
    by_contra low
    apply bad
    refine ⟨ofG q, ofG m, ?_, ?_, ?_, ?_⟩
    · rw [tq]; exact lt_of_lt_of_le one_pos q1
    · rw [tq]; exact qT
    · rw [tm, tq]; exact not_lt.mp low
    · rw [tm, tq, norm_sub_rev, inv]
      refine err.trans ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) T0]
      nlinarith
  have each : ∀ y ∈ F, volume (near y ρ) ≤ ENNReal.ofReal (49 * Real.pi * ρ ^ 2) := by
    intro y hy
    rw [hF, Finset.mem_filter] at hy
    exact volume_near hy.2 ρ0 ρ1
  refine (measure_mono cover).trans ((measure_biUnion_finset_le F _).trans ((Finset.sum_le_sum each).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have card : (F.card : ℝ) ≤ 9 * T ^ 2 := by
    have h1 : F.card ≤ (2 * ⌊T⌋₊ + 1) * (2 * ⌊T⌋₊ + 1) := by
      rw [← card_square]
      exact Finset.card_filter_le _ _
    have h2 : ((2 * ⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * T := by
      have := Nat.floor_le T0.le
      push_cast
      linarith
    have h3 : (F.card : ℝ) ≤ ((2 * ⌊T⌋₊ + 1 : ℕ) : ℝ) * ((2 * ⌊T⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    refine h3.trans (le_trans (mul_le_mul h2 h2 (Nat.cast_nonneg _) (by positivity)) (le_of_eq (by ring)))
  have pw : T ^ 2 * ρ ^ 2 = T⁻¹ := by
    have a : T ^ 2 = S ^ ((1 : ℝ) / 3) := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul S0.le]
      norm_num
    have b : ρ ^ 2 = S ^ (-((1 : ℝ) / 2)) := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul S0.le]
      norm_num
    rw [a, b, ← Real.rpow_add S0, ← inv]
    norm_num
  rw [inv]
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
  have e : 9 * T ^ 2 * (49 * Real.pi * ρ ^ 2) = 441 * Real.pi * T⁻¹ := by
    rw [← pw]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr T0.le)
  linarith [Real.pi_le_four]

end FinalRotors

#print axioms FinalRotors.shiftArea_holds
