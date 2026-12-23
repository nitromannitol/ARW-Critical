/-
Symmetry in final rotors: each lattice site is in the squares of a set of centres of fixed area
(`r1_average`), and the lattice points near the rim are `o(r²)` (`r1_rim`).
-/
import FinalRotors.R12

namespace FinalRotors

open AlignedRotor MeasureTheory Filter Complex LaplacianGrowth
open scoped ENNReal Topology

namespace R1Avg

theorem norm_toC (y : Fin 2 → ℤ) : ‖toC y‖ = zdNorm y := by
  rw [zdNorm, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp [toC]

/-- A point with both coordinates at most `a` in absolute value has norm below `2a`. -/
theorem norm_lt_of_coord {w : ℂ} {a : ℝ} (ha : 0 < a) (h1 : |w.re| ≤ a) (h2 : |w.im| ≤ a) : ‖w‖ < 2 * a := by
  have e1 : w.re ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have e2 : w.im ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by linarith)]
  nlinarith

/-- The area of a rectangle in the plane. -/
theorem volume_rect {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume (Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t)) = volume s * volume t := by
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (hs.prod ht).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

end R1Avg

open R1Avg

theorem r1_average_holds : r1_average := by
  intro r S hr hS Y hY
  rcases hS.eq_or_lt with rfl | hS
  · simp
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1} with hD
  set Q : (Fin 2 → ℤ) → Set ℂ := fun y => Complex.measurableEquivRealProd ⁻¹'
    (Set.Ioc (((y 0 : ℝ) - S / 2) / r) (((y 0 : ℝ) + S / 2) / r) ×ˢ
      Set.Ioc (((y 1 : ℝ) - S / 2) / r) (((y 1 : ℝ) + S / 2) / r)) with hQ
  have hQm : ∀ y, MeasurableSet (Q y) := fun y =>
    (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable
  have hmem : ∀ y z, z ∈ Q y ↔ y ∈ boxAt (r * z) S := by
    intro y z
    simp only [hQ, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Complex.measurableEquivRealProd_apply, boxAt,
      Set.mem_setOf_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, div_lt_iff₀ hr, le_div_iff₀ hr]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hQD : ∀ y ∈ Y, Q y ⊆ D := by
    intro y hy z hz
    obtain ⟨h1, h2, h3, h4⟩ := (hmem y z).1 hz
    rw [Complex.re_ofReal_mul] at h1 h2
    rw [Complex.im_ofReal_mul] at h3 h4
    have hw : ‖(r : ℂ) * z - toC y‖ < 2 * (S / 2) := by
      refine norm_lt_of_coord (half_pos hS) (abs_le.2 ?_) (abs_le.2 ?_)
      · rw [Complex.sub_re, Complex.re_ofReal_mul]
        have : (toC y).re = (y 0 : ℝ) := rfl
        rw [this]
        constructor <;> linarith
      · rw [Complex.sub_im, Complex.im_ofReal_mul]
        have : (toC y).im = (y 1 : ℝ) := rfl
        rw [this]
        constructor <;> linarith
    have h5 := norm_le_norm_add_norm_sub' ((r : ℂ) * z) (toC y)
    rw [norm_toC, norm_mul, Complex.norm_of_nonneg hr.le] at h5
    have h6 := hY y hy
    have h7 : r * ‖z‖ < r * 1 := by linarith
    exact lt_of_mul_lt_mul_left h7 hr.le
  have hvol : ∀ y, volume (Q y) = ENNReal.ofReal ((S / r) ^ 2) := by
    intro y
    have e : ∀ a : ℝ, (a + S / 2) / r - (a - S / 2) / r = S / r := fun a => by ring
    rw [hQ, volume_rect measurableSet_Ioc measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc, e, e, sq,
      ENNReal.ofReal_mul (div_nonneg hS.le hr.le)]
  have hcount : ∀ z : ℂ, ((((Y : Set (Fin 2 → ℤ)) ∩ boxAt (r * z) S).ncard : ℕ) : ℝ≥0∞)
      = ∑ y ∈ Y, (Q y).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    intro z
    classical
    have e : (Y : Set (Fin 2 → ℤ)) ∩ boxAt (r * z) S = (Y.filter fun y => z ∈ Q y : Set (Fin 2 → ℤ)) := by
      ext y
      simp [hmem]
    rw [e, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : z ∈ Q y <;> simp [h]
  refine le_of_eq ?_
  simp only [hcount]
  rw [lintegral_finsetSum _ fun y _ => measurable_const.indicator (hQm y)]
  have : ∀ y ∈ Y, ∫⁻ z in D, (Q y).indicator (fun _ => (1 : ℝ≥0∞)) z = ENNReal.ofReal ((S / r) ^ 2) := by
    intro y hy
    rw [lintegral_indicator_const (hQm y), one_mul, Measure.restrict_apply (hQm y),
      Set.inter_eq_left.2 (hQD y hy), hvol]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

theorem r1_rim_holds : r1_rim := by
  intro C ε hε
  set K : ℝ := max C 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hp : Tendsto (fun r : ℝ => r ^ (-((19 : ℝ) / 20))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have h3 : 0 < 3 * Real.pi * (K + 3) := mul_pos (mul_pos three_pos Real.pi_pos) (by linarith)
  have hsmall : 0 < min (1 / 2) (ε / (3 * Real.pi * (K + 3))) := lt_min (by norm_num) (div_pos hε h3)
  rw [← eventually_atTop]
  filter_upwards [hp.eventually_lt_const hsmall, eventually_ge_atTop (max 2 K)] with r hr hr2
  have h2 : 2 ≤ r := (le_max_left _ _).trans hr2
  have hKr : K ≤ r := (le_max_right _ _).trans hr2
  have hr0 : 0 < r := by linarith
  obtain ⟨hS1, hSle⟩ := R1.S0_range (show 1 ≤ r by linarith)
  set t : ℝ := r ^ ((1 : ℝ) / 20) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
  have htr : r ^ (-((19 : ℝ) / 20)) * r = t := by
    rw [ht, ← Real.rpow_add_one hr0.ne']
    norm_num
  have hthalf : t ≤ r / 2 := by
    have := mul_le_mul_of_nonneg_right (hr.le.trans (min_le_left _ _)) hr0.le
    linarith
  have hteps : 3 * Real.pi * (K + 3) * t ≤ ε * r := by
    have h := (le_div_iff₀ h3).1 (hr.le.trans (min_le_right _ _))
    have := mul_le_mul_of_nonneg_right h hr0.le
    rw [← htr]
    linarith
  set A : Set (Fin 2 → ℤ) := {y | r - S0 r ≤ zdNorm y ∧ zdNorm y < r + C} with hA
  have hfin : A.Finite := by
    apply (Set.finite_Icc (fun _ : Fin 2 => -⌈r + K⌉) (fun _ => ⌈r + K⌉)).subset
    intro x hx
    have h : ∀ i, |((x i : ℤ) : ℝ)| ≤ r + K := by
      intro i
      have hx2 : zdNorm x ≤ r + K := hx.2.le.trans (by linarith [le_max_left C 0])
      refine le_trans ?_ hx2
      unfold zdNorm
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ((x j : ℤ) : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    constructor <;> intro i <;> have := abs_le.1 ((h i).trans (Int.le_ceil (r + K)))
    · exact_mod_cast this.1
    · exact_mod_cast this.2
  refine ⟨hfin, ?_⟩
  set F := hfin.toFinset with hF
  set Q : (Fin 2 → ℤ) → Set ℂ := fun y => Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico ((y 0 : ℝ) - 1 / 2) ((y 0 : ℝ) + 1 / 2) ×ˢ Set.Ico ((y 1 : ℝ) - 1 / 2) ((y 1 : ℝ) + 1 / 2)) with hQ
  have hQm : ∀ y, MeasurableSet (Q y) := fun y =>
    (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable
  have hmem : ∀ y z, z ∈ Q y → ((y 0 : ℝ) - 1 / 2 ≤ z.re ∧ z.re < (y 0 : ℝ) + 1 / 2) ∧
      ((y 1 : ℝ) - 1 / 2 ≤ z.im ∧ z.im < (y 1 : ℝ) + 1 / 2) := by
    intro y z hz
    simpa only [hQ, Set.mem_preimage, Set.mem_prod, Set.mem_Ico, Complex.measurableEquivRealProd_apply] using hz
  have hvol : ∀ y, volume (Q y) = 1 := by
    intro y
    have e : ∀ a : ℝ, a + 1 / 2 - (a - 1 / 2) = 1 := fun a => by ring
    rw [hQ, volume_rect measurableSet_Ico measurableSet_Ico, Real.volume_Ico, Real.volume_Ico, e, e,
      ENNReal.ofReal_one, one_mul]
  have hdis : (F : Set (Fin 2 → ℤ)).PairwiseDisjoint Q := by
    intro y _ y' _ hne
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    have a := hmem y z hz
    have b := hmem y' z hz'
    have key : ∀ m n : ℤ, ∀ x : ℝ, (m : ℝ) - 1 / 2 ≤ x → x < (m : ℝ) + 1 / 2 → (n : ℝ) - 1 / 2 ≤ x →
        x < (n : ℝ) + 1 / 2 → m = n := by
      intro m n x h1 h2 h3 h4
      have u : (m : ℝ) < (n : ℝ) + 1 := by linarith
      have v : (n : ℝ) < (m : ℝ) + 1 := by linarith
      have u' : m < n + 1 := by exact_mod_cast u
      have v' : n < m + 1 := by exact_mod_cast v
      omega
    funext i
    fin_cases i
    · exact key _ _ _ a.1.1 a.1.2 b.1.1 b.1.2
    · exact key _ _ _ a.2.1 a.2.2 b.2.1 b.2.2
  set R1 : ℝ := r - t - 1 with hR1
  set R2 : ℝ := r + K + 1 with hR2
  have hR10 : 0 ≤ R1 := by linarith
  have hR12 : R1 ≤ R2 := by linarith
  have hsub : (⋃ y ∈ F, Q y) ⊆ Metric.closedBall (0 : ℂ) R2 \ Metric.ball 0 R1 := by
    intro z hz
    obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.1 hz
    have hyA : y ∈ A := hfin.mem_toFinset.1 hy
    have h := hmem y z hz
    have hw : ‖z - toC y‖ < 2 * (1 / 2) := by
      refine norm_lt_of_coord one_half_pos (abs_le.2 ?_) (abs_le.2 ?_)
      · rw [Complex.sub_re]
        have : (toC y).re = (y 0 : ℝ) := rfl
        rw [this]
        constructor <;> linarith [h.1.1, h.1.2]
      · rw [Complex.sub_im]
        have : (toC y).im = (y 1 : ℝ) := rfl
        rw [this]
        constructor <;> linarith [h.2.1, h.2.2]
    have h4 := norm_le_norm_add_norm_sub' z (toC y)
    have h5 := norm_le_norm_add_norm_sub' (toC y) z
    rw [norm_sub_rev] at h5
    rw [norm_toC] at h4 h5
    have h6 : zdNorm y ≤ r + K := hyA.2.le.trans (by linarith [le_max_left C 0])
    have h7 := hyA.1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      linarith
  have harea : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (R2 ^ 2 * Real.pi - R1 ^ 2 * Real.pi) := by
    have e : volume (⋃ y ∈ F, Q y) = (F.card : ℝ≥0∞) := by
      rw [measure_biUnion_finset hdis fun y _ => hQm y, Finset.sum_congr rfl fun y _ => hvol y,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← e]
    refine (measure_mono hsub).trans (le_of_eq ?_)
    have hπ : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
    rw [measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR12))
        measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne, Complex.volume_closedBall, Complex.volume_ball,
      hπ, ← ENNReal.ofReal_pow (hR10.trans hR12), ← ENNReal.ofReal_pow hR10, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) Real.pi_pos.le)]
  have hdiff : 0 ≤ R2 ^ 2 * Real.pi - R1 ^ 2 * Real.pi := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR10 hR12 2) Real.pi_pos.le
    linarith
  have hcard : (F.card : ℝ) ≤ R2 ^ 2 * Real.pi - R1 ^ 2 * Real.pi := by
    rw [← ENNReal.ofReal_natCast] at harea
    exact (ENNReal.ofReal_le_ofReal_iff hdiff).1 harea
  have hprod : R2 ^ 2 - R1 ^ 2 ≤ (K + 3) * t * (3 * r) := by
    have e : R2 ^ 2 - R1 ^ 2 = (R2 - R1) * (R2 + R1) := by ring
    have a : R2 - R1 ≤ (K + 3) * t := by
      have := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ K + 2 by linarith)
      linarith
    have b : R2 + R1 ≤ 3 * r := by linarith
    rw [e]
    exact mul_le_mul a b (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hfinal : R2 ^ 2 * Real.pi - R1 ^ 2 * Real.pi ≤ ε * r ^ 2 := by
    have a := mul_le_mul_of_nonneg_right hprod Real.pi_pos.le
    have b := mul_le_mul_of_nonneg_right hteps hr0.le
    nlinarith
  rw [Set.ncard_eq_toFinset_card A hfin]
  exact hcard.trans hfinal

end FinalRotors

#print axioms FinalRotors.r1_average_holds
#print axioms FinalRotors.r1_rim_holds
