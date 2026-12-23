import FourSectors.StatementsRate
import AlignedRotor.Harmonic
import AlignedRotor.LimitBounds

/-! # The local gradient bound

Near a site without departures the unit differences of the odometer are of the order of the distance. The odometer is
cut off outside a square and represented by the potential kernel; the differences fall on the kernel. -/

namespace AlignedRotor.FourSectors

open LaplacianGrowth AlignedRotor AlignedRotor.Harmonic

namespace LocalGradientProofs

/-- The representation of a cut-off function, harmonic or not. -/
theorem cut_representation_lap (η f : Z2 → ℝ) (S : Finset Z2) (hη : ∀ y ∉ S, η y = 0) (x : Z2) :
    η x * f x = (∑' y, potentialKernel 2 (x - y) * (η y * AlignedRotor.lap f y))
      + ∑' y, f y * cutWeight η (potentialKernel 2) x y := by
  set K := potentialKernel 2 with hK
  set T : Finset Z2 := S ∪ Finset.univ.biUnion fun d : Fin 4 => S.image fun y => y - step d with hT
  have hT0 : ∀ y ∉ T, η y = 0 ∧ ∀ d, η (y + step d) = 0 := by
    intro y hy
    rw [hT, Finset.mem_union, not_or] at hy
    refine ⟨hη y hy.1, fun d => hη _ fun h => hy.2 ?_⟩
    exact Finset.mem_biUnion.2 ⟨d, Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩⟩
  have hlapη : ∀ y ∉ T, AlignedRotor.lap η y = 0 := by
    intro y hy
    simp [AlignedRotor.lap, (hT0 y hy).1, (hT0 y hy).2]
  have hs0 : Summable fun y => K (x - y) * (η y * AlignedRotor.lap f y) :=
    summable_of_zero_off T fun y hy => by rw [(hT0 y hy).1, zero_mul, mul_zero]
  have hs1 : Summable fun y => K (x - y) * (f y * AlignedRotor.lap η y) :=
    summable_of_zero_off T fun y hy => by rw [hlapη y hy, mul_zero, mul_zero]
  have hs2 : ∀ d : Fin 4, Summable fun y => K (x - y) * ((η (y + step d) - η y) * f (y + step d)) := fun d =>
    summable_of_zero_off T fun y hy => by
      rw [(hT0 y hy).1, (hT0 y hy).2 d, sub_zero, zero_mul, mul_zero]
  have hs3 : ∀ d : Fin 4, Summable fun y => K (x - y) * ((η (y + step d) - η y) * f y) := fun d =>
    summable_of_zero_off T fun y hy => by
      rw [(hT0 y hy).1, (hT0 y hy).2 d, sub_zero, zero_mul, mul_zero]
  have hs4 : ∀ d : Fin 4, Summable fun y => K (x - y + step d) * ((η y - η (y - step d)) * f y) := by
    intro d
    have := (hs2 d).comp_injective (Equiv.addRight (-(step d))).injective
    refine this.congr fun y => ?_
    simp only [Function.comp, Equiv.coe_addRight]
    rw [show y + -step d + step d = y by abel, show x - (y + -step d) = x - y + step d by abel,
      show y + -step d = y - step d by abel]
  have hshift : ∀ d : Fin 4, ∑' y, K (x - y) * ((η (y + step d) - η y) * f (y + step d)) =
      ∑' y, K (x - y + step d) * ((η y - η (y - step d)) * f y) := by
    intro d
    rw [← tsum_shift (fun y => K (x - y + step d) * ((η y - η (y - step d)) * f y)) (step d)]
    refine tsum_congr fun y => ?_
    rw [show x - (y + step d) + step d = x - y by abel, add_sub_cancel_right]
  have hlap : ∀ y, K (x - y) * AlignedRotor.lap (fun y => η y * f y) y
      = K (x - y) * (η y * AlignedRotor.lap f y) + (K (x - y) * (f y * AlignedRotor.lap η y) +
        ∑ d : Fin 4, (K (x - y) * ((η (y + step d) - η y) * f (y + step d)) -
          K (x - y) * ((η (y + step d) - η y) * f y))) := by
    intro y
    have : AlignedRotor.lap (fun y => η y * f y) y = η y * AlignedRotor.lap f y + f y * AlignedRotor.lap η y +
        ∑ d : Fin 4, ((η (y + step d) - η y) * f (y + step d) - (η (y + step d) - η y) * f y) := by
      simp only [AlignedRotor.lap, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [this, mul_add, mul_add, Finset.mul_sum, add_assoc]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun d _ => by ring))
  have hrep := kernel_representation (fun y => η y * f y) S (fun y hy => by simp only [hη y hy, zero_mul]) x
  rw [← hK] at hrep
  have hsum : Summable fun y => ∑ d : Fin 4, (K (x - y) * ((η (y + step d) - η y) * f (y + step d)) -
      K (x - y) * ((η (y + step d) - η y) * f y)) :=
    summable_sum fun d _ => (hs2 d).sub (hs3 d)
  have hsum' : Summable fun y => ∑ d : Fin 4, (K (x - y + step d) * ((η y - η (y - step d)) * f y) -
      K (x - y) * ((η (y + step d) - η y) * f y)) :=
    summable_sum fun d _ => (hs4 d).sub (hs3 d)
  rw [← hrep, tsum_congr hlap, hs0.tsum_add (hs1.add hsum), hs1.tsum_add hsum,
    Summable.tsum_finsetSum fun d _ => (hs2 d).sub (hs3 d)]
  congr 1
  have hmove : ∀ d : Fin 4,
      ∑' y, (K (x - y) * ((η (y + step d) - η y) * f (y + step d)) - K (x - y) * ((η (y + step d) - η y) * f y)) =
      ∑' y, (K (x - y + step d) * ((η y - η (y - step d)) * f y) - K (x - y) * ((η (y + step d) - η y) * f y)) := by
    intro d
    rw [(hs2 d).tsum_sub (hs3 d), (hs4 d).tsum_sub (hs3 d), hshift d]
  rw [Finset.sum_congr rfl fun d _ => hmove d, ← Summable.tsum_finsetSum fun d _ => (hs4 d).sub (hs3 d),
    ← hs1.tsum_add hsum']
  refine tsum_congr fun y => ?_
  simp only [cutWeight, latticeDiff, AlignedRotor.lap, Fin.sum_univ_four, sub_step0, sub_step1, sub_step2, sub_step3]
  ring

/-- The reciprocal distances over a disk of radius `R`, from its centre, add up to at most `1 + 8R`. -/
lemma sum_inv_latBall (y : Z2) {R : ℝ} (hR : 0 ≤ R) :
    ∑ w ∈ latBall (toC y) R, (1 + zdNorm (y - w))⁻¹ ≤ 1 + 8 * R := by
  have hsub : (latBall (toC y) R).image (fun w => y - w) ⊆ square 0 ⌊R⌋₊ := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    refine mem_square.2 fun i => abs_coord_le_floor hR ?_
    have h := (coord_le_norm w y i).trans (mem_latBall.1 hw)
    rw [abs_sub_comm] at h
    simpa using h
  have h1 : ∑ w ∈ latBall (toC y) R, (1 + zdNorm (y - w))⁻¹
      = ∑ u ∈ (latBall (toC y) R).image (fun w => y - w), (1 + zdNorm u)⁻¹ :=
    (Finset.sum_image (f := fun u => (1 + zdNorm u)⁻¹) fun a _ b _ h => sub_right_injective h).symm
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => ?_).trans ((sum_inv_square_le _).trans ?_)
  · have : 0 ≤ zdNorm u := Real.sqrt_nonneg _
    positivity
  · linarith [Nat.floor_le hR]

end LocalGradientProofs

open LocalGradientProofs in
theorem localGradient_holds : LocalGradient := by
  obtain ⟨M, hM0, hM⟩ := cutoff_differences
  have hker : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ l : List Z2, l.length = k → (∀ e ∈ l, zdNorm e = 1) →
      ∀ x : Z2, |l.foldr latticeDiff (potentialKernel 2) x| ≤ C / (1 + zdNorm x) ^ k := by
    intro k hk
    obtain ⟨C, hC⟩ := kernelDifferences_holds k hk
    refine ⟨max C 0, le_max_right _ _, fun l hl hu x => (hC l hl hu x).trans ?_⟩
    have : 0 ≤ zdNorm x := Real.sqrt_nonneg _
    exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  obtain ⟨C1, hC1, k1⟩ := hker 1 le_rfl
  obtain ⟨C2, hC2, k2⟩ := hker 2 one_le_two
  have hunit : ∀ d, zdNorm (step d) = 1 := by
    intro d
    rw [zdNorm, Fin.sum_univ_two]
    fin_cases d <;> simp [step]
  obtain ⟨Cq, n₀, hq⟩ := quadraticGrowth_holds alignedStack_isRotorStack_holds
  set A : ℝ := C1 * 4 ^ 1 * M + 4 * (C2 * 4 ^ (1 + 1) * M) with hA
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := max Cq 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨45 * C1 + 36 * A * B + 1, Real.sqrt (n₀ / Real.pi), 20, by positivity, by norm_num, ?_⟩
  intro G hr a y R hR hva hya hyfar d
  have hR0 : 0 < R := by linarith
  have hn : n₀ ≤ G.n := by
    have h := (Real.sqrt_le_sqrt_iff (div_nonneg (Nat.cast_nonneg G.n) Real.pi_pos.le)).1 hr
    rw [div_le_div_iff_of_pos_right Real.pi_pos] at h
    exact_mod_cast h
  set η := cutoff R y with hη
  set S := latBall (toC y) R with hS
  have hsupp : ∀ w ∉ S, η w = 0 := by
    intro w hw
    by_contra h
    refine hw (mem_latBall.2 ((norm_le_of_coord (a := R / 2) fun i => ?_).trans (by linarith)))
    by_contra hc
    exact h (cutoff_zero hR0 i (not_le.1 hc).le)
  have h1y : η y = 1 := cutoff_one hR0 fun i => by rw [sub_self, abs_zero]; linarith
  have h1d : η (y + step d) = 1 := cutoff_one hR0 fun i => by
    rw [Pi.add_apply, Int.cast_add, add_sub_cancel_left]
    exact (step_coord_abs d i).trans (by linarith)
  -- values of the odometer on the disk
  have hU : ∀ w ∈ S, |G.U w| ≤ B * (2 * R) ^ 2 := by
    intro w hw
    have hwy : zdNorm (w - y) ≤ R := by
      rw [zdNorm_eq_norm, toC_sub']
      exact mem_latBall.1 hw
    have hwa : zdNorm (w - a) ≤ 2 * R := by
      have h : zdNorm (w - a) ≤ zdNorm (w - y) + zdNorm (y - a) := by
        simp only [zdNorm_eq_norm, toC_sub']
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    have ha : 19 * R + 20 ≤ zdNorm a := by
      have h : zdNorm y ≤ zdNorm (y - a) + zdNorm a := by
        simp only [zdNorm_eq_norm, toC_sub']
        exact norm_le_norm_sub_add _ _
      linarith
    have h := hq G.n hn G.A G.v G.isAgg w a hva (by linarith)
    have h0 : 0 ≤ zdNorm (w - a) := Real.sqrt_nonneg _
    have hU0 : 0 ≤ G.U w := by
      unfold Agg.U
      positivity
    rw [abs_of_nonneg hU0]
    refine le_trans h ?_
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ h0 hwa 2) (sq_nonneg _) hB0
  -- the two representations
  set k : Z2 → ℝ := latticeDiff (step d) (potentialKernel 2) with hk
  have hrep : ∀ x, η x * G.U x = (∑ w ∈ S, potentialKernel 2 (x - w) * (η w * AlignedRotor.lap G.U w))
      + ∑' w, G.U w * cutWeight η (potentialKernel 2) x w := by
    intro x
    rw [cut_representation_lap η G.U S hsupp x, tsum_eq_sum (s := S) fun w hw => by
      rw [hsupp w hw, zero_mul, mul_zero]]
  have hsum : ∀ x : Z2, Summable fun w => G.U w * cutWeight η (potentialKernel 2) x w := by
    intro x
    refine summable_of_zero_off (S ∪ Finset.univ.biUnion fun e : Fin 4 => S.image fun w => w + step e)
      fun w hw => ?_
    have h' : w ∉ (Finset.univ.biUnion fun e : Fin 4 => S.image fun w => w - step e) := by
      intro h
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.1 h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
      refine hw (Finset.mem_union_right _ (Finset.mem_biUnion.2 ?_))
      have : ∃ e', v - step e = v + step e' := by
        fin_cases e
        · exact ⟨2, sub_step0 v⟩
        · exact ⟨3, sub_step1 v⟩
        · exact ⟨0, sub_step2 v⟩
        · exact ⟨1, sub_step3 v⟩
      obtain ⟨e', he'⟩ := this
      exact ⟨e', Finset.mem_univ _, Finset.mem_image.2 ⟨v, hv, he'.symm⟩⟩
    rw [Finset.mem_union, not_or] at hw
    have h0 : η w = 0 := hsupp w hw.1
    have hm : ∀ e, η (w - step e) = 0 := fun e => hsupp _ fun h => hw.2 (Finset.mem_biUnion.2
      ⟨e, Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, sub_add_cancel _ _⟩⟩)
    have hp : ∀ e, η (w + step e) = 0 := fun e => hsupp _ fun h => h' (Finset.mem_biUnion.2
      ⟨e, Finset.mem_univ _, Finset.mem_image.2 ⟨_, h, add_sub_cancel_right _ _⟩⟩)
    have : cutWeight η (potentialKernel 2) x w = 0 := by
      simp [cutWeight, AlignedRotor.lap, h0, hm, hp]
    rw [this, mul_zero]
  have hdiff : G.U (y + step d) - G.U y = (∑ w ∈ S, k (y - w) * (η w * AlignedRotor.lap G.U w))
      + ∑' w, G.U w * cutWeight η k y w := by
    have e1 := hrep (y + step d)
    have e0 := hrep y
    rw [h1d, one_mul] at e1
    rw [h1y, one_mul] at e0
    have hA' : (∑ w ∈ S, k (y - w) * (η w * AlignedRotor.lap G.U w))
        = (∑ w ∈ S, potentialKernel 2 (y + step d - w) * (η w * AlignedRotor.lap G.U w))
          - ∑ w ∈ S, potentialKernel 2 (y - w) * (η w * AlignedRotor.lap G.U w) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← sub_mul, show y + step d - w = y - w + step d by abel]
      rfl
    have hB' : (∑' w, G.U w * cutWeight η k y w)
        = (∑' w, G.U w * cutWeight η (potentialKernel 2) (y + step d) w)
          - ∑' w, G.U w * cutWeight η (potentialKernel 2) y w := by
      rw [← (hsum (y + step d)).tsum_sub (hsum y)]
      refine tsum_congr fun w => ?_
      rw [← mul_sub, cutWeight_step]
    rw [hA', hB', e1, e0]
    ring
  -- the first sum
  have hI : |∑ w ∈ S, k (y - w) * (η w * AlignedRotor.lap G.U w)| ≤ 45 * C1 * R := by
    have hterm : ∀ w ∈ S, |k (y - w) * (η w * AlignedRotor.lap G.U w)| ≤ 5 * C1 * (1 + zdNorm (y - w))⁻¹ := by
      intro w hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        have h := mem_latBall.1 hw
        rw [show toC 0 = 0 by apply Complex.ext <;> simp [toC], zero_sub, norm_neg, ← zdNorm_eq_norm] at h
        linarith
      have hηw : |η w| ≤ 1 := by
        rw [hη, cutoff, abs_mul, abs_of_nonneg (cutProfile_nonneg _), abs_of_nonneg (cutProfile_nonneg _)]
        exact mul_le_one₀ (cutProfile_le_one _) (cutProfile_nonneg _) (cutProfile_le_one _)
      have hk1 : |k (y - w)| ≤ C1 / (1 + zdNorm (y - w)) := by
        have := k1 [step d] rfl (by simp [hunit]) (y - w)
        simpa using this
      have h5 : |η w * AlignedRotor.lap G.U w| ≤ 5 := by
        rw [abs_mul]
        exact (mul_le_mul hηw (LimitBounds.abs_lap_U G w hw0) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h0 : 0 ≤ zdNorm (y - w) := Real.sqrt_nonneg _
      rw [abs_mul]
      refine (mul_le_mul hk1 h5 (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [div_eq_mul_inv]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_inv_latBall y hR0.le) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (show 1 + 8 * R ≤ 9 * R by linarith) (show 0 ≤ 5 * C1 by positivity)
    linarith
  -- the second sum
  have hII : |∑' w, G.U w * cutWeight η k y w| ≤ 36 * A * B * R := by
    have hw := fun w => cutWeight_bound hM0 hM hR y w k (k := 1) hC1 hC2
      (fun u => k1 [step d] rfl (by simp [hunit]) u)
      (fun d' u => k2 [step d', step d] rfl (by simp [hunit]) u)
    rw [tsum_eq_sum (s := S) fun w hwS => by
      by_cases h : cutWeight η k y w = 0
      · rw [h, mul_zero]
      · exact absurd ((hw w).2 h) hwS]
    have hterm : ∀ w ∈ S, |G.U w * cutWeight η k y w| ≤ B * (2 * R) ^ 2 * (A / R ^ 3) := by
      intro w hwS
      rw [abs_mul]
      exact mul_le_mul (hU w hwS) (hw w).1 (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≤ 9 * R ^ 2 := by
      refine (card_latBall_le y hR0.le).trans ?_
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * R + 1) (show 2 * R + 1 ≤ 3 * R by linarith) 2
      linarith [show (3 * R) ^ 2 = 9 * R ^ 2 by ring]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [hdiff]
  refine (abs_add_le _ _).trans ((add_le_add hI hII).trans ?_)
  have e : (45 * C1 + 36 * A * B + 1) * R = 45 * C1 * R + 36 * A * B * R + R := by ring
  rw [e]
  linarith

end AlignedRotor.FourSectors
