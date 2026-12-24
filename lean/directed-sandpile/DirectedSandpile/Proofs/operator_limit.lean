/-
The operator of the final configuration.  `s̄_n - η̄_n` is a second order difference of `w̄_n`;
the difference is moved onto the test function (translation of the integral), Taylor's formula
gives the limit of the difference of the test function, and dominated convergence on a compact
neighbourhood of the support finishes the proof.
-/
import DirectedSandpile.Defs
import Mathlib
import LatticeProb.Analysis.HessianAndViscosityEstimates.HessianTaylorRemainder

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `T Φ_n = -n δ₀` at the times `≥ 0`. -/
private theorem operator_limit_T_Phi (n : ℕ) (z : Pt d) (hz : 0 ≤ z.1) :
    T (PhiN n) z = -(chips n z : ℝ) := by
  obtain ⟨t, x⟩ := z
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  have hd : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  unfold T
  cases k with
  | zero =>
    have h : ∀ y : Site d, PhiN n (((0 : ℕ) : ℤ) - 1, y) = 0 := fun y => by simp [PhiN]
    simp only [h]
    by_cases hx : x = 0
    · subst hx
      simp [PhiN, walk, chips, nbr, Prod.ext_iff]
      field_simp
      ring
    · simp [PhiN, walk, chips, nbr, Prod.ext_iff, hx]
  | succ j =>
    have h : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have h1 : ∀ y : Site d, PhiN n ((j : ℤ), y) = (n : ℝ) / (2 * (d : ℝ) + 1) * walk d j y :=
      fun y => by simp [PhiN]
    have h2 : PhiN n (((j + 1 : ℕ) : ℤ), x) =
        (n : ℝ) / (2 * (d : ℝ) + 1) * walk d (j + 1) x := by
      unfold PhiN
      rw [ite_eq_right (by omega), Int.toNat_natCast]
    have h3 : chips n ((((j + 1 : ℕ) : ℤ), x) : Pt d) = 0 := by
      unfold chips
      rw [ite_eq_right]
      intro h
      have := congrArg Prod.fst h
      simp only [Prod.fst_zero] at this
      omega
    have h4 : nbr (fun y => (n : ℝ) / (2 * (d : ℝ) + 1) * walk d j y) x =
        (n : ℝ) / (2 * (d : ℝ) + 1) * nbr (walk d j) x := by
      unfold nbr
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h, h1, h2, h3, h4, walk, Int.cast_zero, neg_zero]
    field_simp
    ring

private theorem operator_limit_T_wn (η : Config d) (n : ℕ) (z : Pt d) (hz : 0 ≤ z.1) :
    T (wn η n) z = (final η n z : ℝ) - (η z : ℝ) := by
  have h1 : T (wn η n) z = ((T (odo η n) z : ℤ) : ℝ) - T (PhiN n) z := by
    unfold T wn nbr
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [h1, operator_limit_T_Phi n z hz]
  unfold final
  push_cast
  ring

/-! ### The step functions `w̄_n` -/

private theorem operator_limit_meas (η : Config d) (n : ℕ) : Measurable (wbar η n) := by
  have h1 : Measurable fun z : ℝ × Rd d => latticePt d n z := by
    refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
    · exact Int.measurable_floor.comp (measurable_const.mul measurable_fst)
    · exact Int.measurable_floor.comp (measurable_const.mul
        (show Measurable fun z : ℝ × Rd d => z.2 i from
          ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp continuous_snd).measurable))
  exact (measurable_of_countable fun p : Pt d =>
    ((odo η n p : ℝ) - PhiN n p) / Rn d n ^ 2).comp h1

private theorem operator_limit_bdd (η : Config d) (n : ℕ) (K : Set (ℝ × Rd d))
    (hK : IsCompact K) : ∃ C : ℝ, ∀ z ∈ K, |wbar η n z| ≤ C := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hR : 0 ≤ Rn d n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set R := Rn d n with hRdef
  set S : Set (Pt d) := Set.Icc (⌊-(R ^ 2 * B)⌋, fun _ => ⌊-(R * B)⌋)
    (⌊R ^ 2 * B⌋, fun _ => ⌊R * B⌋) with hS
  have hmem : ∀ z ∈ K, latticePt d n z ∈ S := by
    intro z hz
    have h1 : |z.1| ≤ B := (norm_fst_le z).trans (hB z hz)
    have h2 : ∀ i, |z.2 i| ≤ B := fun i =>
      (PiLp.norm_apply_le z.2 i).trans ((norm_snd_le z).trans (hB z hz))
    have h3 := abs_le.1 h1
    have h4 : -(R ^ 2 * B) ≤ R ^ 2 * z.1 ∧ R ^ 2 * z.1 ≤ R ^ 2 * B := by
      constructor
      · have := mul_le_mul_of_nonneg_left h3.1 (sq_nonneg R)
        linarith
      · exact mul_le_mul_of_nonneg_left h3.2 (sq_nonneg R)
    have h5 : ∀ i, -(R * B) ≤ R * z.2 i ∧ R * z.2 i ≤ R * B := by
      intro i
      have h6 := abs_le.1 (h2 i)
      constructor
      · have := mul_le_mul_of_nonneg_left h6.1 hR
        linarith
      · exact mul_le_mul_of_nonneg_left h6.2 hR
    refine ⟨⟨Int.floor_le_floor h4.1, fun i => Int.floor_le_floor (h5 i).1⟩,
      ⟨Int.floor_le_floor h4.2, fun i => Int.floor_le_floor (h5 i).2⟩⟩
  have hfin : S.Finite := Set.finite_Icc _ _
  obtain ⟨C, hC⟩ := (hfin.image fun p : Pt d => |((odo η n p : ℝ) - PhiN n p) / R ^ 2|).bddAbove
  exact ⟨C, fun z hz => hC ⟨_, hmem z hz, rfl⟩⟩

private theorem operator_limit_int (η : Config d) (n : ℕ) (v : ℝ × Rd d)
    (g : ℝ × Rd d → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable fun z => wbar η n (z + v) * g z := by
  have hm : Measurable fun z => wbar η n (z + v) :=
    (operator_limit_meas η n).comp (measurable_add_const v)
  obtain ⟨C, hC⟩ := operator_limit_bdd η n ((fun z => z + v) '' tsupport g)
    (hgc.image (continuous_add_const v))
  obtain ⟨D, hD⟩ := hg.bounded_above_of_compact_support hgc
  have h1 : IntegrableOn (fun z => wbar η n (z + v) * g z) (tsupport g) := by
    refine Measure.integrableOn_of_bounded (M := C * D) hgc.measure_lt_top.ne
      (hm.mul hg.measurable).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (isClosed_tsupport g).measurableSet).2 (ae_of_all _ fun z hz => ?_)
    have h2 := hC (z + v) ⟨z, hz, rfl⟩
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul h2 (hD z) (norm_nonneg _) ((abs_nonneg _).trans h2)
  refine h1.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-- Summation by parts: the difference goes to the test function. -/
private theorem operator_limit_parts (η : Config d) (n : ℕ) (h : ℝ × Rd d)
    (φ : ℝ × Rd d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun z => (wbar η n (z - h) - wbar η n z) * φ z) ∧
      Integrable (fun z => wbar η n z * (φ (z + h) - φ z)) ∧
      ∫ z, (wbar η n (z - h) - wbar η n z) * φ z = ∫ z, wbar η n z * (φ (z + h) - φ z) := by
  have h1 : Integrable fun z => wbar η n (z - h) * φ z := by
    simpa only [sub_eq_add_neg] using operator_limit_int η n (-h) φ hφ hφc
  have h2 : Integrable fun z => wbar η n z * φ z := by
    simpa only [add_zero] using operator_limit_int η n 0 φ hφ hφc
  have h3 : Integrable fun z => wbar η n z * φ (z + h) := by
    have := operator_limit_int η n 0 (fun z => φ (z + h)) (hφ.comp (continuous_add_const h))
      (hφc.comp_homeomorph (Homeomorph.addRight h))
    simpa only [add_zero] using this
  have e1 : (fun z => (wbar η n (z - h) - wbar η n z) * φ z)
      = fun z => wbar η n (z - h) * φ z - wbar η n z * φ z := by
    funext z
    ring
  have e2 : (fun z => wbar η n z * (φ (z + h) - φ z))
      = fun z => wbar η n z * φ (z + h) - wbar η n z * φ z := by
    funext z
    ring
  have e3 : ∫ z, wbar η n (z - h) * φ z = ∫ z, wbar η n z * φ (z + h) := by
    have : (volume : Measure (ℝ × Rd d)).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have := integral_add_right_eq_self (μ := (volume : Measure (ℝ × Rd d)))
      (fun z => wbar η n (z - h) * φ z) h
    simp only [add_sub_cancel_right] at this
    exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact h1.sub h2
  · rw [e2]
    exact h3.sub h2
  · rw [e1, e2, integral_sub h1 h2, integral_sub h3 h2, e3]

/-! ### The difference of the test function -/

/-- `ρ⁻²` times the sum of the differences of `φ` over the `2d + 1` steps of size `ρ`. -/
private noncomputable def operator_limit_diff (φ : ℝ × Rd d → ℝ) (ρ : ℝ) (z : ℝ × Rd d) : ℝ :=
  (ρ ^ 2)⁻¹ * ((φ (z + ρ ^ 2 • (1, 0)) - φ z) +
    ∑ i : Fin d,
      ((φ (z + (ρ ^ 2 • (1, 0) - ρ • (0, EuclideanSpace.single i 1))) - φ z) +
        (φ (z + (ρ ^ 2 • (1, 0) + ρ • (0, EuclideanSpace.single i 1))) - φ z)))

private theorem operator_limit_norm (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (i : Fin d) :
    ‖(ρ ^ 2 • (1, 0) : ℝ × Rd d)‖ ≤ ρ ∧
      ‖(ρ ^ 2 • (1, 0) - ρ • (0, EuclideanSpace.single i 1) : ℝ × Rd d)‖ ≤ ρ ∧
      ‖(ρ ^ 2 • (1, 0) + ρ • (0, EuclideanSpace.single i 1) : ℝ × Rd d)‖ ≤ ρ := by
  have h2 : ρ ^ 2 ≤ ρ := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Prod.norm_def, norm_smul, abs_of_nonneg h0, h0, h2]

private theorem operator_limit_hess (φ : ℝ × Rd d → ℝ) (hf : ContDiff ℝ 2 φ) (z : ℝ × Rd d)
    (i : Fin d) : hess φ z i i =
      fderiv ℝ (fderiv ℝ φ) z (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hf.fderiv_right (by norm_num)
  have h2 := (h1.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const ((0, EuclideanSpace.single i 1) : ℝ × Rd d) z)
  show fderiv ℝ (fun y => fderiv ℝ φ y (0, EuclideanSpace.single i 1)) z
    (0, EuclideanSpace.single i 1) = _
  rw [h2.fderiv]
  simp

private theorem operator_limit_taylor (φ : ℝ × Rd d → ℝ) (hf : ContDiff ℝ 2 φ) (ε C : ℝ)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hT : ∀ x y : ℝ × Rd d, |φ (x + y) - φ x - fderiv ℝ φ x y -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ φ) x y y| ≤ ε * ‖y‖ ^ 2 + C * ‖y‖ ^ 4)
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1) (z : ℝ × Rd d) :
    |operator_limit_diff φ ρ z - (adjOp φ z +
        (2 * (d : ℝ) + 1) / 2 * ρ ^ 2 * fderiv ℝ (fderiv ℝ φ) z (1, 0) (1, 0))| ≤
      (2 * (d : ℝ) + 1) * (ε + C * ρ ^ 2) := by
  set D := fderiv ℝ φ z with hD
  set B := fderiv ℝ (fderiv ℝ φ) z with hB
  set a : ℝ × Rd d := (1, 0) with ha
  set b : Fin d → ℝ × Rd d := fun i => (0, EuclideanSpace.single i 1) with hb
  set r : ℝ × Rd d → ℝ := fun h => φ (z + h) - φ z - D h - (1 / 2 : ℝ) * B h h with hr
  have hr' : ∀ h : ℝ × Rd d, ‖h‖ ≤ ρ → |r h| ≤ ε * ρ ^ 2 + C * ρ ^ 4 := by
    intro h hh
    refine (hT z h).trans ?_
    gcongr
  set X : ℝ := r (ρ ^ 2 • a) + ∑ i, (r (ρ ^ 2 • a - ρ • b i) + r (ρ ^ 2 • a + ρ • b i)) with hX
  have hXle : |X| ≤ (2 * (d : ℝ) + 1) * (ε * ρ ^ 2 + C * ρ ^ 4) := by
    set M := ε * ρ ^ 2 + C * ρ ^ 4 with hM
    have h2 : |∑ i, (r (ρ ^ 2 • a - ρ • b i) + r (ρ ^ 2 • a + ρ • b i))| ≤ ∑ _i : Fin d, 2 * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have h3 := operator_limit_norm ρ h0.le h1 i
      refine (abs_add_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add (hr' _ h3.2.1) (hr' _ h3.2.2)
    have h4 : |r (ρ ^ 2 • a)| ≤ M := by
      refine hr' _ ?_
      have h5 : ρ ^ 2 ≤ ρ := by nlinarith
      simpa [ha, Prod.norm_def, norm_smul, abs_of_nonneg h0.le, h0.le] using h5
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    refine (abs_add_le _ _).trans ((add_le_add h4 h2).trans (le_of_eq ?_))
    ring
  have hsum : operator_limit_diff φ ρ z - (adjOp φ z +
      (2 * (d : ℝ) + 1) / 2 * ρ ^ 2 * B a a) = (ρ ^ 2)⁻¹ * X := by
    have h2 : ∀ i, (φ (z + (ρ ^ 2 • a - ρ • b i)) - φ z) +
        (φ (z + (ρ ^ 2 • a + ρ • b i)) - φ z)
        = (r (ρ ^ 2 • a - ρ • b i) + r (ρ ^ 2 • a + ρ • b i)) +
          (2 * ρ ^ 2 * D a + ρ ^ 4 * B a a + ρ ^ 2 * B (b i) (b i)) := by
      intro i
      simp only [hr, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
      ring
    have h3 : φ (z + ρ ^ 2 • a) - φ z
        = r (ρ ^ 2 • a) + (ρ ^ 2 * D a + ρ ^ 4 / 2 * B a a) := by
      simp only [hr, map_smul, smul_apply, smul_eq_mul]
      ring
    have h4 : adjOp φ z = (∑ i, B (b i) (b i)) + (2 * (d : ℝ) + 1) * D a := by
      unfold adjOp dt
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => operator_limit_hess φ hf z i) rfl
    unfold operator_limit_diff
    rw [← ha, h3, Finset.sum_congr rfl fun i _ => h2 i, h4, hX]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [hsum, abs_mul, abs_inv, abs_of_pos (pow_pos h0 2), inv_mul_le_iff₀ (pow_pos h0 2)]
  refine hXle.trans (le_of_eq ?_)
  ring

private theorem operator_limit_lattice (n : ℕ) (hR : Rn d n ≠ 0) (z : ℝ × Rd d) (e : Site d)
    (u : Rd d) (hu : ∀ i, u i = (e i : ℝ)) :
    latticePt d n (z - ((Rn d n)⁻¹ ^ 2 • (1, 0) - (Rn d n)⁻¹ • (0, u)))
      = ((latticePt d n z).1 - 1, (latticePt d n z).2 + e) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · show ⌊Rn d n ^ 2 * (z - ((Rn d n)⁻¹ ^ 2 • (1, 0) - (Rn d n)⁻¹ • (0, u))).1⌋
      = ⌊Rn d n ^ 2 * z.1⌋ - 1
    rw [← Int.floor_sub_one]
    congr 1
    simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, sub_zero]
    field_simp
  · show ⌊Rn d n * (z - ((Rn d n)⁻¹ ^ 2 • (1, 0) - (Rn d n)⁻¹ • (0, u))).2 i⌋
      = ⌊Rn d n * z.2 i⌋ + e i
    rw [← Int.floor_add_intCast, ← hu i]
    congr 1
    simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, zero_sub, sub_neg_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    field_simp

/-- `s̄_n - η̄_n` as a second order difference of `w̄_n`. -/
private theorem operator_limit_point (η : Config d) (n : ℕ) (hR : Rn d n ≠ 0) (z : ℝ × Rd d)
    (hz : 0 ≤ z.1) :
    sbar η n z - etabar η n z = ((Rn d n)⁻¹ ^ 2)⁻¹ *
      ((wbar η n (z - (Rn d n)⁻¹ ^ 2 • (1, 0)) - wbar η n z) +
        ∑ i : Fin d,
          ((wbar η n (z - ((Rn d n)⁻¹ ^ 2 • (1, 0)
              - (Rn d n)⁻¹ • (0, EuclideanSpace.single i 1))) - wbar η n z) +
            (wbar η n (z - ((Rn d n)⁻¹ ^ 2 • (1, 0)
              + (Rn d n)⁻¹ • (0, EuclideanSpace.single i 1))) - wbar η n z))) := by
  set p := latticePt d n z with hp
  have hw : ∀ y, wbar η n y = wn η n (latticePt d n y) / Rn d n ^ 2 := fun _ => rfl
  have h0 : latticePt d n (z - (Rn d n)⁻¹ ^ 2 • (1, 0)) = (p.1 - 1, p.2) := by
    have := operator_limit_lattice n hR z 0 0 (fun i => by simp)
    simpa [← hp] using this
  have h1 : ∀ i : Fin d, latticePt d n (z - ((Rn d n)⁻¹ ^ 2 • (1, 0)
      - (Rn d n)⁻¹ • (0, EuclideanSpace.single i 1))) = (p.1 - 1, p.2 + unit i) := by
    intro i
    refine operator_limit_lattice n hR z (unit i) _ fun j => ?_
    by_cases hj : j = i <;> simp [unit, hj]
  have h2 : ∀ i : Fin d, latticePt d n (z - ((Rn d n)⁻¹ ^ 2 • (1, 0)
      + (Rn d n)⁻¹ • (0, EuclideanSpace.single i 1))) = (p.1 - 1, p.2 - unit i) := by
    intro i
    have := operator_limit_lattice n hR z (-unit i) (-EuclideanSpace.single i 1) (fun j => by
      by_cases hj : j = i <;> simp [unit, hj])
    have e : ((0, -EuclideanSpace.single i 1) : ℝ × Rd d)
        = -(0, EuclideanSpace.single i 1) := by
      simp
    rwa [e, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at this
  have hp0 : 0 ≤ p.1 := by
    show 0 ≤ ⌊Rn d n ^ 2 * z.1⌋
    exact Int.floor_nonneg.2 (mul_nonneg (sq_nonneg _) hz)
  have h3 := operator_limit_T_wn η n p hp0
  have h4 : sbar η n z - etabar η n z = T (wn η n) p := by
    rw [h3]
    rfl
  rw [h4]
  simp only [hw, h0, h1, h2, ← hp]
  unfold T nbr
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  field_simp
  ring

private theorem operator_limit_move (η : Config d) (n : ℕ) (hR : Rn d n ≠ 0)
    (φ : ℝ × Rd d → ℝ) (hφ : IsTest φ) :
    ∫ z, (sbar η n z - etabar η n z) * φ z
      = ∫ z, wbar η n z * operator_limit_diff φ (Rn d n)⁻¹ z := by
  set ρ := (Rn d n)⁻¹ with hρ
  set h0 : ℝ × Rd d := ρ ^ 2 • (1, 0) with hh0
  set hm : Fin d → ℝ × Rd d :=
    fun i => ρ ^ 2 • (1, 0) - ρ • (0, EuclideanSpace.single i 1) with hhm
  set hp : Fin d → ℝ × Rd d :=
    fun i => ρ ^ 2 • (1, 0) + ρ • (0, EuclideanSpace.single i 1) with hhp
  have P := fun h => operator_limit_parts η n h φ hφ.smooth.continuous hφ.compact
  have e1 : (fun z => (sbar η n z - etabar η n z) * φ z) = fun z => (ρ ^ 2)⁻¹ *
      ((wbar η n (z - h0) - wbar η n z) * φ z +
        ∑ i, ((wbar η n (z - hm i) - wbar η n z) * φ z +
          (wbar η n (z - hp i) - wbar η n z) * φ z)) := by
    funext z
    by_cases hz : φ z = 0
    · simp [hz]
    have hz1 : 0 < z.1 := hφ.supp (subset_tsupport _ hz)
    rw [operator_limit_point η n hR z hz1.le]
    simp only [← add_mul, ← Finset.sum_mul, ← hρ, hh0, hhm, hhp]
    ring
  have e2 : (fun z => wbar η n z * operator_limit_diff φ ρ z) = fun z => (ρ ^ 2)⁻¹ *
      (wbar η n z * (φ (z + h0) - φ z) +
        ∑ i, (wbar η n z * (φ (z + hm i) - φ z) + wbar η n z * (φ (z + hp i) - φ z))) := by
    funext z
    unfold operator_limit_diff
    simp only [← mul_add, ← Finset.mul_sum, hh0, hhm, hhp]
    ring
  have i1 : ∀ i ∈ Finset.univ, Integrable fun z =>
      (wbar η n (z - hm i) - wbar η n z) * φ z + (wbar η n (z - hp i) - wbar η n z) * φ z :=
    fun i _ => (P (hm i)).1.add (P (hp i)).1
  have i2 : ∀ i ∈ Finset.univ, Integrable fun z =>
      wbar η n z * (φ (z + hm i) - φ z) + wbar η n z * (φ (z + hp i) - φ z) :=
    fun i _ => (P (hm i)).2.1.add (P (hp i)).2.1
  rw [e1, e2, integral_const_mul, integral_const_mul,
    integral_add (P h0).1 (integrable_finsetSum _ i1),
    integral_add (P h0).2.1 (integrable_finsetSum _ i2),
    integral_finsetSum _ i1, integral_finsetSum _ i2, (P h0).2.2]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (P (hm i)).1 (P (hp i)).1, integral_add (P (hm i)).2.1 (P (hp i)).2.1,
    (P (hm i)).2.2, (P (hp i)).2.2]

/-! ### Bounds and limits for the difference of the test function -/

private theorem operator_limit_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (hf : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u : E) :
    ∃ M : ℝ, ∀ z : E, |fderiv ℝ (fderiv ℝ φ) z u u| ≤ M := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ φ) := hf.fderiv_right (by norm_num)
  have hBc : Continuous (fderiv ℝ (fderiv ℝ φ)) := hf1.continuous_fderiv (by norm_num)
  have hBs : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) :=
    (hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have h1 : Continuous fun z => fderiv ℝ (fderiv ℝ φ) z u u :=
    (hBc.clm_apply continuous_const).clm_apply continuous_const
  have h2 : HasCompactSupport fun z => fderiv ℝ (fderiv ℝ φ) z u u :=
    hBs.comp_left (g := fun L : E →L[ℝ] E →L[ℝ] ℝ => L u u) rfl
  exact h2.exists_bound_of_continuous h1

private theorem operator_limit_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (hf : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (u : E) :
    ∃ M : ℝ, ∀ z : E, |fderiv ℝ φ z u| ≤ M := by
  have hDc : Continuous (fderiv ℝ φ) := hf.continuous_fderiv (by norm_num)
  have h1 : Continuous fun z => fderiv ℝ φ z u := hDc.clm_apply continuous_const
  have h2 : HasCompactSupport fun z => fderiv ℝ φ z u :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L u) rfl
  exact h2.exists_bound_of_continuous h1

private theorem operator_limit_adj (φ : ℝ × Rd d → ℝ) (hf : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) : ∃ A : ℝ, ∀ z, |adjOp φ z| ≤ A := by
  choose M2 hB using fun i : Fin d =>
    operator_limit_second φ hf hc (0, EuclideanSpace.single i 1)
  obtain ⟨M1, hM1⟩ := operator_limit_first φ hf hc (1, 0)
  refine ⟨(∑ i : Fin d, M2 i) + (2 * (d : ℝ) + 1) * M1, fun z => ?_⟩
  have h1 : |∑ i : Fin d, hess φ z i i| ≤ ∑ i : Fin d, M2 i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [operator_limit_hess φ hf z i]
    exact hB i z
  have h2 : |dt φ z| ≤ M1 := hM1 z
  have h4 : (0 : ℝ) ≤ 2 * (d : ℝ) + 1 := by positivity
  unfold adjOp
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, abs_of_nonneg h4]
  exact mul_le_mul_of_nonneg_left h2 h4

private theorem operator_limit_lim (φ : ℝ × Rd d → ℝ) (hf : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hρ1 : ∀ᶠ k in atTop, 0 < ρ k ∧ ρ k ≤ 1) (z : ℝ × Rd d) :
    Tendsto (fun k => operator_limit_diff φ (ρ k) z) atTop (𝓝 (adjOp φ z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc0 : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
  obtain ⟨C, hC, hT⟩ := LatticeProb.uniform_taylor_remainder_of_contDiff_compactSupport hf hc
    (show 0 < ε / (2 * (2 * (d : ℝ) + 1)) by positivity)
  set q := fderiv ℝ (fderiv ℝ φ) z (1, 0) (1, 0) with hq
  have hsq : Tendsto (fun k => ρ k ^ 2) atTop (𝓝 0) := by
    simpa using hρ.pow 2
  have h1 : Tendsto (fun k => (2 * (d : ℝ) + 1) * C * ρ k ^ 2 +
      (2 * (d : ℝ) + 1) / 2 * ρ k ^ 2 * |q|) atTop (𝓝 0) := by
    simpa using (hsq.const_mul ((2 * (d : ℝ) + 1) * C)).add
      ((hsq.const_mul ((2 * (d : ℝ) + 1) / 2)).mul_const |q|)
  filter_upwards [hρ1, h1.eventually (Iio_mem_nhds (half_pos hε))] with k hk hk2
  have h2 := operator_limit_taylor φ hf _ C (by positivity) hC hT _ hk.1 hk.2 z
  rw [← hq] at h2
  have h3 : (2 * (d : ℝ) + 1) * (ε / (2 * (2 * (d : ℝ) + 1)) + C * ρ k ^ 2)
      = ε / 2 + (2 * (d : ℝ) + 1) * C * ρ k ^ 2 := by
    field_simp
  rw [h3] at h2
  have h4 : |(2 * (d : ℝ) + 1) / 2 * ρ k ^ 2 * q|
      = (2 * (d : ℝ) + 1) / 2 * ρ k ^ 2 * |q| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (d : ℝ) + 1) / 2 * ρ k ^ 2)]
  have h5 : |operator_limit_diff φ (ρ k) z - adjOp φ z|
      ≤ |operator_limit_diff φ (ρ k) z - (adjOp φ z + (2 * (d : ℝ) + 1) / 2 * ρ k ^ 2 * q)|
        + |(2 * (d : ℝ) + 1) / 2 * ρ k ^ 2 * q| := by
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    ring
  rw [Real.dist_eq]
  have hk2' : (2 * (d : ℝ) + 1) * C * ρ k ^ 2 + (2 * (d : ℝ) + 1) / 2 * ρ k ^ 2 * |q|
      < ε / 2 := hk2
  linarith [h5, h4, h2]

private theorem operator_limit_unif (φ : ℝ × Rd d → ℝ) (hf : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ E : ℝ, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ z, |operator_limit_diff φ ρ z| ≤ E := by
  obtain ⟨A, hA⟩ := operator_limit_adj φ hf hc
  obtain ⟨M, hB⟩ := operator_limit_second φ hf hc (1, 0)
  obtain ⟨C, hC, hT⟩ :=
    LatticeProb.uniform_taylor_remainder_of_contDiff_compactSupport hf hc one_pos
  refine ⟨(2 * (d : ℝ) + 1) * (1 + C) + (A + (2 * (d : ℝ) + 1) / 2 * M),
    fun ρ h0 h1 z => ?_⟩
  have h2 := operator_limit_taylor φ hf 1 C zero_le_one hC hT ρ h0 h1 z
  have hc0 : (0 : ℝ) ≤ (2 * (d : ℝ) + 1) / 2 := by positivity
  have h6 : ρ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  set q := fderiv ℝ (fderiv ℝ φ) z (1, 0) (1, 0) with hq
  have h7 : |(2 * (d : ℝ) + 1) / 2 * ρ ^ 2 * q| ≤ (2 * (d : ℝ) + 1) / 2 * M := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc0 (sq_nonneg ρ))]
    exact mul_le_mul (mul_le_of_le_one_right hc0 h6) (hB z) (abs_nonneg _) hc0
  have h8 : (2 * (d : ℝ) + 1) * (1 + C * ρ ^ 2) ≤ (2 * (d : ℝ) + 1) * (1 + C) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_of_le_one_right hC h6
    linarith
  have h9 := abs_sub_abs_le_abs_sub (operator_limit_diff φ ρ z)
    (adjOp φ z + (2 * (d : ℝ) + 1) / 2 * ρ ^ 2 * q)
  have h10 := (abs_add_le (adjOp φ z) ((2 * (d : ℝ) + 1) / 2 * ρ ^ 2 * q)).trans
    (add_le_add (hA z) h7)
  linarith [h9, h10, h2.trans h8]

private theorem operator_limit_off (φ : ℝ × Rd d → ℝ) (δ ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    (h2 : ρ ≤ δ) (z : ℝ × Rd d) (hz : z ∉ Metric.cthickening δ (tsupport φ)) :
    operator_limit_diff φ ρ z = 0 := by
  have h3 : ∀ h : ℝ × Rd d, ‖h‖ ≤ ρ → φ (z + h) = 0 := by
    intro h hh
    refine image_eq_zero_of_notMem_tsupport fun hmem => hz ?_
    refine Metric.mem_cthickening_of_dist_le z (z + h) δ _ hmem ?_
    rw [dist_self_add_right]
    exact hh.trans h2
  have h4 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hz (Metric.self_subset_cthickening _ h)
  have h5 : φ (z + ρ ^ 2 • (1, 0)) = 0 := by
    refine h3 _ ?_
    have h6 : ρ ^ 2 ≤ ρ := by nlinarith
    have ha : ‖((1, 0) : ℝ × Rd d)‖ = 1 := by simp [Prod.norm_def]
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h6
  have h7 := fun i : Fin d => operator_limit_norm ρ h0.le h1 i
  unfold operator_limit_diff
  rw [h4, h5, sub_zero, zero_add, Finset.sum_eq_zero, mul_zero]
  intro i _
  rw [h3 _ (h7 i).2.1, h3 _ (h7 i).2.2, sub_zero, add_zero]

private theorem operator_limit_adj_off (φ : ℝ × Rd d → ℝ) (hf : ContDiff ℝ 2 φ)
    (z : ℝ × Rd d) (hz : z ∉ tsupport φ) : adjOp φ z = 0 := by
  have h1 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ hz
  have h2 : fderiv ℝ (fderiv ℝ φ) z = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h => hz (tsupport_fderiv_subset ℝ h)
  have h3 : ∑ i : Fin d, hess φ z i i = 0 := Finset.sum_eq_zero fun i _ => by
    rw [operator_limit_hess φ hf z i, h2, zero_apply, zero_apply]
  unfold adjOp dt
  rw [h3, h1, zero_apply, mul_zero, add_zero]

private theorem operator_limit_near (η : Config d) (m : ℕ → ℕ) (w : ℝ × Rd d → ℝ)
    (K : Set (ℝ × Rd d)) (hK : IsCompact K)
    (hU : TendstoUniformlyOn (fun k => wbar η (m k)) w atTop K) :
    ∃ W : ℝ, ∀ᶠ k in atTop, ∀ z ∈ K, |wbar η (m k) z| ≤ W := by
  have h1 := Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos
  obtain ⟨k0, hk0⟩ := h1.exists
  obtain ⟨C, hC⟩ := operator_limit_bdd η (m k0) K hK
  refine ⟨C + 2, h1.mono fun k hk z hz => ?_⟩
  have h2 := hk0 z hz
  have h3 := hk z hz
  rw [Real.dist_eq, abs_lt] at h2 h3
  have h4 := abs_le.1 (hC z hz)
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

private theorem operator_limit_cont (φ : ℝ × Rd d → ℝ) (hc : Continuous φ) (ρ : ℝ) :
    Continuous (operator_limit_diff φ ρ) := by
  unfold operator_limit_diff
  fun_prop

/-- Step 2, the operator. -/
theorem operator_limit (hd : 1 ≤ d) (η : Config d) (ηmin ηmax : ℤ) (_hη : Bdd ηmin ηmax η)
    (_hmax : ηmax ≤ 2 * (d : ℤ)) (m : ℕ → ℕ) (hm : StrictMono m) (w : ℝ × Rd d → ℝ)
    (hw : ConvergesLocally η m w) (φ : ℝ × Rd d → ℝ) (hφ : IsTest φ) :
    Tendsto (fun k => ∫ z, (sbar η (m k) z - etabar η (m k) z) * φ z) atTop
      (𝓝 (∫ z, w z * adjOp φ z)) := by
  have hf : ContDiff ℝ 2 φ :=
    hφ.smooth.of_le
      (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)
  have hR : Tendsto (fun k => Rn d (m k)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((d : ℝ) + 2))).comp
      tendsto_natCast_atTop_atTop).comp hm.tendsto_atTop
  have hρ : Tendsto (fun k => (Rn d (m k))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have hopen : IsOpen (Half d) := isOpen_lt continuous_const continuous_fst
  obtain ⟨δ, δpos, hδ⟩ := hφ.compact.isCompact.exists_cthickening_subset_open hopen hφ.supp
  set K := Metric.cthickening δ (tsupport φ) with hK
  have hKc : IsCompact K := hφ.compact.isCompact.cthickening
  have hKD : K ⊆ Dom d := by
    intro z hz
    have h1 : 0 < z.1 := hδ hz
    refine ⟨h1.le, fun h => ?_⟩
    rw [h] at h1
    exact lt_irrefl _ h1
  have hU := hw K hKD hKc
  obtain ⟨W, hW⟩ := operator_limit_near η m w K hKc hU
  have hsmall : ∀ᶠ k in atTop, 0 < (Rn d (m k))⁻¹ ∧ (Rn d (m k))⁻¹ ≤ 1 ∧
      (Rn d (m k))⁻¹ ≤ δ := by
    filter_upwards [hR.eventually_gt_atTop 0, hρ.eventually (Iic_mem_nhds one_pos),
      hρ.eventually (Iic_mem_nhds δpos)] with k h1 h2 h3
    exact ⟨inv_pos.2 h1, h2, h3⟩
  obtain ⟨E, hE⟩ := operator_limit_unif φ hf hφ.compact
  have hoff : ∀ᶠ k in atTop, ∀ z ∉ K, operator_limit_diff φ (Rn d (m k))⁻¹ z = 0 :=
    hsmall.mono fun k hk z hz => operator_limit_off φ δ _ hk.1 hk.2.1 hk.2.2 z hz
  -- dominated convergence
  have hmain : Tendsto
      (fun k => ∫ z, wbar η (m k) z * operator_limit_diff φ (Rn d (m k))⁻¹ z) atTop
      (𝓝 (∫ z, w z * adjOp φ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (K.indicator fun _ => W * E) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun k => ?_
      exact ((operator_limit_meas η (m k)).mul
        (operator_limit_cont φ hf.continuous _).measurable).aestronglyMeasurable
    · filter_upwards [hW, hsmall, hoff] with k h1 h2 h3
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem hz, norm_mul]
        exact mul_le_mul (h1 z hz) (hE _ h2.1 h2.2.1 z) (norm_nonneg _)
          ((abs_nonneg _).trans (h1 z hz))
      · rw [Set.indicator_of_notMem hz, h3 z hz, mul_zero, norm_zero]
    · exact (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator
        hKc.isClosed.measurableSet
    · refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ K
      · exact (hU.tendsto_at hz).mul (operator_limit_lim φ hf hφ.compact _ hρ
          (hsmall.mono fun k hk => ⟨hk.1, hk.2.1⟩) z)
      · have h0 : adjOp φ z = 0 := operator_limit_adj_off φ hf z fun h =>
          hz (Metric.self_subset_cthickening _ h)
        rw [h0, mul_zero]
        refine tendsto_const_nhds.congr' (hoff.mono fun k hk => ?_)
        simp only [hk z hz, mul_zero]
  refine hmain.congr' ((hR.eventually_gt_atTop 0).mono fun k hk => ?_)
  exact (operator_limit_move η (m k) hk.ne' φ hφ).symm

end DirectedSandpile
