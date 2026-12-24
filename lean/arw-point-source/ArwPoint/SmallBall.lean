/-
The inner ball near the origin. A site of a small box without jumps sees, among the walks of the
particles of the source, only walks which belong to the second part of the stabilization: these are
dominated by the walks of one particle per site in the unused instructions. The two counts
concentrate about means of different sizes.
-/
import ArwDensity.StackProb
import ArwPoint.EtaCells
import ArwPoint.SmallBallWalk
import ArwPoint.T5Bounds

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- A count with mean `w` and a count with mean at most `w / 4` are in the wrong order only if one
of the two deviates. -/
private lemma deviates_of_le {Z T : ℕ∞} {w wT : ℝ} (hle : Z ≤ T) (hwT : wT ≤ w / 4) :
    (∀ k : ℕ, Z = k → w / 4 ≤ |(k : ℝ) - w|) ∨ ∀ k : ℕ, T = k → w / 2 ≤ |(k : ℝ) - wT| := by
  refine or_iff_not_imp_left.2 fun h m hm => ?_
  push Not at h
  obtain ⟨k, hk, hlt⟩ := h
  have hkm : (k : ℝ) ≤ m := by
    rw [hk, hm] at hle
    exact_mod_cast hle
  have := (abs_lt.1 hlt).1
  exact le_trans (by linarith) (le_abs_self _)

/-- The exponent of the concentration bound, for a deviation of the order of the large mean. -/
private lemma exp_bound {c cG w t s lg R : ℝ} (hc : 0 < c) (hcG : 0 < cG) (hR : 0 < R)
    (hw : cG * R ^ 2 ≤ w) (hlg : 0 < lg) (hlgR : lg ≤ 6 * R) (hts : w / 20 ≤ t ^ 2 / s) :
    2 * Real.exp (-c * t ^ 2 / (lg * s)) ≤ 2 * Real.exp (-(c * cG / 120) * R) := by
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
  have hw0 : 0 ≤ w := le_trans (by positivity) hw
  have h1 : cG * R / 120 ≤ w / 20 / lg := by
    rw [le_div_iff₀ hlg]
    have h2 : cG * R / 120 * lg ≤ cG * R / 120 * (6 * R) :=
      mul_le_mul_of_nonneg_left hlgR (by positivity)
    nlinarith
  have h3 : w / 20 / lg ≤ t ^ 2 / s / lg := div_le_div_of_nonneg_right hts hlg.le
  have h4 : -c * t ^ 2 / (lg * s) = -c * (t ^ 2 / s / lg) := by
    rw [div_div, mul_comm s lg, mul_div_assoc]
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h3) hc.le
  nlinarith

theorem SmallBall_holds : SmallBall := by
  intro hW hGB hGP hFA hFS hAP hWM hBF d _ hd lam hlam ρ _ _
  have hd0 : d ≠ 0 := NeZero.ne d
  have hprob : IsProbabilityMeasure (instrMeasure d lam) := by
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 hd0) hlam
    unfold instrMeasure
    infer_instance
  obtain ⟨c, hc, hdev⟩ := walk_dev_nbox hW hd
  obtain ⟨cG, CG, hcG, -, HGP⟩ := hGP d hd
  obtain ⟨CB, hCB, HGB⟩ := hGB d hd
  refine ⟨min 1 (cG / (36 * CB)), lt_min one_pos (by positivity), fun b' hb' hbb => ?_⟩
  have hb1 : b' ≤ 1 := hbb.trans (min_le_left _ _)
  have hb2 : b' ≤ cG / (36 * CB) := hbb.trans (min_le_right _ _)
  set a : ℝ := c * cG / 120 with ha
  have ha0 : 0 < a := by positivity
  refine expSmall_of_eventually _ (half_pos ha0) ?_
  have hpoly : ∀ᶠ R : ℕ in atTop,
      (R : ℝ) ^ (2 * d) * Real.exp (-(a / 2) * R) ≤ (4 * (4 : ℝ) ^ d)⁻¹ := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * d : ℕ) : ℝ) (a / 2)
      (half_pos ha0)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < (4 * (4 : ℝ) ^ d)⁻¹ by positivity)]
      with R hR
    simpa only [Function.comp, Real.rpow_natCast] using hR
  filter_upwards [hpoly, eventually_ge_atTop ⌈2 / b'⌉₊, eventually_ge_atTop 1] with R hR hRb hR1
  set L := ⌊b' * R⌋₊ with hL
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R := by linarith
  have h2 : (2 : ℝ) ≤ b' * R := by
    have h := (div_le_iff₀ hb').1 ((Nat.le_ceil (2 / b')).trans (Nat.cast_le.2 hRb))
    linarith
  have hL2 : 2 ≤ L := Nat.le_floor (by exact_mod_cast h2)
  have hLb : (L : ℝ) ≤ b' * R := Nat.floor_le (by positivity)
  have hLr : (L : ℝ) ≤ R := hLb.trans (mul_le_of_le_one_left hR0.le hb1)
  have hLR : L ≤ R := by exact_mod_cast hLr
  set V := nbox (0 : Site d) L with hV
  have h0V : (0 : Site d) ∈ V := by simp [hV, nbox]
  have hsubV : nbox (0 : Site d) (L / 2) ⊆ V := by
    intro x hx
    simp only [hV, nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply] at hx ⊢
    intro i
    have := hx i
    have : ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
    omega
  -- the instructions of a.e. configuration
  have hae : ∀ᵐ ins ∂instrMeasure d lam, ∀ n : ℕ,
      (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (Pi.single 0 n, ins) x ≠ ⊤ :=
    ae_all_iff.2 fun n => hBF d (by omega) lam hlam V (Pi.single 0 n)
  set N : Set (Site d → ℕ → Instr d) := {ins | ¬ ∀ n : ℕ,
    (∀ y, {j | ins y j ≠ none}.Infinite) ∧ ∀ x, odoV d V (Pi.single 0 n, ins) x ≠ ⊤} with hN
  have hN0 : instrMeasure d lam N = 0 := ae_iff.1 hae
  -- the two walk counts
  let arr : (Site d → ℕ → Instr d) → Site d → ℕ → Fin d × Bool := (arwModel d lam).arrow
  have harr : Measurable arr := (hAP d lam hlam).1
  have hmap : (instrMeasure d lam).map arr = arrowMeasure d := (hAP d lam hlam).2
  have harrle : ∀ s, instrMeasure d lam (arr ⁻¹' s) ≤ arrowMeasure d s := by
    intro s
    rw [← hmap]
    exact Measure.le_map_apply harr.aemeasurable s
  let sh : ℕ → (Site d → ℕ → Instr d) → (Site d → ℕ → Instr d) := fun n ins =>
    shiftIns d (fun y => (fillOdo d V (Pi.single 0 n, ins) y).toNat) ins
  have hsh : ∀ n, MeasurePreserving (sh n) (instrMeasure d lam) (instrMeasure d lam) :=
    fun n => hFS d lam hlam V (Pi.single 0 n) (hae.mono fun ins h => (h n).2)
  let Bad : ℕ → Site d → Set (Site d → ℕ → Instr d) := fun n x =>
    {ins | walkOdo d V (Pi.single 0 n) (arr ins) x ≤ walkOdo d V (fun _ => 1) (arr (sh n ins)) x}
  have hbad : ∀ n, R ^ d ≤ n → ∀ x ∈ nbox (0 : Site d) (L / 2),
      instrMeasure d lam (Bad n x) ≤ ENNReal.ofReal (4 * Real.exp (-a * R)) := by
    intro n hn x hx
    have hxV : x ∈ V := hsubV hx
    set w := meanVisits d V (Pi.single 0 n) ⟨x, hxV⟩ with hw
    set wT := meanVisits d V (fun _ => 1) ⟨x, hxV⟩ with hwT
    -- the mean of the walks from the source
    have hwlow : cG * (R : ℝ) ^ 2 ≤ w := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
      have hg : cG * (L : ℝ) ^ ((2 : ℤ) - d) ≤ greenAt d V 0 x := by
        have h := (HGP L hL2).2 x (by rwa [← nbox_zero_eq_box])
        rwa [← nbox_zero_eq_box] at h
      have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      have hz : (L : ℝ) ^ ((2 : ℤ) - d) = ((L : ℝ) ^ k)⁻¹ := by
        rw [show (2 : ℤ) - d = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
      have hz' : ((R : ℝ) ^ k)⁻¹ ≤ ((L : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hL0.le hLr k)
      have hnr : (R : ℝ) ^ d ≤ n := by exact_mod_cast hn
      have hprod : (R : ℝ) ^ d * (cG * ((R : ℝ) ^ k)⁻¹) = cG * (R : ℝ) ^ 2 := by
        rw [hk, pow_add]
        field_simp
      rw [hw, meanVisits_single_source h0V n hxV, ← hprod]
      exact mul_le_mul hnr
        (le_trans (mul_le_mul_of_nonneg_left (hz ▸ hz') hcG.le) hg) (by positivity)
        (Nat.cast_nonneg n)
    have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hwlow
    -- the mean of one particle per site
    have hside : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * (b' * R) := by
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
      push_cast
      linarith
    have hsubc : V ⊆ ArwDensity.shift d (fun _ => -(L : ℤ)) (cube d (2 * L + 1)) := by
      rw [hV, nbox_zero_eq_shift_cube]
    have hGBV := HGB (2 * L + 1) (by omega) _ V hsubc
    have hwTeq : wT = pot d V (fun _ => 1) ⟨x, hxV⟩ := by
      simp [hwT, meanVisits]
    have hwT0 : 0 ≤ wT := by
      rw [hwTeq]
      simp only [pot, Matrix.mulVec, dotProduct, mul_one]
      exact Finset.sum_nonneg fun i _ => (hGBV.2 ⟨x, hxV⟩ i).1
    have hwTup : wT ≤ w / 4 := by
      have h1 : wT ≤ CB * (3 * (b' * R)) ^ 2 := by
        rw [hwTeq]
        refine (hGBV.1 ⟨x, hxV⟩).trans (mul_le_mul_of_nonneg_left ?_ hCB.le)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hside 2
      have h3 : b' * (36 * CB) ≤ cG := (le_div_iff₀ (by positivity)).1 hb2
      have h4 : b' ^ 2 * (36 * CB) ≤ cG := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h3
        nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (R : ℝ))
      nlinarith
    -- the two deviations
    set lg := Real.log (2 * ((2 * L + 1 : ℕ) : ℝ)) with hlg
    have hm1 : (1 : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * L + 1 by omega)
    have hlg0 : 0 < lg := Real.log_pos (by linarith)
    have hlgR : lg ≤ 6 * R := by
      have h1 : lg ≤ 2 * ((2 * L + 1 : ℕ) : ℝ) := Real.log_le_self (by positivity)
      have h3 : b' * R ≤ R := mul_le_of_le_one_left hR0.le hb1
      linarith
    have hA : instrMeasure d lam (arr ⁻¹' {α | ∀ k : ℕ, walkOdo d V (Pi.single 0 n) α x = k →
        w / 4 ≤ |(k : ℝ) - w|}) ≤ ENNReal.ofReal (2 * Real.exp (-a * R)) := by
      refine (harrle _).trans ((hdev L _ x hxV (w / 4) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_))
      refine exp_bound hc hcG hR0 hwlow hlg0 hlgR (le_of_eq ?_)
      change w / 20 = (w / 4) ^ 2 / (w + w / 4)
      field_simp
      ring
    have hB : instrMeasure d lam (sh n ⁻¹' (arr ⁻¹' {α | ∀ k : ℕ,
        walkOdo d V (fun _ => 1) α x = k → w / 2 ≤ |(k : ℝ) - wT|}))
        ≤ ENNReal.ofReal (2 * Real.exp (-a * R)) := by
      have h1 : ∀ s, instrMeasure d lam (sh n ⁻¹' s) ≤ instrMeasure d lam s := by
        intro s
        conv_rhs => rw [← (hsh n).map_eq]
        exact Measure.le_map_apply (hsh n).measurable.aemeasurable s
      refine (h1 _).trans ((harrle _).trans ((hdev L _ x hxV (w / 2) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)))
      refine exp_bound hc hcG hR0 hwlow hlg0 hlgR ?_
      change w / 20 ≤ (w / 2) ^ 2 / (wT + w / 2)
      rw [le_div_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hwTup hw0.le
      nlinarith
    have hsub : Bad n x ⊆ (arr ⁻¹' {α | ∀ k : ℕ, walkOdo d V (Pi.single 0 n) α x = k →
          w / 4 ≤ |(k : ℝ) - w|}) ∪
        (sh n ⁻¹' (arr ⁻¹' {α | ∀ k : ℕ, walkOdo d V (fun _ => 1) α x = k →
          w / 2 ≤ |(k : ℝ) - wT|})) :=
      fun ins hins => deviates_of_le hins hwTup
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the union over the number of particles and the site
  have hcover : {ins : Site d → ℕ → Instr d | ∃ n : ℕ, R ^ d ≤ n ∧ n < (R + 1) ^ d ∧
      ∃ x : Site d, (supNorm x : ℝ) ≤ b' * R / 2 ∧
        (arwModel d lam).jumps V (Pi.single 0 n) ins x = 0}
      ⊆ N ∪ ⋃ n ∈ Finset.Ico (R ^ d) ((R + 1) ^ d), ⋃ x ∈ nbox (0 : Site d) (L / 2), Bad n x := by
    rintro ins ⟨n, hn1, hn2, x, hx, hj⟩
    by_cases hins : ins ∈ N
    · exact Or.inl hins
    refine Or.inr ?_
    have hgood := not_not.1 hins n
    have hsup : supNorm x ≤ L / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      refine Nat.le_floor ?_
      push_cast
      linarith
    have hxh : x ∈ nbox (0 : Site d) (L / 2) := by
      simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]
      intro i
      have h : (x i).natAbs ≤ L / 2 :=
        le_trans (Finset.le_sup (f := fun k => (x k).natAbs) (Finset.mem_univ i)) hsup
      omega
    refine Set.mem_iUnion₂.2 ⟨n, Finset.mem_Ico.2 ⟨hn1, hn2⟩, Set.mem_iUnion₂.2 ⟨x, hxh, ?_⟩⟩
    exact walk_le_of_no_jumps hFA hWM lam V _ ins hgood.1 hgood.2 (hsubV hxh) hj
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  rw [hN0, zero_add]
  have hsum : instrMeasure d lam
        (⋃ n ∈ Finset.Ico (R ^ d) ((R + 1) ^ d), ⋃ x ∈ nbox (0 : Site d) (L / 2), Bad n x)
      ≤ ∑ n ∈ Finset.Ico (R ^ d) ((R + 1) ^ d), ∑ x ∈ nbox (0 : Site d) (L / 2),
          ENNReal.ofReal (4 * Real.exp (-a * R)) := by
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    exact hbad n (Finset.mem_Ico.1 hn).1 x hx
  refine hsum.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, card_nbox_zero]
  have hc1 : (((R + 1) ^ d - R ^ d : ℕ) : ℝ) ≤ (2 * (R : ℝ)) ^ d := by
    have h : (R + 1) ^ d - R ^ d ≤ (2 * R) ^ d :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_left (by omega) d)
    exact_mod_cast h
  have hc2 : (((2 * (L / 2) + 1) ^ d : ℕ) : ℝ) ≤ (2 * (R : ℝ)) ^ d := by
    have h : (2 * (L / 2) + 1) ^ d ≤ (2 * R) ^ d := Nat.pow_le_pow_left (by omega) d
    exact_mod_cast h
  rw [← ENNReal.ofReal_natCast ((R + 1) ^ d - R ^ d),
    ← ENNReal.ofReal_natCast ((2 * (L / 2) + 1) ^ d), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp (-a * R) = Real.exp (-(a / 2) * R) * Real.exp (-(a / 2) * R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : (2 * (R : ℝ)) ^ d * (2 * (R : ℝ)) ^ d = (4 : ℝ) ^ d * (R : ℝ) ^ (2 * d) := by
    rw [← mul_pow, show 2 * d = d + d by ring, pow_add, ← mul_pow, ← mul_pow]
    congr 1
    ring
  have h41 : 4 * (4 : ℝ) ^ d * ((R : ℝ) ^ (2 * d) * Real.exp (-(a / 2) * R)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hR (show (0 : ℝ) ≤ 4 * (4 : ℝ) ^ d by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at h
  calc (((R + 1) ^ d - R ^ d : ℕ) : ℝ) * ((((2 * (L / 2) + 1) ^ d : ℕ) : ℝ)
        * (4 * Real.exp (-a * R)))
      ≤ (2 * (R : ℝ)) ^ d * ((2 * (R : ℝ)) ^ d * (4 * Real.exp (-a * R))) := by
        refine mul_le_mul hc1 (mul_le_mul_of_nonneg_right hc2 (by positivity)) (by positivity)
          (by positivity)
    _ = 4 * (4 : ℝ) ^ d * ((R : ℝ) ^ (2 * d) * Real.exp (-(a / 2) * R))
          * Real.exp (-(a / 2) * R) := by
        rw [← mul_assoc ((2 * (R : ℝ)) ^ d), hpow, he]
        ring
    _ ≤ Real.exp (-(a / 2) * R) := mul_le_of_le_one_left (Real.exp_pos _).le h41

end ArwPoint
