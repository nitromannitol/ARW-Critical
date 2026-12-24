/-
The long-jump component: it lies below what is left of the step law outside the local part, and
some mass remains.
-/
import LongRange.SplitBounds

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace Split

variable {d : ℕ} {lam c₀ C₀ α : ℝ}

/-! ## Boxes and offsets -/

lemma zBox_eq (sc : Scale) (n : ℕ) :
    zBox d sc n = ↑(Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-((side d sc n : ℤ) / 8)) ((side d sc n : ℤ) / 8)) := by
  ext z
  simp only [zBox, Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  rw [← abs_le, Int.le_ediv_iff_mul_le (by norm_num), mul_comm]

lemma zBox_card (sc : Scale) (n : ℕ) :
    (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-((side d sc n : ℤ) / 8)) ((side d sc n : ℤ) / 8)).card
      = (2 * (side d sc n / 8) + 1) ^ d := by
  have h : (Finset.Icc (-((side d sc n : ℤ) / 8)) ((side d sc n : ℤ) / 8)).card
      = 2 * (side d sc n / 8) + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Fintype.card_piFinset, Finset.prod_const, h, Finset.card_univ, Fintype.card_fin]

/-- A point `M J + z - w` of the long-jump component is far and not too far. -/
lemma geom (M : ℕ) (J z w : Site d) (hJ : J ≠ 0) (hz : ∀ i, 8 * |z i| ≤ (M : ℤ))
    (hw : ∀ i, 4 * |w i| ≤ (M : ℤ)) :
    5 * (M : ℝ) / 8 ≤ euclNorm ((M : ℤ) • J + z - w) ∧
      euclNorm ((M : ℤ) • J + z - w) ≤ (1 + Real.sqrt d) * M * euclNorm J ∧ 1 ≤ euclNorm J := by
  obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
    by_contra h
    push Not at h
    exact hJ (funext h)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hzR : ∀ i, |(z i : ℝ)| ≤ (M : ℝ) / 8 := fun i => by
    have : (8 : ℝ) * |(z i : ℝ)| ≤ M := by exact_mod_cast hz i
    linarith
  have hwR : ∀ i, |(w i : ℝ)| ≤ (M : ℝ) / 4 := fun i => by
    have : (4 : ℝ) * |(w i : ℝ)| ≤ M := by exact_mod_cast hw i
    linarith
  have hJi : (1 : ℝ) ≤ |(J i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hJ1 : 1 ≤ euclNorm J := hJi.trans (coord J i)
  refine ⟨?_, ?_, hJ1⟩
  · refine le_trans ?_ (coord _ i)
    have e : ((((M : ℤ) • J + z - w) i : ℤ) : ℝ) = (M : ℝ) * J i + z i - w i := by
      simp
    rw [e]
    have h1 : (M : ℝ) ≤ |(M : ℝ) * J i| := by
      rw [abs_mul, abs_of_nonneg hM]
      exact le_mul_of_one_le_right hM hJi
    have h2 : |(M : ℝ) * J i| ≤ |(M : ℝ) * J i + z i - w i| + |(z i : ℝ)| + |(w i : ℝ)| := by
      have e2 : (M : ℝ) * J i = ((M : ℝ) * J i + z i - w i) - z i + w i := by ring
      conv_lhs => rw [e2]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h3 := hzR i
    have h4 := hwR i
    linarith
  · have hz' := box_norm z _ (by positivity) hzR
    have hw' := box_norm w _ (by positivity) hwR
    have hsd := Real.sqrt_nonneg (d : ℝ)
    have htri : euclNorm ((M : ℤ) • J + z - w) ≤ (M : ℝ) * euclNorm J + euclNorm z + euclNorm w := by
      rw [euclNorm_eq, euclNorm_eq J, euclNorm_eq z, euclNorm_eq w]
      have e : (WithLp.toLp 2 (fun i => ((((M : ℤ) • J + z - w) i : ℤ) : ℝ))
            : EuclideanSpace ℝ (Fin d))
          = (M : ℝ) • WithLp.toLp 2 (fun i => (J i : ℝ)) + WithLp.toLp 2 (fun i => (z i : ℝ))
            - WithLp.toLp 2 (fun i => (w i : ℝ)) := by
        ext j
        simp
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
      rw [norm_smul, Real.norm_of_nonneg hM]
    have h5 : Real.sqrt d * M ≤ Real.sqrt d * M * euclNorm J :=
      le_mul_of_one_le_right (mul_nonneg hsd hM) hJ1
    have h6 : 0 ≤ Real.sqrt d * M := mul_nonneg hsd hM
    nlinarith

/-! ## The component -/

set_option maxHeartbeats 600000 in
-- the pointwise bound of the component
lemma comp_facts (hS : Setting d lam c₀ C₀ α) (n : ℕ) (hn : 1 ≤ n) :
    let sc := scaleOf d lam c₀ α
    0 ≤ omegaN d sc n ∧ IsProbabilityMeasure (zLaw d sc n) ∧
      (∀ w, IsProbabilityMeasure (compLaw d sc n w)) ∧
      (∀ w ∈ wBox d sc n, ENNReal.ofReal (omegaN d sc n) • compLaw d sc n w
        ≤ (dLaw d sc (n - 1)).restrict (locSet d sc n)ᶜ) ∧
      pN d sc n + omegaN d sc n < 1 := by
  intro sc
  have := step_prob hS
  have hε0 := eps_pos hS
  have hP := step_le hS
  have hd : 1 ≤ d := hS.1
  have hc0 : 0 < c₀ := hS.2.2.1.1
  have hα0 : 0 < α := hS.2.2.2.1.1
  have hα1 : α ≤ 1 := hS.2.2.2.1.2.trans (by norm_num)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨-, -, hM200, -, hcthi, hct1, hrhoct, -⟩ := scale_facts hS n
  set ε := eps d α with hε
  set M : ℕ := side d sc n with hM
  have hM0 : (0 : ℝ) < M := by linarith
  set ct : ℝ := cut d sc n with hct
  set loc : Set (Site d) := locSet d sc n with hloc
  set D : Measure (Site d) := dLaw d sc (n - 1) with hD
  have : IsProbabilityMeasure D := d_prob hS _
  have hDp : ∀ m, IsProbabilityMeasure (dLaw d sc m) := d_prob hS
  have := hDp n
  set A : ℕ → Set (Site d) := fun m => {y | rho d m < euclNorm y} with hA
  set T : ℕ → ℝ := fun m => tailMass d α (rho d m) with hT
  have hT0 : ∀ m, 0 < T m := tail_pos hS
  have hTle : ∀ m, T m ≤ 1 := fun m => tail_le_one hS _
  have hTlo : ∀ m, 1 ≤ m → c₀ * rho d m ^ (-α) ≤ T m := fun m hm =>
    (tail_bounds hS _ (one_le_rho d m hm)).1
  have hDat : ∀ m y, y ∈ A m → (dLaw d sc m).real {y} = stepP α y / T m := fun m y hy =>
    d_real hS m y hy
  have hDat0 : ∀ m y, y ∉ A m → (dLaw d sc m).real {y} = 0 := fun m y hy => d_real0 m y hy
  have h1pg : 1 - pN d sc n ≤ gOf lam / 8 := one_sub_p hS n hn
  have hg1 : gOf lam ≤ 1 / 2 := by
    have hlam : 0 < lam := hS.2.1
    have : 0 ≤ lam / (1 + lam) := div_nonneg hlam.le (by linarith)
    rw [gOf, uOf, sOf]
    linarith
  set p : ℝ := pN d sc n with hp
  have hpD : p = D.real loc := rfl
  have hp15 : 15 / 16 ≤ p := by linarith
  have h1p : 1 - p = D.real locᶜ := by
    rw [measureReal_compl .of_discrete, probReal_univ, hpD]
  have hDlocc : D locᶜ = ENNReal.ofReal (1 - p) := by rw [h1p, ofReal_measureReal]
  -- the weight of the long jumps
  set om : ℝ := omegaN d sc n with hom
  have homdef : om = kappaOf d c₀ * (M : ℝ) ^ (-α) * rho d n ^ (-α) := rfl
  have hB1 : (1 : ℝ) ≤ 1 + Real.sqrt d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hκ0 : 0 < kappaOf d c₀ := by
    have : (0 : ℝ) < 1 + Real.sqrt d := one_pos.trans_le hB1
    rw [kappaOf]
    positivity
  have hρn0 : 0 < rho d n := one_pos.trans_le (one_le_rho d n hn)
  have hom0 : 0 ≤ om := by
    rw [homdef]
    have := Real.rpow_nonneg hρn0.le (-α)
    have := Real.rpow_nonneg hM0.le (-α)
    positivity
  -- the long-jump component
  have hzfin : (zBox d sc n).Finite := by
    rw [zBox_eq]
    exact Finset.finite_toSet _
  have hzne : (zBox d sc n).Nonempty := ⟨0, fun i => by simp⟩
  have hzp : IsProbabilityMeasure (zLaw d sc n) := isProbabilityMeasure_uniformOn hzfin hzne
  have hzat : ∀ z, (zLaw d sc n).real {z} ≤ (8 / (M : ℝ)) ^ d := by
    intro z
    set F : Finset (Site d) := Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-((M : ℤ) / 8)) ((M : ℤ) / 8) with hF
    have hbox : zBox d sc n = ↑F := zBox_eq sc n
    have hcard : F.card = (2 * (M / 8) + 1) ^ d := zBox_card sc n
    have h1 : zLaw d sc n {z} ≤ ((F.card : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [zLaw, uniformOn, cond_apply hzfin.measurableSet, hbox, Measure.count_apply_finset]
      refine (mul_le_mul' le_rfl ?_).trans_eq (mul_one _)
      exact (measure_mono Set.inter_subset_right).trans_eq (Measure.count_singleton z)
    have hMnat : 200 ≤ M := by exact_mod_cast hM200
    have h2 : (M : ℝ) / 8 ≤ (2 * (M / 8) + 1 : ℕ) := by
      have : M ≤ 8 * (2 * (M / 8) + 1) := by omega
      have h3 : (M : ℝ) ≤ 8 * ((2 * (M / 8) + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hFpos : 0 < F.card := by
      rw [hcard]
      positivity
    have h4 : (zLaw d sc n).real {z} ≤ ((F.card : ℝ))⁻¹ := by
      have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hFpos.ne')) h1
      rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast] at this
    refine h4.trans ?_
    rw [hcard, Nat.cast_pow, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [show (8 : ℝ) / M = ((M : ℝ) / 8)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) h2
  have hfm : ∀ w : Site d, Measurable fun q : Site d × Site d => (M : ℤ) • q.1 + q.2 - w :=
    fun w => .of_discrete
  have hcp : ∀ w, IsProbabilityMeasure (compLaw d sc n w) := fun w => by
    unfold compLaw
    infer_instance
  -- what the component charges
  have hcsupp : ∀ w ∈ wBox d sc n, ∀ Δ, compLaw d sc n w {Δ} ≠ 0 →
      ∃ J z : Site d, J ∈ A n ∧ z ∈ zBox d sc n ∧ (M : ℤ) • J + z - w = Δ ∧
        (compLaw d sc n w).real {Δ}
          = (dLaw d sc n).real {J} * (zLaw d sc n).real {z} := by
    intro w hw Δ hΔ
    set f : Site d × Site d → Site d := fun q => (M : ℤ) • q.1 + q.2 - w with hf
    set μ2 := (dLaw d sc n).prod (zLaw d sc n) with hμ2
    have hcomp : compLaw d sc n w {Δ} = μ2 (f ⁻¹' {Δ} ∩ Set.univ ×ˢ zBox d sc n) := by
      have h1 : μ2 ((Set.univ : Set (Site d)) ×ˢ zBox d sc n)ᶜ = 0 := by
        have e : ((Set.univ : Set (Site d)) ×ˢ zBox d sc n)ᶜ
            = (Set.univ : Set (Site d)) ×ˢ (zBox d sc n)ᶜ := by
          ext q
          simp
        have h2 : zLaw d sc n (zBox d sc n)ᶜ = 0 := by
          rw [zLaw, uniformOn, cond_apply hzfin.measurableSet, Set.inter_compl_self,
            measure_empty, mul_zero]
        rw [e, hμ2, Measure.prod_prod, h2, mul_zero]
      show μ2.map f {Δ} = _
      rw [Measure.map_apply (hfm w) .of_discrete]
      exact (measure_inter_conull h1).symm
    have hne : (f ⁻¹' {Δ} ∩ Set.univ ×ˢ zBox d sc n).Nonempty :=
      nonempty_of_measure_ne_zero (hcomp ▸ hΔ)
    obtain ⟨⟨J, z⟩, hfJ, -, hz⟩ := hne
    have hfJ' : (M : ℤ) • J + z - w = Δ := hfJ
    have huniq : f ⁻¹' {Δ} ∩ Set.univ ×ˢ zBox d sc n = {J} ×ˢ {z} := by
      ext ⟨J', z'⟩
      constructor
      · rintro ⟨h1, -, hz'⟩
        have h1' : (M : ℤ) • J' + z' - w = Δ := h1
        have key : ∀ i, J' i = J i ∧ z' i = z i := by
          intro i
          have e := congrFun (h1'.trans hfJ'.symm) i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_left_inj] at e
          have a1 := hz i
          have a2 := hz' i
          have hzz : |z' i - z i| < (M : ℤ) := by
            have h3 := abs_sub (z' i) (z i)
            have h4 : (200 : ℤ) ≤ M := by exact_mod_cast hM200
            change 8 * |z i| ≤ (M : ℤ) at a1
            change 8 * |z' i| ≤ (M : ℤ) at a2
            omega
          have hdvd : (M : ℤ) ∣ z' i - z i := ⟨J i - J' i, by linear_combination e⟩
          have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hzz
          have hzi : z' i = z i := by omega
          refine ⟨?_, hzi⟩
          have hM0' : (M : ℤ) ≠ 0 := by
            have : (200 : ℤ) ≤ M := by exact_mod_cast hM200
            omega
          rw [hzi] at e
          exact mul_left_cancel₀ hM0' (by omega)
        exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩
      · rintro ⟨h1, h2⟩
        rw [Set.mem_singleton_iff] at h1 h2
        subst h1 h2
        exact ⟨hfJ, Set.mem_univ _, hz⟩
    have hval : compLaw d sc n w {Δ} = dLaw d sc n {J} * zLaw d sc n {z} := by
      rw [hcomp, huniq, hμ2, Measure.prod_prod]
    have hJA : J ∈ A n := by
      by_contra h
      have h0 := hDat0 n J h
      rw [measureReal_eq_zero_iff] at h0
      exact hΔ (by rw [hval, h0, zero_mul])
    refine ⟨J, z, hJA, hz, hfJ', ?_⟩
    rw [measureReal_def, hval, ENNReal.toReal_mul]
    rfl
  have hgeom : ∀ w ∈ wBox d sc n, ∀ J ∈ A n, ∀ z ∈ zBox d sc n,
      5 * (M : ℝ) / 8 ≤ euclNorm ((M : ℤ) • J + z - w) ∧
        euclNorm ((M : ℤ) • J + z - w) ≤ (1 + Real.sqrt d) * M * euclNorm J ∧
          1 ≤ euclNorm J := by
    intro w hw J hJ z hz
    refine geom M J z w (fun h => ?_) hz hw
    have h1 : rho d n < euclNorm J := hJ
    have h2 : euclNorm (0 : Site d) = 0 := by simp [euclNorm]
    rw [h, h2] at h1
    exact absurd h1 (not_lt.2 hρn0.le)
  have hfar : ct + 1 < 5 * (M : ℝ) / 8 := by linarith
  -- the component lies below what is left
  have hle : ∀ w ∈ wBox d sc n,
      ENNReal.ofReal om • compLaw d sc n w ≤ D.restrict locᶜ := by
    intro w hw
    refine le_of_single _ _ fun Δ => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    by_cases h0 : compLaw d sc n w {Δ} = 0
    · rw [h0, mul_zero]
      exact zero_le
    obtain ⟨J, z, hJ, hz, hΔ, hval⟩ := hcsupp w hw Δ h0
    obtain ⟨g1, g2, g3⟩ := hgeom w hw J hJ z hz
    rw [hΔ] at g1 g2
    have hΔct : ct < euclNorm Δ := by linarith
    have hΔloc : Δ ∈ locᶜ := not_le.2 hΔct
    have hΔA : Δ ∈ A (n - 1) := lt_of_le_of_lt hrhoct hΔct
    have := hcp w
    rw [Measure.restrict_apply .of_discrete,
      Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hΔloc),
      ← ofReal_measureReal (μ := compLaw d sc n w), ← ofReal_measureReal (μ := D),
      ← ENNReal.ofReal_mul hom0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hval, hD, hDat (n - 1) Δ hΔA, hDat n J hJ]
    have hstepΔ : stepP α Δ ≤ stepP α Δ / T (n - 1) := by
      rw [le_div_iff₀ (hT0 _)]
      exact mul_le_of_le_one_right (hP Δ).1 (hTle _)
    refine le_trans ?_ hstepΔ
    set B : ℝ := 1 + Real.sqrt d with hB
    have hB0 : 0 < B := one_pos.trans_le hB1
    have hJ0 : 0 < euclNorm J := one_pos.trans_le g3
    have hΔ0 : 0 < euclNorm Δ := lt_trans (zero_lt_one.trans_le hct1) hΔct
    have hstepval : ∀ y : Site d, 0 < euclNorm y →
        stepP α y = ε * euclNorm y ^ (-((d : ℝ) + α)) := by
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp [euclNorm] at hy
      rw [stepP, weight, ite_eq_right hy0]
    rw [hstepval Δ hΔ0, hstepval J hJ0]
    set e : ℝ := -((d : ℝ) + α) with he
    have he0 : e ≤ 0 := by
      rw [he]
      linarith
    set ρ := rho d n with hρ
    set j : ℝ := euclNorm J ^ e with hj
    have hj0 : 0 ≤ j := Real.rpow_nonneg hJ0.le _
    have h1 : (ε * j) / T n ≤ (ε * j) * (ρ ^ α / c₀) := by
      have h2 : c₀ * (ρ ^ α)⁻¹ ≤ T n := by
        rw [← Real.rpow_neg hρn0.le]
        exact hTlo n hn
      have h3 : (T n)⁻¹ ≤ ρ ^ α / c₀ := by
        have h4 := inv_anti₀ (mul_pos hc0 (inv_pos.2 (Real.rpow_pos_of_pos hρn0 α))) h2
        refine h4.trans_eq ?_
        rw [mul_inv, inv_inv, inv_mul_eq_div]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hε0.le hj0)
    have h5 : om * ((ε * j) / T n * (zLaw d sc n).real {z})
        ≤ om * ((ε * j) * (ρ ^ α / c₀) * (8 / (M : ℝ)) ^ d) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul h1 (hzat z) measureReal_nonneg ?_) hom0
      have : 0 ≤ ρ ^ α := Real.rpow_nonneg hρn0.le _
      exact mul_nonneg (mul_nonneg hε0.le hj0) (div_nonneg this hc0.le)
    refine h5.trans ?_
    have hMe : (M : ℝ) ^ e = (M : ℝ) ^ (-α) * ((M : ℝ) ^ d)⁻¹ := by
      rw [show e = -α + -(d : ℝ) by rw [he]; ring, Real.rpow_add hM0, Real.rpow_neg hM0.le (d : ℝ),
        Real.rpow_natCast]
    have hρα : ρ ^ (-α) * ρ ^ α = 1 := by
      rw [← Real.rpow_add hρn0, neg_add_cancel, Real.rpow_zero]
    have hκ : kappaOf d c₀ * 8 ^ d / c₀ = B ^ (-((d : ℝ) + 1)) := by
      rw [kappaOf, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), Real.rpow_natCast, ← hB]
      field_simp
    have h6 : om * ((ε * j) * (ρ ^ α / c₀) * (8 / (M : ℝ)) ^ d)
        = ε * (B ^ (-((d : ℝ) + 1)) * (M : ℝ) ^ e * j) := by
      rw [homdef, ← hκ, hMe, div_pow]
      have e2 : kappaOf d c₀ * (M : ℝ) ^ (-α) * ρ ^ (-α)
            * (ε * j * (ρ ^ α / c₀) * (8 ^ d / (M : ℝ) ^ d))
          = (ρ ^ (-α) * ρ ^ α)
            * (ε * (kappaOf d c₀ * 8 ^ d / c₀ * ((M : ℝ) ^ (-α) * ((M : ℝ) ^ d)⁻¹) * j)) := by
        ring
      rw [e2, hρα, one_mul]
    rw [h6]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    have h7 : (B * M * euclNorm J) ^ e ≤ euclNorm Δ ^ e :=
      Real.rpow_le_rpow_of_nonpos hΔ0 g2 he0
    refine le_trans ?_ h7
    rw [Real.mul_rpow (mul_nonneg hB0.le hM0.le) hJ0.le, Real.mul_rpow hB0.le hM0.le]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg hM0.le _)) hj0
    refine Real.rpow_le_rpow_of_exponent_le hB1 ?_
    rw [he]
    linarith
  -- the rest
  have hsub : ∀ w ∈ wBox d sc n,
      (D.restrict locᶜ - ENNReal.ofReal om • compLaw d sc n w) Set.univ
          = ENNReal.ofReal (1 - p - om) ∧
        (D.restrict locᶜ - ENNReal.ofReal om • compLaw d sc n w)
          + ENNReal.ofReal om • compLaw d sc n w = D.restrict locᶜ := by
    intro w hw
    have := hcp w
    have : IsFiniteMeasure (ENNReal.ofReal om • compLaw d sc n w) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine ⟨?_, Measure.sub_add_cancel_of_le (hle w hw)⟩
    rw [Measure.sub_apply .univ (hle w hw), Measure.restrict_apply_univ, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one, hDlocc, ← ENNReal.ofReal_sub _ hom0]
  have hstrict : p + om < 1 := by
    have h0w : (0 : Site d) ∈ wBox d sc n := fun i => by simp
    set i0 : Fin d := ⟨0, hd⟩ with hi0
    set y0 : Site d := Pi.single i0 ((⌊ct⌋₊ : ℤ) + 1) with hy0
    have hyn : euclNorm y0 = (⌊ct⌋₊ : ℝ) + 1 := by
      rw [euclNorm, Finset.sum_eq_single i0]
      · rw [hy0, Pi.single_eq_same]
        push_cast
        exact Real.sqrt_sq (by positivity)
      · intro j _ hj
        rw [hy0, Pi.single_eq_of_ne hj]
        simp
      · simp
    have hy1 : ct < euclNorm y0 := by
      rw [hyn]
      exact Nat.lt_floor_add_one _
    have hy2 : euclNorm y0 ≤ ct + 1 := by
      rw [hyn]
      have := Nat.floor_le (zero_le_one.trans hct1)
      linarith
    have hyc : compLaw d sc n 0 {y0} = 0 := by
      by_contra h
      obtain ⟨J, z, hJ, hz, hΔ, -⟩ := hcsupp 0 h0w y0 h
      obtain ⟨g1, -, -⟩ := hgeom 0 h0w J hJ z hz
      rw [hΔ] at g1
      linarith
    have hyA : y0 ∈ A (n - 1) := lt_of_le_of_lt hrhoct hy1
    have hyD : 0 < D {y0} := by
      have h1 : 0 < D.real {y0} := by
        rw [hD, hDat _ _ hyA]
        refine div_pos ?_ (hT0 _)
        have hne : y0 ≠ 0 := by
          intro h
          have h2 : euclNorm (0 : Site d) = 0 := by simp [euclNorm]
          rw [h, h2] at hy1
          linarith
        have hy3 : 0 < euclNorm y0 := by linarith
        rw [stepP, weight, ite_eq_right hne]
        exact mul_pos hε0 (Real.rpow_pos_of_pos hy3 _)
      exact (ENNReal.toReal_pos_iff.1 h1).1
    have hpos : 0 < ENNReal.ofReal (1 - p - om) := by
      rw [← (hsub 0 h0w).1]
      refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_univ {y0}))
      have := hcp 0
      have : IsFiniteMeasure (ENNReal.ofReal om • compLaw d sc n 0) :=
        Measure.smul_finite _ ENNReal.ofReal_ne_top
      rw [Measure.sub_apply .of_discrete (hle 0 h0w), Measure.smul_apply, hyc, smul_zero, tsub_zero,
        Measure.restrict_apply .of_discrete,
        Set.inter_eq_left.2 (Set.singleton_subset_iff.2 (show y0 ∈ locᶜ from not_le.2 hy1))]
      exact hyD
    have := ENNReal.ofReal_pos.1 hpos
    linarith
  exact ⟨hom0, hzp, hcp, hle, hstrict⟩

end Split
end Short
end ArwLongrange
