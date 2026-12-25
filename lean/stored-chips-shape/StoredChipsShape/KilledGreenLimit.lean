import StoredChipsShape.KilledGreenUnique
import ArwPoint.PotByParts

/-!
# The limit of the rescaled Green function (S l.376)

The limits solve the equation with the point mass, by summation by parts, and there is only one
solution off the origin. So the whole sequence converges.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d J : ℕ}

private lemma intV [NeZero d] (h0a : CellsAndLaplacian) {n : ℕ} (hn : 1 ≤ n) (g : Site d → ℝ)
    (hg : ∀ z ∉ killBox d J n, g z = 0) :
    ∫ x : Pt d, g (cellOf (scale d n) x) = (n : ℝ)⁻¹ * ∑ z ∈ killBox d J n, g z := by
  have hR : 0 < scale d n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hpow : scale d n ^ d = (n : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (NeZero.ne d)
  have hsub : Function.support g ⊆ (killBox d J n : Set (Site d)) := fun z hz =>
    by_contra fun h => hz (hg z h)
  rw [(h0a d).2.1 _ hR g ((killBox d J n).finite_toSet.subset hsub), hpow,
    finsum_eq_sum_of_support_subset g hsub]

/-- A limit in `L¹` solves the equation with the point mass at the origin. -/
private lemma solves [NeZero d] (h0 : KilledWalkGreenBounds) (h0a : CellsAndLaplacian) (hJ : 1 ≤ J)
    (σ : ℕ → ℕ)
    (hσ : Tendsto σ atTop atTop) (S : Pt d → ℝ) (hSi : Integrable S)
    (hL : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |scaledGreen d J (σ k) x - S x|)
      atTop (𝓝 0)) :
    Solves (bigCube d J) S fun φ => φ 0 := by
  intro φ h1 h2 h3
  obtain ⟨hψc, hψs, hψ0⟩ := greenLimit_lap_facts h1 h2
  set ψ := Laplacian.laplacian φ with hψ
  obtain ⟨B, hB⟩ := hψs.exists_bound_of_continuous hψc
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  obtain ⟨Cφ, hCφ⟩ := (h0a d).2.2 φ h1 h2
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  set q : ℕ → Pt d → Pt d := fun n y => (scale d n)⁻¹ • toPt (cellOf (scale d n) y) with hq
  set I : ℕ → ℝ := fun n => ∫ y, scaledGreen d J n y * ψ (q n y) with hI
  set M : ℕ → ℝ := fun n => ∫ y, scaledGreen d J n y with hM
  have hstep : ∀ n : ℕ, 1 ≤ n →
      (Integrable fun y => scaledGreen d J n y * ψ (q n y)) ∧
      |φ 0 + 1 / (2 * d) * I n| ≤ Cφ / scale d n * M n := by
    intro n hn
    have hR : 0 < scale d n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hR1 : 1 ≤ scale d n := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hpow : scale d n ^ d = (n : ℝ) :=
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (NeZero.ne d)
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact this.ne'
    set V := killBox d J n with hV
    set G : Site d → ℝ := fun z => greenAt d V 0 z with hG
    set g : Site d → ℝ := fun z => φ ((scale d n)⁻¹ • toPt z) with hg
    set f : Site d → ℝ := fun z => greenS d J n z * ψ ((scale d n)⁻¹ • toPt z) with hf
    have hf0 : ∀ z ∉ V, f z = 0 := fun z hz => by
      simp only [hf]
      rw [greenLimit_green_zero hz, zero_mul]
    refine ⟨(greenLimit_step h0a hn f hf0).2, ?_⟩
    have hIn : I n = ∑ z ∈ V, G z * ψ ((scale d n)⁻¹ • toPt z) / scale d n ^ 2 := by
      show ∫ y, f (cellOf (scale d n) y) = _
      rw [intV h0a hn f hf0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hf, hG, greenS, ← hV]
      field_simp
    have hMn : M n = ∑ z ∈ V, G z / scale d n ^ 2 := by
      show ∫ y, greenS d J n (cellOf (scale d n) y) = _
      rw [intV h0a hn (greenS d J n) fun z hz => greenLimit_green_zero hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [hG, greenS, ← hV]
      field_simp
    have h0V : (0 : Site d) ∈ V := by
      have : 0 < ⌈(J : ℝ) * scale d n⌉₊ :=
        Nat.ceil_pos.2 (mul_pos (by exact_mod_cast hJ) hR)
      refine greenLimit_mem_box'.2 fun i => ?_
      simp only [Pi.zero_apply]
      omega
    have hgz : ∀ z ∉ V, g z = 0 := by
      intro z hz
      simp only [hg]
      refine image_eq_zero_of_notMem_tsupport fun hmem => hz (greenLimit_mem_box'.2 fun i => ?_)
      have hc := greenLimit_mem_bigCube.1 (h3 hmem) i
      change |(scale d n)⁻¹ * (z i : ℝ)| < (J : ℝ) at hc
      rw [abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div, div_lt_iff₀ hR] at hc
      have h4 : |(z i : ℝ)| < (⌈(J : ℝ) * scale d n⌉₊ : ℝ) := lt_of_lt_of_le hc (Nat.le_ceil _)
      rw [abs_lt] at h4
      exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    have hg0 : g 0 = φ 0 := by
      have : toPt (0 : Site d) = 0 := PiLp.ext fun i => by
        show ((0 : ℤ) : ℝ) = 0
        simp
      simp only [hg, this, smul_zero]
    have hparts : φ 0 = ∑ z ∈ V, G z * ArwPoint.lapR g z := by
      have h := ArwPoint.PotByParts_holds d V (Pi.single (⟨0, h0V⟩ : V) 1) g hgz
      have hl : ∑ x : V, (Pi.single (⟨0, h0V⟩ : V) 1 : V → ℝ) x * g x = g 0 := by
        simp [Pi.single_apply, ite_mul]
      rw [hl, hg0] at h
      rw [h, ← Finset.sum_coe_sort V (fun z => G z * ArwPoint.lapR g z)]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      rw [pot, Matrix.mulVec_single_one]
      show greenMat d V x ⟨0, h0V⟩ = greenAt d V 0 x
      rw [(h0 d).2.1 V 0 x]
      unfold greenAt
      rw [dite_eq_left ⟨x.2, h0V⟩]
    set E : Site d → ℝ := fun z => nbrAvg g z - g z
      - ψ ((scale d n)⁻¹ • toPt z) / (2 * d * scale d n ^ 2) with hE
    have hsum : φ 0 + 1 / (2 * d) * I n = -∑ z ∈ V, G z * E z := by
      rw [hparts, hIn, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [ArwPoint.lapR, hE]
      field_simp
      ring
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have h := greenLimit_nonneg h0 (J := J) n ((scale d n)⁻¹ • toPt z)
      have hc : cellOf (scale d n) ((scale d n)⁻¹ • toPt z) = z := by
        funext k
        have e : scale d n * ((scale d n)⁻¹ • toPt z) k = (z k : ℝ) := by
          show scale d n * ((scale d n)⁻¹ * (z k : ℝ)) = (z k : ℝ)
          rw [mul_inv_cancel_left₀ hR.ne']
        show ⌊scale d n * ((scale d n)⁻¹ • toPt z) k⌋ = z k
        rw [e, Int.floor_intCast]
      unfold scaledGreen at h
      rw [hc] at h
      exact nonneg_of_mul_nonneg_right h (div_pos (by exact_mod_cast hn) (pow_pos hR 2))
    rw [hsum, abs_neg, hMn, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (hG0 z)]
    refine (mul_le_mul_of_nonneg_left (hCφ _ hR z) (hG0 z)).trans_eq ?_
    field_simp
  have hev : ∀ᶠ k in atTop, 1 ≤ σ k := hσ.eventually_ge_atTop 1
  have hA : Tendsto (fun k => ∫ y, |scaledGreen d J (σ k) y - S y|) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
    rw [ENNReal.toReal_zero] at h
    refine h.congr' ?_
    filter_upwards [hev] with k hk
    exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      ((greenLimit_green_step (d := d) h0a hk).2.sub hSi).abs.aestronglyMeasurable).symm
  have hMlim : Tendsto (fun k => M (σ k)) atTop (𝓝 (∫ y, S y)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hA)
    filter_upwards [hev] with k hk
    show ‖(∫ y, scaledGreen d J (σ k) y) - ∫ y, S y‖ ≤ _
    rw [← integral_sub (greenLimit_green_step (d := d) h0a hk).2 hSi]
    exact norm_integral_le_integral_norm _
  have hSψ : Integrable fun y => S y * ψ y :=
    hSi.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall hB)
  have hqu : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, ∀ y : Pt d, ‖ψ (q (σ k) y) - ψ y‖ ≤ e := by
    intro e he
    have huc := hψs.uniformContinuous_of_continuous hψc
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1 huc e he
    have ht : Tendsto (fun n : ℕ => Real.sqrt d / scale d n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop greenLimit_scale
    filter_upwards [(ht.comp hσ).eventually (Iio_mem_nhds hη), hev] with k hk hk1 y
    rw [← dist_eq_norm]
    refine (h (lt_of_le_of_lt ?_ hk)).le
    have hR : 0 < scale d (σ k) := Real.rpow_pos_of_pos (by exact_mod_cast hk1) _
    have hc : ∀ i, |(q (σ k) y - y) i| ≤ (scale d (σ k))⁻¹ := by
      intro i
      show |(scale d (σ k))⁻¹ * (⌊scale d (σ k) * y i⌋ : ℝ) - y i| ≤ _
      have a := Int.floor_le (scale d (σ k) * y i)
      have b := Int.lt_floor_add_one (scale d (σ k) * y i)
      have e1 : (scale d (σ k))⁻¹ * (⌊scale d (σ k) * y i⌋ : ℝ) - y i
          = ((⌊scale d (σ k) * y i⌋ : ℝ) - scale d (σ k) * y i) / scale d (σ k) := by
        field_simp
      rw [e1, abs_div, abs_of_pos hR, inv_eq_one_div]
      refine div_le_div_of_nonneg_right ?_ hR.le
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [dist_eq_norm]
    refine (greenLimit_cube_norm _ hc).trans_eq ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (inv_nonneg.2 hR.le)]
    exact (div_eq_mul_inv _ _).symm
  have hIlim : Tendsto (fun k => I (σ k)) atTop (𝓝 (∫ y, S y * ψ y)) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    set N : ℝ := ∫ y, |S y| with hN
    have hN0 : 0 ≤ N := integral_nonneg fun _ => abs_nonneg _
    set δ : ℝ := e / (2 * (N + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hBA : ∀ᶠ k in atTop, B * ∫ y, |scaledGreen d J (σ k) y - S y| < e / 2 := by
      have := hA.const_mul B
      rw [mul_zero] at this
      exact this.eventually (Iio_mem_nhds (half_pos he))
    filter_upwards [hqu δ hδ, hBA, hev] with k hk hk2 hk3
    have hi := (greenLimit_green_step (d := d) (J := J) h0a hk3).2
    have h1' : Integrable fun y => B * |scaledGreen d J (σ k) y - S y| :=
      (hi.sub hSi).abs.const_mul B
    have h2' : Integrable fun y => δ * |S y| := hSi.abs.const_mul δ
    rw [dist_eq_norm]
    show ‖(∫ y, scaledGreen d J (σ k) y * ψ (q (σ k) y)) - ∫ y, S y * ψ y‖ < e
    rw [← integral_sub (hstep _ hk3).1 hSψ]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (h1'.add h2')
      (Eventually.of_forall fun y => ?_)) ?_
    · have e1 : scaledGreen d J (σ k) y * ψ (q (σ k) y) - S y * ψ y
          = (scaledGreen d J (σ k) y - S y) * ψ (q (σ k) y)
            + S y * (ψ (q (σ k) y) - ψ y) := by ring
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)).trans_eq (mul_comm _ _)
      · rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hk y) (abs_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [Pi.add_apply]
      rw [integral_add h1' h2', integral_const_mul, integral_const_mul, ← hN]
      have h3' : δ * N < e / 2 := by
        rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
  have hzero : Tendsto (fun k => φ 0 + 1 / (2 * d) * I (σ k)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k => Cφ / scale d (σ k) * M (σ k)) atTop (𝓝 (0 * ∫ y, S y)) :=
      (tendsto_const_nhds.div_atTop (greenLimit_scale.comp hσ)).mul hMlim
    rw [zero_mul] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hev] with k hk
    exact (hstep _ hk).2
  have heq := tendsto_nhds_unique hzero ((hIlim.const_mul (1 / (2 * (d : ℝ)))).const_add (φ 0))
  have hfull : ∫ x in bigCube d J, S x * ψ x = ∫ x, S x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hψ0 x fun h => hx (h3 h), mul_zero]
  show -(∫ x in bigCube d J, S x * ψ x) / (2 * d) = φ 0
  rw [hfull]
  have e1 : -(∫ x, S x * ψ x) / (2 * d) = -(1 / (2 * (d : ℝ)) * ∫ x, S x * ψ x) := by ring
  rw [e1]
  linarith

/-- Proof of `KilledGreenLimit` (S l.376). -/
theorem killedGreenLimit_holds : KilledGreenBounds → KilledGreenRegularity → KilledWalkGreenBounds →
    CellsAndLaplacian → CompactnessAndLine → KilledGreenLimit := by
  intro h3a h3b h0 h0a h0b d hd J hJ
  have : NeZero d := ⟨by omega⟩
  have := greenLimit_nontriv (d := d)
  have h0ae : ∀ᵐ x : Pt d, x ≠ 0 := by simp [ae_iff]
  have huniq : ∀ S T : Pt d → ℝ, PoleGreen d J S → PoleGreen d J T →
      ∀ x, x ≠ 0 → S x = T x := fun S T hS hT x hx =>
    le_antisymm (greenLimit_le_of_pole hd hJ hS hT x hx) (greenLimit_le_of_pole hd hJ hT hS x hx)
  have key : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ S : Pt d → ℝ,
      PoleGreen d J S ∧
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |scaledGreen d J (φ (ψ k)) x - S x|)
        atTop (𝓝 0) ∧
      TendstoLocallyUniformlyOn (fun k => scaledGreen d J (φ (ψ k))) S atTop {0}ᶜ := by
    intro φ hφ
    obtain ⟨ψ, hψ, S, hSc, hpt, hlu⟩ := greenLimit_sub h3b h0 h0b hd hJ φ hφ
    have hσ := (hφ.comp hψ).tendsto_atTop
    obtain ⟨hout, hSi, hL⟩ := greenLimit_l1 h3a h3b h0 h0a hd hJ _ hσ S hSc hpt hlu
    exact ⟨ψ, hψ, S, ⟨hSc, hout, hSi.integrableOn, solves h0 h0a hJ _ hσ S hSi hL⟩, hL, hlu⟩
  obtain ⟨-, -, S, hS, -, -⟩ := key id strictMono_id
  refine ⟨S, hS, fun S' hS' x hx => huniq S' S hS' hS x hx, ?_⟩
  refine h0b.2.1 d (scaledGreen d J) S fun φ hφ => ?_
  obtain ⟨ψ, hψ, T, hT, h1, h2⟩ := key φ hφ
  refine ⟨ψ, hψ, ?_, ?_, fun h => by omega⟩
  · exact h1.congr fun k => lintegral_congr_ae (h0ae.mono fun x hx => by
      rw [huniq T S hT hS x hx])
  · exact h2.congr_right fun x hx => huniq T S hT hS x hx

end HeightStacks.Shape
