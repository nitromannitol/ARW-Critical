/-
Point (ii) of the geometry (l.223-239): the volume radius. The number of sites of `F` is the volume of its
cubes, which is at most the volume of the star-shaped set plus the small volume outside it
(`GeometryCubes.lean`). Polar coordinates give the volume of the star-shaped set as an average over the sphere
of the `d`-th power of its radius, and one takes the `d`-th root.
-/
import ArwExcursions.GeometryCubes
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions

namespace Volume

variable {d : ℕ}

/-- Second order bound for a power close to `1`. -/
lemma one_add_pow_le (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : (1 + x) ^ n ≤ 1 + n * x + 3 ^ n * x ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  induction n with
  | zero => simp [sq_nonneg]
  | succ n ih =>
    have h1 : (0 : ℝ) ≤ 1 + x := by linarith
    have h3 : (n : ℝ) ≤ 3 ^ n := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    have hx3 : x ^ 3 ≤ x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
      linarith [show x ^ 3 = x ^ 2 * x by ring]
    have h4 := mul_le_mul_of_nonneg_left hx3 (show (0 : ℝ) ≤ 3 ^ n by positivity)
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg x)
    have h6 : (0 : ℝ) ≤ 3 ^ n * x ^ 2 := by positivity
    calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ _ _
      _ ≤ (1 + n * x + 3 ^ n * x ^ 2) * (1 + x) := mul_le_mul_of_nonneg_right ih h1
      _ = 1 + (n + 1) * x + (n * x ^ 2 + 3 ^ n * x ^ 2 + 3 ^ n * x ^ 3) := by ring
      _ ≤ 1 + ((n + 1 : ℕ) : ℝ) * x + 3 ^ (n + 1) * x ^ 2 := by
        rw [Nat.cast_add_one, pow_succ (3 : ℝ) n]
        linarith

/-- `(m + h)^d` to first order, when `h^2 ≤ m`. -/
lemma add_pow_le (hd : 1 ≤ d) {m h : ℝ} (hm : 1 ≤ m) (hh : h ^ 2 ≤ m) :
    (m + h) ^ d ≤ m ^ d + d * m ^ (d - 1) * h + 3 ^ d * m ^ (d - 1) := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hx : |h / m| ≤ 1 := by
    rw [abs_div, abs_of_pos hm0, div_le_one hm0]
    refine abs_le_of_sq_le_sq (hh.trans ?_) hm0.le
    nlinarith
  have hpow : m ^ d = m ^ (d - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hsq : m * (h / m) ^ 2 ≤ 1 := by
    rw [div_pow, show m * (h ^ 2 / m ^ 2) = h ^ 2 / m by field_simp, div_le_one hm0]
    exact hh
  have h1 := mul_le_mul_of_nonneg_left (one_add_pow_le d hx) (pow_nonneg hm0.le d)
  have h2 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 3 ^ d * m ^ (d - 1) by positivity)
  calc (m + h) ^ d = m ^ d * (1 + h / m) ^ d := by
        rw [← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hm0.ne']
    _ ≤ m ^ d * (1 + d * (h / m) + 3 ^ d * (h / m) ^ 2) := h1
    _ = m ^ d + d * m ^ (d - 1) * h + 3 ^ d * m ^ (d - 1) * (m * (h / m) ^ 2) := by
        rw [hpow]; field_simp
    _ ≤ m ^ d + d * m ^ (d - 1) * h + 3 ^ d * m ^ (d - 1) := by linarith

/-- Bernoulli's inequality in the same variables. -/
lemma le_add_pow (hd : 1 ≤ d) {m h : ℝ} (hm : 0 < m) (hh : -m ≤ h) :
    m ^ d + d * m ^ (d - 1) * h ≤ (m + h) ^ d := by
  have hx : -2 ≤ h / m := by
    rw [le_div_iff₀ hm]; linarith
  have hpow : m ^ d = m ^ (d - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h1 := mul_le_mul_of_nonneg_left (one_add_mul_le_pow hx d) (pow_nonneg hm.le d)
  calc m ^ d + d * m ^ (d - 1) * h = m ^ d * (1 + d * (h / m)) := by
        rw [hpow]; field_simp
    _ ≤ m ^ d * (1 + h / m) ^ d := h1
    _ = (m + h) ^ d := by rw [← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ hm.ne']

/-- A star-shaped set of radius at most `ρ u` in the direction `u` has at most the volume given by polar
coordinates. -/
lemma volume_le_lintegral_sphere (hd : 1 ≤ d) {S : Set (E d)} (hS : MeasurableSet S)
    (ρ : Metric.sphere (0 : E d) 1 → ℝ) (hρ : ∀ u, 0 < ρ u)
    (h : ∀ (u : Metric.sphere (0 : E d) 1) (r : ℝ), 0 < r → r • (u : E d) ∈ S → r < ρ u) :
    volume S ≤ ∫⁻ u, ENNReal.ofReal (ρ u ^ d / d) ∂(volume : Measure (E d)).toSphere := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set T := (homeomorphUnitSphereProd (E d)).symm ⁻¹' (Subtype.val ⁻¹' S) with hT
  have hTm : MeasurableSet T :=
    (homeomorphUnitSphereProd (E d)).symm.measurable (measurable_subtype_coe hS)
  have hpre : homeomorphUnitSphereProd (E d) ⁻¹' T = Subtype.val ⁻¹' S := by
    ext x
    simp [hT]
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  have h1 : volume S = ((volume : Measure (E d)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))) T := by
    rw [← hmp.measure_preimage hTm.nullMeasurableSet, hpre,
      comap_subtype_coe_apply (measurableSet_singleton (0 : E d)).compl, Subtype.image_preimage_coe,
      Set.inter_comm, ← Set.sdiff_eq, measure_sdiff_null (measure_singleton _)]
  rw [h1, Measure.prod_apply hTm, finrank_euclideanSpace_fin]
  refine lintegral_mono fun u => ?_
  have hsub : Prod.mk u ⁻¹' T ⊆ Set.Iio (⟨ρ u, hρ u⟩ : Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hr' : (r : ℝ) • (u : E d) ∈ S := by
      simpa [hT, homeomorphUnitSphereProd_symm_apply_coe] using hr
    exact h u r r.2 hr'
  refine (measure_mono hsub).trans_eq ?_
  rw [Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one,
    sub_add_cancel]

end Volume

open Cubes Fill Volume in
theorem volume_holds : VolumePiece := by
  intro root lip d lam hd hlam C1
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1' : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  obtain ⟨C0, hC0, m1, hcub⟩ := cubes_diff_starD lip d lam hd hlam
  obtain ⟨B, hB, hbB⟩ := exists_bRate_le lip hd1 hlam
  have hint := (root d lam hd1 hlam).2
  set σ := (volume : Measure (E d)).toSphere with hσ
  set ω := ballVol d with hω
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hσω : σ.real Set.univ = d * ω := by
    rw [hσ, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    rfl
  set bb := bBar d lam with hbb
  have hbbint : ∫ u : Metric.sphere (0 : E d) 1, bRate d lam u ∂σ = d * ω * bb := by
    have h := measure_smul_average σ (fun u : Metric.sphere (0 : E d) 1 => bRate d lam u)
    rw [hσω, smul_eq_mul] at h
    exact h.symm
  have hbb0 : 0 ≤ bb := by
    have h : 0 ≤ ∫ u : Metric.sphere (0 : E d) 1, bRate d lam u ∂σ :=
      integral_nonneg fun u => bRate_nonneg _
    rw [hbbint] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos hd0 hω0)
  have hbbB : bb ≤ B := by
    have h : ∫ u : Metric.sphere (0 : E d) 1, bRate d lam u ∂σ ≤ ∫ _ : Metric.sphere (0 : E d) 1, B ∂σ :=
      integral_mono hint (integrable_const _) fun u => hbB _ (mem_sphere_zero_iff_norm.1 u.2)
    rw [hbbint, integral_const, hσω, smul_eq_mul] at h
    exact le_of_mul_le_mul_left h (mul_pos hd0 hω0)
  set e : ℝ := d * (C0 + 1) + 3 ^ d with he
  set C2 : ℝ := e + max C1 0 / ω with hC2
  have hC20 : 0 ≤ C2 := by positivity
  set a : ℝ := (d - 1) * B + (C0 + 1) with ha
  have ha0 : 0 ≤ a := by
    have := mul_nonneg hd1' hB
    rw [ha]; linarith
  have hsq : ∀ᶠ m : ℕ in atTop, a ^ 2 * Real.log m ^ 2 ≤ m := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
      (show (0 : ℝ) < (a ^ 2 + 1)⁻¹ by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with m hm
    rw [Real.norm_of_nonneg (sq_nonneg _), id, Real.norm_of_nonneg (Nat.cast_nonneg m),
      inv_mul_eq_div, le_div_iff₀ (by positivity)] at hm
    nlinarith [sq_nonneg (Real.log m)]
  obtain ⟨m2, hm2⟩ := eventually_atTop.1
    ((large hd B hB).and (hsq.and (eventually_ge_atTop 1)))
  refine ⟨C2 / d, max m1 m2, fun m hm F hF => ?_⟩
  obtain ⟨⟨hL1, ht0, htL, htB⟩, hsqm, hm1⟩ := hm2 m (le_trans (le_max_right _ _) hm)
  set L := Real.log m with hL
  set t := tOf d m with ht
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hmR
  have htb : ∀ c : ℝ, 0 ≤ c → c ≤ B → t * c ≤ (d - 1) * L * B := fun c hc0 hc =>
    mul_le_mul htL hc hc0 (mul_nonneg hd1' (zero_le_one.trans hL1))
  -- the radius in the direction `u`, enlarged by `1`
  set ρ : Metric.sphere (0 : E d) 1 → ℝ := fun u => m + (-(t * bRate d lam u) + (C0 + 1)) with hρ
  have hsmall : ∀ u : Metric.sphere (0 : E d) 1, (-(t * bRate d lam u) + (C0 + 1)) ^ 2 ≤ m := by
    intro u
    have hb := hbB _ (mem_sphere_zero_iff_norm.1 u.2)
    have h1 := htb _ (bRate_nonneg _) hb
    have h2 := mul_nonneg ht0 (bRate_nonneg (d := d) (lam := lam) (u : E d))
    have h3 : (C0 + 1) * 1 ≤ (C0 + 1) * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
    have h4 : |-(t * bRate d lam u) + (C0 + 1)| ≤ a * L := by
      have h5 : a * L = (d - 1) * L * B + (C0 + 1) * L := by rw [ha]; ring
      rw [abs_le]
      constructor <;> linarith
    calc (-(t * bRate d lam u) + (C0 + 1)) ^ 2 = |-(t * bRate d lam u) + (C0 + 1)| ^ 2 := (sq_abs _).symm
      _ ≤ (a * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = a ^ 2 * L ^ 2 := mul_pow _ _ _
      _ ≤ m := hsqm
  have hρ0 : ∀ u, 0 < ρ u := by
    intro u
    have hb := hbB _ (mem_sphere_zero_iff_norm.1 u.2)
    have h1 := htb _ (bRate_nonneg _) hb
    have h2 : (d - 1) * L * B ≤ m := htB
    change 0 < (m : ℝ) + (-(t * bRate d lam u) + (C0 + 1))
    linarith
  -- polar coordinates
  have hstar : volume (starD d lam m t C0)
      ≤ ENNReal.ofReal (ω * ((m : ℝ) ^ d + e * (m : ℝ) ^ (d - 1) - d * (m : ℝ) ^ (d - 1) * t * bb)) := by
    have h1 := volume_le_lintegral_sphere hd1 (measurableSet_starD lip hd1 hlam m t C0) ρ hρ0 (by
      intro u r hr hmem
      have hu : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      have hn : ‖r • (u : E d)‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
      have hdir : ‖r • (u : E d)‖⁻¹ • (r • (u : E d)) = u := by
        rw [hn, inv_smul_smul₀ hr.ne']
      change ‖r • (u : E d)‖ ≤ m - t * bRate d lam (‖r • (u : E d)‖⁻¹ • (r • (u : E d))) + C0 at hmem
      rw [hdir, hn] at hmem
      change r < (m : ℝ) + (-(t * bRate d lam u) + (C0 + 1))
      linarith)
    set g : Metric.sphere (0 : E d) 1 → ℝ := fun u =>
      ((m : ℝ) ^ d + e * (m : ℝ) ^ (d - 1)) / d - (m : ℝ) ^ (d - 1) * t * bRate d lam u with hg
    have hpt : ∀ u, ρ u ^ d / d ≤ g u := by
      intro u
      have h := add_pow_le hd1 hmR (hsmall u)
      have h' : ρ u ^ d ≤ (m : ℝ) ^ d + e * (m : ℝ) ^ (d - 1)
          - d * ((m : ℝ) ^ (d - 1) * t * bRate d lam u) := by
        refine h.trans_eq ?_
        rw [he]; ring
      rw [hg]
      refine (div_le_div_of_nonneg_right h' hd0.le).trans_eq ?_
      rw [sub_div, mul_div_cancel_left₀ _ hd0.ne']
    have hgint : Integrable g σ := (integrable_const _).sub (hint.const_mul _)
    have hg0 : ∀ u, 0 ≤ g u := fun u => le_trans (div_nonneg (pow_nonneg (hρ0 u).le _) hd0.le) (hpt u)
    refine h1.trans ((lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpt u)).trans_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hg0)]
    congr 1
    rw [hg, integral_sub (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
      hσω, hbbint, smul_eq_mul]
    field_simp
  -- the number of sites
  have hLk : L * kOf d m ≤ (m : ℝ) ^ (d - 1) := by
    have h1 : L ^ (-(d : ℝ) - 1) ≤ L⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hL1)
    rw [mul_inv_cancel₀ (zero_lt_one.trans_le hL1).ne'] at h2
    calc L * kOf d m = (m : ℝ) ^ (d - 1) * (L * L ^ (-(d : ℝ) - 1)) := by
          unfold kOf; rw [← hL]; ring
      _ ≤ (m : ℝ) ^ (d - 1) * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hm0.le _)
      _ = (m : ℝ) ^ (d - 1) := mul_one _
  have hcount : (F.ncard : ℝ) ≤ ω * ((m : ℝ) ^ d - d * (m : ℝ) ^ (d - 1) * t * bb + C2 * (m : ℝ) ^ (d - 1)) := by
    have hk0 : 0 ≤ L * kOf d m := by
      refine mul_nonneg (zero_le_one.trans hL1) (mul_nonneg (pow_nonneg hm0.le _) ?_)
      exact Real.rpow_nonneg (zero_le_one.trans hL1) _
    have hout : volume (cubes F \ starD d lam m t C0)
        ≤ ENNReal.ofReal (max C1 0 * (m : ℝ) ^ (d - 1)) := by
      refine (hcub C1 m (le_trans (le_max_left _ _) hm) F hF).trans (ENNReal.ofReal_le_ofReal ?_)
      calc C1 * L * kOf d m = C1 * (L * kOf d m) := mul_assoc _ _ _
        _ ≤ max C1 0 * (L * kOf d m) := mul_le_mul_of_nonneg_right (le_max_left _ _) hk0
        _ ≤ max C1 0 * (m : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_left hLk (le_max_right _ _)
    have hMain : 0 ≤ ω * ((m : ℝ) ^ d + e * (m : ℝ) ^ (d - 1) - d * (m : ℝ) ^ (d - 1) * t * bb) := by
      have h1 : t * bb ≤ m := (htb bb hbb0 hbbB).trans htB
      have h2 := le_add_pow hd1 hm0 (show -(m : ℝ) ≤ -(t * bb) by linarith)
      have h3 : (0 : ℝ) ≤ (m + -(t * bb)) ^ d := pow_nonneg (by linarith) _
      have h4 : (m + -(t * bb)) ^ d ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by linarith)
        (by have := mul_nonneg ht0 hbb0; linarith) _
      have h5 : 0 ≤ e * (m : ℝ) ^ (d - 1) := by positivity
      -- `d t bb m^(d-1) ≤ m^d`
      have h6 : (d : ℝ) * (m : ℝ) ^ (d - 1) * t * bb ≤ (m : ℝ) ^ d + e * (m : ℝ) ^ (d - 1) := by
        have h7 : (d : ℝ) * (t * bb) ≤ m + e := by
          have h8 : (d : ℝ) * (t * bb) ≤ d * ((d - 1) * L * B) :=
            mul_le_mul_of_nonneg_left (htb bb hbb0 hbbB) hd0.le
          have h9 : (d : ℝ) * ((d - 1) * L * B) ≤ d * (a * L) := by
            refine mul_le_mul_of_nonneg_left ?_ hd0.le
            have : a * L = (d - 1) * L * B + (C0 + 1) * L := by rw [ha]; ring
            have := mul_nonneg (show 0 ≤ C0 + 1 by linarith) (zero_le_one.trans hL1)
            linarith
          have h10 : (d : ℝ) * (a * L) ≤ (d : ℝ) ^ 2 + (a * L) ^ 2 := by
            nlinarith [sq_nonneg ((d : ℝ) - a * L), mul_nonneg hd0.le (mul_nonneg ha0 (zero_le_one.trans hL1))]
          have h11 : (d : ℝ) ^ 2 ≤ e := by
            have h12 : d ^ 2 ≤ 3 ^ d := by
              have : ∀ n : ℕ, n ^ 2 ≤ 3 ^ n := by
                intro n
                induction n with
                | zero => simp
                | succ n ih =>
                  rcases Nat.lt_or_ge n 2 with h | h
                  · interval_cases n <;> norm_num
                  · rw [pow_succ 3 n]; nlinarith
              exact this d
            have h13 : (d : ℝ) ^ 2 ≤ 3 ^ d := by exact_mod_cast h12
            have := mul_nonneg hd0.le (show 0 ≤ C0 + 1 by linarith)
            rw [he]; linarith
          rw [mul_pow] at h10
          linarith
        have hpow : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * m := by rw [← pow_succ, Nat.sub_add_cancel hd1]
        have := mul_le_mul_of_nonneg_left h7 (pow_nonneg hm0.le (d - 1))
        rw [hpow]; linarith
      exact mul_nonneg hω0.le (by linarith)
    have hvol : ENNReal.ofReal (F.ncard : ℝ)
        ≤ ENNReal.ofReal (ω * ((m : ℝ) ^ d + e * (m : ℝ) ^ (d - 1) - d * (m : ℝ) ^ (d - 1) * t * bb)
          + max C1 0 * (m : ℝ) ^ (d - 1)) := by
      rw [ENNReal.ofReal_add hMain (mul_nonneg (le_max_right _ _) (pow_nonneg hm0.le _)),
        ENNReal.ofReal_natCast, ← volume_cubes hF.1]
      refine (measure_le_inter_add_sdiff volume (cubes F) (starD d lam m t C0)).trans ?_
      exact add_le_add ((measure_mono Set.inter_subset_right).trans hstar) hout
    have h := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg hMain (mul_nonneg (le_max_right _ _) (pow_nonneg hm0.le _)))).1 hvol
    refine h.trans_eq ?_
    rw [hC2]
    field_simp
    ring
  -- the root
  have h1 : t * bb ≤ m := (htb bb hbb0 hbbB).trans htB
  set h' : ℝ := -(t * bb) + C2 / d with hh'
  have hC2d : 0 ≤ C2 / d := div_nonneg hC20 hd0.le
  have hb := le_add_pow hd1 hm0 (show -(m : ℝ) ≤ h' by rw [hh']; linarith)
  have hroot : (F.ncard : ℝ) / ω ≤ (m + h') ^ d := by
    rw [div_le_iff₀' hω0]
    refine hcount.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hb) hω0.le)
    rw [hh']
    field_simp
    ring
  have hpos : 0 ≤ (m : ℝ) + h' := by rw [hh']; linarith
  have hfin := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hω0.le) hroot
    (inv_nonneg.2 hd0.le)
  rw [Real.pow_rpow_inv_natCast hpos (by omega)] at hfin
  change ((F.ncard : ℝ) / ω) ^ ((d : ℝ)⁻¹) ≤ m - t * bb + C2 / d
  rw [show (m : ℝ) - t * bb + C2 / d = m + h' by rw [hh']; ring]
  exact hfin

end ArwExcursions

#print axioms ArwExcursions.volume_holds
