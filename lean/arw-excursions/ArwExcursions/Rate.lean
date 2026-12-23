/-
The rate `a(u)` and `b = 1 / a` (l.51-59 of the text): on the unit sphere `a(u)` lies between two positive
constants and solves the equation, `b` is Lipschitz and integrable, its value at a coordinate vector is
`1 / arcosh (1 + d lam)`, and that number and the spherical average of `b` are positive.
-/
import ArwExcursions.Root

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions

namespace Rate

variable {d : ℕ} {lam : ℝ}

/-- The left side of the equation of the rate. -/
noncomputable def lhs (a : ℝ) (u : E d) : ℝ := (∑ i, Real.cosh (a * u i)) / d

/-- A lower bound for the roots. -/
noncomputable def aMin (lam : ℝ) : ℝ := Real.arcosh (1 + lam)

/-- An upper bound for the roots. -/
noncomputable def aMax (d : ℕ) (lam : ℝ) : ℝ := Real.sqrt (2 * d * lam)

lemma aMin_pos (hlam : 0 < lam) : 0 < aMin lam := Real.arcosh_pos (by linarith)

lemma sum_sq {u : E d} (hu : ‖u‖ = 1) : ∑ i, (u i) ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h.symm

lemma abs_coord_le {u : E d} (hu : ‖u‖ = 1) (i : Fin d) : |u i| ≤ 1 := by
  have h : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
  rwa [hu, Real.norm_eq_abs] at h

lemma continuous_lhs (u : E d) : Continuous fun a => lhs a u := by
  unfold lhs
  fun_prop

lemma lhs_zero (hd : 1 ≤ d) (u : E d) : lhs 0 u = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [lhs, div_self hd0]

lemma lhs_le_cosh (hd : 1 ≤ d) {u : E d} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    lhs a u ≤ Real.cosh a := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  unfold lhs
  rw [div_le_iff₀ hd0]
  have : ∀ i : Fin d, Real.cosh (a * u i) ≤ Real.cosh a := by
    intro i
    rw [Real.cosh_le_cosh, abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (abs_coord_le hu i)
  refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- `cosh y - y ^ 2 / 2` increases on the half line. -/
lemma cosh_sub_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.cosh x - x ^ 2 / 2 ≤ Real.cosh y - y ^ 2 / 2 := by
  have hder : ∀ z : ℝ, HasDerivAt (fun z => Real.cosh z - z ^ 2 / 2) (Real.sinh z - z) z := by
    intro z
    have h := (Real.hasDerivAt_cosh z).sub (((hasDerivAt_id z).pow 2).div_const 2)
    refine h.congr_deriv ?_
    simp
  have hmono : MonotoneOn (fun z => Real.cosh z - z ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun z _ => (hder z).continuousAt.continuousWithinAt
    · exact fun z _ => (hder z).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Ici] at hz
      rw [(hder z).deriv]
      have := Real.self_le_sinh_iff.2 (le_of_lt hz)
      linarith
  exact hmono hx (hx.trans hxy) hxy

lemma lhs_sub_ge (hd : 1 ≤ d) {u : E d} (hu : ‖u‖ = 1) {a a' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') :
    (a' ^ 2 - a ^ 2) / (2 * d) ≤ lhs a' u - lhs a u := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h : ∀ i : Fin d,
      (a' ^ 2 - a ^ 2) * (u i) ^ 2 / 2 ≤ Real.cosh (a' * u i) - Real.cosh (a * u i) := by
    intro i
    have := cosh_sub_sq_mono (mul_nonneg ha (abs_nonneg (u i)))
      (mul_le_mul_of_nonneg_right haa (abs_nonneg (u i)))
    have e : ∀ c : ℝ, 0 ≤ c → Real.cosh (c * |u i|) = Real.cosh (c * u i) := by
      intro c hc
      rw [← Real.cosh_abs (c * u i), abs_mul, abs_of_nonneg hc]
    rw [e a ha, e a' (ha.trans haa), mul_pow, mul_pow, sq_abs] at this
    linarith
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.sum_div, ← Finset.mul_sum, sum_sq hu, mul_one, Finset.sum_sub_distrib] at hs
  unfold lhs
  rw [div_sub_div_same, ← div_div]
  gcongr

lemma lhs_aMax (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) :
    1 + lam ≤ lhs (aMax d lam) u := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h := lhs_sub_ge hd hu le_rfl (Real.sqrt_nonneg (2 * d * lam))
  rw [lhs_zero hd, Real.sq_sqrt (by positivity)] at h
  have e : (2 * (d : ℝ) * lam - 0 ^ 2) / (2 * d) = lam := by
    have := hd0.ne'
    field_simp
    ring
  rw [e] at h
  unfold aMax
  linarith

/-- The set whose infimum is the root. -/
def roots (lam : ℝ) (u : E d) : Set ℝ := {a : ℝ | 0 < a ∧ 1 + lam ≤ (∑ i, Real.cosh (a * u i)) / d}

lemma aMin_le_of_mem (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) {a : ℝ} (ha : a ∈ roots lam u) :
    aMin lam ≤ a := by
  have h1 : 1 + lam ≤ Real.cosh a := le_trans ha.2 (lhs_le_cosh hd hu ha.1.le)
  have h2 := (Real.arcosh_le_arcosh (by linarith : (0 : ℝ) < 1 + lam) (Real.cosh_pos a)).2 h1
  rwa [Real.arcosh_cosh ha.1.le] at h2

lemma aMax_mem (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) : aMax d lam ∈ roots lam u := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  exact ⟨Real.sqrt_pos.2 (by positivity), lhs_aMax hd hlam hu⟩

lemma rateRoot_mem (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) : rateRoot d lam u ∈ roots lam u := by
  have e : roots lam u = Set.Ici (aMin lam) ∩ {a | 1 + lam ≤ lhs a u} := by
    ext a
    refine ⟨fun ha => ⟨aMin_le_of_mem hd hlam hu ha, ha.2⟩, fun ha => ⟨?_, ha.2⟩⟩
    exact lt_of_lt_of_le (aMin_pos hlam) ha.1
  have hc : IsClosed (roots lam u) := by
    rw [e]
    exact isClosed_Ici.inter (isClosed_le continuous_const (continuous_lhs u))
  exact hc.csInf_mem ⟨_, aMax_mem hd hlam hu⟩ ⟨0, fun a ha => ha.1.le⟩

lemma rateRoot_le (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) : rateRoot d lam u ≤ aMax d lam :=
  csInf_le ⟨0, fun _ ha => ha.1.le⟩ (aMax_mem hd hlam hu)

lemma aMin_le_rateRoot (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) : aMin lam ≤ rateRoot d lam u :=
  aMin_le_of_mem hd hlam hu (rateRoot_mem hd hlam hu)

/-- The root solves the equation. -/
lemma lhs_rateRoot (hd : 1 ≤ d) (hlam : 0 < lam) {u : E d} (hu : ‖u‖ = 1) :
    lhs (rateRoot d lam u) u = 1 + lam := by
  have hm := rateRoot_mem hd hlam hu
  have h0 : (0 : ℝ) ≤ rateRoot d lam u := hm.1.le
  have hmem : 1 + lam ∈ Set.Icc (lhs 0 u) (lhs (rateRoot d lam u) u) := by
    rw [lhs_zero hd]
    exact ⟨by linarith, hm.2⟩
  obtain ⟨c, hc, hce'⟩ := intermediate_value_Icc h0 (continuous_lhs u).continuousOn hmem
  have hce : lhs c u = 1 + lam := hce'
  have hc0 : 0 < c := by
    refine lt_of_le_of_ne hc.1 fun h => ?_
    rw [← h, lhs_zero hd] at hce
    linarith
  have : rateRoot d lam u ≤ c := csInf_le ⟨0, fun _ ha => ha.1.le⟩ ⟨hc0, hce.ge⟩
  rw [le_antisymm this hc.2]
  exact hce

lemma abs_cosh_sub_le {A x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |Real.cosh x - Real.cosh y| ≤ Real.sinh A * |x - y| := by
  have hA : 0 ≤ A := (abs_nonneg x).trans hx
  have hder : ∀ z ∈ Set.Icc (-A) A, HasDerivWithinAt Real.cosh (Real.sinh z) (Set.Icc (-A) A) z :=
    fun z _ => (Real.hasDerivAt_cosh z).hasDerivWithinAt
  have hbound : ∀ z ∈ Set.Icc (-A) A, ‖Real.sinh z‖ ≤ Real.sinh A := by
    intro z hz
    rw [Real.norm_eq_abs, Real.abs_sinh, Real.sinh_le_sinh]
    exact abs_le.2 hz
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc (-A) A)
    (abs_le.1 hy) (abs_le.1 hx)
  simpa only [Real.norm_eq_abs] using this

lemma abs_lhs_sub_le (hd : 1 ≤ d) {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a A : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) :
    |lhs a u - lhs a v| ≤ Real.sinh A * A * ‖u - v‖ := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hA : 0 ≤ A := ha.trans haA
  have hsA : 0 ≤ Real.sinh A := Real.sinh_nonneg_iff.2 hA
  have hb : ∀ w : E d, ‖w‖ = 1 → ∀ i, |a * w i| ≤ A := by
    intro w hw i
    rw [abs_mul, abs_of_nonneg ha]
    exact (mul_le_of_le_one_right ha (abs_coord_le hw i)).trans haA
  have h : ∀ i : Fin d, |Real.cosh (a * u i) - Real.cosh (a * v i)| ≤ Real.sinh A * A * ‖u - v‖ := by
    intro i
    refine (abs_cosh_sub_le (hb u hu i) (hb v hv i)).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]
    have hi : |u i - v i| ≤ ‖u - v‖ := by
      have h' : ‖(u - v) i‖ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) i
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h'
    exact mul_le_mul_of_nonneg_left (mul_le_mul haA hi (abs_nonneg _) hA) hsA
  unfold lhs
  rw [div_sub_div_same, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- The Lipschitz constant of the root. -/
noncomputable def lip (d : ℕ) (lam : ℝ) : ℝ :=
  Real.sinh (aMax d lam) * aMax d lam * d / aMin lam

lemma rateRoot_sub_le (hd : 1 ≤ d) (hlam : 0 < lam) {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rateRoot d lam v - rateRoot d lam u ≤ lip d lam * ‖u - v‖ := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hm := aMin_pos hlam
  have hA : 0 ≤ aMax d lam := Real.sqrt_nonneg _
  have hsA : 0 ≤ Real.sinh (aMax d lam) := Real.sinh_nonneg_iff.2 hA
  have hlip : 0 ≤ lip d lam := by unfold lip; positivity
  set a := rateRoot d lam u with ha
  set a' := rateRoot d lam v with ha'
  rcases le_total a' a with h | h
  · exact le_trans (by linarith) (mul_nonneg hlip (norm_nonneg _))
  have h1 : aMin lam ≤ a := aMin_le_rateRoot hd hlam hu
  have ha0 : 0 ≤ a := hm.le.trans h1
  have h2 := lhs_sub_ge hd hu ha0 h
  have h3 := abs_lhs_sub_le hd hu hv (ha0.trans h) (rateRoot_le hd hlam hv)
  have e1 : lhs a u = 1 + lam := lhs_rateRoot hd hlam hu
  have e2 : lhs a' v = 1 + lam := lhs_rateRoot hd hlam hv
  rw [e2, ← e1] at h3
  have h4 : (a' ^ 2 - a ^ 2) / (2 * d) ≤ Real.sinh (aMax d lam) * aMax d lam * ‖u - v‖ :=
    h2.trans ((le_abs_self _).trans h3)
  have h5 : aMin lam * (a' - a) / d ≤ (a' ^ 2 - a ^ 2) / (2 * d) := by
    have e : (a' ^ 2 - a ^ 2) / (2 * d) = (a' + a) / 2 * (a' - a) / d := by
      field_simp
      ring
    rw [e]
    gcongr
    linarith
  have h6 := h5.trans h4
  rw [div_le_iff₀ hd0] at h6
  unfold lip
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  nlinarith [h6]

lemma bRate_lip (hd : 1 ≤ d) (hlam : 0 < lam) {u v : E d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |bRate d lam u - bRate d lam v| ≤ lip d lam / aMin lam ^ 2 * ‖u - v‖ := by
  have hm := aMin_pos hlam
  have h1 := aMin_le_rateRoot hd hlam hu
  have h2 := aMin_le_rateRoot hd hlam hv
  have hu0 : 0 < rateRoot d lam u := hm.trans_le h1
  have hv0 : 0 < rateRoot d lam v := hm.trans_le h2
  have h3 : |rateRoot d lam v - rateRoot d lam u| ≤ lip d lam * ‖u - v‖ := by
    refine abs_sub_le_iff.2 ⟨rateRoot_sub_le hd hlam hu hv, ?_⟩
    rw [norm_sub_rev]
    exact rateRoot_sub_le hd hlam hv hu
  unfold bRate
  rw [inv_sub_inv hu0.ne' hv0.ne', abs_div, abs_of_pos (mul_pos hu0 hv0), div_mul_eq_mul_div, sq]
  exact div_le_div₀ ((abs_nonneg _).trans h3) h3 (mul_pos hm hm) (mul_le_mul h1 h2 hm.le hu0.le)

lemma bRate_single (hd : 1 ≤ d) (hlam : 0 < lam) (i : Fin d) :
    bRate d lam (EuclideanSpace.single i (1 : ℝ)) = bStar d lam := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h1 : 1 < 1 + (d : ℝ) * lam := by
    have := mul_pos hd0 hlam
    linarith
  have hsum : ∀ a : ℝ, (∑ j, Real.cosh (a * (EuclideanSpace.single i (1 : ℝ) : E d) j))
      = Real.cosh a + ((d : ℝ) - 1) := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : ∀ j ∈ Finset.univ.erase i,
        Real.cosh (a * (EuclideanSpace.single i (1 : ℝ) : E d) j) = 1 := by
      intro j hj
      simp [(Finset.mem_erase.1 hj).1]
    rw [Finset.sum_congr rfl h0, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hd, Nat.cast_one]
    simp
  have key : rateRoot d lam (EuclideanSpace.single i (1 : ℝ)) = Real.arcosh (1 + d * lam) := by
    have hmem : Real.arcosh (1 + d * lam) ∈ roots lam (EuclideanSpace.single i (1 : ℝ) : E d) := by
      refine ⟨Real.arcosh_pos h1, ?_⟩
      rw [hsum, Real.cosh_arcosh h1.le, le_div_iff₀ hd0]
      exact le_of_eq (by ring)
    refine le_antisymm (csInf_le ⟨0, fun _ ha => ha.1.le⟩ hmem) (le_csInf ⟨_, hmem⟩ fun a ha => ?_)
    have h2 := ha.2
    rw [hsum, le_div_iff₀ hd0] at h2
    have h3 : 1 + (d : ℝ) * lam ≤ Real.cosh a := by nlinarith [h2]
    have h4 := (Real.arcosh_le_arcosh (by linarith : (0 : ℝ) < 1 + d * lam) (Real.cosh_pos a)).2 h3
    rwa [Real.arcosh_cosh ha.1.le] at h4
  unfold bRate bStar
  rw [key]

lemma norm_sphere (u : Metric.sphere (0 : E d) 1) : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2

lemma integrable_bRate (hd : 1 ≤ d) (hlam : 0 < lam) :
    Integrable (fun u : Metric.sphere (0 : E d) 1 => bRate d lam u) (volume : Measure (E d)).toSphere := by
  have hm := aMin_pos hlam
  have hcont : Continuous fun u : Metric.sphere (0 : E d) 1 => bRate d lam u := by
    refine (LipschitzWith.of_dist_le_mul (K := (lip d lam / aMin lam ^ 2).toNNReal) fun u v => ?_).continuous
    rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    exact (bRate_lip hd hlam (norm_sphere u) (norm_sphere v)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Rate

theorem rateRoot_holds : RateRootStatement := by
  intro d lam hd hlam
  refine ⟨⟨Rate.aMax d lam, fun u hu => ?_⟩, Rate.integrable_bRate hd hlam⟩
  have h := Rate.rateRoot_mem hd hlam hu
  exact ⟨h.1, Rate.rateRoot_le hd hlam hu, h.2⟩

theorem rateLipschitz_holds : RateLipschitzStatement := by
  intro d lam hd hlam
  exact ⟨⟨_, fun u v hu hv => Rate.bRate_lip hd hlam hu hv⟩, Rate.bRate_single hd hlam⟩

theorem rateFacts_holds : RateFacts := by
  intro d lam hd hlam
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  refine ⟨?_, ?_⟩
  · unfold bStar
    exact inv_pos.2 (Real.arcosh_pos (by
      have := mul_pos hd0 hlam
      linarith))
  · set σ := (volume : Measure (E d)).toSphere with hσ
    have hne : σ ≠ 0 := by
      have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
      intro h
      have h' : σ Set.univ = 0 := by rw [h]; rfl
      rw [hσ, Measure.toSphere_apply_univ, mul_eq_zero] at h'
      rcases h' with h' | h'
      · rw [finrank_euclideanSpace_fin, Nat.cast_eq_zero] at h'
        omega
      · exact (Metric.measure_ball_pos volume (0 : E d) one_pos).ne' h'
    have : NeZero σ := ⟨hne⟩
    have hmass : 0 < σ.real Set.univ := by
      refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
      simpa only [Ne, Measure.measure_univ_eq_zero] using hne
    have hM : 0 < Rate.aMax d lam := Real.sqrt_pos.2 (by positivity)
    have hle : ∀ u : Metric.sphere (0 : E d) 1, (Rate.aMax d lam)⁻¹ ≤ bRate d lam u := by
      intro u
      have hu := Rate.norm_sphere u
      exact inv_anti₀ (Rate.rateRoot_mem hd1 hlam hu).1 (Rate.rateRoot_le hd1 hlam hu)
    have hint : σ.real Set.univ * (Rate.aMax d lam)⁻¹ ≤ ∫ u, bRate d lam u ∂σ := by
      have h := integral_mono (integrable_const (Rate.aMax d lam)⁻¹) (Rate.integrable_bRate hd1 hlam) hle
      rwa [integral_const, smul_eq_mul] at h
    unfold bBar
    rw [average_eq, smul_eq_mul]
    exact mul_pos (inv_pos.2 hmass) ((mul_pos hmass (inv_pos.2 hM)).trans_le hint)

end ArwExcursions
