import FinalRotors.M1
import FinalRotors.R0

/-!
# The share of the points of a square near the walls

The lattice sum of a periodic cut-off of the strips around the walls, compared with its integral.
-/

namespace FinalRotors

open AlignedRotor Complex MeasureTheory Set

namespace M1Wall

/-- The distance to the nearest half integer, up to the factor two. -/
noncomputable def hd (t : ℝ) : ℝ := |2 * t - round (2 * t)| / 2

/-- A tent: one within `2σ` of the half integers, zero beyond `4σ`. -/
noncomputable def tent (σ t : ℝ) : ℝ := max 0 (min 1 (2 - hd t / (2 * σ)))

theorem tent_nonneg (σ t : ℝ) : 0 ≤ tent σ t := le_max_left _ _

theorem tent_le_one (σ t : ℝ) : tent σ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem tent_per (σ t : ℝ) : tent σ (t + 1) = tent σ t := by
  have h : hd (t + 1) = hd t := by
    unfold hd
    have e : 2 * (t + 1) = 2 * t + ((2 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, round_add_intCast]
    push_cast
    congr 2
    ring
  unfold tent
  rw [h]

theorem hd_lip (s t : ℝ) : |hd s - hd t| ≤ |s - t| := by
  have key : ∀ s t : ℝ, hd s - hd t ≤ |s - t| := by
    intro s t
    have h1 := round_le (2 * s) (round (2 * t))
    have h2 : |2 * s - round (2 * t)| ≤ |2 * s - 2 * t| + |2 * t - round (2 * t)| := abs_sub_le _ _ _
    have h3 : |2 * s - 2 * t| = 2 * |s - t| := by
      rw [← mul_sub, abs_mul, abs_two]
    unfold hd
    linarith
  refine abs_le.2 ⟨?_, key s t⟩
  have := key t s
  rw [abs_sub_comm] at this
  linarith

theorem tent_lip {σ : ℝ} (σ0 : 0 < σ) (s t : ℝ) : |tent σ s - tent σ t| ≤ |s - t| / (2 * σ) := by
  unfold tent
  have h1 := abs_max_sub_max_le_abs (min 1 (2 - hd s / (2 * σ))) (min 1 (2 - hd t / (2 * σ))) 0
  rw [max_comm 0, max_comm 0]
  refine h1.trans ?_
  have h2 := abs_min_sub_min_le_max 1 (2 - hd s / (2 * σ)) 1 (2 - hd t / (2 * σ))
  refine h2.trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  · have e : 2 - hd s / (2 * σ) - (2 - hd t / (2 * σ)) = (hd t - hd s) / (2 * σ) := by ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * σ), abs_sub_comm]
    exact div_le_div_of_nonneg_right (hd_lip s t) (by positivity)

theorem tent_cont {σ : ℝ} (σ0 : 0 < σ) : Continuous (tent σ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨1 / (2 * σ), by positivity⟩) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  refine (tent_lip σ0 s t).trans (le_of_eq ?_)
  change |s - t| / (2 * σ) = 1 / (2 * σ) * |s - t|
  ring

theorem tent_one {σ t : ℝ} (σ0 : 0 < σ) {n : ℤ} (h : |t - n / 2| ≤ 2 * σ) : tent σ t = 1 := by
  have h1 := round_le (2 * t) n
  have h2 : |2 * t - (n : ℝ)| = 2 * |t - n / 2| := by
    have e : 2 * t - (n : ℝ) = 2 * (t - n / 2) := by ring
    rw [e, abs_mul, abs_two]
  have h3 : hd t / (2 * σ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    unfold hd
    linarith
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tent_int {σ : ℝ} (σ0 : 0 < σ) : ∫ t in Ico (0 : ℝ) 1, tent σ t ≤ 24 * σ := by
  set J : ℝ → Set ℝ := fun a => Icc (a - 4 * σ) (a + 4 * σ) with hJ
  have Ji : ∀ a, Integrable ((J a).indicator (1 : ℝ → ℝ)) := fun a =>
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  have Jv : ∀ a, ∫ t, (J a).indicator (1 : ℝ → ℝ) t = 8 * σ := by
    intro a
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have Jn : ∀ a t, 0 ≤ (J a).indicator (1 : ℝ → ℝ) t := fun a t =>
    indicator_nonneg (fun _ _ => zero_le_one) t
  set g : ℝ → ℝ := fun t => (J 0).indicator 1 t + (J (1 / 2)).indicator 1 t + (J 1).indicator 1 t with hg
  have gint : Integrable g := ((Ji 0).add (Ji (1 / 2))).add (Ji 1)
  have gv : ∫ t, g t = 24 * σ := by
    have h1 : Integrable (fun t => (J 0).indicator (1 : ℝ → ℝ) t + (J (1 / 2)).indicator 1 t) :=
      (Ji 0).add (Ji (1 / 2))
    rw [hg, integral_add h1 (Ji 1), integral_add (Ji 0) (Ji (1 / 2)), Jv, Jv, Jv]
    ring
  have le : ∀ t ∈ Ico (0 : ℝ) 1, tent σ t ≤ g t := by
    intro t ht
    by_cases h : hd t < 4 * σ
    · have r0 : (0 : ℤ) ≤ round (2 * t) := by
        rw [round_eq, Int.le_floor]
        push_cast
        linarith [ht.1]
      have r2 : round (2 * t) ≤ 2 := by
        rw [round_eq]
        have : ⌊2 * t + 1 / 2⌋ < 3 := by
          rw [Int.floor_lt]
          push_cast
          linarith [ht.2]
        omega
      have mem : t ∈ J ((round (2 * t) : ℝ) / 2) := by
        unfold hd at h
        have e : 2 * t - (round (2 * t) : ℝ) = 2 * (t - (round (2 * t) : ℝ) / 2) := by ring
        rw [e, abs_mul, abs_two] at h
        have h' := abs_lt.1 (show |t - (round (2 * t) : ℝ) / 2| < 4 * σ by linarith)
        simp only [hJ, mem_Icc]
        constructor <;> linarith [h'.1, h'.2]
      have one : (1 : ℝ) ≤ g t := by
        have c : round (2 * t) = 0 ∨ round (2 * t) = 1 ∨ round (2 * t) = 2 := by omega
        rcases c with c | c | c <;> rw [c] at mem <;> norm_num only [Int.cast_zero, Int.cast_one,
          Int.cast_ofNat] at mem <;> simp only [hg] <;> rw [indicator_of_mem mem, Pi.one_apply]
        · linarith [Jn (1 / 2) t, Jn 1 t]
        · linarith [Jn 0 t, Jn 1 t]
        · linarith [Jn 0 t, Jn (1 / 2) t]
      exact (tent_le_one _ _).trans one
    · have z : tent σ t = 0 := by
        have h1 : 2 ≤ hd t / (2 * σ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [not_lt.1 h]
        unfold tent
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [z]
      exact add_nonneg (add_nonneg (Jn _ _) (Jn _ _)) (Jn _ _)
  have ti : IntegrableOn (tent σ) (Ico (0 : ℝ) 1) :=
    ((tent_cont σ0).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  refine (setIntegral_mono_on ti gint.integrableOn measurableSet_Ico le).trans (gv ▸ ?_)
  refine setIntegral_le_integral gint (Filter.Eventually.of_forall fun t => ?_)
  exact add_nonneg (add_nonneg (Jn _ _) (Jn _ _)) (Jn _ _)

/-- The periodic cut-off of the strips. -/
noncomputable def cut (σ : ℝ) (z : ℂ) : ℝ := tent σ z.re + tent σ z.im

theorem cut_int {σ : ℝ} (σ0 : 0 < σ) :
    ∫ z in {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1}, cut σ z ≤ 48 * σ := by
  set Q : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 with hQ
  have e : Q = Complex.measurableEquivRealProd.symm ⁻¹'
      {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1} := by
    ext p
    simp [hQ, Complex.measurableEquivRealProd]
  have tr : ∫ z in {z : ℂ | z.re ∈ Set.Ico (0 : ℝ) 1 ∧ z.im ∈ Set.Ico (0 : ℝ) 1}, cut σ z
      = ∫ p in Q, cut σ (Complex.measurableEquivRealProd.symm p) := by
    rw [e]
    exact ((Complex.volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) (cut σ) _).symm
  have re : ∀ p : ℝ × ℝ, cut σ (Complex.measurableEquivRealProd.symm p) = tent σ p.1 + tent σ p.2 := by
    intro p
    rfl
  rw [tr]
  simp only [re]
  have comp : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f Q := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))).mono_set
      (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have i1 : IntegrableOn (fun p : ℝ × ℝ => tent σ p.1) Q := comp _ ((tent_cont σ0).comp continuous_fst)
  have i2 : IntegrableOn (fun p : ℝ × ℝ => tent σ p.2) Q := comp _ ((tent_cont σ0).comp continuous_snd)
  rw [integral_add i1 i2, hQ, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_fst (tent σ), integral_fun_snd (tent σ)]
  have v : (volume.restrict (Ico (0 : ℝ) 1)).real univ = 1 := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ico_of_le zero_le_one, sub_zero]
  rw [v, one_smul]
  have := tent_int σ0
  linarith

end M1Wall

open M1Wall in
theorem wallPiece_holds : wallPiece := by
  intro hgrid
  obtain ⟨C, hC⟩ := hgrid
  refine ⟨48 + 2 * |C|, fun σ σ0 σh q m hq T lam θ h1 h2 c L hL => ?_⟩
  have hq1 : 1 ≤ ‖toC q‖ := by
    have h0 : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      refine hq (funext fun i => ?_)
      fin_cases i
      · exact h.1
      · exact h.2
    rcases h0 with h0 | h0
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      change (1 : ℝ) ≤ |(q 0 : ℝ)|
      exact_mod_cast Int.one_le_abs h0
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      change (1 : ℝ) ≤ |(q 1 : ℝ)|
      exact_mod_cast Int.one_le_abs h0
  have q0 : 0 < ‖toC q‖ := lt_of_lt_of_le one_pos hq1
  have qne : toC q ≠ 0 := norm_pos_iff.1 q0
  have cqne : (starRingEnd ℂ) (toC q) ≠ 0 := (map_ne_zero _).2 qne
  set μ : ℂ := mu lam q m / (starRingEnd ℂ) (toC q) with hμ
  set c' : ℂ := T.c + (starRingEnd ℂ) (toC q) * θ with hc'
  have zeta : ∀ x, zetaAt T lam θ x = c' + μ * (starRingEnd ℂ) (toC x) := by
    intro x
    unfold zetaAt Mmap
    rw [map_div₀, hμ, hc']
    ring
  have nμ : ‖μ‖ = epsOf lam q m / ‖toC q‖ := by
    rw [hμ, norm_div, Complex.norm_conj]
    rfl
  set ε := epsOf lam q m with hε
  have s3 : 0 < σ ^ 3 := pow_pos σ0 3
  have ε0 : 0 < ε := lt_of_lt_of_le s3 h1
  have s2 : σ ^ 2 ≤ 1 / 4 := by nlinarith
  have s3' : σ ^ 3 ≤ σ / 4 := by
    have := mul_le_mul_of_nonneg_left s2 σ0.le
    nlinarith
  have μup : ‖μ‖ ≤ 2 * σ ^ 3 := by
    rw [nμ, div_le_iff₀ q0]
    exact h2.trans (le_mul_of_one_le_right (by positivity) hq1)
  have μ2 : ‖μ‖ ≤ 2 := by linarith
  have μ0 : 0 < ‖μ‖ := by
    rw [nμ]
    exact div_pos ε0 q0
  have s6 : σ ^ (-(6 : ℝ)) = (σ ^ 6)⁻¹ := by
    rw [Real.rpow_neg σ0.le, ← Real.rpow_natCast]
    norm_num
  have Lμ : (σ ^ 3)⁻¹ ≤ L * ‖μ‖ := by
    have h3 : (σ ^ 6)⁻¹ * ‖toC q‖ * (σ ^ 3 / ‖toC q‖) = (σ ^ 3)⁻¹ := by
      field_simp
    have h4 : σ ^ 3 / ‖toC q‖ ≤ ‖μ‖ := by
      rw [nμ]
      exact div_le_div_of_nonneg_right h1 q0.le
    rw [s6] at hL
    have h5 : 0 ≤ (σ ^ 6)⁻¹ * ‖toC q‖ := by positivity
    rw [← h3]
    exact mul_le_mul hL h4 (by positivity) (h5.trans hL)
  have Lμ1 : 1 ≤ L * ‖μ‖ := by
    refine le_trans ?_ Lμ
    rw [one_le_inv₀ s3]
    linarith
  have per : ∀ z, cut σ (z + 1) = cut σ z ∧ cut σ (z + I) = cut σ z := by
    intro z
    unfold cut
    simp [tent_per]
  have bd : ∀ z, |cut σ z| ≤ 2 := by
    intro z
    unfold cut
    rw [abs_of_nonneg (add_nonneg (tent_nonneg _ _) (tent_nonneg _ _))]
    linarith [tent_le_one σ z.re, tent_le_one σ z.im]
  have lip : ∀ z z', |cut σ z - cut σ z'| ≤ 1 / σ * ‖z - z'‖ := by
    intro z z'
    unfold cut
    have e : tent σ z.re + tent σ z.im - (tent σ z'.re + tent σ z'.im)
        = (tent σ z.re - tent σ z'.re) + (tent σ z.im - tent σ z'.im) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have r : |z.re - z'.re| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have i : |z.im - z'.im| ≤ ‖z - z'‖ := by
      rw [← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have t1 := (tent_lip σ0 z.re z'.re).trans
      (div_le_div_of_nonneg_right r (by positivity : (0 : ℝ) ≤ 2 * σ))
    have t2 := (tent_lip σ0 z.im z'.im).trans
      (div_le_div_of_nonneg_right i (by positivity : (0 : ℝ) ≤ 2 * σ))
    refine (add_le_add t1 t2).trans (le_of_eq ?_)
    field_simp
    ring
  have G := hC (cut σ) 2 (1 / σ) per bd lip c' μ c L μ2 Lμ1
  have fin := boxAt_finite c L
  set N : ℝ := ((boxAt c L).ncard : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have count : (({x | x ∈ boxAt c L ∧ NearWall σ (zetaAt T lam θ x)}.ncard : ℕ) : ℝ)
      ≤ ∑ᶠ x ∈ boxAt c L, cut σ (c' + μ * (starRingEnd ℂ) (toC x)) := by
    set W := {x | x ∈ boxAt c L ∧ NearWall σ (zetaAt T lam θ x)} with hW
    have Wsub : W ⊆ boxAt c L := fun x hx => hx.1
    have Wfin : W.Finite := fin.subset Wsub
    rw [finsum_mem_eq_finite_toFinset_sum _ fin, ncard_eq_toFinset_card W Wfin, Finset.cast_card]
    refine le_trans (Finset.sum_le_sum fun x hx => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finite.toFinset_subset_toFinset.2 Wsub) fun x _ _ =>
        add_nonneg (tent_nonneg _ _) (tent_nonneg _ _))
    have hx' := (Wfin.mem_toFinset.1 hx).2
    rw [zeta] at hx'
    obtain ⟨n, hn | hn⟩ := hx'
    · unfold cut
      rw [tent_one σ0 hn]
      linarith [tent_nonneg σ (c' + μ * (starRingEnd ℂ) (toC x)).im]
    · unfold cut
      rw [tent_one σ0 hn]
      linarith [tent_nonneg σ (c' + μ * (starRingEnd ℂ) (toC x)).re]
  have e1 : 1 / σ * ‖μ‖ ≤ σ := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ σ0]
    have := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 2 * σ)
    nlinarith
  have e2 : 2 / (L * ‖μ‖) ≤ σ := by
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos Lμ1)]
    have h := mul_le_mul_of_nonneg_left Lμ σ0.le
    have h' : σ * (σ ^ 3)⁻¹ = (σ ^ 2)⁻¹ := by
      field_simp
    have h'' : (2 : ℝ) ≤ (σ ^ 2)⁻¹ := by
      rw [le_inv_comm₀ two_pos (pow_pos σ0 2)]
      linarith
    linarith
  have err : C * N * (1 / σ * ‖μ‖ + 2 / (L * ‖μ‖)) ≤ 2 * |C| * N * σ := by
    have p : 0 ≤ 1 / σ * ‖μ‖ + 2 / (L * ‖μ‖) := by
      have : 0 < L * ‖μ‖ := lt_of_lt_of_le one_pos Lμ1
      positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) N0) p).trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add e1 e2) (mul_nonneg (abs_nonneg C) N0)
    linarith
  have main := mul_le_mul_of_nonneg_left (cut_int σ0) N0
  have G' := (abs_le.1 G).2
  refine count.trans ?_
  have : (48 + 2 * |C|) * σ * N = N * (48 * σ) + 2 * |C| * N * σ := by ring
  rw [this]
  linarith

end FinalRotors

#print axioms FinalRotors.wallPiece_holds
