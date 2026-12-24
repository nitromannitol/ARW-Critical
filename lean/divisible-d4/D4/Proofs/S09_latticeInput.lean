-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
S09 (l.258-276): the lattice fields `h` and `F_N` exist.

The fields are the isonormal Gaussian process on `L²((0, ∞) × [-π, π]⁴)` evaluated at

  `h_s(x)`: `1_{(τ(n-s), N]}(t) · w(t, ξ)^{1/2} (cos x·ξ + sin x·ξ)`,
  `F_N(x)`: `1_{(N, ∞)}(t) · w(t, ξ)^{1/2} (cos x·ξ + sin x·ξ - 1)`,

with `w(t, ξ) = (2π)^{-4} K̂_t(ξ) / t`.  Since `w` is even in `ξ`, the sine terms of
the products integrate to zero.  `s ↦ h_s(x)` is then replaced by a continuous
modification.
-/
import D4.Proofs.Shared.KernelBasic
import LatticeProb.LQG.QuantumZipper.Proofs.GFF.Existence.GaussianSeries
import LatticeProb.Prob.KolmogorovChentsovContinuity.ChentsovPiModification

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap RealInnerProductSpace

namespace D4

/-! ### The weight -/

private noncomputable def S09_w (χ : ℝ → ℝ) (p : ℝ × E4) : ℝ :=
  ((2 * Real.pi) ^ 4)⁻¹ * Khat χ p.1 p.2 / p.1

private noncomputable def S09_mu : Measure (ℝ × E4) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict torusBox)

private instance S09_mu_sfinite : SFinite S09_mu := by
  unfold S09_mu; infer_instance

private lemma S09_mu_eq : S09_mu =
    (volume : Measure (ℝ × E4)).restrict (Set.Ioi 0 ×ˢ torusBox) := by
  rw [S09_mu, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma S09_S_continuousOn (χ : 𝓢(ℝ, ℝ)) (h0 : ∀ u, 0 ≤ χ u) :
    ContinuousOn (fun p : ℝ × E4 => kbS χ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p hp
  have hp1 : 0 < p.1 := hp.1
  set c : ℝ := p.1 / 2 with hc
  have hc0 : 0 < c := half_pos hp1
  obtain ⟨M, hM0, hM⟩ := kb_decay χ
  have hcont : Continuous fun q : ℝ × E4 => kbS χ (max q.1 c) q.2 := by
    unfold kbS
    refine continuous_tsum (u := fun j : ℤ => M * (1 + (c * Real.pi * j) ^ 2)⁻¹) (fun j => ?_)
      ((kb_sum (c * Real.pi) (by positivity)).1.mul_left M) (fun j q => ?_)
    · have := kb_theta_continuous
      exact χ.continuous.comp (by fun_prop)
    · rw [Real.norm_of_nonneg (h0 _)]
      exact kb_term χ M hM0 hM c _ hc0 (le_max_right _ _) q.2 j
  refine (hcont.continuousAt.congr ?_).continuousWithinAt
  have hnear : ∀ᶠ q : ℝ × E4 in 𝓝 p, c < q.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (show c < p.1 by rw [hc]; linarith)
  filter_upwards [hnear] with q hq
  rw [max_eq_left hq.le]

private lemma S09_w_continuousOn (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) :
    ContinuousOn (S09_w χ) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hS := S09_S_continuousOn χ h.nonneg
  have hf : Continuous fun p : ℝ × E4 =>
      4 * nuStar ^ 2 * (p.1 ^ 4 / moment χ 4 + p.1 ^ 2 / (6 * moment χ 2)) := by fun_prop
  have hK : ContinuousOn (fun p : ℝ × E4 => Khat χ p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    (hf.continuousOn.mul hS).congr fun p _ => kb_Khat χ p.1 p.2
  unfold S09_w
  exact (continuousOn_const.mul hK).div continuousOn_fst fun p hp => ne_of_gt hp.1

private lemma S09_w_nonneg (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (p : ℝ × E4) (hp : 0 < p.1) :
    0 ≤ S09_w χ p :=
  div_nonneg (mul_nonneg (by positivity) (kb_Khat_nonneg χ h p.1 hp p.2)) hp.le

private lemma S09_w_bound (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × E4, 0 < p.1 → p.1 ≤ T → S09_w χ p ≤ C := by
  obtain ⟨M, hM0, hM⟩ := kb_S_le χ h.nonneg
  have h4 := kb_moment χ h 4
  have h2 := kb_moment χ h 2
  set U : ℝ := max T 1 with hU
  have hU0 : 0 < U := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨((2 * Real.pi) ^ 4)⁻¹ * (4 * nuStar ^ 2 * M *
    (U ^ 3 / moment χ 4 + U ^ 2 / moment χ 4 + U / (6 * moment χ 2) + 1 / (6 * moment χ 2))),
    by positivity, fun p hp hpT => ?_⟩
  obtain ⟨t, ξ⟩ := p
  simp only at hp hpT
  have htU : t ≤ U := hpT.trans (le_max_left _ _)
  have hfac := (kb_factor_pos χ h t hp).le
  have hK : Khat χ t ξ ≤
      4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) * (M * (1 + 1 / t)) := by
    rw [kb_Khat]
    exact mul_le_mul_of_nonneg_left (hM t hp ξ) hfac
  have e : 4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) * (M * (1 + 1 / t)) / t
      = 4 * nuStar ^ 2 * M * (t ^ 3 / moment χ 4 + t ^ 2 / moment χ 4 + t / (6 * moment χ 2)
        + 1 / (6 * moment χ 2)) := by
    field_simp
    try ring
  unfold S09_w
  simp only
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (div_le_div_of_nonneg_right hK hp.le).trans (e.le.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  gcongr

/-! ### The trigonometric factors -/

private noncomputable def S09_cas (x : Z4) (ξ : E4) : ℝ :=
  Real.cos (inner ℝ (toE x) ξ) + Real.sin (inner ℝ (toE x) ξ)

private lemma S09_cas_continuous (x : Z4) : Continuous (S09_cas x) := by
  unfold S09_cas
  fun_prop

private lemma S09_toE_add (x y : Z4) : toE (x + y) = toE x + toE y := by
  unfold toE
  ext i
  simp

private lemma S09_toE_sub (x y : Z4) : toE (x - y) = toE x - toE y := by
  unfold toE
  ext i
  simp

private lemma S09_Khat_int (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t)
    (g : E4 → ℝ) (hg : Continuous g) :
    IntegrableOn (fun ξ => g ξ * Khat χ t ξ) torusBox :=
  (hg.mul (kb_Khat_continuous χ h t ht)).continuousOn.integrableOn_compact kb_torus_compact

/-- The sine part of the Fourier integral vanishes. -/
private lemma S09_sin_zero (χ : ℝ → ℝ) (t : ℝ) (z : Z4) :
    ∫ ξ in torusBox, Real.sin (inner ℝ (toE z) ξ) * Khat χ t ξ = 0 := by
  set f : E4 → ℝ := fun ξ => Real.sin (inner ℝ (toE z) ξ) * Khat χ t ξ with hf
  have hbox : ∀ ξ : E4, -ξ ∈ torusBox ↔ ξ ∈ torusBox := by
    intro ξ
    simp only [torusBox, Set.mem_ofPred_eq, PiLp.neg_apply, Set.mem_Icc]
    refine forall_congr' fun i => ⟨fun hh => ?_, fun hh => ?_⟩
    · exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
    · exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hodd : ∀ ξ, f (-ξ) = -f ξ := by
    intro ξ
    have hth : theta (-ξ) = theta ξ := by
      unfold theta lam
      simp
    have hK : Khat χ t (-ξ) = Khat χ t ξ := by
      unfold Khat
      rw [hth]
    simp only [hf, inner_neg_right, Real.sin_neg, hK, neg_mul]
  have hm : MeasurableSet torusBox := kb_torus_compact.measurableSet
  have h1 : ∫ ξ, torusBox.indicator f (-ξ) = ∫ ξ, torusBox.indicator f ξ :=
    integral_neg_eq_self _ _
  have h2 : (fun ξ => torusBox.indicator f (-ξ)) = fun ξ => -torusBox.indicator f ξ := by
    funext ξ
    by_cases hξ : ξ ∈ torusBox
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem ((hbox ξ).2 hξ), hodd]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem (mt (hbox ξ).1 hξ), neg_zero]
  rw [h2, integral_neg, integral_indicator hm] at h1
  linarith

private lemma S09_Klat (χ : ℝ → ℝ) (t : ℝ) (z : Z4) :
    ((2 * Real.pi) ^ 4)⁻¹ * ∫ ξ in torusBox, Real.cos (inner ℝ (toE z) ξ) * Khat χ t ξ
      = Klat χ t z := rfl

/-- The inner integral for two values of `h`. -/
private lemma S09_inner_h (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t) (x y : Z4) :
    ∫ ξ in torusBox, S09_w χ (t, ξ) * (S09_cas x ξ * S09_cas y ξ) = Klat χ t (x - y) / t := by
  have e : ∀ ξ, S09_w χ (t, ξ) * (S09_cas x ξ * S09_cas y ξ) =
      ((2 * Real.pi) ^ 4)⁻¹ / t * (Real.cos (inner ℝ (toE (x - y)) ξ) * Khat χ t ξ
        + Real.sin (inner ℝ (toE (x + y)) ξ) * Khat χ t ξ) := by
    intro ξ
    have hp : S09_cas x ξ * S09_cas y ξ = Real.cos (inner ℝ (toE (x - y)) ξ)
        + Real.sin (inner ℝ (toE (x + y)) ξ) := by
      rw [S09_toE_sub, S09_toE_add, inner_sub_left, inner_add_left, Real.cos_sub, Real.sin_add]
      unfold S09_cas
      ring
    rw [hp]
    unfold S09_w
    dsimp only
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_add (S09_Khat_int χ h t ht _ (by fun_prop))
    (S09_Khat_int χ h t ht _ (by fun_prop)), S09_sin_zero, add_zero, ← S09_Klat]
  ring

/-- The inner integral for two values of `F_N`. -/
private lemma S09_inner_F (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t) (x y : Z4) :
    ∫ ξ in torusBox, S09_w χ (t, ξ) * ((S09_cas x ξ - 1) * (S09_cas y ξ - 1)) =
      (Klat χ t (x - y) - Klat χ t x - Klat χ t y + Klat χ t 0) / t := by
  set c : Z4 → E4 → ℝ := fun z ξ => Real.cos (inner ℝ (toE z) ξ) * Khat χ t ξ with hc
  set s : Z4 → E4 → ℝ := fun z ξ => Real.sin (inner ℝ (toE z) ξ) * Khat χ t ξ with hs
  have hci : ∀ z, Integrable (c z) (volume.restrict torusBox) := fun z =>
    S09_Khat_int χ h t ht _ (by fun_prop)
  have hsi : ∀ z, Integrable (s z) (volume.restrict torusBox) := fun z =>
    S09_Khat_int χ h t ht _ (by fun_prop)
  have h0 : toE (0 : Z4) = 0 := by
    unfold toE
    ext i
    simp
  have e : ∀ ξ, S09_w χ (t, ξ) * ((S09_cas x ξ - 1) * (S09_cas y ξ - 1)) =
      ((2 * Real.pi) ^ 4)⁻¹ / t * ((c (x - y) ξ + s (x + y) ξ) - (c x ξ + s x ξ)
        - (c y ξ + s y ξ) + c 0 ξ) := by
    intro ξ
    have hp : S09_cas x ξ * S09_cas y ξ = Real.cos (inner ℝ (toE (x - y)) ξ)
        + Real.sin (inner ℝ (toE (x + y)) ξ) := by
      rw [S09_toE_sub, S09_toE_add, inner_sub_left, inner_add_left, Real.cos_sub, Real.sin_add]
      unfold S09_cas
      ring
    have hp' : (S09_cas x ξ - 1) * (S09_cas y ξ - 1) =
        S09_cas x ξ * S09_cas y ξ - S09_cas x ξ - S09_cas y ξ + 1 := by ring
    rw [hp', hp]
    simp only [hc, hs, h0, inner_zero_left, Real.cos_zero]
    unfold S09_w S09_cas
    dsimp only
    ring
  simp_rw [e]
  have i1 : Integrable (fun ξ => c (x - y) ξ + s (x + y) ξ) (volume.restrict torusBox) :=
    (hci _).add (hsi _)
  have i2 : Integrable (fun ξ => c x ξ + s x ξ) (volume.restrict torusBox) := (hci _).add (hsi _)
  have i3 : Integrable (fun ξ => c y ξ + s y ξ) (volume.restrict torusBox) := (hci _).add (hsi _)
  have hsz : ∀ z, ∫ ξ in torusBox, s z ξ = 0 := fun z => S09_sin_zero χ t z
  have hcz : ∀ z, ∫ ξ in torusBox, c z ξ = (2 * Real.pi) ^ 4 * Klat χ t z := by
    intro z
    show ∫ ξ in torusBox, Real.cos (inner ℝ (toE z) ξ) * Khat χ t ξ = _
    rw [← S09_Klat, mul_inv_cancel_left₀ (by positivity)]
  rw [integral_const_mul]
  have hsum : ∫ ξ in torusBox, ((c (x - y) ξ + s (x + y) ξ) - (c x ξ + s x ξ)
        - (c y ξ + s y ξ) + c 0 ξ) = (2 * Real.pi) ^ 4 *
      (Klat χ t (x - y) - Klat χ t x - Klat χ t y + Klat χ t 0) := by
    have j1 : Integrable (fun ξ => c (x - y) ξ + s (x + y) ξ - (c x ξ + s x ξ))
        (volume.restrict torusBox) := i1.sub i2
    have j2 : Integrable (fun ξ => c (x - y) ξ + s (x + y) ξ - (c x ξ + s x ξ) - (c y ξ + s y ξ))
        (volume.restrict torusBox) := j1.sub i3
    rw [integral_add j2 (hci 0), integral_sub j1 i3, integral_sub i1 i2,
        integral_add (hci _) (hsi _),
      integral_add (hci _) (hsi _), integral_add (hci _) (hsi _), hsz, hsz, hsz, hcz, hcz, hcz,
      hcz]
    ring
  rw [hsum]
  have := Real.pi_pos.ne'
  field_simp
  try ring

/-! ### `V` and `τ` -/

private noncomputable def S09_k (χ : ℝ → ℝ) (q : ℝ) : ℝ := Klat χ q 0 / q

private lemma S09_k_eq (χ : ℝ → ℝ) (q : ℝ) : S09_k χ q = ∫ ξ in torusBox, S09_w χ (q, ξ) := by
  unfold S09_k S09_w
  rw [kb_Klat_zero, ← integral_const_mul, ← integral_div]

private lemma S09_k_nonneg (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (q : ℝ) (hq : 0 < q) :
    0 ≤ S09_k χ q := by
  rw [S09_k_eq]
  exact integral_nonneg fun ξ => S09_w_nonneg χ h (q, ξ) hq

private lemma S09_torus_finite : IsFiniteMeasure (volume.restrict torusBox) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact kb_torus_compact.measure_lt_top⟩

/-- `w` is integrable over a bounded range of scales. -/
private lemma S09_w_integrable_bounded (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (T : ℝ) :
    Integrable (S09_w χ)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict torusBox)) := by
  have := S09_torus_finite
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  obtain ⟨C, hC0, hC⟩ := S09_w_bound χ h T
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ torusBox ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    fun p hp => ⟨hp.1.1, trivial⟩
  have hm : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ torusBox) :=
    measurableSet_Ioc.prod kb_torus_compact.measurableSet
  have e : (volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume.restrict torusBox) =
      (volume : Measure (ℝ × E4)).restrict (Set.Ioc 0 T ×ˢ torusBox) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine Integrable.of_bound ?_ C ?_
  · rw [e]
    exact ((S09_w_continuousOn χ h).mono hsub).aestronglyMeasurable hm
  · rw [e]
    refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun p hp => ?_)
    rw [Real.norm_of_nonneg (S09_w_nonneg χ h p hp.1.1)]
    exact hC p hp.1.1 hp.1.2

private lemma S09_k_integrable (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (T : ℝ) :
    IntegrableOn (S09_k χ) (Set.Ioc 0 T) := by
  have := S09_torus_finite
  refine (S09_w_integrable_bounded χ h T).integral_prod_left.congr (Eventually.of_forall fun q =>
      ?_)
  exact (S09_k_eq χ q).symm

private lemma S09_V_eq (χ : ℝ → ℝ) (t : ℝ) : Vsc χ t = ∫ q in Set.Ioc 0 t, S09_k χ q := rfl

private lemma S09_V_sub (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (a N : ℝ) (ha : 0 ≤ a) (haN : a ≤ N) :
    ∫ t in Set.Ioc a N, S09_k χ t = Vsc χ N - Vsc χ a := by
  have hsplit : Set.Ioc (0 : ℝ) N = Set.Ioc 0 a ∪ Set.Ioc a N :=
      (Set.Ioc_union_Ioc_eq_Ioc ha haN).symm
  have hint := S09_k_integrable χ h N
  rw [S09_V_eq χ N, S09_V_eq χ a, hsplit,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint.mono_set (Set.Ioc_subset_Ioc_right haN))
      (hint.mono_set (Set.Ioc_subset_Ioc_left ha))]
  ring

/-- `V(τ(u)) = u` and `τ(u) ∈ [0, N]` for `u ∈ [0, V(N)]`. -/
private lemma S09_tau (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (N u : ℝ) (hN : 0 ≤ N) (hu0 : 0 ≤ u)
    (hu : u ≤ Vsc χ N) :
    0 ≤ tau χ u ∧ tau χ u ≤ N ∧ Vsc χ (tau χ u) = u := by
  have hcont : ContinuousOn (Vsc χ) (Set.Icc 0 N) := by
    have h1 : IntegrableOn (S09_k χ) (Set.Icc 0 N) :=
      (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 (S09_k_integrable χ h N)
    exact intervalIntegral.continuousOn_primitive h1
  set A : Set ℝ := Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici u with hA
  have hAc : IsClosed A := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAk : IsCompact A := isCompact_Icc.of_isClosed_subset hAc Set.inter_subset_left
  have hAne : A.Nonempty := ⟨N, ⟨hN, le_rfl⟩, hu⟩
  have hmem := hAk.sInf_mem hAne
  set c : ℝ := sInf A with hc
  have htau : tau χ u = c := by
    refine IsLeast.csInf_eq ⟨⟨hmem.1.1, hmem.2⟩, fun t ht => ?_⟩
    by_cases htN : t ≤ N
    · exact csInf_le hAk.bddBelow ⟨⟨ht.1, htN⟩, ht.2⟩
    · exact hmem.1.2.trans (le_of_lt (not_le.1 htN))
  rw [htau]
  refine ⟨hmem.1.1, hmem.1.2, le_antisymm ?_ hmem.2⟩
  have hV0 : Vsc χ 0 = 0 := by simp [S09_V_eq]
  have hivt := intermediate_value_Icc hmem.1.1
    (hcont.mono (Set.Icc_subset_Icc_right hmem.1.2))
  obtain ⟨d, hd, hVd⟩ := hivt ⟨hV0.le.trans hu0, hmem.2⟩
  have hdA : d ∈ A := ⟨⟨hd.1, hd.2.trans hmem.1.2⟩, hVd.ge⟩
  have hcd : c ≤ d := csInf_le hAk.bddBelow hdA
  have : d = c := le_antisymm hd.2 hcd
  rw [← this, hVd]

private lemma S09_tau_nonneg (χ : ℝ → ℝ) (u : ℝ) : 0 ≤ tau χ u :=
  Real.sInf_nonneg fun _ ht => ht.1

private lemma S09_tau_mono (χ : 𝓢(ℝ, ℝ)) (N u u' : ℝ) (hN : 0 ≤ N) (huu : u ≤ u')
    (hu : u' ≤ Vsc χ N) : tau χ u ≤ tau χ u' :=
  csInf_le_csInf ⟨0, fun _ ht => ht.1⟩ ⟨N, hN, hu⟩ fun _ ht => ⟨ht.1, huu.trans ht.2⟩

/-! ### The feature vectors -/

private abbrev S09_T : Type := (ℝ × Z4) ⊕ Z4

private noncomputable def S09_clamp (n s : ℝ) : ℝ := max 0 (min s n)

private noncomputable def S09_Iv (χ : ℝ → ℝ) (N : ℝ) : S09_T → Set ℝ :=
  Sum.elim (fun p => Set.Ioc (tau χ (Vsc χ N - S09_clamp (Vsc χ N) p.1)) N) (fun _ => Set.Ioi N)

private noncomputable def S09_Tr : S09_T → E4 → ℝ :=
  Sum.elim (fun p ξ => S09_cas p.2 ξ) (fun x ξ => S09_cas x ξ - 1)

private noncomputable def S09_Phi (χ : ℝ → ℝ) (N : ℝ) (i : S09_T) : ℝ × E4 → ℝ :=
  (S09_Iv χ N i ×ˢ Set.univ).indicator fun p => Real.sqrt (S09_w χ p) * S09_Tr i p.2

private lemma S09_Iv_meas (χ : ℝ → ℝ) (N : ℝ) (i : S09_T) : MeasurableSet (S09_Iv χ N i) := by
  rcases i with p | x
  · exact measurableSet_Ioc
  · exact measurableSet_Ioi

private lemma S09_Iv_pos (χ : ℝ → ℝ) (N : ℝ) (hN : 1 ≤ N) (i : S09_T) :
    S09_Iv χ N i ⊆ Set.Ioi 0 := by
  rcases i with p | x
  · intro t ht
    exact lt_of_le_of_lt (S09_tau_nonneg _ _) ht.1
  · intro t ht
    exact lt_of_lt_of_le one_pos (hN.trans (le_of_lt ht))

private lemma S09_Tr_continuous (i : S09_T) : Continuous (S09_Tr i) := by
  rcases i with p | x
  · exact S09_cas_continuous _
  · exact (S09_cas_continuous _).sub continuous_const

/-- The square of a feature vector. -/
private lemma S09_Phi_sq (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (N : ℝ) (hN : 1 ≤ N) (i : S09_T)
    (p : ℝ × E4) : S09_Phi χ N i p ^ 2 =
      (S09_Iv χ N i ×ˢ Set.univ).indicator (fun p => S09_w χ p * S09_Tr i p.2 ^ 2) p := by
  unfold S09_Phi
  by_cases hp : p ∈ S09_Iv χ N i ×ˢ (Set.univ : Set E4)
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_pow,
      Real.sq_sqrt (S09_w_nonneg χ h p (S09_Iv_pos χ N hN i hp.1))]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    simp

private lemma S09_Phi_meas (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (N : ℝ) (i : S09_T) :
    AEStronglyMeasurable (S09_Phi χ N i) S09_mu := by
  refine AEStronglyMeasurable.indicator ?_ ((S09_Iv_meas χ N i).prod MeasurableSet.univ)
  rw [S09_mu_eq]
  refine ContinuousOn.aestronglyMeasurable ?_
    (measurableSet_Ioi.prod kb_torus_compact.measurableSet)
  have hsub : Set.Ioi (0 : ℝ) ×ˢ torusBox ⊆ Set.Ioi 0 ×ˢ Set.univ :=
    fun p hp => ⟨hp.1, trivial⟩
  exact (((S09_w_continuousOn χ h).mono hsub).sqrt).mul
    ((S09_Tr_continuous i).comp continuous_snd).continuousOn

private lemma S09_mu_restrict (S : Set ℝ) (hS : S ⊆ Set.Ioi 0) (hm : MeasurableSet S) :
    S09_mu.restrict (S ×ˢ Set.univ) = (volume.restrict S).prod (volume.restrict torusBox) := by
  unfold S09_mu
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict hm,
    Set.inter_eq_self_of_subset_left hS]

/-- `‖ξ‖²/(2π²) ≤ 1 - λ(ξ)` on the torus. -/
private lemma S09_lam (ξ : E4) (hξ : ξ ∈ torusBox) :
    ‖ξ‖ ^ 2 / (2 * Real.pi ^ 2) ≤ 1 - lam ξ := by
  have hc : ∀ i : Fin 4, Real.cos (ξ i) ≤ 1 - 2 / Real.pi ^ 2 * (ξ i) ^ 2 := fun i =>
    Real.cos_le_one_sub_mul_cos_sq (abs_le.2 ⟨(hξ i).1, (hξ i).2⟩)
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hc i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold lam
  have e : (∑ i, (ξ i) ^ 2) / (2 * Real.pi ^ 2) = (2 / Real.pi ^ 2 * ∑ i, (ξ i) ^ 2) / 4 := by
    have := Real.pi_pos.ne'
    field_simp
    try ring
  rw [e]
  linarith

private lemma S09_cas_sub (x : Z4) (ξ : E4) : (S09_cas x ξ - 1) ^ 2 ≤ 4 * ‖toE x‖ ^ 2 * ‖ξ‖ ^ 2 :=
    by
  set u : ℝ := inner ℝ (toE x) ξ with hu
  have h1 : |Real.cos u - 1| ≤ |u| := by
    have := Real.abs_cos_sub_cos_le u 0
    simpa using this
  have h2 : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  have h3 : |S09_cas x ξ - 1| ≤ 2 * |u| := by
    unfold S09_cas
    rw [← hu, show Real.cos u + Real.sin u - 1 = (Real.cos u - 1) + Real.sin u by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have h4 : |u| ≤ ‖toE x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
  have h5 : |S09_cas x ξ - 1| ≤ 2 * (‖toE x‖ * ‖ξ‖) := h3.trans (by linarith)
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rw [sq_abs] at h6
  refine h6.trans (le_of_eq ?_)
  ring

/-- The part of the square of `F_N` over the scales above `N` is integrable. -/
private lemma S09_F_integrable (h1 : S05_decomp) (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (N : ℝ)
    (hN : 1 ≤ N) (x : Z4) :
    Integrable (fun p : ℝ × E4 => S09_w χ p * (S09_cas x p.2 - 1) ^ 2)
      ((volume.restrict (Set.Ioi N)).prod (volume.restrict torusBox)) := by
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  have hIoi : Set.Ioi N ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hN0.le
  have hm : AEStronglyMeasurable (fun p : ℝ × E4 => S09_w χ p * (S09_cas x p.2 - 1) ^ 2)
      ((volume.restrict (Set.Ioi N)).prod (volume.restrict torusBox)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ContinuousOn.aestronglyMeasurable ?_
      (measurableSet_Ioi.prod kb_torus_compact.measurableSet)
    have hsub : Set.Ioi N ×ˢ torusBox ⊆ Set.Ioi 0 ×ˢ Set.univ :=
      fun p hp => ⟨hIoi hp.1, trivial⟩
    refine ((S09_w_continuousOn χ h).mono hsub).mul (Continuous.continuousOn ?_)
    exact (((S09_cas_continuous x).comp continuous_snd).sub continuous_const).pow 2
  have hae : ∀ᵐ ξ : E4 ∂volume.restrict torusBox, ξ ∈ torusBox ∧ ξ ≠ 0 := by
    refine (ae_restrict_mem kb_torus_compact.measurableSet).and (ae_restrict_of_ae ?_)
    exact Measure.ae_ne volume (0 : E4)
  have hsec : ∀ ξ : E4, ξ ∈ torusBox → ξ ≠ 0 →
      IntegrableOn (fun t => S09_w χ (t, ξ) * (S09_cas x ξ - 1) ^ 2) (Set.Ioi N) ∧
      ∫ t in Set.Ioi N, S09_w χ (t, ξ) * (S09_cas x ξ - 1) ^ 2 ≤
        16 * Real.pi ^ 4 * nuStar ^ 2 * ‖toE x‖ ^ 2 * ‖ξ‖ ^ (-(2 : ℝ)) := by
    intro ξ hξ hξ0
    obtain ⟨hint, hval⟩ := h1 χ h ξ hξ hξ0
    set d : ℝ := ((2 * Real.pi) ^ 4)⁻¹ * (S09_cas x ξ - 1) ^ 2 with hd
    have hd0 : 0 ≤ d := by rw [hd]; positivity
    have e : (fun t => S09_w χ (t, ξ) * (S09_cas x ξ - 1) ^ 2) =
        fun t => d * (Khat χ t ξ / t) := by
      funext t
      rw [hd]
      unfold S09_w
      simp only
      ring
    rw [e]
    refine ⟨(hint.mono_set hIoi).const_mul d, ?_⟩
    rw [integral_const_mul]
    have hmono : ∫ t in Set.Ioi N, Khat χ t ξ / t ≤ ∫ t in Set.Ioi 0, Khat χ t ξ / t := by
      refine setIntegral_mono_set hint ?_ hIoi.eventuallyLE
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      exact div_nonneg (kb_Khat_nonneg χ h t ht ξ) (le_of_lt ht)
    rw [hval] at hmono
    refine (mul_le_mul_of_nonneg_left hmono hd0).trans ?_
    have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
    have hp := Real.pi_pos
    have hl := S09_lam ξ hξ
    have hl0 : 0 < ‖ξ‖ ^ 2 / (2 * Real.pi ^ 2) := by positivity
    have hdl : d ≤ 4 * ‖toE x‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 :=
        one_le_pow₀ (by linarith [Real.pi_gt_three])
      have h3 : d ≤ (S09_cas x ξ - 1) ^ 2 := by
        rw [hd]
        exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ h2)
      exact h3.trans (S09_cas_sub x ξ)
    have hq : nuStar ^ 2 / (1 - lam ξ) ^ 2 ≤
        nuStar ^ 2 / (‖ξ‖ ^ 2 / (2 * Real.pi ^ 2)) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hl0.le hl 2)
    refine (mul_le_mul hdl hq (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (by positivity)).trans (le_of_eq ?_)
    rw [Real.rpow_neg hr.le, Real.rpow_two]
    field_simp
    try ring
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · filter_upwards [hae] with ξ hξ
    exact (hsec ξ hξ.1 hξ.2).1
  · have hdom : IntegrableOn (fun ξ : E4 =>
        16 * Real.pi ^ 4 * nuStar ^ 2 * ‖toE x‖ ^ 2 * ‖ξ‖ ^ (-(2 : ℝ))) torusBox := by
      obtain ⟨R, hR⟩ := kb_torus_compact.isBounded.subset_ball (0 : E4)
      refine IntegrableOn.mono_set ?_ hR
      refine integrableOn_ball_of_norm_le_rpow (C := 16 * Real.pi ^ 4 * nuStar ^ 2 * ‖toE x‖ ^ 2)
        (α := 2) (by simp) (by rw [finrank_euclideanSpace_fin]; norm_num)
        (Eventually.of_forall fun ξ => ?_) ?_
      · exact (Real.norm_of_nonneg (by positivity)).le
      · exact (((measurable_norm.pow_const _)).const_mul _).aestronglyMeasurable
    refine Integrable.mono' hdom hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [hae] with ξ hξ
    have hnn : ∀ t ∈ Set.Ioi N, ‖S09_w χ (t, ξ) * (S09_cas x ξ - 1) ^ 2‖ =
        S09_w χ (t, ξ) * (S09_cas x ξ - 1) ^ 2 := fun t ht =>
      Real.norm_of_nonneg (mul_nonneg (S09_w_nonneg χ h (t, ξ) (hIoi ht)) (sq_nonneg _))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      setIntegral_congr_fun measurableSet_Ioi hnn]
    exact (hsec ξ hξ.1 hξ.2).2

private lemma S09_Phi_memLp (h1 : S05_decomp) (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (N : ℝ)
    (hN : 1 ≤ N) (i : S09_T) : MemLp (S09_Phi χ N i) 2 S09_mu := by
  rw [memLp_two_iff_integrable_sq (S09_Phi_meas χ h N i)]
  simp_rw [S09_Phi_sq χ h N hN i]
  rw [integrable_indicator_iff ((S09_Iv_meas χ N i).prod MeasurableSet.univ), IntegrableOn,
    S09_mu_restrict _ (S09_Iv_pos χ N hN i) (S09_Iv_meas χ N i)]
  rcases i with p | x
  · have := S09_torus_finite
    have hsub : S09_Iv χ N (Sum.inl p) ⊆ Set.Ioc 0 N :=
      Set.Ioc_subset_Ioc_left (S09_tau_nonneg _ _)
    have hbig : Integrable (fun q : ℝ × E4 => 4 * S09_w χ q)
        ((volume.restrict (S09_Iv χ N (Sum.inl p))).prod (volume.restrict torusBox)) := by
      have hb := S09_w_integrable_bounded χ h N
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hb ⊢
      exact (IntegrableOn.mono_set hb (Set.prod_mono hsub subset_rfl)).const_mul 4
    have hpos := S09_Iv_pos χ N hN (Sum.inl p)
    refine Integrable.mono' hbig ?_ ?_
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine ContinuousOn.aestronglyMeasurable ?_
        ((S09_Iv_meas χ N _).prod kb_torus_compact.measurableSet)
      have hs : S09_Iv χ N (Sum.inl p) ×ˢ torusBox ⊆ Set.Ioi 0 ×ˢ Set.univ :=
        fun q hq => ⟨hpos hq.1, trivial⟩
      exact ((S09_w_continuousOn χ h).mono hs).mul
        (((S09_Tr_continuous _).comp continuous_snd).pow 2).continuousOn
    · rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine (ae_restrict_iff' ((S09_Iv_meas χ N _).prod kb_torus_compact.measurableSet)).2
        (Eventually.of_forall fun q hq => ?_)
      have hw := S09_w_nonneg χ h q (hpos hq.1)
      have hc : S09_Tr (Sum.inl p) q.2 ^ 2 ≤ 4 := by
        show (Real.cos _ + Real.sin _) ^ 2 ≤ 4
        have a1 := Real.cos_le_one (inner ℝ (toE p.2) q.2)
        have a2 := Real.neg_one_le_cos (inner ℝ (toE p.2) q.2)
        have a3 := Real.sin_le_one (inner ℝ (toE p.2) q.2)
        have a4 := Real.neg_one_le_sin (inner ℝ (toE p.2) q.2)
        exact (sq_le_sq' (by linarith : (-2 : ℝ) ≤ _) (by linarith)).trans (by norm_num)
      rw [Real.norm_of_nonneg (mul_nonneg hw (sq_nonneg _)), mul_comm 4]
      exact mul_le_mul_of_nonneg_left hc hw
  · exact S09_F_integrable h1 χ h N hN x

private lemma S09_integral (h1 : S05_decomp) (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (N : ℝ)
    (hN : 1 ≤ N) (i j : S09_T) :
    ∫ p, S09_Phi χ N i p * S09_Phi χ N j p ∂S09_mu =
      ∫ t in S09_Iv χ N i ∩ S09_Iv χ N j,
        ∫ ξ in torusBox, S09_w χ (t, ξ) * (S09_Tr i ξ * S09_Tr j ξ) := by
  set S : Set ℝ := S09_Iv χ N i ∩ S09_Iv χ N j with hS
  have hSm : MeasurableSet S := (S09_Iv_meas χ N i).inter (S09_Iv_meas χ N j)
  have hSpos : S ⊆ Set.Ioi 0 := Set.inter_subset_left.trans (S09_Iv_pos χ N hN i)
  have e : (fun p => S09_Phi χ N i p * S09_Phi χ N j p) =
      (S ×ˢ Set.univ).indicator fun p => S09_w χ p * (S09_Tr i p.2 * S09_Tr j p.2) := by
    funext p
    unfold S09_Phi
    by_cases hi : p.1 ∈ S09_Iv χ N i
    · by_cases hj : p.1 ∈ S09_Iv χ N j
      · rw [Set.indicator_of_mem (show p ∈ S09_Iv χ N i ×ˢ (Set.univ : Set E4) from ⟨hi, trivial⟩),
          Set.indicator_of_mem (show p ∈ S09_Iv χ N j ×ˢ (Set.univ : Set E4) from ⟨hj, trivial⟩),
          Set.indicator_of_mem (show p ∈ S ×ˢ (Set.univ : Set E4) from ⟨⟨hi, hj⟩, trivial⟩)]
        have hw := S09_w_nonneg χ h p (S09_Iv_pos χ N hN i hi)
        have := Real.mul_self_sqrt hw
        linear_combination (S09_Tr i p.2 * S09_Tr j p.2) * this
      · rw [Set.indicator_of_notMem (s := S09_Iv χ N j ×ˢ Set.univ) (fun hh => hj hh.1),
          Set.indicator_of_notMem (s := S ×ˢ Set.univ) (fun hh => hj hh.1.2), mul_zero]
    · rw [Set.indicator_of_notMem (s := S09_Iv χ N i ×ˢ Set.univ) (fun hh => hi hh.1),
        Set.indicator_of_notMem (s := S ×ˢ Set.univ) (fun hh => hi hh.1.1), zero_mul]
  have hint : Integrable (fun p => S09_Phi χ N i p * S09_Phi χ N j p) S09_mu :=
    (S09_Phi_memLp h1 χ h N hN i).integrable_mul (S09_Phi_memLp h1 χ h N hN j)
  rw [e] at hint ⊢
  have hm : MeasurableSet (S ×ˢ (Set.univ : Set E4)) := hSm.prod MeasurableSet.univ
  rw [integrable_indicator_iff hm, IntegrableOn, S09_mu_restrict S hSpos hSm] at hint
  rw [integral_indicator hm, S09_mu_restrict S hSpos hSm, integral_prod _ hint]

/-! ### The process -/

/-- A family with the laws of an isonormal process is Gaussian. -/
private lemma S09_gaussian {Ω T : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (v : T → H) (X : T → Ω → ℝ)
    (hm : ∀ i, Measurable (X i))
    (hlaw : ∀ {ι : Type} [Fintype ι] (τ : ι → T) (c : ι → ℝ),
      HasLaw (fun ω => ∑ i, c i * X (τ i) ω)
        (gaussianReal 0 (‖∑ i, c i • v (τ i)‖ ^ 2).toNNReal) P) :
    IsGaussianProcess X P := by
  classical
  refine ⟨fun I => ?_⟩
  have hR : Measurable fun ω => I.restrict (X · ω) :=
    Measurable.of_eval fun i => hm _
  refine { aemeasurable := hR.aemeasurable,
           isGaussian_map := isGaussian_of_map_eq_gaussianReal fun L => ?_ }
  rw [Measure.map_map L.continuous.measurable hR]
  have e : (L ∘ fun ω => I.restrict (X · ω)) =
      fun ω => ∑ i : I, L (Pi.single i 1) * X i.1 ω := by
    funext ω
    have hdec : I.restrict (X · ω) = ∑ i : I, X i.1 ω • Pi.single (M := fun _ : I => ℝ) i 1 := by
      conv_lhs => rw [← Finset.univ_sum_single (I.restrict (X · ω))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rfl
    rw [Function.comp_apply, hdec, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [e]
  exact ⟨_, _, (hlaw (ι := I) (fun i => i.1) (fun i => L (Pi.single i 1))).map_eq⟩

theorem S09_latticeInput_holds (h1 : S05_decomp) : S09_latticeInput := by
  intro χ h N hN
  have hN0 : 0 ≤ N := le_trans zero_le_one hN
  set n : ℝ := Vsc χ N with hn
  have hn0 : 0 ≤ n := by
    rw [hn, S09_V_eq]
    exact setIntegral_nonneg measurableSet_Ioc fun q hq => S09_k_nonneg χ h q hq.1
  -- the feature vectors in `L²`
  set v : S09_T → Lp ℝ 2 S09_mu := fun i => (S09_Phi_memLp h1 χ h N hN i).toLp _ with hv
  have hinner : ∀ i j, ⟪v i, v j⟫ = ∫ t in S09_Iv χ N i ∩ S09_Iv χ N j,
      ∫ ξ in torusBox, S09_w χ (t, ξ) * (S09_Tr i ξ * S09_Tr j ξ) := by
    intro i j
    rw [← S09_integral h1 χ h N hN i j, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(S09_Phi_memLp h1 χ h N hN i).coeFn_toLp,
      (S09_Phi_memLp h1 χ h N hN j).coeFn_toLp] with p hi hj
    simp only [hv]
    rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
  -- the covariances
  have hcl : ∀ s, 0 ≤ S09_clamp n s ∧ S09_clamp n s ≤ n := fun s =>
    ⟨le_max_left _ _, max_le hn0 (min_le_right _ _)⟩
  have hcl2 : ∀ s ∈ Set.Icc 0 n, S09_clamp n s = s := by
    intro s hs
    unfold S09_clamp
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have hcov_h : ∀ s s' x y, ⟪v (Sum.inl (s, x)), v (Sum.inl (s', y))⟫ =
      ∫ t in Set.Ioc (tau χ (n - min (S09_clamp n s) (S09_clamp n s'))) N,
        Klat χ t (x - y) / t := by
    intro s s' x y
    set a := S09_clamp n s with ha
    set b := S09_clamp n s' with hb
    have hmono : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ n → tau χ (n - d) ≤ tau χ (n - c) :=
      fun c d hc0 hcd hd =>
        S09_tau_mono χ N (n - d) (n - c) hN0 (by linarith) (by rw [← hn]; linarith)
    have hI : S09_Iv χ N (Sum.inl (s, x)) ∩ S09_Iv χ N (Sum.inl (s', y)) =
        Set.Ioc (tau χ (n - min a b)) N := by
      show Set.Ioc (tau χ (n - a)) N ∩ Set.Ioc (tau χ (n - b)) N = _
      simp only [Set.Ioc_inter_Ioc, min_self]
      congr 1
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab]
        exact max_eq_left (hmono a b (hcl s).1 hab (hcl s').2)
      · rw [min_eq_right hab]
        exact max_eq_right (hmono b a (hcl s').1 hab (hcl s).2)
    rw [hinner, hI]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact S09_inner_h χ h t (lt_of_le_of_lt (S09_tau_nonneg _ _) ht.1) x y
  have hnorm : ∀ s x, ‖v (Sum.inl (s, x))‖ ^ 2 = S09_clamp n s := by
    intro s x
    rw [← real_inner_self_eq_norm_sq, hcov_h, min_self, sub_self]
    have htau := S09_tau χ h N (n - S09_clamp n s) hN0 (by linarith [(hcl s).2])
      (by rw [← hn]; linarith [(hcl s).1])
    have e : (fun t => Klat χ t 0 / t) = S09_k χ := rfl
    rw [e, S09_V_sub χ h _ N htau.1 htau.2.1, htau.2.2, ← hn]
    ring
  have hdiff : ∀ s s' x, ‖v (Sum.inl (s, x)) - v (Sum.inl (s', x))‖ ^ 2 =
      |S09_clamp n s - S09_clamp n s'| := by
    intro s s' x
    set a := S09_clamp n s with ha
    set b := S09_clamp n s' with hb
    have hm : ⟪v (Sum.inl (s, x)), v (Sum.inl (s', x))⟫ = min a b := by
      rw [hcov_h, sub_self]
      have hmn : 0 ≤ min a b ∧ min a b ≤ n :=
        ⟨le_min (hcl s).1 (hcl s').1, (min_le_left _ _).trans (hcl s).2⟩
      have htau := S09_tau χ h N (n - min a b) hN0 (by linarith [hmn.2])
        (by rw [← hn]; linarith [hmn.1])
      have e : (fun t => Klat χ t 0 / t) = S09_k χ := rfl
      rw [← ha, ← hb, e, S09_V_sub χ h _ N htau.1 htau.2.1, htau.2.2, ← hn]
      ring
    rw [norm_sub_sq_real, hnorm, hnorm, hm, ← ha, ← hb]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
  -- the isonormal process
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨X0, hX0m, hX0⟩ := QuantumZipper.GFFExist.gs_process_hilbert S09_T v
  set g : S09_T → S09_T := Sum.map (fun p => (S09_clamp n p.1, p.2)) id with hg
  have hvg : ∀ i, v (g i) = v i := by
    intro i
    have : S09_Phi χ N (g i) = S09_Phi χ N i := by
      rcases i with ⟨s, x⟩ | x
      · have hcc : S09_clamp n (S09_clamp n s) = S09_clamp n s := hcl2 _ (hcl s)
        have hI : S09_Iv χ N (g (Sum.inl (s, x))) = S09_Iv χ N (Sum.inl (s, x)) := by
          show Set.Ioc (tau χ (n - S09_clamp n (S09_clamp n s))) N =
            Set.Ioc (tau χ (n - S09_clamp n s)) N
          rw [hcc]
        unfold S09_Phi
        rw [hI]
        rfl
      · rfl
    simp only [hv]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun p => congrFun this p)
  set X : S09_T → (ℕ → ℝ) → ℝ := fun i => X0 (g i) with hX
  have hXm : ∀ i, Measurable (X i) := fun i => hX0m _
  have hXlaw : ∀ {ι : Type} [Fintype ι] (τ : ι → S09_T) (c : ι → ℝ),
      HasLaw (fun ω => ∑ i, c i * X (τ i) ω)
        (gaussianReal 0 (‖∑ i, c i • v (τ i)‖ ^ 2).toNNReal) LQGDimension.ExistAsm.stdP := by
    intro ι _ τ c
    have := hX0 (fun i => g (τ i)) c
    simp_rw [hvg] at this
    exact this
  set P : Measure (ℕ → ℝ) := LQGDimension.ExistAsm.stdP with hP
  have hPprob : IsProbabilityMeasure P := by
    rw [hP]; unfold LQGDimension.ExistAsm.stdP; infer_instance
  -- one and two variables
  have hlaw1 : ∀ i, HasLaw (X i) (gaussianReal 0 (‖v i‖ ^ 2).toNNReal) P := by
    intro i
    have := hXlaw (ι := Unit) (fun _ => i) (fun _ => 1)
    simpa using this
  have hlaw2 : ∀ (c d : ℝ) i j, HasLaw (fun ω => c * X i ω + d * X j ω)
      (gaussianReal 0 (‖c • v i + d • v j‖ ^ 2).toNNReal) P := by
    intro c d i j
    have := hXlaw (ι := Fin 2) ![i, j] ![c, d]
    simpa [Fin.sum_univ_two] using this
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := by
    intro i
    rw [(hlaw1 i).integral_eq, integral_id_gaussianReal]
  have hsq : ∀ (Y : (ℕ → ℝ) → ℝ) (r : ℝ), 0 ≤ r → HasLaw Y (gaussianReal 0 r.toNNReal) P →
      MemLp Y 2 P ∧ ∫ ω, Y ω ^ 2 ∂P = r := by
    intro Y r hr hY
    have hmem : MemLp Y 2 P := by
      have h2 := memLp_id_gaussianReal (μ := 0) (v := r.toNNReal) 2
      rw [← hY.map_eq] at h2
      exact (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).1 h2
    refine ⟨hmem, ?_⟩
    have h3 : Var[Y; P] = r := by
      rw [hY.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hr]
    have h4 : ∫ ω, Y ω ∂P = 0 := by rw [hY.integral_eq, integral_id_gaussianReal]
    rw [← h3, variance_of_integral_eq_zero hY.aemeasurable h4]
  have hcov : ∀ i j, ∫ ω, X i ω * X j ω ∂P = ⟪v i, v j⟫ := by
    intro i j
    have a := hsq (X i) _ (sq_nonneg _) (hlaw1 i)
    have b := hsq (X j) _ (sq_nonneg _) (hlaw1 j)
    have c := hsq (fun ω => X i ω + X j ω) (‖v i + v j‖ ^ 2) (sq_nonneg _)
      (by simpa using hlaw2 1 1 i j)
    have e : ∀ ω, X i ω * X j ω = ((X i ω + X j ω) ^ 2 - X i ω ^ 2 - X j ω ^ 2) / 2 :=
      fun ω => by ring
    simp_rw [e]
    have d1 : Integrable (fun ω => (X i ω + X j ω) ^ 2) P := c.1.integrable_sq
    have d2 : Integrable (fun ω => X i ω ^ 2) P := a.1.integrable_sq
    have d3 : Integrable (fun ω => X j ω ^ 2) P := b.1.integrable_sq
    have d4 : Integrable (fun ω => (X i ω + X j ω) ^ 2 - X i ω ^ 2) P := d1.sub d2
    rw [integral_div, integral_sub d4 d3, integral_sub d1 d2, a.2, b.2, c.2, norm_add_sq_real]
    ring
  -- the continuous modification in `s`
  set m4 : ℝ≥0∞ := ∫⁻ y, ‖y‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1) with hm4
  have hm4top : m4 ≠ ⊤ := by
    have h4 := memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by norm_num)
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 4) (by norm_num) (by norm_num)
      h4.eLpNorm_lt_top
    exact ne_of_lt (by simpa [hm4] using this)
  have hfour : ∀ (Y : (ℕ → ℝ) → ℝ) (r : ℝ), 0 ≤ r → HasLaw Y (gaussianReal 0 r.toNNReal) P →
      ∫⁻ ω, ‖Y ω‖ₑ ^ (4 : ℝ) ∂P = ENNReal.ofReal (r ^ 2) * m4 := by
    intro Y r hr hY
    have hf : Measurable fun y : ℝ => ‖y‖ₑ ^ (4 : ℝ) := measurable_enorm.pow_const _
    have h5 : (gaussianReal 0 1).map (fun y => Real.sqrt r * y) = gaussianReal 0 r.toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ hr]
      exact Real.sq_sqrt hr
    have h6 : ∫⁻ ω, ‖Y ω‖ₑ ^ (4 : ℝ) ∂P = ∫⁻ y, ‖y‖ₑ ^ (4 : ℝ) ∂(P.map Y) :=
      (lintegral_map' hf.aemeasurable hY.aemeasurable).symm
    rw [h6, hY.map_eq, ← h5,
      lintegral_map hf (measurable_const_mul _), hm4,
      ← lintegral_const_mul _ hf]
    refine lintegral_congr fun y => ?_
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hr]
  have hmod : ∀ x : Z4, ∃ Y : (Fin 1 → ℝ) → (ℕ → ℝ) → ℝ, (∀ z, Measurable (Y z)) ∧
      (∀ z, X (Sum.inl (z 0, x)) =ᵐ[P] Y z) ∧ ∀ ω, Continuous fun z => Y z ω := by
    intro x
    have hK : IsKolmogorovProcess (fun (z : Fin 1 → ℝ) ω => X (Sum.inl (z 0, x)) ω) P 4 2
        m4.toNNReal := by
      refine ⟨fun a b => ?_, fun a b => ?_, by norm_num, by norm_num⟩
      · rw [← Prod.borelSpace.measurable_eq]
        exact (hXm _).prodMk (hXm _)
      · have hd := hlaw2 1 (-1) (Sum.inl (a 0, x)) (Sum.inl (b 0, x))
        simp only [one_mul, neg_one_mul, one_smul, neg_one_smul, ← sub_eq_add_neg] at hd
        have h6 := hfour _ _ (sq_nonneg _) hd
        simp_rw [edist_eq_enorm_sub]
        rw [← edist_eq_enorm_sub a b]
        refine (le_of_eq h6).trans ?_
        rw [hdiff, ENNReal.coe_toNNReal hm4top, mul_comm]
        refine mul_le_mul' le_rfl ?_
        have h7 : |S09_clamp n (a 0) - S09_clamp n (b 0)| ≤ |a 0 - b 0| := by
          unfold S09_clamp
          refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
          rw [sub_self, abs_zero]
          refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
          rw [sub_self, abs_zero]
          exact max_le le_rfl (abs_nonneg _)
        have h8 : ENNReal.ofReal (|a 0 - b 0|) ≤ edist a b := by
          rw [← Real.dist_eq, ← edist_dist]
          exact edist_le_pi_edist a b 0
        rw [ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast, Nat.cast_ofNat]
        exact ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal h7).trans h8) (by norm_num)
    exact LatticeProb.exists_continuous_modification_pi_all hK (by norm_num)
  choose Y hYm hYae hYc using hmod
  set hf : ℝ → Z4 → (ℕ → ℝ) → ℝ := fun s x ω => Y x (fun _ => S09_clamp n s) ω with hhf
  set Fl : Z4 → (ℕ → ℝ) → ℝ := fun x ω => if x = 0 then 0 else X (Sum.inr x) ω with hFl
  have hF0 : X (Sum.inr 0) =ᵐ[P] fun _ => (0 : ℝ) := by
    have htr : ∀ ξ, S09_Tr (Sum.inr 0) ξ = 0 := by
      intro ξ
      have h0 : toE (0 : Z4) = 0 := by
        unfold toE
        ext i
        simp
      show S09_cas 0 ξ - 1 = 0
      unfold S09_cas
      rw [h0, inner_zero_left, Real.cos_zero, Real.sin_zero]
      ring
    have h00 : ∫ ω, X (Sum.inr 0) ω * X (Sum.inr 0) ω ∂P = 0 := by
      rw [hcov, hinner]
      simp [htr]
    have hmem := (hsq (X (Sum.inr 0)) _ (sq_nonneg _) (hlaw1 _)).1
    have hint : Integrable (fun ω => X (Sum.inr 0) ω * X (Sum.inr 0) ω) P :=
      hmem.integrable_mul hmem
    have hz := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hint).1 h00
    filter_upwards [hz] with ω hω
    exact mul_self_eq_zero.1 hω
  have hFae : ∀ x, X (Sum.inr x) =ᵐ[P] Fl x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have e : Fl 0 = fun _ => (0 : ℝ) := by
        funext ω
        simp [hFl]
      rw [e]
      exact hF0
    · have e : Fl x = X (Sum.inr x) := by
        funext ω
        simp [hFl, hx]
      rw [e]
  have hae : ∀ s x, X (Sum.inl (s, x)) =ᵐ[P] hf s x := by
    intro s x
    have h9 : X (Sum.inl (S09_clamp n s, x)) =ᵐ[P] hf s x := hYae x (fun _ => S09_clamp n s)
    have h10 : X (Sum.inl (S09_clamp n s, x)) = X (Sum.inl (s, x)) := by
      have hcc : S09_clamp n (S09_clamp n s) = S09_clamp n s := hcl2 _ (hcl s)
      show X0 (Sum.inl (S09_clamp n (S09_clamp n s), x)) = X0 (Sum.inl (S09_clamp n s, x))
      rw [hcc]
    rw [h10] at h9
    exact h9
  refine ⟨ℕ → ℝ, inferInstance, P, hPprob, hf, Fl, ?_⟩
  refine
    { measurable_h := fun s x => hYm x _
      measurable_F := fun x => ?_
      continuous := fun x ω => ?_
      clamp := fun s x ω => ?_
      gaussian := ?_
      centred_h := fun s x => ?_
      centred_F := fun x => ?_
      cov_h := fun s hs s' hs' x y => ?_
      cov_F := fun x y => ?_
      cov_hF := fun s x y => ?_
      F_zero := fun ω => by simp [hFl] }
  · by_cases hx : x = 0
    · simp only [hFl, hx, ↓reduceIte]
      exact measurable_const
    · simp only [hFl, hx, ↓reduceIte]
      exact hXm _
  · have hc : Continuous fun s : ℝ => (fun _ : Fin 1 => S09_clamp n s) :=
      continuous_pi fun _ => by unfold S09_clamp; fun_prop
    exact (hYc x ω).comp hc
  · have hcc : S09_clamp n (S09_clamp n s) = S09_clamp n s := hcl2 _ (hcl s)
    show Y x (fun _ => S09_clamp n s) ω = Y x (fun _ => S09_clamp n (S09_clamp n s)) ω
    rw [hcc]
  · refine (S09_gaussian P v X hXm hXlaw).congr fun i => ?_
    rcases i with ⟨s, x⟩ | x
    · exact hae s x
    · exact hFae x
  · rw [← integral_congr_ae (hae s x)]
    exact hmean _
  · rw [← integral_congr_ae (hFae x)]
    exact hmean _
  · have e : ∫ ω, hf s x ω * hf s' y ω ∂P =
        ∫ ω, X (Sum.inl (s, x)) ω * X (Sum.inl (s', y)) ω ∂P :=
      integral_congr_ae (((hae s x).symm).mul ((hae s' y).symm))
    rw [e, hcov, hcov_h, hcl2 s hs, hcl2 s' hs']
    rfl
  · have e : ∫ ω, Fl x ω * Fl y ω ∂P = ∫ ω, X (Sum.inr x) ω * X (Sum.inr y) ω ∂P :=
      integral_congr_ae (((hFae x).symm).mul ((hFae y).symm))
    rw [e, hcov, hinner]
    have hI : S09_Iv χ N (Sum.inr x) ∩ S09_Iv χ N (Sum.inr y) = Set.Ioi N := Set.inter_self _
    rw [hI]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact S09_inner_F χ h t (lt_of_le_of_lt hN0 ht) x y
  · have e : ∫ ω, hf s x ω * Fl y ω ∂P = ∫ ω, X (Sum.inl (s, x)) ω * X (Sum.inr y) ω ∂P :=
      integral_congr_ae (((hae s x).symm).mul ((hFae y).symm))
    rw [e, hcov, hinner]
    have hI : S09_Iv χ N (Sum.inl (s, x)) ∩ S09_Iv χ N (Sum.inr y) = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => absurd ht.2 (not_lt.2 ht.1.2)
    rw [hI, setIntegral_empty]

end D4
