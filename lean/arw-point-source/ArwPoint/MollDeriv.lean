/-
Derivatives of mollified functions, integration by parts for test functions, and convergence of
mollifications in `L^2`. For the limit equation.
-/
import ArwPoint.Moll

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff Convolution InnerProductSpace

namespace ArwPoint.Moll

variable {d : ℕ}

/-! ### Derivatives -/

/-- The test function `y ↦ K (x - y)` and its derivative. -/
lemma test_flip {K : E d → ℝ} (hK : Test K) (x : E d) : Test fun y => K (x - y) :=
  ⟨hK.1.comp (contDiff_const.sub contDiff_id), hK.2.comp_homeomorph (Homeomorph.subLeft x)⟩

lemma pd_flip {K : E d → ℝ} (hK : ContDiff ℝ ∞ K) (x j : E d) :
    pd j (fun y => K (x - y)) = fun y => -pd j K (x - y) := by
  funext y
  have h : HasFDerivAt (fun y => K (x - y))
      ((fderiv ℝ K (x - y)).comp (-ContinuousLinearMap.id ℝ (E d))) y :=
    ((hK.differentiable (by simp)).differentiableAt (x := x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
  unfold pd
  rw [h.fderiv]
  simp

lemma pd_mol_of_weak {v g : E d → ℝ} (hv : LocallyIntegrable v volume) {j : E d}
    (h : WeakDeriv v g j) (n : ℕ) :
    pd j (mol n v) = mol n g := by
  unfold mol
  rw [pd_conv (test_rho n) hv]
  funext x
  have hφ := test_flip (test_rho (d := d) n) x
  have := h _ hφ.1 hφ.2
  have e : ∀ y, fderiv ℝ (fun y => rho n (x - y)) y j = -pd j (rho n) (x - y) := fun y => congrFun (pd_flip (test_rho n).1 x j) y
  simp only [e, mul_neg, integral_neg, neg_inj] at this
  unfold conv
  simpa only [mul_comm] using this

lemma integral_pd_mul {u w : E d → ℝ} (hu : Test u) (hw : ContDiff ℝ ∞ w) (j : E d) :
    ∫ x, pd j u x * w x = -∫ x, u x * pd j w x := by
  have h1 : Integrable (fun x => pd j u x * w x) volume :=
    ((hu.pd j).continuous.mul hw.continuous).integrable_of_hasCompactSupport (hu.pd j).2.mul_right
  have h2 : Integrable (fun x => u x * pd j w x) volume :=
    (hu.continuous.mul (contDiff_pd hw j).continuous).integrable_of_hasCompactSupport hu.2.mul_right
  have h3 : Integrable (fun x => u x * w x) volume :=
    (hu.continuous.mul hw.continuous).integrable_of_hasCompactSupport hu.2.mul_right
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := u) (g := w)
    (v := j) h1 h2 h3
    (fun x _ => (hu.1.differentiable (by simp)).differentiableAt)
    (fun x _ => (hw.differentiable (by simp)).differentiableAt)
  change ∫ x, u x * pd j w x = -∫ x, pd j u x * w x at this
  rw [this, neg_neg]

lemma fderiv_pd {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (j x y : E d) :
    fderiv ℝ (pd j w) x y = fderiv ℝ (fderiv ℝ w) x y j := by
  have h : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt
  unfold pd
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

lemma pd_comm {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (j k : E d) :
    pd j (pd k w) = pd k (pd j w) := by
  funext x
  change fderiv ℝ (pd k w) x _ = fderiv ℝ (pd j w) x _
  rw [fderiv_pd hw, fderiv_pd hw]
  exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma laplacian_eq {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (x : E d) :
    Laplacian.laplacian w x = ∑ j, pd (bv j) (pd (bv j) w) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  change _ = fderiv ℝ (pd (bv j) w) x (bv j)
  rw [fderiv_pd hw, EuclideanSpace.basisFun_apply]
  rfl

lemma pd_add {a b : E d → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : E d) :
    pd j (fun x => a x + b x) = fun x => pd j a x + pd j b x := by
  funext x
  unfold pd
  rw [fderiv_fun_add (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)]
  rfl

lemma pd_const_mul {a : E d → ℝ} (ha : ContDiff ℝ ∞ a) (c : ℝ) (j : E d) :
    pd j (fun x => c * a x) = fun x => c * pd j a x := by
  funext x
  unfold pd
  rw [fderiv_const_mul (ha.differentiable (by simp) x)]
  rfl

lemma pd_neg (f : E d → ℝ) (j : E d) : pd j (fun y => -f y) = fun y => -pd j f y := by
  funext y
  unfold pd
  rw [fderiv_fun_neg]
  rfl

/-- The Laplacian of a mollification is the function tested against the Laplacian of the
reflected bump. -/
lemma laplacian_mol {v : E d → ℝ} (hv : LocallyIntegrable v volume) (n : ℕ) (x : E d) :
    Laplacian.laplacian (mol n v) x
      = ∫ y, v y * (Laplacian.laplacian (fun y => rho n (x - y)) : E d → ℝ) y := by
  have hK := test_rho (d := d) n
  have hφ := test_flip hK x
  have e1 : ∀ j : Fin d, pd (bv j) (pd (bv j) (mol n v)) x
      = ∫ y, v y * pd (bv j) (pd (bv j) fun y => rho n (x - y)) y := by
    intro j
    rw [mol, pd_conv hK hv, pd_conv (hK.pd _) hv, pd_flip hK.1, pd_neg,
      pd_flip (contDiff_pd hK.1 _)]
    simp only [neg_neg, conv, mul_comm]
  have hi : ∀ j : Fin d, Integrable
      (fun y => v y * pd (bv j) (pd (bv j) fun y => rho n (x - y)) y) volume := by
    intro j
    exact hv.integrable_smul_right_of_hasCompactSupport ((hφ.pd _).pd _).continuous
      ((hφ.pd _).pd _).2
  rw [laplacian_eq (w := mol n v) (contDiff_conv hK hv)]
  simp only [e1, laplacian_eq hφ.1, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hi j]

/-! ### `L^2` convergence of mollifications -/

lemma tendsto_mol_L2_of_compact {c : E d → ℝ} (hc : Continuous c) (hs : HasCompactSupport c) :
    Tendsto (fun n => ∫ x, (mol n c x - c x) ^ 2) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  set K := Metric.cthickening 1 (tsupport c) with hK
  have hKc : IsCompact K := hs.isCompact.cthickening
  have h0 : ∫ _ : E d, (0 : ℝ) = 0 := integral_zero _ _
  rw [← h0]
  refine tendsto_integral_of_dominated_convergence
    (K.indicator fun _ => (B + B) ^ 2) (fun n => ?_) ?_
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · exact (((contDiff_conv (test_rho n) hc.locallyIntegrable).continuous.sub hc).pow 2
      ).aestronglyMeasurable
  · exact (integrable_indicator_iff hKc.measurableSet).2
      (integrableOn_const hKc.measure_lt_top.ne)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have h1 := abs_mol_le (fun y => hB y) n x
      have h2 : |c x| ≤ B := hB x
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 h2)) 2
    · rw [Set.indicator_of_notMem hx]
      have h1 : c x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (Metric.self_subset_cthickening _ h)
      have h2 : mol n c x = 0 := by
        unfold mol conv
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ tsupport c
        · have : rho n (x - y) = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun h => hx ?_
            rw [rho, (bump n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right,
              ← dist_eq_norm] at h
            refine Metric.mem_cthickening_of_dist_le x y 1 _ hy (h.trans ?_)
            change 1 / ((n : ℝ) + 1) ≤ 1
            rw [div_le_one (by positivity)]
            exact le_add_of_nonneg_left (Nat.cast_nonneg n)
          simp [this]
        · simp [image_eq_zero_of_notMem_tsupport hy]
      simp [h1, h2]
  · have := ((tendsto_mol hc x).sub_const (c x)).pow 2
    simpa using this

lemma tendsto_mol_L2 {h : E d → ℝ} (hh : MemLp h 2 volume) :
    Tendsto (fun n => ∫ x, (mol n h x - h x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have key : ∀ f : E d → ℝ, MemLp f 2 volume →
      (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, f x ^ 2 := by
    intro f hf
    have h1 : (eLpNorm f 2 volume).toReal = ‖hf.toLp f‖ := (Lp.norm_toLp f hf).symm
    rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_eq_mul, sq]
  set δ := Real.sqrt (ε / 12) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨c, hcs, hclose, hcc, hcm⟩ := hh.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hδ0).ne'
  have hsmall : ∫ x, (h x - c x) ^ 2 ≤ ε / 12 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hclose
    rw [ENNReal.toReal_ofReal hδ0.le] at h1
    have h2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    rw [key _ (hh.sub hcm), hδ, Real.sq_sqrt (by positivity)] at h2
    exact h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_mol_L2_of_compact hcc hcs) (ε / 12)
    (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h3 ⊢
  have hsub : MemLp (fun x => h x - c x) 2 volume := hh.sub hcm
  have m1 := (mol_L2 hsub n)
  have m2 : MemLp (fun x => mol n c x - c x) 2 volume := (mol_L2 hcm n).1.sub hcm
  have e : ∀ x, mol n h x - h x
      = mol n (fun x => h x - c x) x + (mol n c x - c x) - (h x - c x) := by
    intro x
    have i1 := integrable_rho_mul (hh.locallyIntegrable one_le_two) n x
    have i2 := integrable_rho_mul hcc.locallyIntegrable n x
    have : mol n (fun x => h x - c x) x = mol n h x - mol n c x := by
      unfold mol conv
      rw [← integral_sub i1 i2]
      simp only [mul_sub]
    rw [this]
    ring
  have hbound : ∫ x, (mol n h x - h x) ^ 2 ≤ ∫ x, (3 * mol n (fun x => h x - c x) x ^ 2
      + 3 * (mol n c x - c x) ^ 2 + 3 * (h x - c x) ^ 2) := by
    refine integral_mono (((mol_L2 hh n).1.sub hh).integrable_sq)
      (((m1.1.integrable_sq.const_mul 3).add (m2.integrable_sq.const_mul 3)).add
        (hsub.integrable_sq.const_mul 3)) fun x => ?_
    change (mol n h x - h x) ^ 2 ≤ _
    rw [e x]
    set p := mol n (fun x => h x - c x) x
    set q := mol n c x - c x
    set r := h x - c x
    nlinarith [sq_nonneg (p - q), sq_nonneg (p + r), sq_nonneg (q + r)]
  have i1 : Integrable (fun x => 3 * mol n (fun x => h x - c x) x ^ 2) volume :=
    m1.1.integrable_sq.const_mul 3
  have i2 : Integrable (fun x => 3 * (mol n c x - c x) ^ 2) volume := m2.integrable_sq.const_mul 3
  have i3 : Integrable (fun x => 3 * (h x - c x) ^ 2) volume := hsub.integrable_sq.const_mul 3
  have i12 : Integrable (fun x => 3 * mol n (fun x => h x - c x) x ^ 2
      + 3 * (mol n c x - c x) ^ 2) volume := i1.add i2
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul] at hbound
  have := m1.2
  linarith

end ArwPoint.Moll
