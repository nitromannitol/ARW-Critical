/-
Test functions, the Riesz representation of a functional on test functions which is bounded in
`L^2`, and mollification. For the limit equation.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff Convolution InnerProductSpace

namespace ArwPoint.Moll

variable {d : ℕ}

/-- A smooth function with compact support. -/
def Test (φ : E d → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

lemma inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- The `j`-th coordinate vector. -/
noncomputable abbrev bv (j : Fin d) : E d := EuclideanSpace.single j 1

/-- The derivative in the direction `j`. -/
noncomputable def pd (j : E d) (φ : E d → ℝ) : E d → ℝ := fun x => fderiv ℝ φ x j

lemma contDiff_pd {φ : E d → ℝ} (h : ContDiff ℝ ∞ φ) (j : E d) : ContDiff ℝ ∞ (pd j φ) :=
  (h.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma Test.pd {φ : E d → ℝ} (h : Test φ) (j : E d) : Test (pd j φ) :=
  ⟨contDiff_pd h.1 j, h.2.fderiv_apply ℝ _⟩

lemma Test.continuous {φ : E d → ℝ} (h : Test φ) : Continuous φ := h.1.continuous

lemma Test.memLp {φ : E d → ℝ} (h : Test φ) : MemLp φ 2 volume :=
  h.continuous.memLp_of_hasCompactSupport h.2

lemma abs_integral_mul_le {a b : E d → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    |∫ x, a x * b x| ≤ Real.sqrt (∫ x, a x ^ 2) * Real.sqrt (∫ x, b x ^ 2) := by
  have key : ∀ f g : E d → ℝ, (hf : MemLp f 2 volume) → (hg : MemLp g 2 volume) →
      ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, inner_eq_mul]
  have norm : ∀ f : E d → ℝ, (hf : MemLp f 2 volume) → ‖hf.toLp f‖ = Real.sqrt (∫ x, f x ^ 2) := by
    intro f hf
    rw [norm_eq_sqrt_real_inner, key f f hf hf]
    simp only [sq]
  rw [← key a b ha hb, ← norm a ha, ← norm b hb]
  exact abs_real_inner_le_norm _ _

/-- A functional on test functions which is bounded in `L^2` is given by a function in `L^2`. -/
theorem exists_L2 (L : (E d → ℝ) → ℝ)
    (hadd : ∀ φ ψ, Test φ → Test ψ → L (φ + ψ) = L φ + L ψ)
    (hsmul : ∀ (c : ℝ) φ, Test φ → L (c • φ) = c * L φ)
    (C : ℝ) (hC : ∀ φ, Test φ → |L φ| ≤ C * Real.sqrt (∫ x, φ x ^ 2)) :
    ∃ g : E d → ℝ, MemLp g 2 volume ∧ ∀ φ, Test φ → L φ = ∫ x, g x * φ x := by
  let S : Submodule ℝ (E d → ℝ) :=
    { carrier := {φ | Test φ}
      add_mem' := fun h k => ⟨h.1.add k.1, h.2.add k.2⟩
      zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
      smul_mem' := fun c _ h => ⟨h.1.const_smul c, h.2.smul_left (f := fun _ => c)⟩ }
  let T : S →ₗ[ℝ] Lp ℝ 2 (volume : Measure (E d)) :=
    { toFun := fun φ => (Test.memLp φ.2).toLp φ.1
      map_add' := fun φ ψ => MemLp.toLp_add _ _
      map_smul' := fun c φ => MemLp.toLp_const_smul _ _ }
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := fun φ => L φ.1
      map_add' := fun φ ψ => hadd _ _ φ.2 ψ.2
      map_smul' := fun c φ => hsmul c _ φ.2 }
  let K := (LinearMap.range T).topologicalClosure
  have : CompleteSpace K :=
    (LinearMap.range T).isClosed_topologicalClosure.completeSpace_coe
  let e : S →ₗ[ℝ] K := T.codRestrict K fun φ =>
    (LinearMap.range T).le_topologicalClosure (LinearMap.mem_range_self T φ)
  have hdense : DenseRange e := by
    intro x
    rw [closure_subtype, ← Set.range_comp]
    exact x.2
  have norm : ∀ φ : S, ‖e φ‖ = Real.sqrt (∫ x, φ.1 x ^ 2) := by
    intro φ
    change ‖(Test.memLp φ.2).toLp φ.1‖ = _
    rw [norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(Test.memLp φ.2).coeFn_toLp] with x h
    rw [h, inner_eq_mul, sq]
  have hbound : ∃ C, ∀ φ : S, ‖F φ‖ ≤ C * ‖e φ‖ :=
    ⟨C, fun φ => by rw [norm, Real.norm_eq_abs]; exact hC _ φ.2⟩
  set g := (InnerProductSpace.toDual ℝ K).symm (F.extendOfNorm e) with hg
  refine ⟨(g : Lp ℝ 2 (volume : Measure (E d))), Lp.memLp _, fun φ hφ => ?_⟩
  have h1 : ⟪g, e ⟨φ, hφ⟩⟫_ℝ = L φ := by
    rw [hg, InnerProductSpace.toDual_symm_apply, LinearMap.extendOfNorm_eq hdense hbound]
    rfl
  rw [← h1, Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.memLp.coeFn_toLp] with x h
  change ⟪_, ((hφ.memLp.toLp φ : E d → ℝ)) x⟫_ℝ = _
  rw [h, inner_eq_mul]

/-! ### Convolution with a test function -/

noncomputable def conv (K h : E d → ℝ) (x : E d) : ℝ := ∫ y, K (x - y) * h y

lemma conv_eq (K h : E d → ℝ) : conv K h = K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h := by
  funext x
  have := integral_sub_left_eq_self (fun y => K (x - y) * h y) volume x
  simp only [sub_sub_cancel] at this
  exact this.symm

lemma contDiff_conv {K h : E d → ℝ} (hK : Test K) (hh : LocallyIntegrable h volume) :
    ContDiff ℝ ∞ (conv K h) := by
  rw [conv_eq]
  exact hK.2.contDiff_convolution_left _ hK.1 hh

lemma test_conv {K h : E d → ℝ} (hK : Test K) (hh : LocallyIntegrable h volume)
    (hs : HasCompactSupport h) : Test (conv K h) := by
  refine ⟨contDiff_conv hK hh, ?_⟩
  rw [conv_eq]
  exact HasCompactSupport.convolution _ hK.2 hs

lemma pd_conv {K h : E d → ℝ} (hK : Test K) (hh : LocallyIntegrable h volume) (j : E d) :
    pd j (conv K h) = conv (pd j K) h := by
  funext x
  have hd := hK.2.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hK.1.of_le (by norm_num)) hh x
  rw [← conv_eq] at hd
  have hi : Integrable (fun t => (ContinuousLinearMap.lsmul ℝ ℝ).precompL (E d)
      (fderiv ℝ K t) (h (x - t))) volume :=
    (hK.2.fderiv ℝ).convolutionExists_left _ (hK.1.continuous_fderiv (by norm_num)) hh x
  rw [conv_eq (pd j K)]
  unfold pd
  rw [hd.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
  rfl

/-! ### The mollifiers -/

noncomputable def bump (n : ℕ) : ContDiffBump (0 : E d) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

noncomputable def rho (n : ℕ) : E d → ℝ := (bump n).normed volume

noncomputable def mol (n : ℕ) (h : E d → ℝ) : E d → ℝ := conv (rho n) h

lemma test_rho (n : ℕ) : Test (rho n : E d → ℝ) :=
  ⟨(bump n).contDiff_normed, (bump n).hasCompactSupport_normed⟩

lemma integral_rho_sub (n : ℕ) (x : E d) : ∫ y, rho n (x - y) = 1 := by
  rw [integral_sub_left_eq_self (rho n) volume x]
  exact (bump n).integral_normed

lemma integrable_rho_mul {h : E d → ℝ} (hh : LocallyIntegrable h volume) (n : ℕ) (x : E d) :
    Integrable (fun y => rho n (x - y) * h y) volume := by
  have h1 : Continuous fun y => rho n (x - y) :=
    (test_rho n).continuous.comp (continuous_const.sub continuous_id)
  have h2 : HasCompactSupport fun y => rho n (x - y) :=
    (test_rho n).2.comp_homeomorph (Homeomorph.subLeft x)
  exact hh.integrable_smul_left_of_hasCompactSupport h1 h2

/-- Mollification does not increase the `L^2` norm. -/
lemma mol_L2 {h : E d → ℝ} (hh : MemLp h 2 volume) (n : ℕ) :
    MemLp (mol n h) 2 volume ∧ ∫ x, mol n h x ^ 2 ≤ ∫ x, h x ^ 2 := by
  have hl : LocallyIntegrable h volume := hh.locallyIntegrable one_le_two
  have hsq : Integrable (fun x => h x ^ 2) volume := hh.integrable_sq
  have hρ : Integrable (rho n : E d → ℝ) volume :=
    (test_rho n).continuous.integrable_of_hasCompactSupport (test_rho n).2
  set G := conv (rho n) (fun x => h x ^ 2) with hG
  have hGi : Integrable G volume := by
    rw [hG, conv_eq]
    exact hρ.integrable_convolution _ hsq
  have hGint : ∫ x, G x = ∫ x, h x ^ 2 := by
    rw [hG, conv_eq, integral_convolution _ hρ hsq]
    simp [rho, (bump n).integral_normed]
  have hpt : ∀ x, mol n h x ^ 2 ≤ G x := by
    intro x
    set a := mol n h x with ha
    have i1 := integrable_rho_mul hsq.locallyIntegrable n x
    have i2 := integrable_rho_mul hl n x
    have i3 : Integrable (fun y => rho n (x - y)) volume := hρ.comp_sub_left x
    have h0 : 0 ≤ ∫ y, rho n (x - y) * (h y - a) ^ 2 :=
      integral_nonneg fun y => mul_nonneg ((bump n).nonneg_normed _) (sq_nonneg _)
    have e : (fun y => rho n (x - y) * (h y - a) ^ 2) = fun y =>
        (rho n (x - y) * h y ^ 2 - (2 * a) * (rho n (x - y) * h y)) + a ^ 2 * rho n (x - y) := by
      funext y
      ring
    have i4 : Integrable (fun y => rho n (x - y) * h y ^ 2 - 2 * a * (rho n (x - y) * h y))
        volume := i1.sub (i2.const_mul _)
    rw [e, integral_add i4 (i3.const_mul _), integral_sub i1 (i2.const_mul _),
      integral_const_mul, integral_const_mul, integral_rho_sub] at h0
    change 0 ≤ G x - 2 * a * a + a ^ 2 * 1 at h0
    nlinarith
  have hc : Continuous (mol n h) := (contDiff_conv (test_rho n) hl).continuous
  have hi : Integrable (fun x => mol n h x ^ 2) volume := by
    refine hGi.mono' (hc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  exact ⟨(memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 hi,
    (integral_mono hi hGi hpt).trans hGint.le⟩

lemma tendsto_mol {h : E d → ℝ} (hh : Continuous h) (x : E d) :
    Tendsto (fun n => mol n h x) atTop (𝓝 (h x)) := by
  have : Tendsto (fun n => (bump n : ContDiffBump (0 : E d)).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) this hh x
  refine this.congr fun n => ?_
  rw [mol, conv_eq]
  rfl

lemma abs_mol_le {h : E d → ℝ} {B : ℝ} (hB : ∀ x, |h x| ≤ B)
    (n : ℕ) (x : E d) : |mol n h x| ≤ B := by
  have hρ : Integrable (fun y => rho n (x - y)) volume :=
    ((test_rho n).continuous.integrable_of_hasCompactSupport (test_rho n).2).comp_sub_left x
  have := norm_integral_le_of_norm_le (hρ.mul_const B)
    (f := fun y => rho n (x - y) * h y) (Eventually.of_forall fun y => by
      have h0 : 0 ≤ rho n (x - y) := (bump n).nonneg_normed _
      rw [norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hB y) h0)
  rwa [integral_mul_const, integral_rho_sub, one_mul, Real.norm_eq_abs] at this

lemma tendsto_integral_mol {v ψ : E d → ℝ} (hv : Continuous v) (hs : HasCompactSupport v)
    (hψ : Integrable ψ volume) :
    Tendsto (fun n => ∫ x, mol n v x * ψ x) atTop (𝓝 (∫ x, v x * ψ x)) := by
  obtain ⟨B, hB⟩ := hv.bounded_above_of_compact_support hs
  refine tendsto_integral_of_dominated_convergence (fun x => B * ‖ψ x‖) (fun n => ?_)
    (hψ.norm.const_mul B) (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (tendsto_mol hv x).mul_const _)
  · exact (contDiff_conv (test_rho n) hv.locallyIntegrable).continuous.aestronglyMeasurable.mul
      hψ.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (abs_mol_le (fun y => hB y) n x) (norm_nonneg _)

end ArwPoint.Moll
