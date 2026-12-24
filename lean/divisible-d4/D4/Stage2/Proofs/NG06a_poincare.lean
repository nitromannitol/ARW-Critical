/-
NG06a (l.1625-1628): the conditional Poincaré inequality for Lipschitz functions.
It is the Poincaré inequality in the last `k` variables, integrated over the first `m`.
-/
import D4.Stage2.NonGauss
import D4.Proofs.Shared.GaussCov

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace D4

/-- Joining the two blocks of coordinates preserves the Gaussian measure. -/
private lemma NG06a_append_mp (m k : ℕ) :
    MeasurePreserving (fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2)
      ((gaussCov_std m).prod (gaussCov_std k)) (gaussCov_std (m + k)) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin m ⊕ Fin k => ℝ) (fun _ => gaussianReal 0 1)
  have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin (m + k) => ℝ)
    (fun _ => gaussianReal 0 1) finSumFinEquiv
  have h := h2.comp h1
  have e : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + k) => ℝ) finSumFinEquiv) ∘
      ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin k => ℝ).symm)
      = fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 := by
    funext p j
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective j
    rw [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rcases s with i | i
    · rw [finSumFinEquiv_apply_left, Fin.append_left]
      rfl
    · rw [finSumFinEquiv_apply_right, Fin.append_right]
      rfl
  rwa [e] at h

private lemma NG06a_append_lip (m k : ℕ) (x : Fin m → ℝ) :
    LipschitzWith 1 (fun w : Fin k → ℝ => Fin.append x w) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp
  · simp only [Fin.append_right]
    exact dist_le_pi_dist w w' i

private lemma NG06a_append_diff (m k : ℕ) (x : Fin m → ℝ) :
    Differentiable ℝ (fun w : Fin k → ℝ => Fin.append x w) := by
  refine differentiable_pi.2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]
    exact differentiable_const _
  · simp only [Fin.append_right]
    exact differentiable_apply i

private lemma NG06a_append_line (m k : ℕ) (x : Fin m → ℝ) (w : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    Fin.append x (w + t • Pi.single i 1)
      = Fin.append x w + t • (Pi.single (Fin.natAdd m i) 1 : Fin (m + k) → ℝ) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · have h : Fin.castAdd k a ≠ Fin.natAdd m i := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    simp [h]
  · simp [Pi.single_apply]

/-- At a point of differentiability the derivatives in the last block are the derivatives
of the section. -/
private lemma NG06a_section_d {m k : ℕ} {f : (Fin (m + k) → ℝ) → ℝ} (x : Fin m → ℝ)
    (w : Fin k → ℝ) (hf : DifferentiableAt ℝ f (Fin.append x w)) (i : Fin k) :
    gaussCov_d (fun w => f (Fin.append x w)) i w
      = gaussCov_d f (Fin.natAdd m i) (Fin.append x w) := by
  have hg : DifferentiableAt ℝ (fun w => f (Fin.append x w)) w :=
    hf.comp w (NG06a_append_diff m k x w)
  unfold gaussCov_d
  rw [← hg.lineDeriv_eq_fderiv, ← hf.lineDeriv_eq_fderiv]
  unfold lineDeriv
  congr 1
  funext t
  exact congrArg f (NG06a_append_line m k x w i t)

theorem NG06a_poincare_holds : NG06a_poincare := by
  intro m k f K hf
  have hLp : MemLp f 2 (gaussCov_std (m + k)) := gaussCov_memLp hf
  refine ⟨hLp, ?_⟩
  change ∫ p, (f (Fin.append p.1 p.2) - ∫ w, f (Fin.append p.1 w) ∂gaussCov_std k) ^ 2
      ∂(gaussCov_std m).prod (gaussCov_std k) ≤
    ∫ x, ∑ i : Fin k, gaussCov_d f (Fin.natAdd m i) x ^ 2 ∂gaussCov_std (m + k)
  have hmp := NG06a_append_mp m k
  set F : (Fin m → ℝ) × (Fin k → ℝ) → ℝ := fun p => f (Fin.append p.1 p.2) with hF
  set S : (Fin (m + k) → ℝ) → ℝ := fun x => ∑ i : Fin k, gaussCov_d f (Fin.natAdd m i) x ^ 2
    with hS
  have hFLp : MemLp F 2 ((gaussCov_std m).prod (gaussCov_std k)) := hLp.comp_measurePreserving hmp
  have hSi : Integrable S (gaussCov_std (m + k)) := by
    refine integrable_finsetSum _ fun i _ => Integrable.of_bound
      ((gaussCov_d_measurable f _).pow_const 2).aestronglyMeasurable ((K : ℝ) ^ 2)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (gaussCov_d_le hf _ _) 2
  have hSp : Integrable (fun p => S (Fin.append p.1 p.2))
      ((gaussCov_std m).prod (gaussCov_std k)) := hmp.integrable_comp_of_integrable hSi
  have hR : ∫ x, S x ∂gaussCov_std (m + k)
      = ∫ x, ∫ w, S (Fin.append x w) ∂gaussCov_std k ∂gaussCov_std m := by
    rw [← integral_prod _ hSp, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
    rw [hmp.map_eq]
    exact hSi.aestronglyMeasurable
  have hsec : ∀ x : Fin m → ℝ, LipschitzWith K (fun w => f (Fin.append x w)) := fun x => by
    have := hf.comp (NG06a_append_lip m k x)
    rwa [mul_one] at this
  -- the conditional mean is square integrable
  have hcm : StronglyMeasurable (fun x => ∫ w, f (Fin.append x w) ∂gaussCov_std k) := by
    have hFm : Measurable F := hf.continuous.measurable.comp hmp.measurable
    exact StronglyMeasurable.integral_prod_right' (f := F) hFm.stronglyMeasurable
  have hGi : Integrable (fun p : (Fin m → ℝ) × (Fin k → ℝ) =>
      (F p - ∫ w, f (Fin.append p.1 w) ∂gaussCov_std k) ^ 2)
      ((gaussCov_std m).prod (gaussCov_std k)) := by
    have hLc : MemLp (fun p : (Fin m → ℝ) × (Fin k → ℝ) =>
        ∫ w, f (Fin.append p.1 w) ∂gaussCov_std k) 2
        ((gaussCov_std m).prod (gaussCov_std k)) := by
      refine MemLp.mono' (g := fun p => |f 0| + K * ‖Fin.append p.1 (0 : Fin k → ℝ)‖
        + K * ∫ w : Fin k → ℝ, ‖w‖ ∂gaussCov_std k) ?_ ?_ (ae_of_all _ fun p => ?_)
      · have hf0 : LipschitzWith K (fun y : Fin (m + k) → ℝ => f y) := hf
        have hap : MemLp (fun p : (Fin m → ℝ) × (Fin k → ℝ) =>
            ‖Fin.append p.1 (0 : Fin k → ℝ)‖) 2 ((gaussCov_std m).prod (gaussCov_std k)) := by
          have hid : MemLp (fun x : Fin (m + k) → ℝ => ‖x‖) 2 (gaussCov_std (m + k)) := by
            have h := (gaussCov_memLp (n := m + k)
              (f := fun x => ‖x‖) (K := 1) lipschitzWith_one_norm)
            exact h
          have h2 := hid.comp_measurePreserving hmp
          refine h2.mono' ?_ (ae_of_all _ fun p => ?_)
          · exact (continuous_norm.comp_aestronglyMeasurable
              (hmp.measurable.comp ((measurable_fst).prodMk measurable_const)
                ).aestronglyMeasurable)
          · rw [Real.norm_eq_abs, abs_norm, Function.comp_apply]
            refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
            refine Fin.addCases (fun i => ?_) (fun i => ?_) j
            · rw [Fin.append_left]
              have := norm_le_pi_norm (Fin.append p.1 p.2) (Fin.castAdd k i)
              rwa [Fin.append_left] at this
            · rw [Fin.append_right]
              simp
        have h1 : MemLp (fun _ : (Fin m → ℝ) × (Fin k → ℝ) => |f 0|) 2
            ((gaussCov_std m).prod (gaussCov_std k)) := memLp_const _
        have h2' : MemLp (fun p : (Fin m → ℝ) × (Fin k → ℝ) =>
            (K : ℝ) * ‖Fin.append p.1 (0 : Fin k → ℝ)‖) 2
            ((gaussCov_std m).prod (gaussCov_std k)) := hap.const_mul (K : ℝ)
        have h3 : MemLp (fun _ : (Fin m → ℝ) × (Fin k → ℝ) =>
            (K : ℝ) * ∫ w : Fin k → ℝ, ‖w‖ ∂gaussCov_std k) 2
            ((gaussCov_std m).prod (gaussCov_std k)) := memLp_const _
        have h4 : MemLp (fun p : (Fin m → ℝ) × (Fin k → ℝ) =>
            |f 0| + (K : ℝ) * ‖Fin.append p.1 (0 : Fin k → ℝ)‖
              + (K : ℝ) * ∫ w : Fin k → ℝ, ‖w‖ ∂gaussCov_std k) 2
            ((gaussCov_std m).prod (gaussCov_std k)) := (h1.add h2').add h3
        exact h4
      · exact (hcm.comp_measurable measurable_fst).aestronglyMeasurable
      · have hbd : ∀ w : Fin k → ℝ, ‖f (Fin.append p.1 w)‖
            ≤ (|f 0| + K * ‖Fin.append p.1 (0 : Fin k → ℝ)‖) + K * ‖w‖ := by
          intro w
          have h1 := (hsec p.1).dist_le_mul w 0
          rw [Real.dist_eq, dist_zero_right] at h1
          have h2 := hf.dist_le_mul (Fin.append p.1 (0 : Fin k → ℝ)) 0
          rw [Real.dist_eq, dist_zero_right] at h2
          have h3 := abs_sub_abs_le_abs_sub (f (Fin.append p.1 w))
            (f (Fin.append p.1 (0 : Fin k → ℝ)))
          have h4 := abs_sub_abs_le_abs_sub (f (Fin.append p.1 (0 : Fin k → ℝ))) (f 0)
          rw [Real.norm_eq_abs]
          linarith
        have hni : Integrable (fun w : Fin k → ℝ => ‖w‖) (gaussCov_std k) :=
          (gaussCov_memLp (n := k) (f := fun x => ‖x‖) (K := 1)
            lipschitzWith_one_norm).integrable one_le_two
        refine (norm_integral_le_of_norm_le ((integrable_const _).add (hni.const_mul _))
          (ae_of_all _ hbd)).trans_eq ?_
        rw [integral_add' (integrable_const _) (hni.const_mul _), integral_const_mul]
        simp
    exact (hFLp.sub hLc).integrable_sq
  rw [hR, integral_prod _ hGi]
  refine integral_mono_ae hGi.integral_prod_left hSp.integral_prod_left ?_
  -- the Poincaré inequality for almost every first block
  have hdiff : ∀ᵐ x ∂gaussCov_std m, ∀ᵐ w ∂gaussCov_std k,
      DifferentiableAt ℝ f (Fin.append x w) := by
    have h : ∀ᵐ y ∂gaussCov_std (m + k), DifferentiableAt ℝ f y :=
      (gaussCov_ac _).ae_le hf.ae_differentiableAt
    exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h)
  filter_upwards [hdiff, hSp.prod_right_ae] with x hx hSx
  have hP := gaussCov_poincare (hsec x)
  rw [variance_eq_integral (hsec x).continuous.measurable.aemeasurable] at hP
  refine hP.trans_eq (integral_congr_ae ?_)
  filter_upwards [hx] with w hw
  exact Finset.sum_congr rfl fun i _ => by rw [NG06a_section_d x w hw i]

end D4

#print axioms D4.NG06a_poincare_holds
