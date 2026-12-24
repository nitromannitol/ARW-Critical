/-
NG06b (l.1656-1668): the deficit `E|∇f|² - Var f` does not increase when all variables
but the first are averaged out.  Condition on the first variable, apply the Poincaré
inequality in the others, and use Jensen for the derivative of the average.
-/
import D4.Stage2.NonGauss
import D4.Proofs.Shared.GaussCov

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace D4

private lemma NG06b_cons_mp (k : ℕ) :
    MeasurePreserving (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ))
      ((gaussianReal 0 1).prod (gaussCov_std k)) (gaussCov_std (k + 1)) := by
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).symm
  have e : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm
      = fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ) := by
    funext p
    change (Fin.insertNth (α := fun _ : Fin (k + 1) => ℝ) 0 p.1 p.2 : Fin (k + 1) → ℝ) = _
    rw [Fin.insertNth_zero']
  rwa [e] at h

private lemma NG06b_cons_lip (k : ℕ) (s : ℝ) :
    LipschitzWith 1 (fun w : Fin k → ℝ => (Fin.cons s w : Fin (k + 1) → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun w w' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp only [Fin.cons_succ]
    exact dist_le_pi_dist w w' i

private lemma NG06b_cons_lip_fst (k : ℕ) (w : Fin k → ℝ) :
    LipschitzWith 1 (fun s : ℝ => (Fin.cons s w : Fin (k + 1) → ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun s s' => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp

private lemma NG06b_cons_line (k : ℕ) (s : ℝ) (w : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    (Fin.cons s (w + t • Pi.single i 1) : Fin (k + 1) → ℝ)
      = Fin.cons s w + t • (Pi.single i.succ 1 : Fin (k + 1) → ℝ) := by
  funext j
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [(Fin.succ_ne_zero i).symm]
  · simp [Pi.single_apply]

private lemma NG06b_section_d {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} (s : ℝ) (w : Fin k → ℝ)
    (hf : DifferentiableAt ℝ f (Fin.cons s w)) (i : Fin k) :
    gaussCov_d (fun w => f (Fin.cons s w)) i w = gaussCov_d f i.succ (Fin.cons s w) := by
  have hc : Differentiable ℝ (fun w : Fin k → ℝ => (Fin.cons s w : Fin (k + 1) → ℝ)) := by
    refine differentiable_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [Fin.cons_zero]
      exact differentiable_const _
    · simp only [Fin.cons_succ]
      exact differentiable_apply a
  have hg : DifferentiableAt ℝ (fun w => f (Fin.cons s w)) w := hf.comp w (hc w)
  unfold gaussCov_d
  rw [← hg.lineDeriv_eq_fderiv, ← hf.lineDeriv_eq_fderiv]
  unfold lineDeriv
  congr 1
  funext t
  exact congrArg f (NG06b_cons_line k s w i t)

private lemma NG06b_first_d {k : ℕ} {f : (Fin (k + 1) → ℝ) → ℝ} (s : ℝ) (w : Fin k → ℝ)
    (hf : DifferentiableAt ℝ f (Fin.cons s w)) :
    HasDerivAt (fun t : ℝ => f (Fin.cons t w)) (gaussCov_d f 0 (Fin.cons s w)) s := by
  have hc : HasDerivAt (fun t : ℝ => (Fin.cons t w : Fin (k + 1) → ℝ)) (Pi.single 0 1) s := by
    refine hasDerivAt_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [Fin.cons_zero, Pi.single_eq_same]
      exact hasDerivAt_id' s
    · simp only [Fin.cons_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero a)]
      exact hasDerivAt_const _ _
  exact hf.hasFDerivAt.comp_hasDerivAt s hc

theorem NG06b_deficit_holds : NG06b_deficit := by
  intro k f K hf h
  change (∫ s, deriv h s ^ 2 ∂gaussianReal 0 1) - variance h (gaussianReal 0 1) ≤
    (∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std (k + 1)) - variance f (gaussCov_std (k + 1))
  set γ1 := gaussianReal 0 1 with hγ1
  have hmp := NG06b_cons_mp k
  have hLp : MemLp f 2 (gaussCov_std (k + 1)) := gaussCov_memLp hf
  have hFLp : MemLp (fun p : ℝ × (Fin k → ℝ) => f (Fin.cons p.1 p.2)) 2
      (γ1.prod (gaussCov_std k)) := hLp.comp_measurePreserving hmp
  have hsec : ∀ s : ℝ, LipschitzWith K (fun w => f (Fin.cons s w)) := fun s => by
    have := hf.comp (NG06b_cons_lip k s)
    rwa [mul_one] at this
  have hfst : ∀ w : Fin k → ℝ, LipschitzWith K (fun s : ℝ => f (Fin.cons s w)) := fun w => by
    have := hf.comp (NG06b_cons_lip_fst k w)
    rwa [mul_one] at this
  have hsi : ∀ s : ℝ, Integrable (fun w => f (Fin.cons s w)) (gaussCov_std k) := fun s =>
    (gaussCov_memLp (hsec s)).integrable one_le_two
  have hh : ∀ s, h s = ∫ w, f (Fin.cons s w) ∂gaussCov_std k := fun s => rfl
  have hhl : LipschitzWith K h := by
    refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    rw [dist_eq_norm, hh, hh, ← integral_sub (hsi s) (hsi s')]
    refine (norm_integral_le_of_norm_le_const (C := K * dist s s')
      (ae_of_all _ fun w => ?_)).trans (by simp)
    rw [← dist_eq_norm]
    exact (hfst w).dist_le_mul s s'
  have hhLp : MemLp h 2 γ1 := by
    have hL1 : MemLp h 2 (gaussCov_std 1 |>.map (fun x : Fin 1 → ℝ => x 0)) := by
      have he : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (gaussCov_std 1) γ1 :=
        measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
      have hcomp : LipschitzWith K (fun x : Fin 1 → ℝ => h (x 0)) := by
        have := hhl.comp (LipschitzWith.eval (α := fun _ : Fin 1 => ℝ) 0)
        rwa [mul_one] at this
      rw [he.map_eq, ← he.map_eq]
      exact (memLp_map_measure_iff hhl.continuous.aestronglyMeasurable
        he.measurable.aemeasurable).2 (gaussCov_memLp hcomp)
    rwa [(measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0 :
      MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (gaussCov_std 1) γ1).map_eq] at hL1
  -- the variances
  have hint : ∀ (G : (Fin (k + 1) → ℝ) → ℝ), Integrable G (gaussCov_std (k + 1)) →
      ∫ x, G x ∂gaussCov_std (k + 1)
        = ∫ s, ∫ w, G (Fin.cons s w) ∂gaussCov_std k ∂γ1 := by
    intro G hG
    have hGp : Integrable (fun p : ℝ × (Fin k → ℝ) => G (Fin.cons p.1 p.2))
        (γ1.prod (gaussCov_std k)) := hmp.integrable_comp_of_integrable hG
    rw [← integral_prod _ hGp, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
    rw [hmp.map_eq]
    exact hG.aestronglyMeasurable
  have hsq : Integrable (fun s => ∫ w, f (Fin.cons s w) ^ 2 ∂gaussCov_std k) γ1 :=
    hFLp.integrable_sq.integral_prod_left
  set V : ℝ → ℝ := fun s => variance (fun w => f (Fin.cons s w)) (gaussCov_std k) with hV
  have hVeq : ∀ s, V s = (∫ w, f (Fin.cons s w) ^ 2 ∂gaussCov_std k) - h s ^ 2 := fun s => by
    simp only [hV]
    rw [variance_eq_sub (gaussCov_memLp (hsec s))]
    rfl
  have hVi : Integrable V γ1 :=
    (hsq.sub hhLp.integrable_sq).congr (ae_of_all _ fun s => (hVeq s).symm)
  have hvar : variance f (gaussCov_std (k + 1)) = (∫ s, V s ∂γ1) + variance h γ1 := by
    have h1 : ∫ s, h s ∂γ1 = ∫ x, f x ∂gaussCov_std (k + 1) := by
      rw [hint f (hLp.integrable one_le_two)]
      rfl
    have h2 : ∫ s, V s ∂γ1
        = (∫ x, f x ^ 2 ∂gaussCov_std (k + 1)) - ∫ s, h s ^ 2 ∂γ1 := by
      rw [hint (fun x => f x ^ 2) hLp.integrable_sq, ← integral_sub hsq hhLp.integrable_sq]
      exact integral_congr_ae (ae_of_all _ hVeq)
    rw [h2, variance_eq_sub hLp, variance_eq_sub hhLp]
    simp only [Pi.pow_apply]
    rw [h1]
    ring
  -- the derivatives
  have hdi : ∀ i : Fin (k + 1), Integrable (fun x => gaussCov_d f i x ^ 2)
      (gaussCov_std (k + 1)) := fun i => by
    refine Integrable.of_bound ((gaussCov_d_measurable f i).pow_const 2).aestronglyMeasurable
      ((K : ℝ) ^ 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (gaussCov_d_le hf _ _) 2
  set S : (Fin (k + 1) → ℝ) → ℝ := fun x => ∑ i : Fin k, gaussCov_d f i.succ x ^ 2 with hS
  have hSi : Integrable S (gaussCov_std (k + 1)) := integrable_finsetSum _ fun i _ => hdi i.succ
  have hsplit : ∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std (k + 1)
      = (∫ x, gaussCov_d f 0 x ^ 2 ∂gaussCov_std (k + 1))
        + ∫ x, S x ∂gaussCov_std (k + 1) := by
    rw [← integral_add (hdi 0) hSi]
    exact integral_congr_ae (ae_of_all _ fun x => Fin.sum_univ_succ _)
  have hdiff : ∀ᵐ s ∂γ1, ∀ᵐ w ∂gaussCov_std k, DifferentiableAt ℝ f (Fin.cons s w) := by
    have h' : ∀ᵐ y ∂gaussCov_std (k + 1), DifferentiableAt ℝ f y :=
      (gaussCov_ac _).ae_le hf.ae_differentiableAt
    exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h')
  have hSp : Integrable (fun p : ℝ × (Fin k → ℝ) => S (Fin.cons p.1 p.2))
      (γ1.prod (gaussCov_std k)) := hmp.integrable_comp_of_integrable hSi
  have hD0p : Integrable (fun p : ℝ × (Fin k → ℝ) => gaussCov_d f 0 (Fin.cons p.1 p.2) ^ 2)
      (γ1.prod (gaussCov_std k)) := hmp.integrable_comp_of_integrable (hdi 0)
  -- Poincaré in the other variables
  have hV_le : ∫ s, V s ∂γ1 ≤ ∫ x, S x ∂gaussCov_std (k + 1) := by
    rw [hint S hSi]
    refine integral_mono_ae hVi hSp.integral_prod_left ?_
    filter_upwards [hdiff] with s hs
    refine (gaussCov_poincare (hsec s)).trans_eq (integral_congr_ae ?_)
    filter_upwards [hs] with w hw
    exact Finset.sum_congr rfl fun i _ => by rw [NG06b_section_d s w hw i]
  -- Jensen for the derivative of the average
  have hder : ∫ s, deriv h s ^ 2 ∂γ1 ≤ ∫ x, gaussCov_d f 0 x ^ 2 ∂gaussCov_std (k + 1) := by
    rw [hint _ (hdi 0)]
    have hbd : Integrable (fun s => deriv h s ^ 2) γ1 := by
      refine Integrable.of_bound ((measurable_deriv h).pow_const 2).aestronglyMeasurable
        ((K : ℝ) ^ 2) (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hhl) 2
    refine integral_mono_ae hbd hD0p.integral_prod_left ?_
    filter_upwards [hdiff] with s hs
    have hm : ∀ t : ℝ, AEStronglyMeasurable (fun w => f (Fin.cons t w)) (gaussCov_std k) :=
      fun t => (hsec t).continuous.aestronglyMeasurable
    have hdm : AEStronglyMeasurable (fun w => gaussCov_d f 0 (Fin.cons s w))
        (gaussCov_std k) := by
      have hcm : Measurable (fun w : Fin k → ℝ => (Fin.cons s w : Fin (k + 1) → ℝ)) :=
        (NG06b_cons_lip k s).continuous.measurable
      exact ((gaussCov_d_measurable f 0).comp hcm).aestronglyMeasurable
    have hD : HasDerivAt h (∫ w, gaussCov_d f 0 (Fin.cons s w) ∂gaussCov_std k) s := by
      refine (hasDerivAt_integral_of_dominated_loc_of_lip
        (F := fun t w => f (Fin.cons t w)) (bound := fun _ => (K : ℝ)) (s := Set.univ)
        univ_mem (Eventually.of_forall hm) (hsi s) hdm (ae_of_all _ fun w => ?_)
        (integrable_const _) ?_).2
      · have e : Real.nnabs (K : ℝ) = K := by
          ext
          simp
        rw [e]
        exact (hfst w).lipschitzOnWith
      · filter_upwards [hs] with w hw
        exact NG06b_first_d s w hw
    rw [hD.deriv]
    have hL2 : MemLp (fun w => gaussCov_d f 0 (Fin.cons s w)) 2 (gaussCov_std k) :=
      MemLp.of_bound hdm K (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]
        exact gaussCov_d_le hf _ _)
    have hv := variance_nonneg (fun w => gaussCov_d f 0 (Fin.cons s w)) (gaussCov_std k)
    rw [variance_eq_sub hL2] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  rw [hsplit, hvar]
  linarith

end D4

#print axioms D4.NG06b_deficit_holds
