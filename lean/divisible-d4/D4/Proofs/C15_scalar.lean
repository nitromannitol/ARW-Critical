-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C15, eq:scalar (l.1019-1034): the integrals converge by the Gaussian tail against
`e^{-2u}`, vanish for `z ≤ 0`, are monotone in `z`, and the tags average to `J_{M,L}`.
-/
import D4.Pieces.Charge
import D4.Pieces.Heat
import D4.Proofs.Shared.Payoff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem C15_scalar_holds (h1 : C03_total) (h2 : C02_bounds) : C15_scalar := by
  intro χ hχ M hM L hL Ω _ P _ Ψ Fl H
  set Q := cube M 0 with hQ
  -- exponential moments of the last values
  have hexpI : ∀ x : Z4, Integrable (fun ω => Real.exp (3 * Ψ L x ω)) P := by
    intro x
    have hX : HasGaussianLaw (fun ω => Ψ L x ω) P :=
      (pathLaw_gaussian H).hasGaussianLaw_eval (t := (L, x))
    have h : Integrable (fun y => Real.exp (3 * y)) (P.map fun ω => Ψ L x ω) := by
      rw [hX.map_eq_gaussianReal]
      exact integrable_exp_mul_gaussianReal 3
    exact (integrable_map_measure h.aestronglyMeasurable
      (H.measurable_h L x).aemeasurable).1 h
  -- joint measurability in `(u, ω)`
  have hmeas : ∀ (z : ℝ) (x : Z4),
      Measurable fun p : ℝ × Ω => charge Q (Rpay 2 L p.1 z Ψ p.2) x := by
    intro z x
    set Ψ' : ℝ → Z4 → ℝ × Ω → ℝ := fun s y p => p.1 + Ψ s y p.2 with hΨ'
    have hm : ∀ s y, Measurable (Ψ' s y) := fun s y =>
      measurable_fst.add ((H.measurable_h s y).comp measurable_snd)
    have hc : ∀ y p, Continuous fun s => Ψ' s y p := fun y p =>
      continuous_const.add (H.continuous y p.2)
    have he : (fun p : ℝ × Ω => Rpay 2 L p.1 z Ψ p.2) = fun p => Rpay 2 L 0 z Ψ' p := by
      funext p y
      classical
      have e : (fun s => p.1 + Ψ s y p.2) = fun s => 0 + Ψ' s y p := by
        funext s
        rw [zero_add]
      unfold Rpay
      exact congrArg (fun f : ℝ → ℝ =>
        if ∀ s ∈ Set.Icc 0 L, f s - 2 * s ≤ z then max (f L - 2 * L) 0 else 0) e
    have h := pathPay_Rpay_measurable (Ψ := Ψ') hm hc hL.le 2 0 z
    rw [← he] at h
    exact pathPay_charge_measurable h2 Q x h
  have hbound : ∀ (u z : ℝ) (x : Z4) (ω : Ω),
      0 ≤ charge Q (Rpay 2 L u z Ψ ω) x ∧
      charge Q (Rpay 2 L u z Ψ ω) x ≤ Real.exp (3 * u - 6 * L) * Real.exp (3 * Ψ L x ω) := by
    intro u z x ω
    have hc := pathPay_charge_bounds h2 Q (Rpay 2 L u z Ψ ω) x
    have hR := pathPay_Rpay_bounds (Ψ := Ψ) 2 L u z ω x
    refine ⟨hc.1, hc.2.trans ?_⟩
    rw [max_eq_left hR.1, ← Real.exp_add]
    refine hR.2.trans (max_le ?_ (Real.exp_nonneg _))
    have he := Real.add_one_le_exp (3 * u - 6 * L + 3 * Ψ L x ω)
    rcases le_or_gt (u + Ψ L x ω - 2 * L) 0 with h | h
    · exact h.trans (Real.exp_nonneg _)
    · linarith
  have hint : ∀ (u z : ℝ) (x : Z4), Integrable (fun ω => charge Q (Rpay 2 L u z Ψ ω) x) P := by
    intro u z x
    refine Integrable.mono' ((hexpI x).const_mul (Real.exp (3 * u - 6 * L)))
      ((hmeas z x).comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hbound u z x ω).1]
    exact (hbound u z x ω).2
  -- the integrals over `u`
  have hintu : ∀ (z : ℝ) (x : Z4), IntegrableOn (fun u => (z - u) * Real.exp (-2 * u) *
      ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P) (Set.Iio z) := by
    intro z x
    set m := ∫ ω, Real.exp (3 * Ψ L x ω) ∂P with hm
    have hm0 : 0 ≤ m := integral_nonneg fun _ => Real.exp_nonneg _
    have hg : IntegrableOn (fun u => 2 * Real.exp (z / 2) * Real.exp (-6 * L) * m
        * Real.exp (1 / 2 * u)) (Set.Iio z) :=
      ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) z).mono_set
        Set.Iio_subset_Iic_self).const_mul _
    have hE : StronglyMeasurable fun u => ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P :=
      (hmeas z x).stronglyMeasurable.integral_prod_right'
    refine Integrable.mono' hg
      (((measurable_const.sub measurable_id).mul
        (measurable_id.const_mul (-2)).exp).aestronglyMeasurable.mul hE.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Iio).2 (Eventually.of_forall fun u hu => ?_))
    have hu' : u < z := hu
    have hE0 : 0 ≤ ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P :=
      integral_nonneg fun ω => (hbound u z x ω).1
    have hE1 : ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P ≤ Real.exp (3 * u - 6 * L) * m := by
      rw [hm, ← integral_const_mul]
      exact integral_mono (hint u z x) ((hexpI x).const_mul _) fun ω => (hbound u z x ω).2
    have hzu : z - u ≤ 2 * Real.exp ((z - u) / 2) := by
      have := Real.add_one_le_exp ((z - u) / 2)
      linarith
    have hee : Real.exp ((z - u) / 2) * Real.exp (-2 * u) * Real.exp (3 * u - 6 * L)
        = Real.exp (z / 2) * Real.exp (-6 * L) * Real.exp (1 / 2 * u) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _)) hE0)]
    calc (z - u) * Real.exp (-2 * u) * ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P
        ≤ 2 * Real.exp ((z - u) / 2) * Real.exp (-2 * u) * (Real.exp (3 * u - 6 * L) * m) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hzu (Real.exp_nonneg _)) hE1 hE0
            (by positivity)
      _ = 2 * (Real.exp ((z - u) / 2) * Real.exp (-2 * u) * Real.exp (3 * u - 6 * L)) * m := by
          ring
      _ = 2 * Real.exp (z / 2) * Real.exp (-6 * L) * m * Real.exp (1 / 2 * u) := by
          rw [hee]
          ring
  -- the average over the tags
  have htot : ∀ (u z : ℝ), ∫ ω, total Q (Rpay 2 L u z Ψ ω) / (M : ℝ) ^ 4 ∂P
      = (∑ x ∈ Q, ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P) / (M : ℝ) ^ 4 := by
    intro u z
    rw [integral_div]
    unfold total
    rw [integral_finsetSum _ fun x _ => hint u z x]
  have hsplit : ∀ z u : ℝ, (z - u) * Real.exp (-2 * u)
        * ∫ ω, total Q (Rpay 2 L u z Ψ ω) / (M : ℝ) ^ 4 ∂P
      = (∑ x ∈ Q, (z - u) * Real.exp (-2 * u)
          * ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P) / (M : ℝ) ^ 4 := by
    intro z u
    rw [htot, ← Finset.mul_sum, mul_div_assoc]
  have havg : ∀ z, JML χ M L P Ψ z
      = (∑ x ∈ Q, Jint χ (fun H => charge Q H x) L P Ψ z) / (M : ℝ) ^ 4 := by
    intro z
    unfold JML Jint
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [← integral_finsetSum _ fun x _ => hintu z x, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall (hsplit z))
  -- vanishing for `z ≤ 0`
  have hzero : ∀ z ≤ 0, JML χ M L P Ψ z = 0 := by
    intro z hz
    have h0 : ∀ u < z, ∀ ω, Rpay 2 L u z Ψ ω = fun _ => 0 := by
      intro u hu ω
      funext y
      unfold Rpay
      split_ifs with h
      · have := h L ⟨hL.le, le_rfl⟩
        exact max_eq_right (by linarith)
      · rfl
    have hc : ∀ x, charge Q (fun _ => 0) x = 0 := by
      intro x
      have h := pathPay_charge_bounds h2 Q (fun _ => 0) x
      rw [max_self] at h
      exact le_antisymm h.2 h.1
    unfold JML Jint
    rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro u hu
    have h : ∀ ω, total Q (Rpay 2 L u z Ψ ω) / (M : ℝ) ^ 4 = 0 := by
      intro ω
      rw [h0 u hu ω]
      unfold total
      rw [Finset.sum_eq_zero fun x _ => hc x, zero_div]
    rw [integral_congr_ae (Eventually.of_forall h), integral_zero, mul_zero]
  -- monotonicity
  have hmono : Monotone (JML χ M L P Ψ) := by
    intro z1 z2 hz
    set G : ℝ → ℝ → ℝ := fun z u => (z - u) * Real.exp (-2 * u)
      * ∫ ω, total Q (Rpay 2 L u z Ψ ω) / (M : ℝ) ^ 4 ∂P with hG
    have hGi : ∀ z, IntegrableOn (G z) (Set.Iio z) := by
      intro z
      have h : IntegrableOn (fun u => (∑ x ∈ Q, (z - u) * Real.exp (-2 * u)
          * ∫ ω, charge Q (Rpay 2 L u z Ψ ω) x ∂P) / (M : ℝ) ^ 4) (Set.Iio z) :=
        (integrable_finsetSum _ fun x _ => hintu z x).div_const _
      exact h.congr_fun (fun u _ => (hsplit z u).symm) measurableSet_Iio
    have hti : ∀ u z, Integrable (fun ω => total Q (Rpay 2 L u z Ψ ω) / (M : ℝ) ^ 4) P := by
      intro u z
      unfold total
      exact (integrable_finsetSum _ fun x _ => hint u z x).div_const _
    have hG0 : ∀ z u, u < z → 0 ≤ G z u := by
      intro z u hu
      refine mul_nonneg (mul_nonneg (by linarith) (Real.exp_nonneg _))
        (integral_nonneg fun ω => div_nonneg ?_ (by positivity))
      exact Finset.sum_nonneg fun x _ => (hbound u z x ω).1
    have hGm : ∀ u < z1, G z1 u ≤ G z2 u := by
      intro u hu
      have hR : ∀ ω y, Rpay 2 L u z1 Ψ ω y ≤ Rpay 2 L u z2 Ψ ω y := by
        intro ω y
        by_cases h : ∀ s ∈ Set.Icc 0 L, u + Ψ s y ω - 2 * s ≤ z1
        · have h' : ∀ s ∈ Set.Icc 0 L, u + Ψ s y ω - 2 * s ≤ z2 := fun s hs => (h s hs).trans hz
          unfold Rpay
          rw [ite_eq_left h, ite_eq_left h']
        · have h0 : Rpay 2 L u z1 Ψ ω y = 0 := by
            unfold Rpay
            rw [ite_eq_right h]
          rw [h0]
          exact (pathPay_Rpay_bounds (Ψ := Ψ) 2 L u z2 ω y).1
      have hI : ∫ ω, total Q (Rpay 2 L u z1 Ψ ω) / (M : ℝ) ^ 4 ∂P
          ≤ ∫ ω, total Q (Rpay 2 L u z2 Ψ ω) / (M : ℝ) ^ 4 ∂P :=
        integral_mono (hti u z1) (hti u z2) fun ω =>
          div_le_div_of_nonneg_right ((h1 Q).2.1 _ _ fun y _ => hR ω y) (by positivity)
      have hI0 : 0 ≤ ∫ ω, total Q (Rpay 2 L u z1 Ψ ω) / (M : ℝ) ^ 4 ∂P :=
        integral_nonneg fun ω => div_nonneg
          (Finset.sum_nonneg fun x _ => (hbound u z1 x ω).1) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)) hI hI0
        (mul_nonneg (by linarith) (Real.exp_nonneg _))
    have h12 : ∫ u in Set.Iio z1, G z1 u ≤ ∫ u in Set.Iio z2, G z2 u := by
      have hsub : Set.Iio z1 ⊆ Set.Iio z2 := Set.Iio_subset_Iio hz
      calc ∫ u in Set.Iio z1, G z1 u ≤ ∫ u in Set.Iio z1, G z2 u :=
            setIntegral_mono_on (hGi z1) ((hGi z2).mono_set hsub) measurableSet_Iio hGm
        _ ≤ ∫ u in Set.Iio z2, G z2 u :=
            setIntegral_mono_set (hGi z2)
              ((ae_restrict_iff' measurableSet_Iio).2 (Eventually.of_forall fun u hu =>
                  hG0 z2 u hu))
              (Eventually.of_forall hsub)
    unfold JML Jint
    exact mul_le_mul_of_nonneg_left h12 (by positivity)
  exact ⟨fun x _ z => ⟨fun u => hint u z x, hintu z x⟩, hzero, hmono, havg⟩

end D4
