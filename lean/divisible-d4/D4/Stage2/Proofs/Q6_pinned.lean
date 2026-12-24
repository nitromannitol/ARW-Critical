import D4.Stage2.Large
import D4.Stage2.Proofs.Shared.Q4Field

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem Q6_pinned_holds (s06 : S06_scalebounds) : Q6_pinned := by
  intro χ hχ
  obtain ⟨C0, hC0⟩ := s06 χ hχ
  set C := max C0 0 with hC
  refine ⟨C, fun N hN Ω _ P _ h Fl hin x y => ?_⟩
  have hN0 : (0 : ℝ) < N := by linarith
  have hfar : ∀ t : ℝ, 1 ≤ t → ∀ v : Z4, 0 ≤ Klat χ t 0 - Klat χ t v ∧
      Klat χ t 0 - Klat χ t v ≤ C * min 1 (‖toE v‖ ^ 2 / t ^ 2) := fun t ht v =>
    ⟨((hC0 t ht).2 v).1, ((hC0 t ht).2 v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_min zero_le_one (by positivity)))⟩
  have mx : MemLp (Fl x) 2 P := Q4_memF hin x
  have my : MemLp (Fl y) 2 P := Q4_memF hin y
  refine ⟨mx.sub my, ?_⟩
  have j : ∀ u v : Z4, IntegrableOn (fun t => Q4_g χ t u v / t) (Set.Ioi N) := fun u v =>
    Q4_integrable_far hχ hfar (le_max_right _ _) hN u v
  have i1 : Integrable (fun ω => Fl x ω * Fl x ω) P := mx.integrable_mul mx
  have i2 : Integrable (fun ω => Fl x ω * Fl y ω) P := mx.integrable_mul my
  have i3 : Integrable (fun ω => Fl y ω * Fl x ω) P := my.integrable_mul mx
  have i4 : Integrable (fun ω => Fl y ω * Fl y ω) P := my.integrable_mul my
  have i12 : Integrable (fun ω => Fl x ω * Fl x ω - Fl x ω * Fl y ω) P := i1.sub i2
  have i34 : Integrable (fun ω => Fl y ω * Fl x ω - Fl y ω * Fl y ω) P := i3.sub i4
  have e : ∀ ω, (Fl x ω - Fl y ω) ^ 2
      = (Fl x ω * Fl x ω - Fl x ω * Fl y ω) - (Fl y ω * Fl x ω - Fl y ω * Fl y ω) :=
    fun ω => by ring
  have j12 : IntegrableOn (fun t => Q4_g χ t x x / t - Q4_g χ t x y / t) (Set.Ioi N) :=
    (j _ _).sub (j _ _)
  have j34 : IntegrableOn (fun t => Q4_g χ t y x / t - Q4_g χ t y y / t) (Set.Ioi N) :=
    (j _ _).sub (j _ _)
  have hval : ∫ ω, (Fl x ω - Fl y ω) ^ 2 ∂P
      = ∫ t in Set.Ioi N, 2 * (Klat χ t 0 - Klat χ t (x - y)) / t := by
    simp only [e]
    rw [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4, hin.cov_F, hin.cov_F,
      hin.cov_F, hin.cov_F]
    simp only [Q4_covF]
    rw [← integral_sub (j _ _) (j _ _), ← integral_sub (j _ _) (j _ _), ← integral_sub j12 j34]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have s : y - x = -(x - y) := (neg_sub _ _).symm
    simp only [Q4_g, sub_self, s, W04_edge_Klat_neg]
    ring
  rw [hval, Q4_norm_toE_sub]
  have hI := Q4_integrable_cube hN0 (2 * C * ‖toE (x - y)‖ ^ 2)
  have hint : IntegrableOn (fun t => 2 * (Klat χ t 0 - Klat χ t (x - y)) / t) (Set.Ioi N) := by
    have k : IntegrableOn (fun t => (Q4_g χ t x x / t - Q4_g χ t x y / t)
        - (Q4_g χ t y x / t - Q4_g χ t y y / t)) (Set.Ioi N) := j12.sub j34
    refine IntegrableOn.congr_fun k (fun t _ => ?_) measurableSet_Ioi
    have s : y - x = -(x - y) := (neg_sub _ _).symm
    simp only [Q4_g, sub_self, s, W04_edge_Klat_neg]
    ring
  refine (setIntegral_mono_on hint hI.1 measurableSet_Ioi fun t (ht : N < t) => ?_).trans
    (le_of_eq (by rw [hI.2]; field_simp))
  have ht1 : 1 ≤ t := hN.trans ht.le
  have ht0 : 0 < t := by linarith
  have key : Klat χ t 0 - Klat χ t (x - y) ≤ C * ‖toE (x - y)‖ ^ 2 / t ^ 2 := by
    refine (hfar t ht1 (x - y)).2.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_right _ _)
  rw [pow_succ t 2, ← div_div]
  refine div_le_div_of_nonneg_right ?_ ht0.le
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left key zero_le_two

end D4

#print axioms D4.Q6_pinned_holds
