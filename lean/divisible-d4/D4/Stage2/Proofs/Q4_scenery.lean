import D4.Stage2.Large
import D4.Stage2.Proofs.Shared.Q4Field

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The second moments of the increments `Y_N(x) - Y_N(0)`: no `N` in them. -/
private lemma Q4_scenery_cov (h3 : S03_origin) (h6 : S06_scalebounds) (h8 : S08_variance)
    {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {N : ℝ} (hN : 1 ≤ N) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hin : IsLatticeInput χ N P h Fl) (x y : Z4) :
    ∫ ω, (Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω)
        * (Q4_field χ N h Fl 0 y ω - Q4_field χ N h Fl 0 0 ω) ∂P
      = ∫ t in Set.Ioi (0 : ℝ), Q4_g χ t x y / t := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨_, hmono, hV0, _, _, _, _⟩ := h8 χ hχ
  have htau : tau χ 0 = 0 := by
    refine le_antisymm (csInf_le ⟨0, fun t ht => ht.1⟩ ⟨le_rfl, hV0.ge⟩) ?_
    exact le_csInf ⟨0, le_rfl, hV0.ge⟩ fun t ht => ht.1
  obtain ⟨C0, hC0⟩ := h6 χ hχ
  have hfar : ∀ t : ℝ, 1 ≤ t → ∀ v : Z4, 0 ≤ Klat χ t 0 - Klat χ t v ∧
      Klat χ t 0 - Klat χ t v ≤ max C0 0 * min 1 (‖toE v‖ ^ 2 / t ^ 2) := fun t ht v =>
    ⟨((hC0 t ht).2 v).1, ((hC0 t ht).2 v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_min zero_le_one (by positivity)))⟩
  set C : Z4 → Z4 → ℝ := fun u v =>
    covH χ N (Vsc χ N) (Vsc χ N) u v + covF χ N u v with hC
  have mem : ∀ u : Z4, MemLp (Q4_field χ N h Fl 0 u) 2 P := fun u =>
    ((Q4_field_gaussian hin 0).hasGaussianLaw_eval u).memLp_two
  have hmul : ∀ u v : Z4,
      Integrable (fun ω => Q4_field χ N h Fl 0 u ω * Q4_field χ N h Fl 0 v ω) P :=
    fun u v => (mem u).integrable_mul (mem v)
  have hcov : ∀ u v : Z4,
      ∫ ω, Q4_field χ N h Fl 0 u ω * Q4_field χ N h Fl 0 v ω ∂P = C u v :=
    fun u v => Q4_field_cov h3 h6 h8 hχ hN hin 0 u v
  have hsum : ∫ ω, (Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω)
        * (Q4_field χ N h Fl 0 y ω - Q4_field χ N h Fl 0 0 ω) ∂P
      = (C x y - C x 0) - (C 0 y - C 0 0) := by
    have e : ∀ ω, (Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω)
          * (Q4_field χ N h Fl 0 y ω - Q4_field χ N h Fl 0 0 ω)
        = (Q4_field χ N h Fl 0 x ω * Q4_field χ N h Fl 0 y ω
            - Q4_field χ N h Fl 0 x ω * Q4_field χ N h Fl 0 0 ω)
          - (Q4_field χ N h Fl 0 0 ω * Q4_field χ N h Fl 0 y ω
            - Q4_field χ N h Fl 0 0 ω * Q4_field χ N h Fl 0 0 ω) := fun ω => by ring
    have i1 : Integrable (fun ω => Q4_field χ N h Fl 0 x ω * Q4_field χ N h Fl 0 y ω
        - Q4_field χ N h Fl 0 x ω * Q4_field χ N h Fl 0 0 ω) P := (hmul _ _).sub (hmul _ _)
    have i2 : Integrable (fun ω => Q4_field χ N h Fl 0 0 ω * Q4_field χ N h Fl 0 y ω
        - Q4_field χ N h Fl 0 0 ω * Q4_field χ N h Fl 0 0 ω) P := (hmul _ _).sub (hmul _ _)
    simp only [e]
    rw [integral_sub i1 i2, integral_sub (hmul _ _) (hmul _ _),
      integral_sub (hmul _ _) (hmul _ _), hcov, hcov, hcov, hcov]
  rw [hsum]
  have near : ∀ u v : Z4, IntegrableOn (fun t => Klat χ t (u - v) / t) (Set.Ioc 0 N) :=
    fun u v => Q4_integrable_near h3 h8 hχ hN0 _
  have hH : ∀ u v : Z4, covH χ N (Vsc χ N) (Vsc χ N) u v
      = ∫ t in Set.Ioc 0 N, Klat χ t (u - v) / t := by
    intro u v
    unfold covH
    rw [min_self, sub_self, htau]
  have gnear : IntegrableOn (fun t => Q4_g χ t x y / t) (Set.Ioc 0 N) := by
    have a : IntegrableOn (fun t => Klat χ t (x - y) / t - Klat χ t x / t) (Set.Ioc 0 N) :=
      (Q4_integrable_near h3 h8 hχ hN0 _).sub (Q4_integrable_near h3 h8 hχ hN0 _)
    have b : IntegrableOn (fun t => Klat χ t (x - y) / t - Klat χ t x / t - Klat χ t y / t)
        (Set.Ioc 0 N) := a.sub (Q4_integrable_near h3 h8 hχ hN0 _)
    have c : IntegrableOn (fun t => Klat χ t (x - y) / t - Klat χ t x / t - Klat χ t y / t
        + Klat χ t 0 / t) (Set.Ioc 0 N) := b.add (Q4_integrable_near h3 h8 hχ hN0 _)
    refine IntegrableOn.congr_fun c (fun t _ => ?_) measurableSet_Ioc
    simp only [Q4_g]
    ring
  have gfar : IntegrableOn (fun t => Q4_g χ t x y / t) (Set.Ioi N) :=
    Q4_integrable_far hχ hfar (le_max_right _ _) hN x y
  have hF0 : ∀ u v : Z4, (u = 0 ∨ v = 0) → covF χ N u v = 0 := by
    intro u v huv
    have : ∀ t, Q4_g χ t u v = 0 := by
      intro t
      rcases huv with rfl | rfl
      · simp only [Q4_g, zero_sub, W04_edge_Klat_neg]
        ring
      · simp only [Q4_g, sub_zero]
        ring
    simp [Q4_covF, this]
  have hnear : (covH χ N (Vsc χ N) (Vsc χ N) x y - covH χ N (Vsc χ N) (Vsc χ N) x 0)
        - (covH χ N (Vsc χ N) (Vsc χ N) 0 y - covH χ N (Vsc χ N) (Vsc χ N) 0 0)
      = ∫ t in Set.Ioc 0 N, Q4_g χ t x y / t := by
    have j1 : IntegrableOn (fun t => Klat χ t (x - y) / t - Klat χ t (x - 0) / t)
        (Set.Ioc 0 N) := (near _ _).sub (near _ _)
    have j2 : IntegrableOn (fun t => Klat χ t (0 - y) / t - Klat χ t (0 - 0) / t)
        (Set.Ioc 0 N) := (near _ _).sub (near _ _)
    rw [hH, hH, hH, hH, ← integral_sub (near _ _) (near _ _),
      ← integral_sub (near _ _) (near _ _), ← integral_sub j1 j2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [Q4_g, sub_zero, zero_sub, W04_edge_Klat_neg]
    ring
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), Q4_g χ t x y / t
      = (∫ t in Set.Ioc 0 N, Q4_g χ t x y / t) + ∫ t in Set.Ioi N, Q4_g χ t x y / t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hN0.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi gnear gfar]
  rw [hsplit, ← hnear, ← Q4_covF]
  simp only [hC]
  rw [hF0 x 0 (Or.inr rfl), hF0 0 y (Or.inl rfl), hF0 0 0 (Or.inl rfl)]
  ring

theorem Q4_scenery_holds (s03 : S03_origin) (s06 : S06_scalebounds) (s08 : S08_variance) :
    Q4_scenery := by
  intro χ hχ N M hN hM Ω _ P _ h Fl hin Ω' _ P' _ h' Fl' hin'
  have e : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : ℝ) (h : ℝ → Z4 → Ω → ℝ)
      (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      (fun ω x => YN χ N h Fl ω x - YN χ N h Fl ω 0)
        = fun ω x => Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω := by
    intro Ω _ P N h Fl hin
    funext ω x
    simp only [Q4_field, YN, zero_add, add_zero, hin.F_zero, sub_zero]
  rw [e N h Fl hin, e M h' Fl' hin']
  have gauss : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl →
      IsGaussianProcess
        (fun x ω => Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω) P ∧
      (∀ x : Z4, Measurable fun ω => Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω) ∧
      ∀ x : Z4, ∫ ω, (Q4_field χ N h Fl 0 x ω - Q4_field χ N h Fl 0 0 ω) ∂P = 0 := by
    intro Ω _ P _ N h Fl hin
    refine ⟨?_, fun x => (Q4_field_measurable hin 0 x).sub (Q4_field_measurable hin 0 0), ?_⟩
    · have := (Q4_field_gaussian hin 0).shift 0
      simpa only [zero_add] using this
    · intro x
      have i : ∀ z : Z4, Integrable (Q4_field χ N h Fl 0 z) P := fun z =>
        ((Q4_field_gaussian hin 0).hasGaussianLaw_eval z).memLp_two.integrable one_le_two
      rw [integral_sub (i _) (i _), Q4_field_mean hin, Q4_field_mean hin, sub_zero]
  obtain ⟨g1, m1, z1⟩ := gauss N h Fl hin
  obtain ⟨g2, m2, z2⟩ := gauss M h' Fl' hin'
  refine Q4_identDistrib _ _ g1 g2 m1 m2 z1 z2 fun x y => ?_
  rw [Q4_scenery_cov s03 s06 s08 hχ hN hin, Q4_scenery_cov s03 s06 s08 hχ hM hin']

end D4

#print axioms D4.Q4_scenery_holds
