/-
The comparison argument for the growth of the support (l.918-922): the two cases of the density
against the critical value, from the weak maximum principle and the positivity of nonnegative
superharmonic functions.
-/
import ArwPoint.Radial

open MeasureTheory Filter
open scoped Topology ContDiff Classical

namespace ArwPoint

open ArwPoint.Moll

variable {d : ℕ}

private lemma integral_quadratic_laplacian (c a : ℝ) {φ : E d → ℝ} (hφ : Test φ) :
    ∫ x, (c + a * ‖x‖ ^ 2) * Laplacian.laplacian φ x = 2 * d * a * ∫ x, φ x := by
  have h : ContDiff ℝ ∞ fun x : E d => c + a * ‖x‖ ^ 2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  have hl : ∀ x : E d, Laplacian.laplacian (fun x : E d => c + a * ‖x‖ ^ 2) x = 2 * d * a := by
    intro x
    have := laplacian_radial (0 : E d) (g := fun t => c + a * t) (g' := fun _ => a)
      (g'' := fun _ => 0) (by simpa using h)
      (fun _ => by simpa using ((hasDerivAt_id _).const_mul a).const_add c)
      (fun _ => hasDerivAt_const _ _) x
    simpa using this
  rw [integral_mul_laplacian_test h hφ]
  simp_rw [hl]
  exact integral_const_mul _ _

private lemma closedBall_subset_openCube {A : ℝ} (hA : 0 < A) :
    Metric.closedBall (0 : E d) (A / 2) ⊆ openCube d A := by
  intro x hx i
  have h1 := (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)
  rw [Real.norm_eq_abs] at h1
  linarith

private lemma not_subcritical (hW : WeakMax) (hd : 1 ≤ d) {A M p ρ : ℝ} (hA : 0 < A)
    (hpρ : p < ρ) (hM : M < (ρ - p) * A ^ 2 / 4) {Ω : Set (E d)} {U : E d → ℝ}
    (hU : ContinuousOn U (openCube d A)) (hUb : ∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M)
    (hUΩ : ∀ x ∈ openCube d A, x ∉ Ω → U x = 0)
    (hpde : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p - ρ) * (if 0 < U x then 1 else 0) * φ x)
    (h0 : 0 < U 0) : False := by
  have hbc : Metric.ball (0 : E d) (A / 2) ⊆ openCube d A :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_openCube hA)
  set S : Set (E d) := Metric.ball 0 (A / 2) ∩ U ⁻¹' Set.Ioi 0 with hSdef
  have hS : IsOpen S := (hU.mono hbc).isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  have h0S : (0 : E d) ∈ S := ⟨Metric.mem_ball_self (half_pos hA), h0⟩
  set V := connectedComponentIn S 0 with hVdef
  have hV : IsOpen V := hS.connectedComponentIn
  have h0V : (0 : E d) ∈ V := mem_connectedComponentIn h0S
  have hVS : V ⊆ S := connectedComponentIn_subset _ _
  have hVb : V ⊆ Metric.ball 0 (A / 2) := hVS.trans Set.inter_subset_left
  have hcl : closure V ⊆ Metric.closedBall 0 (A / 2) :=
    (closure_mono hVb).trans Metric.closure_ball_subset_closedBall
  have hclc := hcl.trans (closedBall_subset_openCube hA)
  have hVΩ : V ⊆ Ω := fun x hx => by
    by_contra h
    exact (hVS hx).2.ne' (hUΩ x (hbc (hVb hx)) h)
  set w : E d → ℝ := fun x => U x + (0 + -(ρ - p) * ‖x‖ ^ 2) with hwdef
  have hq : Continuous fun x : E d => 0 + -(ρ - p) * ‖x‖ ^ 2 := by fun_prop
  have hfr : ∃ z ∈ frontier V, 0 < w z := by
    by_contra h
    push Not at h
    have hle := hW d hd V hV (Metric.isBounded_ball.subset hVb) w
      ((hU.mono hclc).add hq.continuousOn)
      (fun φ hφ hφc hφs _ => by
        have hT : Test φ := ⟨hφ, hφc⟩
        have i1 := integrable_mul_laplacian_test hV (hU.mono (subset_closure.trans hclc)) hT hφs
        have i2 := integrable_mul_laplacian_test hV hq.continuousOn hT hφs
        have e : ∫ x, (p - ρ) * (if 0 < U x then 1 else 0) * φ x = (p - ρ) * ∫ x, φ x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ tsupport φ
          · have : 0 < U x := (hVS (hφs hx)).2
            simp [this]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        have h1 := hpde φ hφ hφc (hφs.trans hVΩ)
        rw [e] at h1
        have h2 : ∫ x, U x * Laplacian.laplacian φ x = 2 * d * (ρ - p) * ∫ x, φ x := by
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          field_simp at h1
          linear_combination -h1
        have e2 : ∫ x, w x * Laplacian.laplacian φ x
            = (∫ x, U x * Laplacian.laplacian φ x)
              + ∫ x, (0 + -(ρ - p) * ‖x‖ ^ 2) * Laplacian.laplacian φ x := by
          rw [← integral_add i1 i2]
          exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hwdef]; ring)
        rw [e2, h2, integral_quadratic_laplacian 0 (-(ρ - p)) hT]
        exact le_of_eq (by ring))
      h 0 h0V
    simp only [hwdef, norm_zero] at hle
    linarith
  obtain ⟨z, hz, hwz⟩ := hfr
  rw [hV.frontier_eq] at hz
  have hzc := hclc hz.1
  have hUz : (ρ - p) * ‖z‖ ^ 2 < U z := by
    simp only [hwdef] at hwz
    linarith
  have hzn : ‖z‖ = A / 2 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 (hcl hz.1)) (not_lt.1 fun hlt => hz.2 ?_)
    have hzS : z ∈ S := ⟨mem_ball_zero_iff.2 hlt,
      lt_of_le_of_lt (mul_nonneg (sub_pos.2 hpρ).le (sq_nonneg _)) hUz⟩
    have hpre : IsPreconnected (insert z V) :=
      isPreconnected_connectedComponentIn.subset_closure (Set.subset_insert _ _)
        (Set.insert_subset hz.1 subset_closure)
    exact hpre.subset_connectedComponentIn (Set.mem_insert_of_mem _ h0V)
      (Set.insert_subset hzS hVS) (Set.mem_insert _ _)
  rw [hzn] at hUz
  nlinarith [(hUb z hzc).2]

private lemma not_supercritical (hW : WeakMax) (hP : PosPropagateC) (hd : 1 ≤ d)
    {A M p ρ : ℝ} (hA : 0 < A) (hρp : ρ < p) (hM : M < (p - ρ) * A ^ 2 / 4) {U qs : E d → ℝ}
    (hU : ContinuousOn U (openCube d A)) (hUb : ∀ x ∈ openCube d A, U x ∈ Set.Icc 0 M)
    (hqm : Measurable qs) (hqb : ∀ x, qs x ∈ Set.Icc (0 : ℝ) 2)
    (hO : IsOpen (openCube d A))
    (hpde : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube d A → -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
        = ∫ x, (p + qs x - ρ) * (if 0 < U x then 1 else 0) * φ x)
    (h0 : 0 < U 0) : False := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h2 : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube d A → ∫ x, U x * Laplacian.laplacian φ x
        = -(2 * d) * ∫ x, (p + qs x - ρ) * (if 0 < U x then 1 else 0) * φ x := by
    intro φ hφ hφc hφs
    have h1 := hpde φ hφ hφc hφs
    field_simp at h1
    linear_combination -h1
  have hconv : Convex ℝ (openCube d A) := by
    intro x hx y hy a b ha hb hab i
    exact abs_lt.2 ((convex_Ioo (-A) A) (abs_lt.1 (hx i)) (abs_lt.1 (hy i)) ha hb hab)
  have h0c : (0 : E d) ∈ openCube d A :=
    closedBall_subset_openCube hA (Metric.mem_closedBall_self (half_pos hA).le)
  have hpos : ∀ x ∈ openCube d A, 0 < U x := by
    refine hP d hd _ hO hconv.isPreconnected U hU (fun x hx => (hUb x hx).1)
      (fun φ hφ hφc hφs hφ0 => ?_) ⟨0, h0c, h0⟩
    rw [h2 φ hφ hφc hφs]
    refine mul_nonpos_of_nonpos_of_nonneg (by simp) (integral_nonneg fun x => ?_)
    have : 0 ≤ p + qs x - ρ := by linarith [(hqb x).1]
    exact mul_nonneg (mul_nonneg this (by split_ifs <;> norm_num)) (hφ0 x)
  have hbc : Metric.ball (0 : E d) (A / 2) ⊆ openCube d A :=
    Metric.ball_subset_closedBall.trans (closedBall_subset_openCube hA)
  set c := (p - ρ) * A ^ 2 / 4 with hc
  have hq : Continuous fun x : E d => c + -(p - ρ) * ‖x‖ ^ 2 := by fun_prop
  have hcl : closure (Metric.ball (0 : E d) (A / 2)) ⊆ openCube d A :=
    Metric.closure_ball_subset_closedBall.trans (closedBall_subset_openCube hA)
  have hle := hW d hd _ Metric.isOpen_ball Metric.isBounded_ball
    (fun x => (c + -(p - ρ) * ‖x‖ ^ 2) - U x) (hq.continuousOn.sub (hU.mono hcl))
    (fun φ hφ hφc hφs hφ0 => by
      have hT : Test φ := ⟨hφ, hφc⟩
      have i1 := integrable_mul_laplacian_test Metric.isOpen_ball hq.continuousOn hT hφs
      have i2 := integrable_mul_laplacian_test Metric.isOpen_ball (hU.mono hbc) hT hφs
      have iφ : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
      have iq : Integrable (fun x => qs x * φ x) volume :=
        iφ.bdd_mul (c := 2) hqm.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hqb x).1]
          exact (hqb x).2)
      have e : ∫ x, (p + qs x - ρ) * (if 0 < U x then 1 else 0) * φ x
          = (p - ρ) * (∫ x, φ x) + ∫ x, qs x * φ x := by
        rw [← integral_const_mul, ← integral_add (iφ.const_mul _) iq]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · have : 0 < U x := hpos x (hbc (hφs hx))
          simp only [this, ite_true]
          ring
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have e2 : ∫ x, ((c + -(p - ρ) * ‖x‖ ^ 2) - U x) * Laplacian.laplacian φ x
          = (∫ x, (c + -(p - ρ) * ‖x‖ ^ 2) * Laplacian.laplacian φ x)
            - ∫ x, U x * Laplacian.laplacian φ x := by
        rw [← integral_sub i1 i2]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      have hq0 : 0 ≤ ∫ x, qs x * φ x := integral_nonneg fun x => mul_nonneg (hqb x).1 (hφ0 x)
      rw [e2, h2 φ hφ hφc (hφs.trans hbc), e, integral_quadratic_laplacian c (-(p - ρ)) hT]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hq0])
    (fun z hz => by
      rw [frontier_ball _ (half_pos hA).ne', mem_sphere_zero_iff_norm] at hz
      have hzc : z ∈ openCube d A :=
        closedBall_subset_openCube hA (mem_closedBall_zero_iff.2 hz.le)
      have e : c + -(p - ρ) * ‖z‖ ^ 2 = 0 := by rw [hz, hc]; ring
      rw [e, zero_sub, neg_nonpos]
      exact (hUb z hzc).1)
    0 (Metric.mem_ball_self (half_pos hA))
  simp only [norm_zero] at hle
  linarith [(hUb 0 h0c).2]

theorem GrowMax_holds : GrowMax := by
  intro hW hP d _ hd A M p ρ hA hM Ω hΩ _ U hU hUb hUΩ qs hqm hqb hpde h0
  constructor
  · intro hpρ hqs
    rw [abs_of_neg (sub_neg.2 hpρ), neg_sub] at hM
    refine not_subcritical hW (by omega) hA hpρ hM hU hUb hUΩ (fun φ hφ hφc hφs => ?_) h0
    simpa [hqs] using hpde φ hφ hφc hφs
  · intro hρp hΩc
    rw [abs_of_pos (sub_pos.2 hρp)] at hM
    subst hΩc
    exact not_supercritical hW (hP hW) (by omega) hA hρp hM hU hUb hqm hqb hΩ hpde h0

end ArwPoint
