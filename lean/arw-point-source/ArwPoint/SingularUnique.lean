/-
Uniqueness for the singular equation (Step 3, l.1158-1170): a solution is the radial profile. The
difference with the profile is bounded near the origin, and the maximum principle with one
removable point applies where the difference has a sign.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma measurable_off_zero {f : E d → ℝ} (hf : ContinuousOn f {0}ᶜ) : Measurable f :=
  measurable_of_continuousOn_compl_singleton 0 hf

/-- The Laplacian of a test function is continuous, with compact support in the support. -/
private lemma lap_support {φ : E d → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ) :
    Continuous (Laplacian.laplacian φ) ∧ HasCompactSupport (Laplacian.laplacian φ) ∧
      tsupport (Laplacian.laplacian φ) ⊆ tsupport φ := by
  have hsub : tsupport (Laplacian.laplacian φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => by_contra fun h => hx ?_) (isClosed_tsupport _)
    rw [notMem_tsupport_iff_eventuallyEq] at h
    rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  refine ⟨?_, h2.of_isClosed_subset (isClosed_tsupport _) hsub, hsub⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous (iteratedFDeriv ℝ 2 φ) :=
    h1.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E d) ℝ _).continuous.comp h

/-- A function integrable where a continuous compactly supported one lives has an integrable
product with it. -/
private lemma integrable_times {f g : E d → ℝ} {s : Set (E d)} (hf : IntegrableOn f s)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ s) :
    Integrable fun x => f x * g x := by
  have h : IntegrableOn (fun x => f x * g x) (tsupport g) :=
    (hf.mono_set hs).mul_continuousOn hg.continuousOn hc
  refine h.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private lemma source_integrable {u φ : E d → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : Measurable u)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable fun x => (if 0 < u x then ρ else 0) * φ x := by
  refine (hφ.integrable_of_hasCompactSupport hc).bdd_mul (c := ρ) ?_ ?_
  · exact (Measurable.ite (measurableSet_lt measurable_const hu) measurable_const
      measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    split
    · rw [Real.norm_of_nonneg hρ]
    · simpa using hρ

/-- The part of the maximum principle: `v` solves `Δv = h`, and `h ≥ 0` where `v > 0`. -/
private lemma nonpos_of_source (hmax : PuncturedMaxC) (hd : 2 ≤ d) {v h : E d → ℝ}
    (hv : ContinuousOn v {0}ᶜ) (hbound : ∃ B : ℝ, ∀ x ≠ 0, v x ≤ B)
    (C : Set (E d)) (hC : Bornology.IsBounded C) (hpos : ∀ x ≠ 0, 0 < v x → x ∈ C)
    (heq : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ C →
      ∫ x, v x * Laplacian.laplacian φ x = ∫ x, h x * φ x)
    (hh : ∀ x ≠ 0, 0 < v x → 0 ≤ h x) : ∀ x ≠ 0, v x ≤ 0 := by
  set O : Set (E d) := {0}ᶜ ∩ v ⁻¹' Set.Ioi 0 with hO
  have hOopen : IsOpen O := hv.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have hOC : O ⊆ C := fun x hx => hpos x hx.1 hx.2
  have key : ∀ x ∈ O, x ≠ 0 → v x ≤ 0 := by
    refine hmax d hd O hOopen (hC.subset hOC) v (hv.mono fun x hx => hx.2) ?_ ?_ ?_
    · obtain ⟨B, hB⟩ := hbound
      exact ⟨B, fun x _ hx => hB x hx⟩
    · intro φ h1 h2 h3 h4
      rw [heq φ h1 h2 (h3.trans (Set.sdiff_subset.trans hOC))]
      refine integral_nonneg fun x => ?_
      by_cases hx : x ∈ tsupport φ
      · have hxO := (h3 hx).1
        exact mul_nonneg (hh x hxO.1 hxO.2) (h4 x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · intro x hx hx0
      rw [hOopen.frontier_eq] at hx
      exact not_lt.1 fun hlt => hx.2 ⟨hx0, hlt⟩
  intro x hx
  by_contra hlt
  exact hlt (key x ⟨hx, lt_of_not_ge hlt⟩ hx)

theorem SingularUnique_holds : SingularUnique := by
  intro hprof hnear hmax d _ hd ρ hρ K hK U hUc hU0 hUout hUint hUeq
  obtain ⟨hFloc, hFc, hFout, _, hF0, hFeq⟩ := hprof d hd ρ hρ
  set F := profile d ρ with hF
  have hrad : 0 ≤ critRad d ρ :=
    Real.rpow_nonneg (mul_nonneg ENNReal.toReal_nonneg hρ.le) _
  have hUm := measurable_off_zero hUc
  have hFm := measurable_off_zero hFc
  set w : E d → ℝ := fun x => U x - F x with hw
  set h : E d → ℝ := fun x =>
    2 * d * ((if 0 < U x then ρ else 0) - (if 0 < F x then ρ else 0)) with hh
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcube : ∀ x : E d, ‖x‖ < K → x ∈ openCube d K := fun x hx i => by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    exact this.trans_lt hx
  -- the equation for the difference
  have heq : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube d K →
      ∫ x, w x * Laplacian.laplacian φ x = ∫ x, h x * φ x := by
    intro φ h1 h2 h3
    obtain ⟨hLc, hLs, hLsub⟩ := lap_support h1 h2
    have iU : Integrable fun x => U x * Laplacian.laplacian φ x :=
      integrable_times hUint hLc hLs (hLsub.trans h3)
    have iF : Integrable fun x => F x * Laplacian.laplacian φ x :=
      integrable_times (hFloc.integrableOn_isCompact hLs) hLc hLs subset_rfl
    have iu := source_integrable hρ.le hUm h1.continuous h2
    have iff := source_integrable hρ.le hFm h1.continuous h2
    have e1 := hUeq φ ⟨h1, h2, h3⟩
    have e2 := hFeq φ h1 h2
    have l : ∫ x, w x * Laplacian.laplacian φ x
        = (∫ x, U x * Laplacian.laplacian φ x) - ∫ x, F x * Laplacian.laplacian φ x := by
      rw [← integral_sub iU iF]
      simp only [hw, sub_mul]
    have r : ∫ x, h x * φ x = 2 * d * ((∫ x, (if 0 < U x then ρ else 0) * φ x)
        - ∫ x, (if 0 < F x then ρ else 0) * φ x) := by
      rw [← integral_sub iu iff, ← integral_const_mul]
      simp only [hh, mul_sub, sub_mul, mul_assoc]
    rw [l, r]
    have e3 := congrArg (fun t => 2 * (d : ℝ) * t) (congrArg₂ (· - ·) e1 e2)
    have c : 2 * (d : ℝ) * (1 / (2 * d)) = 1 := by field_simp
    linear_combination (-1 : ℝ) * e3 -
      ((∫ x, U x * Laplacian.laplacian φ x) - ∫ x, F x * Laplacian.laplacian φ x) * c
  have hwc : ContinuousOn w {0}ᶜ := hUc.sub hFc
  -- bounded near the origin
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hball : Metric.ball (0 : E d) 1 ⊆ openCube d K := fun x hx =>
    hcube x ((mem_ball_zero_iff.1 hx).trans_le hK1)
  have hhm : Measurable h :=
    ((Measurable.ite (measurableSet_lt measurable_const hUm) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_lt measurable_const hFm)
      measurable_const measurable_const)).const_mul _
  have hhb : ∀ x, |h x| ≤ 2 * d * ρ := fun x => by
    rw [hh]
    simp only [abs_mul, Nat.abs_cast, Nat.abs_ofNat]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (by positivity)
    constructor <;> split <;> split <;> linarith
  obtain ⟨B1, hB1⟩ := hnear d (by omega) w h 1 one_pos
    ((hUint.mono_set hball).sub
      ((hFloc.integrableOn_isCompact (isCompact_closedBall (0 : E d) 1)).mono_set
        Metric.ball_subset_closedBall))
    (hwc.mono fun x hx => hx.2) hhm ⟨_, hhb⟩
    (fun φ h1 h2 h3 => heq φ h1 h2 (h3.trans hball))
  -- the difference is bounded off the origin
  have hcb : Bornology.IsBounded (openCube d K) := by
    refine (Metric.isBounded_closedBall (x := (0 : E d))
      (r := Real.sqrt (d * (K : ℝ) ^ 2))).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i).le 2
  have hbounded : ∃ B : ℝ, ∀ x ≠ 0, |w x| ≤ B := by
    obtain ⟨S, hS⟩ := hcb.subset_closedBall (0 : E d)
    set S' := max S (critRad d ρ) with hS'
    have hL : IsCompact (Metric.closedBall (0 : E d) S' \ Metric.ball 0 (1 / 2)) :=
      (isCompact_closedBall _ _).diff Metric.isOpen_ball
    obtain ⟨B2, hB2⟩ := hL.exists_bound_of_continuousOn (hwc.mono fun x hx h0 => by
      rw [Set.mem_singleton_iff] at h0
      exact hx.2 (h0 ▸ Metric.mem_ball_self (by norm_num)))
    refine ⟨max (max B1 B2) 0, fun x hx => ?_⟩
    by_cases h1 : x ∈ Metric.ball (0 : E d) (1 / 2)
    · exact (hB1 x h1 hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    by_cases h2 : x ∈ Metric.closedBall (0 : E d) S'
    · have := hB2 x ⟨h2, h1⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    have hfar : S' < ‖x‖ := by simpa using h2
    have e1 : U x = 0 := hUout x hx fun hc =>
      h2 (Metric.closedBall_subset_closedBall (le_max_left _ _) (hS hc))
    have e2 : F x = 0 := hFout x hx ((le_max_right _ _).trans hfar.le)
    simp [hw, e1, e2]
  obtain ⟨B, hB⟩ := hbounded
  -- the maximum principle on both sides
  have up : ∀ x ≠ 0, w x ≤ 0 := by
    refine nonpos_of_source hmax hd hwc ⟨B, fun x hx => (le_abs_self _).trans (hB x hx)⟩
      (openCube d K) hcb (fun x hx hlt => ?_) heq (fun x hx hlt => ?_)
    · by_contra hout
      have := hF0 x hx
      rw [hw] at hlt
      simp only [hUout x hx hout] at hlt
      linarith
    · have hFx := hF0 x hx
      rw [hw] at hlt
      have hUx : 0 < U x := by
        simp only at hlt
        linarith
      rw [hh]
      refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      simp only [ite_eq_left hUx]
      split
      · exact le_rfl
      · exact hρ.le
  have down : ∀ x ≠ 0, -w x ≤ 0 := by
    have hcrit : critRad d ρ ≤ K := by linarith
    refine nonpos_of_source (h := fun x => -h x) hmax hd hwc.neg
      ⟨B, fun x hx => (neg_le_abs _).trans (hB x hx)⟩
      (Metric.ball 0 (critRad d ρ)) Metric.isBounded_ball (fun x hx hlt => ?_)
      (fun φ h1 h2 h3 => ?_) (fun x hx hlt => ?_)
    · by_contra hout
      have := hFout x hx (not_lt.1 (mt mem_ball_zero_iff.2 hout))
      have := hU0 x hx
      simp only [hw] at hlt
      linarith
    · have h4 : tsupport φ ⊆ openCube d K := fun x hx =>
        hcube x ((mem_ball_zero_iff.1 (h3 hx)).trans_le hcrit)
      simp only [neg_mul, integral_neg, heq φ h1 h2 h4]
    · have hUx := hU0 x hx
      have hFx : 0 < F x := by
        simp only [hw] at hlt
        linarith
      simp only [hh, ite_eq_left hFx, neg_nonneg]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ?_)
      split
      · exact le_rfl
      · exact hρ.le
  intro x hx
  have h1 := up x hx
  have h2 := down x hx
  simp only [hw] at h1 h2
  linarith

end ArwPoint
