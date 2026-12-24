/-
Tests of the statements in the extreme cases.
-/
import DirectedSandpile.Statements

open MeasureTheory Filter Topology
open scoped ContDiff

namespace DirectedSandpile

open LatticeProb (Site unit)

/-- The hypotheses can be met: a constant background, in every dimension. -/
theorem hyp_const (d : ℕ) (c : ℤ) : Hyp (Measure.dirac (fun _ : Pt d => c)) c c where
  prob := inferInstance
  stationary z := by
    have h : Measurable (shift z : Config d → Config d) :=
      measurable_pi_iff.2 fun y => measurable_pi_apply (y + z)
    refine ⟨h, ?_⟩
    rw [Measure.map_dirac' h]
    rfl
  ergodic S hS _ := by
    rw [Measure.dirac_apply' _ hS]
    by_cases h : (fun _ : Pt d => c) ∈ S
    · exact Or.inr (by simp [h])
    · exact Or.inl (by simp [h])
  bounds := by
    have h : MeasurableSet {η : Config d | ∀ z, c ≤ η z ∧ η z ≤ c} := by
      have : {η : Config d | ∀ z, c ≤ η z ∧ η z ≤ c} = {fun _ => c} := by
        ext η
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
        exact forall_congr' fun z => by omega
      rw [this]
      exact measurableSet_singleton _
    rw [ae_dirac_iff h]
    exact fun _ => ⟨le_rfl, le_rfl⟩

/-- The version with the set of the text given implies the theorem. -/
theorem mainTheorem_of_sigma (H : MainTheoremSigma) : MainTheorem := by
  intro d hd P a b h hb
  obtain ⟨w, s, hw⟩ := H d hd P a b h hb
  exact ⟨SigmaBar P, w, s, hw⟩

/-- With no chips and a background at most `2d` nothing topples. -/
theorem layer_zero_chips {d : ℕ} (η : Config d) (hη : ∀ z, η z ≤ 2 * (d : ℤ)) (k : ℕ)
    (x : Site d) : layer η 0 k x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h0 : nbr (layer η 0 k) x = 0 := by simp [nbr, ih]
    have hc : chips 0 ((k : ℤ), x) = 0 := by simp [chips]
    simp only [layer, h0, hc, ih, add_zero]
    have := hη ((k : ℤ), x)
    exact Int.ediv_eq_zero_of_lt (le_max_left _ _) (max_lt (by omega) (by omega))

/-- One chip more than the threshold at the origin topples once, in every dimension. -/
theorem odo_origin (d : ℕ) : odo (fun _ : Pt d => 0) (2 * d + 1) 0 = 1 := by
  have h : (2 * (d : ℤ) + 1) ≠ 0 := by omega
  have h1 : max 0 (2 * (d : ℤ) + 1) = 2 * (d : ℤ) + 1 := by omega
  have hn : nbr (fun _ : Site d => (0 : ℤ)) 0 = 0 := by simp [nbr]
  have hl : layer (fun _ : Pt d => (0 : ℤ)) (2 * d + 1) 0 = fun _ => 0 := rfl
  have hc : chips (2 * d + 1) ((0 : ℤ), (0 : Site d)) = 2 * (d : ℤ) + 1 := by
    simp [chips, Prod.ext_iff]
  show layer (fun _ : Pt d => (0 : ℤ)) (2 * d + 1) (0 + 1) 0 = 1
  rw [layer, hl]
  simp only [Nat.cast_zero, hn, hc, zero_add, add_zero, h1]
  exact Int.ediv_self h

/-- The empty constraint set holds for no continuous function: `Σ̄ = ∅` cannot satisfy
(ii). -/
theorem not_inSet_empty {d : ℕ} {v : ℝ × Rd d → ℝ} (hv : ContinuousOn v (Half d)) :
    ¬ InSet (∅ : Set (SymMat d × ℝ)) (Half d) v := by
  intro H
  set z₀ : ℝ × Rd d := (2, 0)
  have hsub : Metric.closedBall z₀ 1 ⊆ Half d := by
    intro z hz
    have h1 : dist z.1 2 ≤ 1 :=
      le_trans (le_max_left _ _) (by rwa [Metric.mem_closedBall, Prod.dist_eq] at hz)
    rw [Real.dist_eq, abs_le] at h1
    show (0 : ℝ) < z.1
    linarith [h1.1]
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn (hv.mono hsub)
  have hC0 : 0 ≤ C :=
    le_trans (norm_nonneg _) (hC z₀ (Metric.mem_closedBall_self zero_le_one))
  -- the test function
  set K : ℝ := 2 * C + 1
  set φ : ℝ × Rd d → ℝ := fun z => -K * ((z.1 - 2) ^ 2 + ‖z.2‖ ^ 2)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.mul (((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd))
  obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z₀ 1).exists_isMinOn
    ⟨z₀, Metric.mem_closedBall_self zero_le_one⟩
    ((hv.mono hsub).sub hφ.continuous.continuousOn)
  have hφ0 : φ z₀ = 0 := by simp [φ, z₀]
  have hin : m ∈ Metric.ball z₀ 1 := by
    rw [Metric.mem_ball]
    refine lt_of_le_of_ne hm fun heq => ?_
    have h1 : v m - φ m ≤ v z₀ - φ z₀ := hmin (Metric.mem_closedBall_self zero_le_one)
    have h2 : φ m ≤ -K := by
      have h3 : 1 ≤ (m.1 - 2) ^ 2 + ‖m.2‖ ^ 2 := by
        rw [Prod.dist_eq] at heq
        simp only [z₀, dist_zero_right] at heq
        rcases max_choice (dist m.1 2) ‖m.2‖ with h | h <;> rw [h] at heq
        · rw [Real.dist_eq] at heq
          have : (m.1 - 2) ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
          nlinarith [sq_nonneg ‖m.2‖]
        · rw [heq]
          nlinarith [sq_nonneg (m.1 - 2)]
      have hK : 0 ≤ K := by positivity
      simp only [φ, neg_mul]
      exact neg_le_neg (le_mul_of_one_le_right hK h3)
    have h4 := hC m hm
    have h5 := hC z₀ (Metric.mem_closedBall_self zero_le_one)
    rw [Real.norm_eq_abs, abs_le] at h4 h5
    simp only [K] at h2
    linarith [h4.1, h5.2]
  have hloc : IsLocalMin (fun y => v y - φ y) m :=
    hmin.isLocalMin (mem_of_superset (Metric.isOpen_ball.mem_nhds hin)
      Metric.ball_subset_closedBall)
  exact H φ hφ.contDiffOn m (hsub (Metric.ball_subset_closedBall hin)) hloc

end DirectedSandpile
