/-
What the column and the row of line 132 have in common: an operator on a Banach space whose `h`-th
power is near the rank one operator `W ν` has an eigenvector near `W`, with eigenvalue near `b`
if `ν M` is near `b ν`. The eigenvector of `M ^ h` is the fixed point of
`V = W + (M ^ h - W ν) V / ν V`; it is an eigenvector of `M` since the eigenspace is a line.
-/
import Mathlib

namespace ArwLongrange
namespace StageB

theorem eigen_of_rank (K : ℝ) (hK : 1 ≤ K) (h : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ 4 * K * ε₀ ≤ 1 / 2 ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (M : E →L[ℝ] E) (ν : E →L[ℝ] ℝ) (W : E) (b ε : ℝ),
        ‖ν‖ ≤ K → ‖W‖ ≤ K → 0 ≤ ε → ε ≤ ε₀ → |b - 1| ≤ ε₀ →
        ‖M ^ h - ν.smulRight W‖ ≤ ε → (∀ f, |ν (M f) - b * ν f| ≤ ε * ‖f‖) → |ν W - b ^ h| ≤ ε →
          ∃ (V : E) (γ μ : ℝ), 1 / 2 ≤ μ ∧ ν V = μ ∧ (M ^ h) V = μ • V ∧ M V = γ • V ∧
            ‖V - W‖ ≤ 4 * K * ε ∧ |γ - b| ≤ 4 * K * ε := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hcont : ContinuousAt (fun x : ℝ => x ^ h) 1 := (continuous_pow h).continuousAt
  obtain ⟨η, hη, hpow⟩ := Metric.continuousAt_iff.1 hcont (1 / 8) (by norm_num)
  set ε₀ : ℝ := min (η / 2) (1 / (32 * K ^ 2)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
  have h32 : ε₀ * (32 * K ^ 2) ≤ 1 := by
    have := min_le_right (η / 2) (1 / (32 * K ^ 2))
    rwa [← hε₀, le_div_iff₀ (by positivity)] at this
  have h4K : 4 * K * ε₀ ≤ 1 / 2 := by
    have : ε₀ * K ≤ ε₀ * K ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hK two_ne_zero) hε₀0.le
    linarith
  refine ⟨ε₀, hε₀0, h4K, ?_⟩
  intro E _ _ _ M ν W b ε hν hW hε0 hε hb hrank hνM hνW
  set R : E →L[ℝ] E := M ^ h - ν.smulRight W with hR
  have hMR : ∀ x, (M ^ h) x = R x + ν x • W := by
    intro x
    simp [hR]
  have hRx : ∀ x, ‖R x‖ ≤ ε * ‖x‖ := fun x => R.le_of_opNorm_le hrank x
  have hε32 : ε * (32 * K ^ 2) ≤ 1 := le_trans (by gcongr) h32
  have hεK : ε * K ≤ ε * K ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hK two_ne_zero) hε0
  have hε1 : ε * 1 ≤ ε * K ^ 2 := mul_le_mul_of_nonneg_left hK2 hε0
  have hνW1 : |ν W - 1| ≤ 1 / 4 := by
    have h1 : |b ^ h - 1| ≤ 1 / 8 := by
      have : dist b 1 < η := by
        rw [Real.dist_eq]
        have := min_le_left (η / 2) (1 / (32 * K ^ 2))
        rw [← hε₀] at this
        linarith
      have := hpow this
      rw [Real.dist_eq, one_pow] at this
      exact this.le
    have h2 := abs_sub_le (ν W) (b ^ h) 1
    linarith
  set S : Set E := Metric.closedBall W (1 / (4 * K)) with hS
  have hmem : ∀ x ∈ S, ‖x - W‖ ≤ 1 / (4 * K) := by
    intro x hx
    rwa [hS, Metric.mem_closedBall, dist_eq_norm] at hx
  have hKr : K * (1 / (4 * K)) = 1 / 4 := by field_simp
  have hr1 : 1 / (4 * K) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbound : ∀ x ∈ S, 1 / 2 ≤ ν x ∧ ‖x‖ ≤ 2 * K := by
    intro x hx
    have h1 := hmem x hx
    have h2 : |ν x - ν W| ≤ 1 / 4 := by
      rw [← map_sub, ← Real.norm_eq_abs, ← hKr]
      exact (ν.le_of_opNorm_le hν _).trans (mul_le_mul_of_nonneg_left h1 hK0.le)
    refine ⟨?_, ?_⟩
    · have := (abs_le.1 h2).1
      have := (abs_le.1 hνW1).1
      linarith
    · have := norm_le_norm_add_norm_sub' x W
      linarith
  set Φ : E → E := fun x => W + (ν x)⁻¹ • R x with hΦ
  have hΦW : ∀ x ∈ S, ‖Φ x - W‖ ≤ 4 * K * ε := by
    intro x hx
    obtain ⟨h1, h2⟩ := hbound x hx
    have h3 : |(ν x)⁻¹| ≤ 2 := by
      rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
      norm_num at this ⊢
      linarith
    have h4 : ‖R x‖ ≤ ε * (2 * K) := (hRx x).trans (mul_le_mul_of_nonneg_left h2 hε0)
    simp only [hΦ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |(ν x)⁻¹| * ‖R x‖ ≤ 2 * (ε * (2 * K)) :=
          mul_le_mul h3 h4 (norm_nonneg _) (by norm_num)
      _ = 4 * K * ε := by ring
  have hsmall : 4 * K * ε ≤ 1 / (4 * K) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ ε * K ^ 2 := mul_nonneg hε0 (sq_nonneg K)
    linarith
  have hmaps : Set.MapsTo Φ S S := by
    intro x hx
    rw [hS, Metric.mem_closedBall, dist_eq_norm]
    exact (hΦW x hx).trans hsmall
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    change dist (Φ x) (Φ y) ≤ ((1 / 2 : NNReal) : ℝ) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    obtain ⟨hx1, _⟩ := hbound x hx
    obtain ⟨hy1, hy2⟩ := hbound y hy
    have hx0 : 0 < ν x := by linarith
    have hy0 : 0 < ν y := by linarith
    have e : Φ x - Φ y = (ν x)⁻¹ • R (x - y) + ((ν x)⁻¹ - (ν y)⁻¹) • R y := by
      simp only [hΦ, map_sub, smul_sub, sub_smul]
      abel
    have hix : |(ν x)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.2 hx0)]
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hx1
      norm_num at this ⊢
      linarith
    have hdiff : |(ν x)⁻¹ - (ν y)⁻¹| ≤ 4 * (K * ‖x - y‖) := by
      have h1 : |ν y - ν x| ≤ K * ‖x - y‖ := by
        rw [abs_sub_comm, ← map_sub, ← Real.norm_eq_abs]
        exact ν.le_of_opNorm_le hν _
      have h2 : 1 / 4 ≤ ν x * ν y := by
        have := mul_le_mul hx1 hy1 (by norm_num) hx0.le
        linarith
      rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0),
        div_le_iff₀ (mul_pos hx0 hy0)]
      refine h1.trans ?_
      have h3 : (0 : ℝ) ≤ 4 * (K * ‖x - y‖) := by positivity
      have := mul_le_mul_of_nonneg_left h2 h3
      linarith
    have hRy : ‖R y‖ ≤ ε * (2 * K) := (hRx y).trans (mul_le_mul_of_nonneg_left hy2 hε0)
    have hcoef : 2 * ε + 8 * (ε * K ^ 2) ≤ 1 / 2 := by linarith
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 : |(ν x)⁻¹| * ‖R (x - y)‖ ≤ 2 * (ε * ‖x - y‖) :=
      mul_le_mul hix (hRx _) (norm_nonneg _) (by norm_num)
    have t2 : |(ν x)⁻¹ - (ν y)⁻¹| * ‖R y‖ ≤ 4 * (K * ‖x - y‖) * (ε * (2 * K)) :=
      mul_le_mul hdiff hRy (norm_nonneg _) (by positivity)
    have t3 := mul_le_mul_of_nonneg_right hcoef (norm_nonneg (x - y))
    have : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hWS : W ∈ S := Metric.mem_closedBall_self (by positivity)
  obtain ⟨V, hVS, hfix, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
    hmaps hWS (edist_ne_top _ _)
  obtain ⟨hμ, hVn⟩ := hbound V hVS
  set μ := ν V with hμd
  have hμ0 : 0 < μ := by linarith
  have hfix' : W + μ⁻¹ • R V = V := hfix
  have hMV : (M ^ h) V = μ • V := by
    conv_rhs => rw [← hfix']
    rw [hMR, smul_add, smul_inv_smul₀ hμ0.ne', ← hμd, add_comm]
  have hline : ∀ U, (M ^ h) U = μ • U → U = (ν U / μ) • V := by
    intro U hU
    set Z := U - (ν U / μ) • V with hZ
    have hνZ : ν Z = 0 := by
      rw [hZ, map_sub, map_smul, ← hμd, smul_eq_mul, div_mul_cancel₀ _ hμ0.ne', sub_self]
    have hMZ : (M ^ h) Z = μ • Z := by
      rw [hZ, map_sub, map_smul, hU, hMV, smul_sub, smul_comm]
    have h1 : R Z = μ • Z := by
      rw [← hMZ, hMR, hνZ, zero_smul, add_zero]
    have h2 : μ * ‖Z‖ ≤ ε * ‖Z‖ := by
      have := hRx Z
      rwa [h1, norm_smul, Real.norm_of_nonneg hμ0.le] at this
    have h3 : ε < μ := by linarith
    have h4 : ‖Z‖ = 0 := by
      by_contra h5
      have := mul_lt_mul_of_pos_right h3 (lt_of_le_of_ne (norm_nonneg Z) (Ne.symm h5))
      linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hcomm : (M ^ h) (M V) = μ • M V := by
    have : (M ^ h) (M V) = M ((M ^ h) V) := by
      change (M ^ h * M) V = (M * M ^ h) V
      rw [← pow_succ, ← pow_succ']
    rw [this, hMV, map_smul]
  have hMV1 : M V = (ν (M V) / μ) • V := hline _ hcomm
  refine ⟨V, ν (M V) / μ, μ, hμ, rfl, hMV, hMV1, ?_, ?_⟩
  · have := hΦW V hVS
    rwa [show Φ V = V from hfix] at this
  · have h1 := hνM V
    rw [← hμd] at h1
    have e : ν (M V) / μ - b = (ν (M V) - b * μ) / μ := by field_simp
    rw [e, abs_div, abs_of_pos hμ0, div_le_iff₀ hμ0]
    refine h1.trans ?_
    have h2 : ε * ‖V‖ ≤ ε * (2 * K) := mul_le_mul_of_nonneg_left hVn hε0
    have h3 : 4 * K * ε * (1 / 2) ≤ 4 * K * ε * μ :=
      mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith

end StageB
end ArwLongrange
