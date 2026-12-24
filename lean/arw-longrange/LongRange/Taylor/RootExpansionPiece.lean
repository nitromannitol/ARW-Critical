/-
Line 330: the critical density at depth `h` has an expansion in powers of `α` to every order.
The approximant `Ã` of `A_h` has an analytic zero near `s`, the critical density is within
`C ε ^ q` of it, and two expansions of one function have the same coefficients.
-/
import LongRange.StageBTaylor
import LongRange.WalkMassPiece
import LongRange.Tree.BranchReal
import LongRange.Tree.OperatorPiece
import LongRange.Tree.SystemPiece

open MeasureTheory ArwMonotonicity Filter
open scoped Topology

namespace ArwLongrange
namespace StageB

namespace RootExpansion

/-! ## Uniqueness of expansions -/

/-- A polynomial of degree below `n` which is `O(α ^ n)` at `0+` is zero. -/
private lemma coeff_zero : ∀ (n : ℕ) (a : ℕ → ℝ),
    (∃ C α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
      |∑ k ∈ Finset.range n, a k * α ^ k| ≤ C * α ^ n) → ∀ k < n, a k = 0 := by
  intro n
  induction n with
  | zero => intro a _ k hk; omega
  | succ n ih =>
    rintro a ⟨C, α₀, hα₀, hC⟩
    have hsplit : ∀ α : ℝ, ∑ k ∈ Finset.range (n + 1), a k * α ^ k
        = α * (∑ k ∈ Finset.range n, a (k + 1) * α ^ k) + a 0 := by
      intro α
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    have h0 : a 0 = 0 := by
      have h1 : Tendsto (fun α : ℝ => ∑ k ∈ Finset.range (n + 1), a k * α ^ k) (𝓝[>] 0)
          (𝓝 (a 0)) := by
        have hc : Continuous fun α : ℝ => ∑ k ∈ Finset.range (n + 1), a k * α ^ k := by
          fun_prop
        have h := hc.tendsto 0
        rw [hsplit 0, zero_mul, zero_add] at h
        exact h.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun α : ℝ => ∑ k ∈ Finset.range (n + 1), a k * α ^ k) (𝓝[>] 0)
          (𝓝 0) := by
        have hb : Tendsto (fun α : ℝ => C * α ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous fun α : ℝ => C * α ^ (n + 1) := by fun_prop
          have h := hc.tendsto 0
          rw [zero_pow (Nat.succ_ne_zero n), mul_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hb
        filter_upwards [Ioc_mem_nhdsGT hα₀] with α hα
        exact hC α hα
      exact tendsto_nhds_unique h1 h2
    have hrec : ∀ k < n, a (k + 1) = 0 := by
      refine ih (fun k => a (k + 1)) ⟨C, α₀, hα₀, fun α hα => ?_⟩
      have h := hC α hα
      rw [hsplit α, h0, add_zero, abs_mul, abs_of_pos hα.1, pow_succ'] at h
      have h' : α * |∑ k ∈ Finset.range n, a (k + 1) * α ^ k| ≤ α * (C * α ^ n) :=
        h.trans_eq (by ring)
      exact le_of_mul_le_mul_left h' hα.1
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact hrec k (by omega)

/-- `f` is within `C α ^ q` of the polynomial with coefficients `c` below degree `q`. -/
private def Expands (f : ℝ → ℝ) (c : ℕ → ℝ) (q : ℕ) : Prop :=
  ∃ α₀ C : ℝ, 0 < α₀ ∧ 0 < C ∧ ∀ α ∈ Set.Ioc (0 : ℝ) α₀,
    |f α - ∑ k ∈ Finset.range q, c k * α ^ k| ≤ C * α ^ q

private lemma coeff_agree {f : ℝ → ℝ} {c c' : ℕ → ℝ} {q q' : ℕ} (hq : q ≤ q')
    (h : Expands f c q) (h' : Expands f c' q') : ∀ k < q, c k = c' k := by
  obtain ⟨α₀, C, hα₀, -, H⟩ := h
  obtain ⟨α₁, C', hα₁, hC', H'⟩ := h'
  have key : ∀ k < q, c k - c' k = 0 := by
    refine coeff_zero q (fun k => c k - c' k)
      ⟨C + C' + ∑ k ∈ Finset.Ico q q', |c' k|, min α₀ (min α₁ 1),
        lt_min hα₀ (lt_min hα₁ one_pos), fun α hα => ?_⟩
    have hα0 : 0 < α := hα.1
    have hαa : α ≤ α₀ := hα.2.trans (min_le_left _ _)
    have hαb : α ≤ α₁ := hα.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hα1 : α ≤ 1 := hα.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 := H α ⟨hα0, hαa⟩
    have h2 : |f α - ∑ k ∈ Finset.range q', c' k * α ^ k| ≤ C' * α ^ q :=
      (H' α ⟨hα0, hαb⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hα0.le hα1 hq) hC'.le)
    have h3 : |∑ k ∈ Finset.Ico q q', c' k * α ^ k|
        ≤ (∑ k ∈ Finset.Ico q q', |c' k|) * α ^ q := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hα0.le k)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hα0.le hα1 (Finset.mem_Ico.1 hk).1) (abs_nonneg _)
    have hsum : ∑ k ∈ Finset.range q, (c k - c' k) * α ^ k
        = (f α - ∑ k ∈ Finset.range q', c' k * α ^ k)
          - (f α - ∑ k ∈ Finset.range q, c k * α ^ k)
          + ∑ k ∈ Finset.Ico q q', c' k * α ^ k := by
      rw [← Finset.sum_range_add_sum_Ico (fun k => c' k * α ^ k) hq]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hsum]
    refine (abs_add_le _ _).trans ?_
    have h4 := abs_sub (f α - ∑ k ∈ Finset.range q', c' k * α ^ k)
      (f α - ∑ k ∈ Finset.range q, c k * α ^ k)
    linarith
  exact fun k hk => sub_eq_zero.1 (key k hk)

/-! ## The analytic zero -/

/-- A function which is `s - r` on `α = 0` near `s` has an analytic zero `z α` near `s`, and near
`(s, 0)` the distance to that zero is at most twice the value of the function. -/
private lemma analytic_zero {At : ℂ × ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hAt : AnalyticAt ℂ At (s, 0)) (h0 : ∀ r : ℂ, ‖r - s‖ < ρ → At (r, 0) = s - r) :
    ∃ z : ℂ → ℂ, AnalyticAt ℂ z 0 ∧ z 0 = s ∧ ∃ η : ℝ, 0 < η ∧
      ∀ r w : ℂ, ‖r - s‖ < η → ‖w‖ < η →
        At (z w, w) = 0 ∧ ‖r - z w‖ ≤ 2 * ‖At (r, w)‖ := by
  set x₀ : ℂ × ℂ := (s, 0) with hx₀
  set L := fderiv ℂ At x₀ with hL
  have hLd : HasFDerivAt At L x₀ := hAt.differentiableAt.hasFDerivAt
  -- the derivative in `r` is `-1`
  have hL1 : L (1, 0) = -1 := by
    have h1 : HasDerivAt (fun r : ℂ => At (r, 0)) (L (1, 0)) s := by
      have hi : HasDerivAt (fun r : ℂ => ((r, 0) : ℂ × ℂ)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
      exact hLd.comp_hasDerivAt s hi
    have h2 : HasDerivAt (fun r : ℂ => At (r, 0)) (-1) s := by
      refine ((hasDerivAt_id s).const_sub s).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds s hρ] with r hr
      exact h0 r (by rwa [Metric.mem_ball, dist_eq_norm] at hr)
    exact h1.unique h2
  have hLr : ∀ u : ℂ, L (u, 0) = -u := by
    intro u
    have : ((u, 0) : ℂ × ℂ) = u • (1, 0) := by simp
    rw [this, map_smul, hL1, smul_eq_mul, mul_neg_one]
  set b : ℂ := L (0, 1) with hb
  have hLv : ∀ v : ℂ × ℂ, L v = b * v.2 - v.1 := by
    intro v
    have : v = (v.1, 0) + v.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, hLr, ← hb, smul_eq_mul]
    ring
  set g : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
    (b • ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℂ ℂ ℂ) with hg
  have hgg : Function.LeftInverse g g := by
    intro v; simp [hg]
  set e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.equivOfInverse g g hgg hgg with he
  set F : ℂ × ℂ → ℂ × ℂ := fun p => (At p, p.2) with hF
  have hFa : AnalyticAt ℂ F x₀ := hAt.prod analyticAt_snd
  have hFd : HasFDerivAt F (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) x₀ := by
    have h1 := hLd.prodMk (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := x₀))
    have h2 : L.prod (ContinuousLinearMap.snd ℂ ℂ ℂ) = (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) := by
      refine ContinuousLinearMap.ext fun v => ?_
      refine Prod.ext ?_ rfl
      show L v = b * v.2 - v.1
      exact hLv v
    rwa [h2] at h1
  have hFs : HasStrictFDerivAt F (e : ℂ × ℂ →L[ℂ] ℂ × ℂ) x₀ := by
    have h := hFa.hasStrictFDerivAt
    rwa [hFd.fderiv] at h
  set Φ := hFs.toOpenPartialHomeomorph F with hΦ
  have hsrc : x₀ ∈ Φ.source := hFs.mem_toOpenPartialHomeomorph_source
  have hF0 : F x₀ = (0, 0) := by
    have : At x₀ = 0 := by
      rw [hx₀, h0 s (by simpa using hρ), sub_self]
    show (At x₀, (0 : ℂ)) = (0, 0)
    rw [this]
  have hsym : AnalyticAt ℂ Φ.symm (0, 0) := by
    have h := Φ.analyticAt_symm' (i := e) hsrc hFa hFd.fderiv
    change AnalyticAt ℂ Φ.symm (F x₀) at h
    rwa [hF0] at h
  have htgt : ((0, 0) : ℂ × ℂ) ∈ Φ.target := by
    have h := Φ.map_source hsrc
    change F x₀ ∈ Φ.target at h
    rwa [hF0] at h
  have hsym0 : Φ.symm (0, 0) = x₀ := by
    have h := Φ.left_inv hsrc
    change Φ.symm (F x₀) = x₀ at h
    rwa [hF0] at h
  set ψ : ℂ → ℂ × ℂ := fun w => Φ.symm (0, w) with hψ
  have hψa : AnalyticAt ℂ ψ 0 :=
    AnalyticAt.comp (g := Φ.symm) (f := fun w : ℂ => ((0, w) : ℂ × ℂ)) hsym
      (analyticAt_const.prod analyticAt_id)
  have hψ0 : ψ 0 = x₀ := hsym0
  have hzero : ∀ᶠ w : ℂ in 𝓝 0, F (ψ w) = (0, w) := by
    have hc : Tendsto (fun w : ℂ => ((0, w) : ℂ × ℂ)) (𝓝 0) (𝓝 (0, 0)) :=
      (Continuous.prodMk_right (0 : ℂ)).tendsto 0
    filter_upwards [hc (Φ.open_target.mem_nhds htgt)] with w hw
    exact Φ.right_inv hw
  -- strict differentiability: the function moves at least half as fast as `r`
  have hstr : HasStrictFDerivAt At L x₀ := by
    have h := hAt.hasStrictFDerivAt
    rwa [← hL] at h
  obtain ⟨η₁, hη₁, H1⟩ := Metric.eventually_nhds_iff.1
    (hstr.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2))
  have hnear : ∀ᶠ w : ℂ in 𝓝 0, dist (ψ w) x₀ < η₁ := by
    have h := hψa.continuousAt.tendsto
    rw [hψ0] at h
    exact h (Metric.ball_mem_nhds x₀ hη₁)
  obtain ⟨η₂, hη₂, H2⟩ := Metric.eventually_nhds_iff.1 (hzero.and hnear)
  refine ⟨fun w => (ψ w).1, analyticAt_fst.comp hψa, by simp only [hψ0, hx₀],
    min η₁ η₂, lt_min hη₁ hη₂, fun r w hr hw => ?_⟩
  obtain ⟨hFw, hdw⟩ := H2 (y := w) (by
    rw [dist_zero_right]; exact hw.trans_le (min_le_right _ _))
  have hw2 : (ψ w).2 = w := congrArg Prod.snd hFw
  have hψw : ψ w = ((ψ w).1, w) := Prod.ext rfl hw2
  have hAz : At ((ψ w).1, w) = 0 := by
    rw [← hψw]; exact congrArg Prod.fst hFw
  refine ⟨hAz, ?_⟩
  have hy : dist ((r, w) : ℂ × ℂ) x₀ < η₁ := by
    rw [hx₀, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
    exact ⟨hr.trans_le (min_le_left _ _), hw.trans_le (min_le_left _ _)⟩
  have hz : dist (((ψ w).1, w) : ℂ × ℂ) x₀ < η₁ := by rwa [← hψw]
  have h := H1 (y := ((r, w), ((ψ w).1, w))) (by
    rw [Prod.dist_eq]; exact max_lt hy hz)
  have hd : (r, w) - ((ψ w).1, w) = (r - (ψ w).1, (0 : ℂ)) := by simp
  simp only [hd, hAz, sub_zero, hLr, sub_neg_eq_add] at h
  have hn : ‖((r - (ψ w).1, 0) : ℂ × ℂ)‖ = ‖r - (ψ w).1‖ := by
    simp [Prod.norm_def]
  rw [hn] at h
  have htri := norm_sub_le (At (r, w) + (r - (ψ w).1)) (At (r, w))
  rw [add_sub_cancel_left] at htri
  linarith

/-- The real parts of the Taylor coefficients expand a real function close to an analytic one. -/
private lemma expands_of_near {f : ℝ → ℝ} {z : ℂ → ℂ} (hz : AnalyticAt ℂ z 0) {q : ℕ}
    {α₀ C : ℝ} (hα₀ : 0 < α₀) (hC : 0 < C)
    (h : ∀ α ∈ Set.Ioc (0 : ℝ) α₀, ‖(f α : ℂ) - z α‖ ≤ C * α ^ q) :
    ∃ c : ℕ → ℝ, Expands f c q := by
  obtain ⟨p, hp⟩ := hz
  refine ⟨fun k => (p.coeff k).re, ?_⟩
  obtain ⟨c, hc, hb⟩ := (hp.isBigO_sub_partialSum_pow q).exists_pos
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 hb.bound
  refine ⟨min α₀ (η / 2), C + c, lt_min hα₀ (half_pos hη), add_pos hC hc, fun α hα => ?_⟩
  have hα0 : 0 < α := hα.1
  have hn : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_of_nonneg hα0.le]
  have h1 := h α ⟨hα0, hα.2.trans (min_le_left _ _)⟩
  have h2 := H (y := (α : ℂ)) (by
    rw [dist_zero_right, hn]
    exact (hα.2.trans (min_le_right _ _)).trans_lt (half_lt_self hη))
  rw [zero_add, hn, Real.norm_of_nonneg (pow_nonneg hα0.le q)] at h2
  have hsum : (p.partialSum q (α : ℂ)).re
      = ∑ k ∈ Finset.range q, (p.coeff k).re * α ^ k := by
    unfold FormalMultilinearSeries.partialSum
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      mul_comm]
  have h3 : ‖(f α : ℂ) - p.partialSum q (α : ℂ)‖ ≤ (C + c) * α ^ q := by
    have := norm_sub_le_norm_sub_add_norm_sub (f α : ℂ) (z α) (p.partialSum q (α : ℂ))
    linarith
  rw [← hsum]
  have h4 := Complex.abs_re_le_norm ((f α : ℂ) - p.partialSum q (α : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at h4
  exact h4.trans h3

end RootExpansion

open RootExpansion in
/-- **E4. The critical density at depth `h` has an expansion in powers of `α` to every order.** -/
theorem RootExpansionPiece_holds : RootExpansionPiece := by
  intro hApprox hCrit _ d hd lam hlam h hh
  set f : ℝ → ℝ := fun α => rCrit d lam α h with hf
  have hq : ∀ q : ℕ, ∃ c : ℕ → ℝ, 1 ≤ q → Expands f c q := by
    intro q
    by_cases hq1 : 1 ≤ q
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hq1⟩
    obtain ⟨ρ, αA, CA, hρ, hαA, -, hCA, At, hAn, hA0, hAb⟩ := hApprox d hd lam hlam h q hh hq1
    obtain ⟨αc, Cc, hαc, hCc, Hc⟩ := hCrit d hd lam hlam h hh
    obtain ⟨-, c₁, C₁, hc₁, hcC, Hw⟩ := WalkMassPiece_holds d hd
    have hC₁ : 0 < C₁ := hc₁.trans_le hcC
    obtain ⟨δ₀, ρb, hδ₀, hρb, Hb⟩ :=
      branchA_ofReal OperatorPiece_holds SystemPiece_holds h hh lam hlam
    obtain ⟨z, hza, -, η, hη, Hz⟩ := analytic_zero hρ
      (hAn _ (Metric.mem_ball_self hρ)) hA0
    set m : ℝ := min (min ρ ρb) η with hm
    have hm0 : 0 < m := lt_min (lt_min hρ hρb) hη
    set α₁ : ℝ := min (min (min αc αA) (1 / 4))
      (min (min (δ₀ / C₁) (m / (2 * (Cc * C₁)))) (η / 2)) with hα₁
    have hα₁0 : 0 < α₁ :=
      lt_min (lt_min (lt_min hαc hαA) (by norm_num))
        (lt_min (lt_min (div_pos hδ₀ hC₁) (div_pos hm0 (by positivity))) (half_pos hη))
    have hnear : ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        ‖(f α : ℂ) - z α‖ ≤ 2 * CA * C₁ ^ q * α ^ q := by
      intro α hα
      have hα0 : 0 < α := hα.1
      have hL : α ≤ min (min αc αA) (1 / 4) := hα.2.trans (min_le_left _ _)
      have hR : α ≤ min (min (δ₀ / C₁) (m / (2 * (Cc * C₁)))) (η / 2) :=
        hα.2.trans (min_le_right _ _)
      have h_c : α ≤ αc := hL.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h_A : α ≤ αA := hL.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h_4 : α ≤ 1 / 4 := hL.trans (min_le_right _ _)
      have h_δ : α ≤ δ₀ / C₁ := hR.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h_m : α ≤ m / (2 * (Cc * C₁)) := hR.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h_η : α ≤ η / 2 := hR.trans (min_le_right _ _)
      obtain ⟨hlo, hhi, hstep, hsum⟩ := Hw α ⟨hα0, h_4⟩
      have heps : 0 ≤ eps d α := (by positivity : 0 ≤ c₁ * α).trans hlo
      have hP : IsStepLaw (fun x : Site d => stepP α x) (eps d α) :=
        ⟨fun x => (hstep x).1, hsum, fun x => (hstep x).2.1⟩
      have hδ : eps d α ≤ δ₀ := by
        have := (le_div_iff₀ hC₁).1 h_δ
        linarith
      obtain ⟨hr1, hr2⟩ := Hc α ⟨hα0, h_c⟩
      have hrm : |f α - sOf lam| < m := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Cc * C₁))).1 h_m
        have h2 : Cc * eps d α ≤ Cc * (C₁ * α) := mul_le_mul_of_nonneg_left hhi hCc.le
        have h3 : |f α - sOf lam| ≤ Cc * eps d α := hr1
        nlinarith
      have hn : ‖(f α : ℂ) - sOf lam‖ = |f α - sOf lam| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hw : ‖(α : ℂ)‖ < η := by
        rw [Complex.norm_real, Real.norm_of_nonneg hα0.le]
        exact h_η.trans_lt (half_lt_self hη)
      obtain ⟨-, hz⟩ := Hz (f α : ℂ) (α : ℂ)
        (by rw [hn]; exact hrm.trans_le (min_le_right _ _)) hw
      have hreal : branchA (fun x : Site d => stepP α x) (sOf lam) (f α : ℂ) 1 h = 0 := by
        have h1 := Hb (Site d) _ (eps d α) hP hδ (f α) 1
          (hrm.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
          ⟨by norm_num, le_rfl⟩
        rw [Complex.ofReal_one] at h1
        rw [h1]
        exact_mod_cast hr2
      have hA := hAb α ⟨hα0, h_A⟩ (f α : ℂ)
        (by rw [hn]; exact hrm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [hreal, zero_sub, norm_neg] at hA
      have hpow : eps d α ^ q ≤ C₁ ^ q * α ^ q := by
        rw [← mul_pow]; exact pow_le_pow_left₀ heps hhi q
      have := hz.trans (mul_le_mul_of_nonneg_left
        (hA.trans (mul_le_mul_of_nonneg_left hpow hCA.le)) zero_le_two)
      linarith
    obtain ⟨c, hc⟩ := expands_of_near hza hα₁0 (by positivity) hnear
    exact ⟨c, fun _ => hc⟩
  choose c hc using hq
  refine ⟨fun k => c (k + 1) k, fun q hq1 => ?_⟩
  have hsame : ∀ k ∈ Finset.range q, ∀ α : ℝ, c (k + 1) k * α ^ k = c q k * α ^ k := by
    intro k hk α
    have hk' : k < q := Finset.mem_range.1 hk
    rw [coeff_agree (by omega : k + 1 ≤ q) (hc (k + 1) (by omega)) (hc q hq1) k
      (Nat.lt_succ_self k)]
  obtain ⟨α₀, C, hα₀, hC, H⟩ := hc q hq1
  refine ⟨α₀, C, hα₀, hC, fun α hα => ?_⟩
  rw [Finset.sum_congr rfl fun k hk => hsame k hk α]
  exact H α hα

end StageB
end ArwLongrange
