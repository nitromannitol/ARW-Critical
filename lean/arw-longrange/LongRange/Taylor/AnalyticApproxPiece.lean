/-
`A_h` is within `C ε ^ q` of a function analytic near `(s, 0)` in `(r, α)` which equals `s - r` at
`α = 0`.
-/
import LongRange.StageBTaylor
import LongRange.Tree.RankPiece
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- A positive number below finitely many positive numbers. -/
lemma approx_radius {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ρ ≤ f i := by
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ (f i)⁻¹ := fun i _ => (inv_pos.2 (hf i)).le
  have h1 : (0 : ℝ) ≤ ∑ i, (f i)⁻¹ := Finset.sum_nonneg h0
  refine ⟨(1 + ∑ i, (f i)⁻¹)⁻¹, inv_pos.2 (by linarith), fun i => ?_⟩
  refine inv_le_of_inv_le₀ (hf i) ?_
  have h2 := Finset.single_le_sum h0 (Finset.mem_univ i)
  linarith

/-- A function continuous at `(r, 0)` whose values at small positive `α` are within a vanishing
error of `v` takes the value `v` at `(r, 0)`. -/
lemma approx_value (f : ℂ × ℂ → ℂ) (r v : ℂ) (hf : ContinuousAt f (r, 0)) (g : ℝ → ℝ)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ α : ℝ in 𝓝[>] 0, ‖f (r, (α : ℂ)) - v‖ ≤ g α) : f (r, 0) = v := by
  have h1 : Tendsto (fun α : ℝ => (r, (α : ℂ))) (𝓝[>] 0) (𝓝 (r, 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun α : ℝ => (r, (α : ℂ)) :=
      continuous_const.prodMk Complex.continuous_ofReal
    simpa using this.tendsto 0
  have h2 : Tendsto (fun α : ℝ => ‖f (r, (α : ℂ)) - v‖) (𝓝[>] 0) (𝓝 ‖f (r, 0) - v‖) :=
    ((hf.tendsto.comp h1).sub_const v).norm
  have h3 : ‖f (r, 0) - v‖ ≤ 0 := le_of_tendsto_of_tendsto h2 hg h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

theorem AnalyticApproxPiece_holds : AnalyticApproxPiece := by
  intro graph moment trunc expansion d hd lam hlam h q hh hq
  obtain ⟨-, c₀, Cw, hc₀, hcC, walk⟩ := WalkMassPiece_holds d hd
  have hCw : 0 < Cw := hc₀.trans_le hcC
  obtain ⟨N, Φ, δT, ρT, CT, hδT, hρT, hCT, htr⟩ := trunc h hh lam hlam q hq
  obtain ⟨δR, ρR, CR, hδR, hρR, hCR, hrank⟩ := RankPiece_holds h hh lam hlam
  obtain ⟨δE, ρE, CE, hδE, hρE, hCE, hexp⟩ := expansion h hh lam hlam
  -- the moments, as finite combinations of analytic functions
  choose m n E c hconn hmom using fun i : Fin (N + 1) × Bool => moment h hh lam hlam i.1 i.2
  choose ρG hρG F hF hFeq using fun k : (Σ i : Fin (N + 1) × Bool, Fin (m i)) =>
    graph d hd (n k.1 k.2) (E k.1 k.2) (hconn k.1 k.2)
  obtain ⟨ρ0, hρ0, hρ0le⟩ := approx_radius ρG hρG
  set x₀ : ℂ × ℂ := ((sOf lam : ℂ), 0) with hx₀
  set M : Fin (N + 1) × Bool → ℂ × ℂ → ℂ :=
    fun i x => ∑ j, (c i j).eval x.1 * F ⟨i, j⟩ x.2 with hM
  have hMan : ∀ i, ∀ x ∈ Metric.ball x₀ ρ0, AnalyticAt ℂ (M i) x := by
    intro i x hx
    have hx2 : x.2 ∈ Metric.ball (0 : ℂ) ρ0 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
      exact hx.2
    refine Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.mul ?_ ?_
    · simpa only [Polynomial.coe_aeval_eq_eval] using
        (analyticAt_fst (𝕜 := ℂ) (p := x)).aeval_polynomial (c i j)
    · exact (hF ⟨i, j⟩ x.2 (Metric.ball_subset_ball (hρ0le _) hx2)).comp analyticAt_snd
  -- the walk
  set e : ℝ := min δT (min δR δE) with he
  have he0 : 0 < e := lt_min hδT (lt_min hδR hδE)
  set a₁ : ℝ := min (min (1 / 4) (e / Cw)) (ρ0 / 2) with ha₁
  have ha₁0 : 0 < a₁ := lt_min (lt_min (by norm_num) (div_pos he0 hCw)) (half_pos hρ0)
  have hstep : ∀ α ∈ Set.Ioc (0 : ℝ) a₁, IsStepLaw (fun x : Site d => stepP α x) (eps d α) ∧
      0 ≤ eps d α ∧ eps d α ≤ Cw * α ∧ eps d α ≤ e ∧ α ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧ α < ρ0 := by
    intro α hα
    have h4 : α ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
      ⟨hα.1, hα.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    obtain ⟨h1, h2, h3, h5⟩ := walk α h4
    have h6 : Cw * α ≤ e := by
      have := mul_le_mul_of_nonneg_left
        (hα.2.trans ((min_le_left _ _).trans (min_le_right _ _))) hCw.le
      rwa [mul_div_cancel₀ _ hCw.ne'] at this
    exact ⟨⟨fun x => (h3 x).1, h5, fun x => (h3 x).2.1⟩, (mul_nonneg hc₀.le hα.1.le).trans h1, h2,
      h2.trans h6, h4, (hα.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ0)⟩
  have hsmall : ∀ᶠ α : ℝ in 𝓝[>] 0, α ∈ Set.Ioc (0 : ℝ) a₁ := Ioc_mem_nhdsGT ha₁0
  have heps : Tendsto (fun α => eps d α) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ => Cw * α) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (continuous_const_mul Cw).tendsto 0
    exact squeeze_zero' (hsmall.mono fun α hα => (hstep α hα).2.1)
      (hsmall.mono fun α hα => (hstep α hα).2.2.1) h1
  -- the moments are those of the tree
  have hnu : ∀ i, ∀ α ∈ Set.Ioc (0 : ℝ) a₁, ∀ r : ℂ,
      nu (h := h) (fun x : Site d => stepP α x) (sOf lam) r 1
          ((meanOp (fun x : Site d => stepP α x) (sOf lam) r 1)^[(i.1 : ℕ)]
            (if i.2 then Wfun else Ffun))
        = M i (r, (α : ℂ)) := by
    intro i α hα r
    obtain ⟨-, -, -, -, h4, h5⟩ := hstep α hα
    rw [hmom i d hd α h4 r]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hFeq ⟨i, j⟩ α ⟨hα.1, h5.trans_le (hρ0le _)⟩]
  -- at `α = 0` the frontier has mean `(u + r) ^ h`
  have hW0 : ∀ r : ℂ, ‖r - (sOf lam : ℂ)‖ < min ρ0 ρR →
      M (0, true) (r, 0) = ((uOf lam : ℂ) + r) ^ h := by
    intro r hr
    have hx : (r, (0 : ℂ)) ∈ Metric.ball x₀ ρ0 := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt (hr.trans_le (min_le_left _ _)) hρ0
    refine approx_value _ r _ (hMan _ _ hx).continuousAt (fun α => CR * eps d α)
      (by simpa using heps.const_mul CR) (hsmall.mono fun α hα => ?_)
    obtain ⟨h1, -, -, h3, -, -⟩ := hstep α hα
    have hnear : NearPar lam ρR r 1 :=
      ⟨(hr.trans_le (min_le_right _ _)).le, 1, by norm_num, by simpa using hρR.le⟩
    have h6 := (hrank (Site d) _ _ h1 (h3.trans ((min_le_right _ _).trans (min_le_left _ _)))
      r 1 hnear).2.2
    have h7 := hnu (0, true) α hα r
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, ite_true] at h7
    rw [h7] at h6
    simpa [bOf] using h6
  have hus : (uOf lam : ℂ) + (sOf lam : ℂ) = 1 := by
    simp [uOf]
  have hx₀0 : x₀ ∈ Metric.ball x₀ ρ0 := Metric.mem_ball_self hρ0
  have hne : ∀ᶠ x in 𝓝 x₀, M (0, true) x ≠ 0 := by
    refine (hMan _ _ hx₀0).continuousAt.eventually_ne ?_
    rw [hx₀, hW0 (sOf lam) (by simpa using lt_min hρ0 hρR), hus, one_pow]
    exact one_ne_zero
  obtain ⟨ρ1, hρ1, hne⟩ := Metric.eventually_nhds_iff_ball.1 hne
  -- the radius and the function
  set ρ : ℝ := min ρ0 (min ρ1 (min ρT (min ρR (min ρE (1 / 2))))) with hρ
  have hρpos : 0 < ρ := lt_min hρ0 (lt_min hρ1 (lt_min hρT (lt_min hρR (lt_min hρE
    (by norm_num)))))
  have hle0 : ρ ≤ ρ0 := min_le_left _ _
  have hle1 : ρ ≤ ρ1 := (min_le_right _ _).trans (min_le_left _ _)
  have hleT : ρ ≤ ρT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleR : ρ ≤ ρR := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hleE : ρ ≤ ρE := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle2 : ρ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  set V : ℂ × ℂ → (Fin 3 ⊕ Fin (N + 1) ⊕ Fin (N + 1)) → ℂ := fun x =>
    Sum.elim ![x.1, ((uOf lam : ℂ) + x.1)⁻¹, (M (0, true) x)⁻¹]
      (Sum.elim (fun i => M (i, true) x) (fun i => M (i, false) x)) with hV
  set At : ℂ × ℂ → ℂ := fun x => MvPolynomial.eval (V x) Φ with hAt
  have hAtan : AnalyticOnNhd ℂ At (Metric.ball x₀ ρ) := by
    intro x hx
    have hx0 := Metric.ball_subset_ball hle0 hx
    have hu : (uOf lam : ℂ) + x.1 ≠ 0 := by
      intro h0
      have h1 : ‖x.1 - (sOf lam : ℂ)‖ < ρ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm] at hx
        exact hx.1
      have h2 : x.1 - (sOf lam : ℂ) = -1 := by linear_combination h0 - hus
      rw [h2, norm_neg, norm_one] at h1
      linarith
    have hVan : ∀ k, AnalyticAt ℂ (fun x => V x k) x := by
      rintro (k | k | k)
      · fin_cases k
        · exact analyticAt_fst
        · exact (analyticAt_const.add analyticAt_fst).inv hu
        · exact (hMan _ x hx0).inv (hne x (Metric.ball_subset_ball hle1 hx))
      · exact hMan _ x hx0
      · exact hMan _ x hx0
    simpa only [hAt, MvPolynomial.aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hVan Φ
  -- `A_h` against the function
  have happ : ∀ α ∈ Set.Ioc (0 : ℝ) a₁, ∀ r : ℂ, ‖r - (sOf lam : ℂ)‖ < ρ →
      ‖branchA (fun x : Site d => stepP α x) (sOf lam) r 1 h - At (r, (α : ℂ))‖
        ≤ CT * eps d α ^ q := by
    intro α hα r hr
    obtain ⟨h1, -, -, h3, -, -⟩ := hstep α hα
    have h6 := htr (Site d) _ _ h1 (h3.trans (min_le_left _ _)) r (hr.le.trans hleT)
    have hW : ∀ i : Fin (N + 1), nu (h := h) (fun x : Site d => stepP α x) (sOf lam) r 1
        ((meanOp (fun x : Site d => stepP α x) (sOf lam) r 1)^[(i : ℕ)] Wfun)
          = M (i, true) (r, (α : ℂ)) := fun i => by simpa using hnu (i, true) α hα r
    have hF' : ∀ i : Fin (N + 1), nu (h := h) (fun x : Site d => stepP α x) (sOf lam) r 1
        ((meanOp (fun x : Site d => stepP α x) (sOf lam) r 1)^[(i : ℕ)] Ffun)
          = M (i, false) (r, (α : ℂ)) := fun i => by simpa using hnu (i, false) α hα r
    have hW1 : nu (h := h) (fun x : Site d => stepP α x) (sOf lam) r 1 Wfun
        = M (0, true) (r, (α : ℂ)) := by simpa using hW 0
    simp only [hW1, hW, hF'] at h6
    exact h6
  refine ⟨ρ, min a₁ (ρ / 2), CT, hρpos, lt_min ha₁0 (half_pos hρpos),
    (min_le_right _ _).trans_lt (half_lt_self hρpos), hCT, At, hAtan, ?_, ?_⟩
  · intro r hr
    have hx : (r, (0 : ℂ)) ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hr hρpos
    refine approx_value _ r _ (hAtan _ hx).continuousAt
      (fun α => CT * eps d α ^ q + CE * eps d α) ?_ (hsmall.mono fun α hα => ?_)
    · have := ((heps.pow q).const_mul CT).add (heps.const_mul CE)
      rwa [zero_pow (by omega), mul_zero, mul_zero, add_zero] at this
    obtain ⟨h1, -, -, h3, -, -⟩ := hstep α hα
    have hnear : NearPar lam ρE r 1 :=
      ⟨hr.le.trans hleE, 1, by norm_num, by simpa using hρE.le⟩
    have h6 := (hexp (Site d) _ _ h1 (h3.trans ((min_le_right _ _).trans (min_le_right _ _)))
      r 1 hnear).1
    have hb : (1 : ℂ) - bOf lam r 1 = (sOf lam : ℂ) - r := by
      unfold bOf
      linear_combination -hus
    rw [hb] at h6
    have h7 := happ α hα r hr
    rw [norm_sub_rev] at h7
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h7 h6)
  · intro α hα r hr
    exact happ α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ r hr

end StageB
end ArwLongrange
