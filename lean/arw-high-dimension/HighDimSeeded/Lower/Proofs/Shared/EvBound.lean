/-
Lower half of the seeded theorem, shared: bounds for the polynomials in `(r, p, τ)` of the
rational forms, on a box and near `τ = 0`.
-/
import HighDimSeeded.Lower.Pieces2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.EvBound

/-- A polynomial is bounded and Lipschitz on a box. -/
lemma poly_lip (P : MvPolynomial (Fin 3) ℝ) (M : ℝ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ x y : Fin 3 → ℝ, (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) →
      |MvPolynomial.eval x P| ≤ B ∧
        |MvPolynomial.eval x P - MvPolynomial.eval y P| ≤ L * ∑ i, |x i - y i| := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg _, le_rfl, fun x y _ _ => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨B, L, hB, hL, h⟩ := hP
    obtain ⟨B', L', hB', hL', h'⟩ := hQ
    refine ⟨B + B', L + L', add_nonneg hB hB', add_nonneg hL hL', fun x y hx hy => ?_⟩
    simp only [map_add]
    refine ⟨(abs_add_le _ _).trans (add_le_add (h x y hx hy).1 (h' x y hx hy).1), ?_⟩
    rw [add_mul, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h x y hx hy).2 (h' x y hx hy).2)
  | mul_X P n hP =>
    obtain ⟨B, L, hB, hL, h⟩ := hP
    refine ⟨B * |M|, L * |M| + B, by positivity, by positivity, fun x y hx hy => ?_⟩
    simp only [map_mul, MvPolynomial.eval_X]
    have hxn : |x n| ≤ |M| := (hx n).trans (le_abs_self _)
    refine ⟨by rw [abs_mul]; exact mul_le_mul (h x y hx hy).1 hxn (abs_nonneg _) hB, ?_⟩
    have hsum : |x n - y n| ≤ ∑ i, |x i - y i| :=
      Finset.single_le_sum (f := fun i => |x i - y i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ n)
    have hS : 0 ≤ ∑ i, |x i - y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc |MvPolynomial.eval x P * x n - MvPolynomial.eval y P * y n|
        = |(MvPolynomial.eval x P - MvPolynomial.eval y P) * x n
            + MvPolynomial.eval y P * (x n - y n)| := by ring_nf
      _ ≤ |MvPolynomial.eval x P - MvPolynomial.eval y P| * |x n|
            + |MvPolynomial.eval y P| * |x n - y n| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (L * ∑ i, |x i - y i|) * |M| + B * ∑ i, |x i - y i| :=
          add_le_add (mul_le_mul (h x y hx hy).2 hxn (abs_nonneg _) (mul_nonneg hL hS))
            (mul_le_mul (h y x hy hx).1 hsum (abs_nonneg _) hB)
      _ = (L * |M| + B) * ∑ i, |x i - y i| := by ring

/-- The same for `ev` at points `(r, p, τ)` with entries at most `3`. -/
lemma ev_lip (P : MvPolynomial (Fin 3) ℝ) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ r p τ r' p' τ' : ℝ, |r| ≤ 3 → |p| ≤ 3 → |τ| ≤ 3 →
      |r'| ≤ 3 → |p'| ≤ 3 → |τ'| ≤ 3 → |ev P r p τ| ≤ B ∧
        |ev P r p τ - ev P r' p' τ'| ≤ L * (|r - r'| + |p - p'| + |τ - τ'|) := by
  obtain ⟨B, L, hB, hL, h⟩ := poly_lip P 3
  refine ⟨B, L, hB, hL, fun r p τ r' p' τ' h1 h2 h3 h4 h5 h6 => ?_⟩
  have hbox : ∀ a b c : ℝ, |a| ≤ 3 → |b| ≤ 3 → |c| ≤ 3 → ∀ i, |(![a, b, c] : Fin 3 → ℝ) i| ≤ 3 := by
    intro a b c ha hb hc i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have h' := h _ _ (hbox r p τ h1 h2 h3) (hbox r' p' τ' h4 h5 h6)
  rw [Fin.sum_univ_three] at h'
  exact h'

/-- What is left of a polynomial after its value at `τ = 0` is divisible by `τ`. -/
lemma ev_split (P : MvPolynomial (Fin 3) ℝ) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, ∀ r p τ : ℝ, ev P r p τ = ev P r p 0 + τ * ev Q r p τ := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun r p τ => by simp [ev]⟩
  | add P Q hP hQ =>
    obtain ⟨A, hA⟩ := hP
    obtain ⟨B, hB⟩ := hQ
    refine ⟨A + B, fun r p τ => ?_⟩
    have h1 := hA r p τ
    have h2 := hB r p τ
    simp only [ev, map_add] at h1 h2 ⊢
    linear_combination h1 + h2
  | mul_X P n hP =>
    obtain ⟨A, hA⟩ := hP
    by_cases hn : n = 2
    · subst hn
      refine ⟨P, fun r p τ => ?_⟩
      simp [ev, mul_comm]
    · refine ⟨A * MvPolynomial.X n, fun r p τ => ?_⟩
      have hx : (![r, p, 0] : Fin 3 → ℝ) n = ![r, p, τ] n := by
        fin_cases n
        · rfl
        · rfl
        · exact absurd rfl hn
      have h1 := hA r p τ
      simp only [ev, map_mul, MvPolynomial.eval_X] at h1 ⊢
      rw [hx]
      linear_combination (![r, p, τ] : Fin 3 → ℝ) n * h1

/-- `ev` is continuous in `p`. -/
lemma ev_cont (P : MvPolynomial (Fin 3) ℝ) (r τ : ℝ) : Continuous fun p => ev P r p τ := by
  unfold ev
  refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

/-- Any multiple of `1/(2d)` is eventually below a positive number. -/
lemma tau_small (K : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ d in atTop, K * tauOf d ≤ c := by
  have h : Tendsto tauOf atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).congr fun d => ?_
    unfold tauOf
    rw [div_div]
  exact (h.const_mul K).eventually (Iic_mem_nhds (by simpa using hc))

/-- A polynomial which does not vanish at `τ = 0` on the box stays away from `0` there. -/
lemma ev_ne (Δ : MvPolynomial (Fin 3) ℝ)
    (h : ∀ z p : ℝ, |z| ≤ 2 → p ∈ Set.Icc (0 : ℝ) 1 → ev Δ z p 0 ≠ 0) :
    ∀ᶠ d in atTop, ∀ z : ℝ, |z| ≤ 2 → ev Δ z 1 (tauOf d) ≠ 0 := by
  have hc : Continuous fun z : ℝ => |ev Δ z 1 0| := by
    unfold ev
    refine ((MvPolynomial.continuous_eval Δ).comp (continuous_pi fun i => ?_)).abs
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMinOn
    ⟨0, by norm_num, by norm_num⟩ hc.continuousOn
  have hm : 0 < |ev Δ z₀ 1 0| :=
    abs_pos.2 (h z₀ 1 (abs_le.2 hz₀) ⟨zero_le_one, le_rfl⟩)
  obtain ⟨_, L, _, _, hlip⟩ := ev_lip Δ
  filter_upwards [tau_small 1 one_pos, tau_small L (half_pos hm)] with d h1 h2 z hz h0
  have hτ : 0 ≤ tauOf d := by unfold tauOf; positivity
  have h3 : |tauOf d| ≤ 3 := by rw [abs_of_nonneg hτ]; linarith
  have h4 := (hlip z 1 0 z 1 (tauOf d) (by linarith) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) h3).2
  rw [h0, sub_zero, sub_self, sub_self, abs_zero, zero_add, zero_add, zero_sub, abs_neg,
    abs_of_nonneg hτ] at h4
  have h5 : |ev Δ z₀ 1 0| ≤ |ev Δ z 1 0| := hmin (show z ∈ Set.Icc (-2 : ℝ) 2 from abs_le.1 hz)
  linarith

end ArwHighDim.Seeded.Lower.EvBound
