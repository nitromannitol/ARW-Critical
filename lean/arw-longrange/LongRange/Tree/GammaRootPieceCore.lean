/-
Line 132: at `p = 1`, `γ - 1 = (1 + O(δ)) (r - r_h)`. The row `ℓ_*` applied to `eq:aug` with
`f = 0` and `c = 1` gives `(1 - γ) ℓ_* V = A_h ℓ_* F`; both `ℓ_* V` and `ℓ_* F` are `1 / ν W` up
to `O(δ)`, and `A_h` vanishes at `r_h` with derivative `-1 + O(δ)`.
-/
import LongRange.Tree.TorusLimitCore

namespace ArwLongrange
namespace StageB
namespace GammaRoot

open TorusLimit

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p B : ℝ}

omit [DecidableEq G] in
private lemma frontier_le (hh : 1 ≤ h) (t : TState G h) : frontier t ≤ 2 ^ h := by
  unfold frontier
  refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans ?_
  · split_ifs
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _
  · rw [Nat.card_Ico, smul_eq_mul]
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    omega

private lemma abs_nu_le (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {f : TState G h → ℝ}
    (hf : ∀ t, ‖f t‖ ≤ B) : |nu P s r p f| ≤ B := by
  rw [← Real.norm_eq_abs]
  unfold nu rootMean
  refine norm_oldSum_le (𝕜 := ℝ) hr none fun a _ => ?_
  refine norm_emitSum_le (𝕜 := ℝ) hs hp a fun b k => ?_
  exact norm_visits_le (𝕜 := ℝ) hP hs hr hp _ (fun _ => hf _) _

/-- `ν F = 1` at real parameters and `p = 1`. -/
private lemma nu_Ffun (hO : OperatorPiece) (hh : 1 ≤ h) (hP : IsStepLaw P δ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    nu P s r 1 (Ffun (G := G) (h := h)) = 1 := by
  obtain ⟨C, -, H⟩ := hO h hh
  have hr2 : ‖(r : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2.trans one_le_two
  have h1 := (H G P δ hP s hs (r : ℂ) ((1 : ℝ) : ℂ) hr2 (by simp)).1
  have eF : (Ffun (G := G) (h := h) : TState G h → ℂ)
      = fun t => ((Ffun t : ℝ) : ℂ) := by
    funext t
    unfold Ffun
    split_ifs <;> simp
  have hv := fun u => ofReal_visits (P := P) (s := s) (r := r) (p := 1)
    (List.range' 2 (2 ^ h - 2)) (fun u => Ffun (G := G) (h := h) fun i => u i) u
  have e : nu P s (r : ℂ) ((1 : ℝ) : ℂ) (fun t : TState G h => ((Ffun t : ℝ) : ℂ))
      = ((nu P s r 1 (Ffun (G := G) (h := h)) : ℝ) : ℂ) := by
    simp only [nu, rootMean, hv]
    simp [oldSum, emitSum, bern, binw]
  rw [eF, e] at h1
  exact_mod_cast h1

omit [AddCommGroup G] [DecidableEq G] in
private lemma summable_row {l f : TState G h → ℝ} (hl0 : ∀ t, 0 ≤ l t) (hl : Summable l)
    (hf : ∀ t, ‖f t‖ ≤ B) : Summable fun t => l t * f t :=
  Summable.of_norm_bounded (hl.mul_right B) fun t => by
    rw [norm_mul, Real.norm_of_nonneg (hl0 t)]
    exact mul_le_mul_of_nonneg_left (hf t) (hl0 t)

end GammaRoot

open TorusLimit GammaRoot

/-- `GammaRootPiece` from the bounds on the operators, the linear system and the derivative. -/
theorem GammaRoot_of (hO : OperatorPiece) (hS : SystemPiece) (hD : DerivativePiece) :
    GammaRootPiece := by
  intro h hh lam hlam C₀ hC₀
  obtain ⟨δ₁, ρ₁, C₁, hδ₁, hρ₁, hC₁, hsys⟩ := hS h hh lam hlam
  obtain ⟨δ₂, ρ₂, C₂, hδ₂, hρ₂, hC₂, hder⟩ := hD h hh lam hlam
  have hs0 : 0 < sOf lam := by
    unfold sOf
    positivity
  have hu0 : 0 < uOf lam := by
    unfold uOf sOf
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hs : sOf lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, by unfold uOf at hu0; linarith⟩
  set N : ℝ := 2 ^ h with hN
  have hN1 : 1 ≤ N := one_le_pow₀ one_le_two
  set K : ℝ := N * C₀ * (C₁ + 1) with hK
  have hK0 : 0 < K := by positivity
  set ρ : ℝ := min ρ₁ (min ρ₂ (min (sOf lam) (uOf lam))) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (lt_min hρ₂ (lt_min hs0 hu0))
  have hρ1 : ρ ≤ ρ₁ := min_le_left _ _
  have hρ2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hρs : ρ ≤ sOf lam := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρu : ρ ≤ uOf lam := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨min δ₁ (min δ₂ (1 / (4 * K))), ρ, 4 * (C₂ + K),
    lt_min hδ₁ (lt_min hδ₂ (by positivity)), hρ0, by positivity, ?_⟩
  intro G _ _ P δ hP hδ r r₀ γ hr hr₀ hA₀ Vs l hspec
  have hδ0 : 0 ≤ δ := (hP.1 0).trans (hP.2.2 0)
  have hδ1 : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKδ : K * δ ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * K) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := abs_le.1 (hr.trans hρs)
    have h2 := abs_le.1 (hr.trans hρu)
    unfold uOf at h2
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  have h1p : (1 : ℝ) ∈ Set.Icc (1 / 16 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h1p' : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the solution of `eq:aug` with `f = 0`, `c = 1`
  obtain ⟨U, a, hsol, hU, -, huniq⟩ :=
    real_system (h := h) hsys hρ₁.le hP hδ1 hs hr01 (hr.trans hρ1) h1p
  have hAr : branchA P (sOf lam) r 1 h = -a := branchA_eq hsol huniq
  obtain ⟨-, heq, hnuU⟩ := hsol
  have hUn : ∀ t, ‖U t‖ ≤ C₁ := fun t => hU t
  have hF1 : ∀ t : TState G h, ‖(Ffun t : ℝ)‖ ≤ 1 := fun t => by
    unfold Ffun
    split_ifs <;> simp
  have hMU : ∀ t, ‖meanOp P (sOf lam) r 1 U t‖ ≤ C₁ + C₁ := fun t =>
    norm_visits_le (𝕜 := ℝ) hP hs hr01 h1p' _ (fun u => norm_kidSum_le (𝕜 := ℝ) hUn u) _
  -- the row applied to the equation
  have hid : (1 - γ) * rowSum l U + a * rowSum l (Ffun (G := G) (h := h)) = 0 := by
    have S1 := summable_row hspec.l_nonneg hspec.l_summable hUn
    have S2 := summable_row hspec.l_nonneg hspec.l_summable hMU
    have S3 := summable_row hspec.l_nonneg hspec.l_summable hF1
    have H := (S1.hasSum.sub S2.hasSum).add (S3.hasSum.mul_left a)
    have H0 : HasSum (fun t => l t * U t - l t * meanOp P (sOf lam) r 1 U t
        + a * (l t * Ffun t)) 0 := by
      convert hasSum_zero with t
      linear_combination (l t) * heq t
    have := H.unique H0
    have hl : rowSum l (meanOp P (sOf lam) r 1 U) = γ * rowSum l U := hspec.left U C₁ hUn
    unfold rowSum at hl ⊢
    rw [hl] at this
    linear_combination this
  set w : ℝ := nu P (sOf lam) r 1 (Wfun (G := G) (h := h)) with hw
  have hWn : ∀ t : TState G h, ‖(Wfun t : ℝ)‖ ≤ N := fun t => by
    unfold Wfun
    rw [RCLike.norm_natCast, hN]
    exact_mod_cast frontier_le hh t
  have hwN : |w| ≤ N := abs_nu_le hP hs hr01 h1p' hWn
  have hC₀δ : C₀ * δ * N ≤ K * δ := by
    have : 0 ≤ N * C₀ * C₁ * δ := by positivity
    rw [hK]
    linarith
  have hC₀δ' : C₀ * δ ≤ K * δ :=
    (le_mul_of_one_le_right (by positivity) hN1).trans hC₀δ
  have hw0 : w ≠ 0 := by
    intro h0
    have hVs : ∀ t, ‖Vs t‖ ≤ N + 1 := fun t => by
      have h1 : ‖Vs t - Wfun t‖ ≤ 1 := (hspec.V_near t).trans (by linarith)
      have := norm_le_norm_add_norm_sub' (Vs t) (Wfun t)
      linarith [hWn t]
    have h2 := hspec.l_near Vs (N + 1) hVs
    rw [hspec.unit, ← hw, h0, div_zero, sub_zero, abs_one] at h2
    linarith
  have hx : |rowSum l U * w - 1| ≤ K * δ := by
    have h2 := hspec.l_near U C₁ hUn
    rw [hnuU, ← hw] at h2
    have e : rowSum l U * w - 1 = (rowSum l U - 1 / w) * w := by
      rw [sub_mul, one_div_mul_cancel hw0]
    rw [e, abs_mul]
    refine (mul_le_mul h2 hwN (abs_nonneg _) (by positivity)).trans ?_
    have : 0 ≤ N * C₀ * δ := by positivity
    rw [hK]
    linarith
  have hy : |rowSum l (Ffun (G := G) (h := h)) * w - 1| ≤ K * δ := by
    have h2 := hspec.l_near Ffun 1 hF1
    rw [nu_Ffun hO hh hP hs hr01, ← hw, mul_one] at h2
    have e : rowSum l (Ffun (G := G) (h := h)) * w - 1
        = (rowSum l (Ffun (G := G) (h := h)) - 1 / w) * w := by
      rw [sub_mul, one_div_mul_cancel hw0]
    rw [e, abs_mul]
    exact (mul_le_mul h2 hwN (abs_nonneg _) (by positivity)).trans hC₀δ
  -- `A_h` near its zero
  have hAd : |-a + (r - r₀)| ≤ C₂ * δ * |r - r₀| := by
    have hg : ∀ x ∈ Set.Icc (sOf lam - ρ) (sOf lam + ρ),
        DifferentiableAt ℝ (fun x : ℝ => branchA P (sOf lam) x 1 h + x) x ∧
          ‖deriv (fun x : ℝ => branchA P (sOf lam) x 1 h + x) x‖ ≤ C₂ * δ := by
      intro x hx
      have hxs : |x - sOf lam| ≤ ρ₂ :=
        (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hρ2
      obtain ⟨-, D, hD1, hDb⟩ := hder G P δ hP hδ2 x 1 hxs h1p
      have H : HasDerivAt (fun x : ℝ => branchA P (sOf lam) x 1 h + x) (D + 1) x :=
        hD1.add (hasDerivAt_id x)
      refine ⟨H.differentiableAt, ?_⟩
      rw [H.deriv]
      exact hDb
    have hmem : ∀ x : ℝ, |x - sOf lam| ≤ ρ → x ∈ Set.Icc (sOf lam - ρ) (sOf lam + ρ) :=
      fun x hx => ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
    have H := (convex_Icc (sOf lam - ρ) (sOf lam + ρ)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hg x hx).1) (fun x hx => (hg x hx).2) (hmem r₀ hr₀) (hmem r hr)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hAr, hA₀, zero_add] at H
    rwa [add_sub_assoc] at H
  -- conclusion
  set x : ℝ := rowSum l U * w with hxd
  set y : ℝ := rowSum l (Ffun (G := G) (h := h)) * w with hyd
  clear_value x y
  have hxy : (1 - γ) * x = -a * y := by
    rw [hxd, hyd]
    linear_combination w * hid
  have hx1 := abs_le.1 (hx.trans hKδ)
  have hy1 := abs_le.1 (hy.trans hKδ)
  have hxh : 1 / 2 ≤ x := by linarith [hx1.1]
  have hyb : |y| ≤ 2 := abs_le.2 ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
  have hyx : |y - x| ≤ 2 * (K * δ) := by
    have e : y - x = (y - 1) - (x - 1) := by ring
    rw [e, two_mul]
    exact (abs_sub _ _).trans (add_le_add hy hx)
  have e : (γ - 1 - (r - r₀)) * x = -((-a + (r - r₀)) * y) + (r - r₀) * (y - x) := by
    linear_combination -hxy
  have h3 : |γ - 1 - (r - r₀)| * x
      ≤ (C₂ * δ * |r - r₀|) * 2 + |r - r₀| * (2 * (K * δ)) := by
    have hx0 : 0 ≤ x := le_trans (by norm_num) hxh
    rw [← abs_of_nonneg hx0, ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hAd hyb (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left hyx (abs_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left hxh (abs_nonneg (γ - 1 - (r - r₀)))
  linarith

end StageB
end ArwLongrange
