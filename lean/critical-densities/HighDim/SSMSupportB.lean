/-
The piece `SupportB` of SSMPieces.lean: only strongly connected edge sets with at most `n` edges
count, for every smooth law of the bits.

The vanishing is `supp_vanish` with `ℓ = n`. For the differentiability: with weight `y` on the
edges of `E`, `Phic` is `1 + U(y)` for a polynomial `U` without constant term whose coefficients
are finitely many `bitP`. The coefficient of degree `n` of `log (1 + U)` is that of the initial `n`
terms of the logarithm series, hence a polynomial in the coefficients of `U`.
-/
import HighDim.SSMPieces
import HighDim.Support

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

private theorem ssmsup_iteratedDeriv_eval (p : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => p.eval y) 0 = p.coeff n * n.factorial := by
  have h : ∀ k : ℕ, iteratedDeriv k (fun y => p.eval y)
      = fun y => (Polynomial.derivative^[k] p).eval y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext y
      rw [Polynomial.deriv, Function.iterate_succ_apply']
  rw [h n]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, mul_comm]

private theorem ssmsup_diff_coeff_pow (U : ℝ → Polynomial ℝ)
    (hU : ∀ k, DifferentiableAt ℝ (fun t => (U t).coeff k) 0) (m : ℕ) : ∀ k,
    DifferentiableAt ℝ (fun t => (U t ^ m).coeff k) 0 := by
  induction m with
  | zero =>
    intro k
    simp only [pow_zero]
    exact differentiableAt_const _
  | succ m ih =>
    intro k
    simp only [pow_succ, Polynomial.coeff_mul]
    exact DifferentiableAt.fun_sum fun x _ => (ih x.1).mul (hU x.2)

private theorem ssmsup_diff (β : ℝ → Measure (ℤ → Bool)) [∀ t, IsProbabilityMeasure (β t)]
    (hβ : SmoothBits β) {V : Type} [Fintype V] [DecidableEq V] (n : ℕ) (E : Finset (V × V)) :
    DifferentiableAt ℝ (fun t => coef (fun y => Real.log (Phic β n (ind E y) t)) n) 0 := by
  set A : Finset (Finset (Spec V n)) := (Finset.univ : Finset (Spec V n)).powerset.erase ∅ with hA
  set s : Finset (Spec V n) → ℕ := fun F => (slots F).card with hs
  set U : ℝ → Polynomial ℝ := fun t =>
    ∑ F ∈ A, Polynomial.C (cycleCo β t E F) * Polynomial.X ^ s F with hU
  set c : ℕ → ℝ := fun i => (-1 : ℝ) ^ i / (i + 1) with hc
  set Λ : ℝ → Polynomial ℝ := fun t =>
    ∑ i ∈ Finset.range n, Polynomial.C (c i) * U t ^ (i + 1) with hΛ
  -- the specifications are not empty
  have hspos : ∀ F ∈ A, 1 ≤ s F := by
    intro F hF
    obtain ⟨S, hS⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hF).1
    obtain ⟨a, ha⟩ := S.2.nonempty
    exact Finset.card_pos.mpr ⟨a, Finset.mem_biUnion.mpr ⟨S, hS, ha⟩⟩
  -- the coefficient through the logarithm series
  have hcoef : ∀ t : ℝ, coef (fun y => Real.log (Phic β n (ind E y) t)) n = (Λ t).coeff n := by
    intro t
    set Q : ℝ → ℝ := fun y => 1 + (U t).eval y with hQ
    have heval : ∀ y : ℝ, (U t).eval y = ∑ F ∈ A, cycleCo β t E F * y ^ s F := by
      intro y
      simp only [hU, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hw0 : cycleCo β t E (∅ : Finset (Spec V n)) = 1 := by
      have hcons : Consistent (∅ : Finset (Spec V n))
          ∧ usedEdges (∅ : Finset (Spec V n)) ⊆ E := by
        constructor
        · intro a ha
          simp [slots] at ha
        · simp [usedEdges, slots]
      have hb : bitP β (∅ : Finset (Spec V n)) t = 1 := by
        have : IsProbabilityMeasure (bitsT (V := V) β t) := by
          unfold bitsT; infer_instance
        simp [bitP]
      simp only [cycleCo, edgeWt, ite_eq_left hcons, hb, Finset.card_empty, pow_zero, one_mul]
    set K := ∑ F ∈ A, |cycleCo β t E F| with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hu : ∀ y ∈ Set.Icc (0 : ℝ) 1, |(U t).eval y| ≤ K * y := by
      intro y hy
      rw [heval, hK, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun F hF => ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa using pow_le_pow_of_le_one hy.1 hy.2 (hspos F hF)
    set y1 : ℝ := 1 / ((Fintype.card V : ℝ) + 1) with hy1
    have hN : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
    have hy10 : 0 < y1 := by positivity
    have hPQ : ∀ y ∈ Set.Icc (0 : ℝ) y1, Phic β n (ind E y) t = Q y := by
      intro y hy
      have hsub : Sub (ind E y) := by
        refine sub_ind E y hy.1 ?_
        have h1 := hy.2
        rw [hy1, le_div_iff₀ hN] at h1
        nlinarith [hy.1]
      rw [cycle_Phic_poly β E y t hsub,
        ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (Finset.univ : Finset (Spec V n))),
        hw0, one_mul]
      have h0 : (slots (∅ : Finset (Spec V n))).card = 0 := by simp [slots]
      rw [h0, pow_zero, hQ]
      dsimp only
      rw [heval]
    set δ : ℝ := min 1 (1 / (2 * (K + 1))) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    set H : ℝ → ℝ := fun y => Real.log (Q y) - (Λ t).eval y with hH
    have hbound : ∀ y ∈ Set.Icc (0 : ℝ) δ, |H y| ≤ (2 * K ^ (n + 1)) * y ^ (n + 1) := by
      intro y hy
      have hy1' : y ≤ 1 := le_trans hy.2 (min_le_left _ _)
      have h := hu y ⟨hy.1, hy1'⟩
      set u := (U t).eval y with huu
      have hKy : K * y ≤ 1 / 2 := by
        have h1 : y ≤ 1 / (2 * (K + 1)) := le_trans hy.2 (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h1
        nlinarith [hy.1]
      have hu2 : |u| ≤ 1 / 2 := le_trans h hKy
      have hux : |-u| < 1 := by
        rw [abs_neg]
        linarith
      have hser := Real.abs_log_sub_add_sum_range_le hux n
      have hsum : ∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1) = -(Λ t).eval y := by
        simp only [hΛ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, ← huu, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, neg_pow, pow_succ (-1 : ℝ)]
        ring
      have hHy : H y = (∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1))
          + Real.log (1 - -u) := by
        rw [hsum, sub_neg_eq_add, hH, hQ]
        dsimp only
        rw [← huu]
        ring
      rw [hHy]
      refine le_trans hser ?_
      rw [abs_neg, div_le_iff₀ (by linarith)]
      have h1 : |u| ^ (n + 1) ≤ K ^ (n + 1) * y ^ (n + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
      have h2 : 0 ≤ K ^ (n + 1) * y ^ (n + 1) :=
        mul_nonneg (pow_nonneg hK0 _) (pow_nonneg hy.1 _)
      nlinarith [mul_nonneg h2 (show (0 : ℝ) ≤ 1 - 2 * |u| by linarith)]
    have hQ0 : Q 0 = 1 := by
      have h := hu 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero, abs_nonpos_iff] at h
      simp only [hQ, h, add_zero]
    have hQs : ContDiffAt ℝ n (fun y => Real.log (Q y)) 0 := by
      refine ContDiffAt.log ?_ (by rw [hQ0]; exact one_ne_zero)
      simp only [hQ, heval]
      exact contDiffAt_const.add
        (ContDiffAt.sum fun F _ => contDiffAt_const.mul (contDiffAt_id.pow _))
    have hΛs : ContDiffAt ℝ n (fun y => (Λ t).eval y) 0 := by
      rw [funext fun y => Polynomial.eval_eq_sum_range (p := Λ t) y]
      exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (contDiffAt_id.pow _)
    have hz := iteratedDeriv_eq_zero_of_le_pow H n (hQs.sub hΛs) _ δ hδ0 hbound
    have hder : iteratedDeriv n (fun y => Real.log (Q y)) 0 = (Λ t).coeff n * n.factorial := by
      have h1 : iteratedDeriv n H 0 = iteratedDeriv n (fun y => Real.log (Q y)) 0
          - iteratedDeriv n (fun y => (Λ t).eval y) 0 := iteratedDeriv_fun_sub hQs hΛs
      rw [hz, ssmsup_iteratedDeriv_eval] at h1
      linarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y1 := ⟨le_rfl, hy10.le⟩
    have heq : (fun y => Real.log (Phic β n (ind E y) t))
        =ᶠ[𝓝[Set.Ici 0] 0] fun y => Real.log (Q y) := by
      filter_upwards [Icc_mem_nhdsGE hy10] with y hy
      rw [hPQ y hy]
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    unfold coef
    rw [heq.iteratedDerivWithin_eq (by rw [hPQ 0 h0mem]),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hQs Set.self_mem_Ici, hder,
      mul_div_cancel_right₀ _ hfac]
  -- the coefficients of `U` are differentiable in `t`
  have hw : ∀ F : Finset (Spec V n), DifferentiableAt ℝ (fun t => cycleCo β t E F) 0 := by
    intro F
    obtain ⟨C, hC⟩ := hβ n (Fintype.card (Spec V n))
    have hb : DifferentiableAt ℝ (bitP β F) 0 :=
      ((hC V F (Finset.card_le_univ F)).1.differentiable two_ne_zero) 0
    simp only [cycleCo, edgeWt]
    split_ifs
    · exact hb.const_mul _
    · exact differentiableAt_const _
  have hUd : ∀ k, DifferentiableAt ℝ (fun t => (U t).coeff k) 0 := by
    intro k
    simp only [hU, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine DifferentiableAt.fun_sum fun F _ => ?_
    split_ifs
    · exact hw F
    · exact differentiableAt_const _
  rw [funext hcoef]
  simp only [hΛ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  exact DifferentiableAt.fun_sum fun i _ =>
    (ssmsup_diff_coeff_pow U hUd (i + 1) n).const_mul _

theorem SupportB_holds : SupportB := by
  intro hVi hFa hBo hOS hEA hDS hCE hLE hTS β _ hβ V _ _ n E hn
  refine ⟨ssmsup_diff β hβ n E, ?_⟩
  intro _ _ hbad t
  exact supp_vanish hVi hFa hBo hOS hEA hDS hCE hLE hTS β n n hn le_rfl E hbad t

end ArwHighDim
