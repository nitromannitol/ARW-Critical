/-
Symmetry in final rotors, the second cost estimate, the identity the cost identity summed over a set of vertices.

At a vertex the weights of the references add to one. So the weighted mean of the products of the differences
from a reference is the product of the differences from the means, plus half the weighted mean over pairs of
references. The losses of the stack test are nonnegative, so the extended sums are the sums of the real
series, which converge because the currents grow linearly in the label.
-/
import FinalRotors.K3
import FinalRotors.K1Forms

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K3Identity

variable {ι : Type*}

/-- The weighted mean of a product of differences from two constants. -/
lemma mean_one (w e r : ι → ℝ) (P Q ebar rbar S : ℝ) (hw : HasSum w 1)
    (he : HasSum (fun a => w a * e a) ebar) (hr : HasSum (fun a => w a * r a) rbar)
    (hs : HasSum (fun a => w a * (e a * r a)) S) :
    HasSum (fun a => w a * ((P - e a) * (Q - r a))) (P * Q - P * rbar - Q * ebar + S) := by
  have h := (((hw.mul_left (P * Q)).sub (hr.mul_left P)).sub (he.mul_left Q)).add hs
  rw [mul_one] at h
  exact h.congr_fun fun a => by ring

/-- The mean over pairs is twice the covariance. -/
lemma mean_pairs (w e r : ι → ℝ) (ebar rbar S : ℝ) (hw : HasSum w 1)
    (he : HasSum (fun a => w a * e a) ebar) (hr : HasSum (fun a => w a * r a) rbar)
    (hs : HasSum (fun a => w a * (e a * r a)) S) :
    HasSum (fun ab : ι × ι => w ab.1 * w ab.2 * ((e ab.1 - e ab.2) * (r ab.1 - r ab.2)))
      (2 * (S - ebar * rbar)) := by
  have m : ∀ (f g : ι → ℝ) (u v : ℝ), HasSum f u → HasSum g v →
      HasSum (fun ab : ι × ι => f ab.1 * g ab.2) (u * v) := fun f g u v hf hg =>
    hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)
  have h := (((m _ _ _ _ hs hw).sub (m _ _ _ _ he hr)).sub (m _ _ _ _ hr he)).add (m _ _ _ _ hw hs)
  have v : S * 1 - ebar * rbar - rbar * ebar + 1 * S = 2 * (S - ebar * rbar) := by ring
  rw [v] at h
  exact h.congr_fun fun ab => by ring

/-- A weight on the compatible pairs below `Cw W^1`, times a function of polynomial growth in the first label,
is summable over the pairs. -/
lemma summ (ζ : ℂ) (w : Z2 → Z2 → ℝ) (Cw : ℝ) (hw0 : ∀ k ℓ, 0 ≤ w k ℓ)
    (hw1 : ∀ k ℓ, ¬ Compatible k ℓ → w k ℓ = 0) (hw2 : ∀ k ℓ, w k ℓ ≤ Cw * Wtail 1 ζ (toC k))
    (g : Z2 × Z2 → ℝ) (B : ℝ) (hB : 0 ≤ B) (p : ℕ) (hg : ∀ a, |g a| ≤ B * (1 + ‖toC a.1 - ζ‖) ^ p) :
    Summable fun a : Z2 × Z2 => w a.1 a.2 * g a := by
  have sub : Summable fun a : Ref => w a.1.1 a.1.2 * g a.1 := by
    obtain ⟨S, -, h⟩ := WtailSums.bound_Ref one_pos p
    have s := (h ζ B (fun a : Ref => |g a.1|) hB (fun a => by rw [abs_abs]; exact hg a.1)).1
    refine Summable.of_norm_bounded (s.mul_left Cw) fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw2 _ _) (abs_nonneg _)
  refine (Function.Injective.summable_iff (g := (Subtype.val : Ref → Z2 × Z2)) Subtype.val_injective ?_).1 sub
  intro a ha
  have : ¬ Compatible a.1 a.2 := fun c => ha ⟨⟨a, c⟩, rfl⟩
  rw [hw1 _ _ this, zero_mul]

lemma identity : k3_identity := by
  intro hst href hV hW c0 Cu Cst _ hCst
  obtain ⟨Cs, -, hst⟩ := hst
  obtain ⟨Cw, -, hw⟩ := hW
  refine ⟨min 1 (1 / (2 * Cst + 2)), lt_min one_pos (by positivity), fun σ hσ hσle => ⟨0, ?_⟩⟩
  intro one lam q m hA _ T R _ θ B X hX Ω hΩ s hs
  have hq : q ≠ 0 := by
    intro h
    have := hA.1
    rw [h] at this
    have z : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [z, norm_zero] at this
    linarith
  have σ1 : σ ≤ 1 := hσle.trans (min_le_left _ _)
  have hh : Cst * σ ^ 2 ≤ 1 / 2 := by
    have a : σ ≤ 1 / (2 * Cst + 2) := hσle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at a
    have b : σ ^ 2 ≤ σ := by nlinarith
    have c := mul_le_mul_of_nonneg_left b hCst
    nlinarith
  have hγ : Allowed s 1 := Or.inr ⟨rfl, by rcases hs with rfl | rfl <;> exact fun h => Scale.noConfusion h⟩
  have hsv : 0 ≤ sval σ s := by
    rcases hs with h | h <;> rw [h] <;> simp [sval, hσ.le]
  -- the identity at one vertex
  have vertex : ∀ x ∈ Ω, ∃ D C : ℝ,
      (∑' a : Z2 × Z2, ENNReal.ofReal (wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2
          * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2)) = ENNReal.ofReal D ∧ 0 ≤ D ∧
      (∑' ab : (Z2 × Z2) × (Z2 × Z2), ENNReal.ofReal (wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2
          * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
          * pairS T R (zetaAt T lam θ x) x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2)) = ENNReal.ofReal C ∧ 0 ≤ C ∧
      D - C = -∑ d : Fin 4,
        (stepVal X.E x d - Etil T Cst σ s one (zetaAt T lam θ x) x d - corr lam q m d)
          * (rfTrue X x d - rftil T R Cst σ s one (zetaAt T lam θ x) x d + corr lam q m d / 2) := by
    intro x hx
    set ζ := zetaAt T lam θ x with hζ
    obtain ⟨wpos, wsum, -, -, -, wtail⟩ := hw Cst σ hCst hσ σ1 hh s one ζ
    set w : Z2 × Z2 → ℝ := fun a => wt_a Cst σ s one ζ a.1 a.2 with hwdef
    have w0 : ∀ k ℓ, 0 ≤ wt_a Cst σ s one ζ k ℓ := fun k ℓ => (wpos k ℓ).1
    have w1 : ∀ k ℓ, ¬ Compatible k ℓ → wt_a Cst σ s one ζ k ℓ = 0 := fun k ℓ => (wpos k ℓ).2
    have w2 : ∀ k ℓ, wt_a Cst σ s one ζ k ℓ ≤ Cw * Wtail 1 ζ (toC k) := by
      intro k ℓ
      have t := (wtail 1 hγ).1 k ℓ
      have := mul_nonneg hsv (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ))
      linarith
    have ws : HasSum w 1 := wsum
    set e : Fin 4 → Z2 × Z2 → ℝ := fun d a => stepVal (T.E ζ a.1) x d with he
    set r : Fin 4 → Z2 × Z2 → ℝ := fun d a => pdir d (R.Ta a.1 a.2 x) - stepVal (T.E ζ a.1) x d / 2 with hr
    set M : Fin 4 → ℝ := fun d => |stepVal (T.E ζ (kstar ζ)) x d| + 2 with hMdef
    have M0 : ∀ d, 0 ≤ M d := fun d => by positivity
    have ge : ∀ d (a : Z2 × Z2), |e d a| ≤ M d * (1 + ‖toC a.1 - ζ‖) := fun d a =>
      K1Forms.cur_growth hV T hq ζ x a.1 d
    have gr : ∀ d (a : Z2 × Z2), |r d a| ≤ (M d + 1) * (1 + ‖toC a.1 - ζ‖) := by
      intro d a
      have p := K1Forms.abs_pdir d (R.Ta a.1 a.2 x)
      have g := ge d a
      have t := abs_sub (pdir d (R.Ta a.1 a.2 x)) (e d a / 2)
      rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at t
      have n := norm_nonneg (toC a.1 - ζ)
      have c := mul_nonneg (M0 d) (add_nonneg zero_le_one n)
      have u : (M d + 1) * (1 + ‖toC a.1 - ζ‖) = M d * (1 + ‖toC a.1 - ζ‖) + (1 + ‖toC a.1 - ζ‖) := by ring
      change |pdir d (R.Ta a.1 a.2 x) - e d a / 2| ≤ _
      linarith
    have se : ∀ d, Summable fun a => w a * e d a := fun d =>
      summ ζ _ Cw w0 w1 w2 (e d) (M d) (M0 d) 1 fun a => by rw [pow_one]; exact ge d a
    have sr : ∀ d, Summable fun a => w a * r d a := fun d =>
      summ ζ _ Cw w0 w1 w2 (r d) (M d + 1) (add_nonneg (M0 d) zero_le_one) 1 fun a => by
        rw [pow_one]; exact gr d a
    have ser : ∀ d, Summable fun a => w a * (e d a * r d a) := fun d =>
      summ ζ _ Cw w0 w1 w2 (fun a => e d a * r d a) (M d * (M d + 1))
        (mul_nonneg (M0 d) (add_nonneg (M0 d) zero_le_one)) 2 fun a => by
        rw [abs_mul]
        refine (mul_le_mul (ge d a) (gr d a) (abs_nonneg _)
          (mul_nonneg (M0 d) (add_nonneg zero_le_one (norm_nonneg _)))).trans_eq ?_
        ring
    set P : Fin 4 → ℝ := fun d => stepVal X.E x d - corr lam q m d with hP
    set Q : Fin 4 → ℝ := fun d => rfTrue X x d + corr lam q m d / 2 with hQ
    set eb : Fin 4 → ℝ := fun d => Etil T Cst σ s one ζ x d with heb
    set rb : Fin 4 → ℝ := fun d => rftil T R Cst σ s one ζ x d with hrb
    set S : Fin 4 → ℝ := fun d => ∑' a, w a * (e d a * r d a) with hS
    have he' : ∀ d, HasSum (fun a => w a * e d a) (eb d) := fun d => (se d).hasSum
    have hr' : ∀ d, HasSum (fun a => w a * r d a) (rb d) := fun d => (sr d).hasSum
    have hD : HasSum (fun a => w a * lossS T R X lam ζ x a.1 a.2)
        (-∑ d, (P d * Q d - P d * rb d - Q d * eb d + S d)) := by
      have h := (hasSum_sum (s := Finset.univ) fun d _ =>
        mean_one w (e d) (r d) (P d) (Q d) _ _ _ ws (he' d) (hr' d) (ser d).hasSum).neg
      refine h.congr_fun fun a => ?_
      unfold lossS Eref
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [hP, hQ, he, hr, rfTrue]
      ring
    have hC : HasSum (fun ab : (Z2 × Z2) × (Z2 × Z2) =>
          w ab.1 * w ab.2 * pairS T R ζ x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2)
        (-((∑ d, 2 * (S d - eb d * rb d)) / 2)) := by
      have h := ((hasSum_sum (s := Finset.univ) fun d _ =>
        mean_pairs w (e d) (r d) _ _ _ ws (he' d) (hr' d) (ser d).hasSum).div_const 2).neg
      refine h.congr_fun fun ab => ?_
      unfold pairS
      rw [mul_neg, neg_div, Finset.mul_sum]
    have nD : ∀ a : Z2 × Z2, 0 ≤ w a * lossS T R X lam ζ x a.1 a.2 := by
      intro a
      by_cases c : Compatible a.1 a.2
      · obtain ⟨n, hn⟩ := (hst q m hq T R B lam θ X hX x (hΩ x hx).1 (hΩ x hx).2 a.1 a.2 c).1
        rw [← hζ] at hn
        rw [hn]
        exact mul_nonneg (w0 _ _) (Nat.cast_nonneg _)
      · simp only [hwdef]
        rw [w1 _ _ c, zero_mul]
    have nC : ∀ ab : (Z2 × Z2) × (Z2 × Z2),
        0 ≤ w ab.1 * w ab.2 * pairS T R ζ x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2 := by
      intro ab
      by_cases c : Compatible ab.1.1 ab.1.2
      · by_cases c' : Compatible ab.2.1 ab.2.2
        · obtain ⟨n, hn⟩ := (href q m hq T R ζ x _ _ _ _ c c').2
          rw [hn]
          exact div_nonneg (mul_nonneg (mul_nonneg (w0 _ _) (w0 _ _)) (Nat.cast_nonneg _)) zero_le_two
        · simp only [hwdef]
          rw [w1 _ _ c', mul_zero, zero_mul, zero_div]
      · simp only [hwdef]
        rw [w1 _ _ c, zero_mul, zero_mul, zero_div]
    refine ⟨_, _, ((ENNReal.ofReal_tsum_of_nonneg nD hD.summable).symm.trans (by rw [hD.tsum_eq])),
      hD.tsum_eq ▸ tsum_nonneg nD,
      ((ENNReal.ofReal_tsum_of_nonneg nC hC.summable).symm.trans (by rw [hC.tsum_eq])),
      hC.tsum_eq ▸ tsum_nonneg nC, ?_⟩
    rw [neg_sub_neg, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hP, hQ, heb, hrb]
    ring
  choose! D C hD D0 hC C0 hDC using vertex
  have h1 : (DsumOf T Cst σ s one lam θ (fun ζ x k ℓ => lossS T R X lam ζ x k ℓ) Ω).toReal
      = ∑ x ∈ Ω, D x := by
    unfold DsumOf
    rw [Finset.tsum_subtype' Ω (fun x => ∑' a : Z2 × Z2, ENNReal.ofReal
      (wt_a Cst σ s one (zetaAt T lam θ x) a.1 a.2 * lossS T R X lam (zetaAt T lam θ x) x a.1 a.2)),
      Finset.sum_congr rfl hD, ← ENNReal.ofReal_sum_of_nonneg D0,
      ENNReal.toReal_ofReal (Finset.sum_nonneg D0)]
  have h2 : (CsumOf T Cst σ s one lam θ (fun ζ x a b => pairS T R ζ x a.1 a.2 b.1 b.2) Ω).toReal
      = ∑ x ∈ Ω, C x := by
    unfold CsumOf
    rw [Finset.tsum_subtype' Ω (fun x => ∑' ab : (Z2 × Z2) × (Z2 × Z2), ENNReal.ofReal
      (wt_a Cst σ s one (zetaAt T lam θ x) ab.1.1 ab.1.2 * wt_a Cst σ s one (zetaAt T lam θ x) ab.2.1 ab.2.2
        * pairS T R (zetaAt T lam θ x) x ab.1.1 ab.1.2 ab.2.1 ab.2.2 / 2)),
      Finset.sum_congr rfl hC, ← ENNReal.ofReal_sum_of_nonneg C0,
      ENNReal.toReal_ofReal (Finset.sum_nonneg C0)]
  rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hDC

end K3Identity

theorem k3_identity_holds : k3_identity := K3Identity.identity

end FinalRotors

#print axioms FinalRotors.k3_identity_holds
