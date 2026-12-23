import FinalRotors.K2
import FinalRotors.K2Loss

/-!
# The directions outside the varying groups

A reference index at `kstar ζ` is always retained, and in a direction outside the varying groups its current is
the common current of all retained indices. It serves as the constant `z0` in the first form of the trial
estimates; an index where the current differs from it is discarded.
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

/-- The bound on the directions outside the varying groups. -/
theorem k2_out_holds : k2_out := by
  intro htr hdisc hwU _ hcorr c0 Cu Cst C hc0 hCst
  obtain ⟨Cw, hCw, hw⟩ := hwU
  obtain ⟨K2, σ2, hσ2, H2⟩ := hdisc c0 Cu hc0
  obtain ⟨K4, σ4, hσ4, H4⟩ := htr c0 Cu Cst C hc0 hCst
  have h5pos : (0 : ℝ) < 1 / (2 * (Cst + 1)) := by positivity
  have p1 : 0 ≤ max K4 0 * (max K2 0 + 1) :=
    mul_nonneg (le_max_right _ _) (add_nonneg (le_max_right _ _) zero_le_one)
  have p2 : 0 ≤ Cw * max K2 0 := mul_nonneg hCw.le (le_max_right _ _)
  refine ⟨max K4 0 * (max K2 0 + 1) + Cw * max K2 0 + 1,
    min σ2 (min σ4 (min 1 (1 / (2 * (Cst + 1))))), lt_min hσ2 (lt_min hσ4 (lt_min one_pos h5pos)),
    fun σ hσ hσle => ?_⟩
  simp only [le_min_iff] at hσle
  obtain ⟨s2, s4, s5, s6⟩ := hσle
  obtain ⟨Q2, G2⟩ := H2 σ hσ s2
  obtain ⟨Q4, G4⟩ := H4 σ hσ s4
  have hCs : Cst * σ ^ 2 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at s6
    have : σ ^ 2 ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hCst]
  refine ⟨max Q2 (max Q4 1), fun one lam q m hA hQ T R hU => ?_⟩
  simp only [max_le_iff] at hQ
  obtain ⟨t2, t4, t5⟩ := hQ
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at t5
    linarith
  intro θ B X x n hAt
  dsimp only
  intro G hGr s hs F d hd
  obtain ⟨⟨hsys, hx, hnb, a0, ha0, hl0⟩, -⟩ := id hAt
  set ζ := zetaAt T lam θ x with hζ
  set z0 := stepVal (T.E ζ (kstar ζ)) x d with hz0
  have kcB : InBall n (kstar ζ) (kstar ζ) := by simp [InBall]
  have ret0 : Retained T R X lam ζ x n a0 := ⟨by rw [ha0]; exact kcB, hl0⟩
  -- the retained indices agree in the direction `d`
  have agree : ∀ a b : Ref, Retained T R X lam ζ x n a → Retained T R X lam ζ x n b →
      stepVal (T.E ζ a.1.1) x d = stepVal (T.E ζ b.1.1) x d := by
    intro a b ha hb
    by_cases h : ∃ g ∈ G, d ∈ g
    · obtain ⟨g, hg, hdg⟩ := h
      by_contra hne
      exact hd g hg ⟨a, b, ha, hb, d, hdg, hne⟩ hdg
    · push Not at h
      obtain ⟨-, -, -, hsame, -⟩ := hGr
      exact hsame a.1.1 b.1.1 ha.1 hb.1 d h
  have aret : ∀ a : Ref, Retained T R X lam ζ x n a → stepVal (T.E ζ a.1.1) x d = z0 := by
    intro a ha
    rw [agree a a0 ha ret0, ha0]
  have hwk := hw Cst σ hCst hσ s5 hCs s one ζ
  obtain ⟨hw1, hw2, -, -, -, hw6⟩ := hwk
  have hall : Allowed s 1 := Or.inr ⟨rfl, by rcases hs with rfl | rfl <;> intro h <;> cases h⟩
  have hsv : 0 ≤ sval σ s := by
    rcases hs with rfl | rfl
    · exact hσ.le
    · exact zero_le_one
  have supp : ∀ f : Z2 × Z2 → ℝ,
      Function.support (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * f a)
        ⊆ {a | Compatible a.1 a.2} := by
    intro f a ha
    by_contra h
    exact ha (by simp [(hw1 a.1 a.2).2 h])
  set w : Ref → ℝ := fun a => wt_a Cst σ s one ζ a.1.1 a.1.2 with hwdef
  have hw0 : ∀ a, 0 ≤ w a := fun a => (hw1 _ _).1
  have hwV : ∀ a : Ref, w a ≤ Cw * Wtail 1 ζ (toC a.1.1) := fun a =>
    le_trans (le_add_of_nonneg_right (mul_nonneg hsv (norm_nonneg _))) ((hw6 1 hall).1 a.1.1 a.1.2)
  have hws : HasSum w 1 := by
    have hsub : Function.support (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2)
        ⊆ {a | Compatible a.1 a.2} := by
      have := supp (fun _ => 1)
      simpa using this
    exact (hasSum_subtype_iff_of_support_subset hsub).2 hw2
  have hT : Etil T Cst σ s one ζ x d = ∑' a : Ref, w a * stepVal (T.E ζ a.1.1) x d :=
    (tsum_subtype_eq_of_support_subset (supp (fun a => stepVal (T.E ζ a.1) x d))).symm
  have hβ : 0 ≤ ballBeta T R X lam ζ x n :=
    add_nonneg (Real.exp_pos _).le (tsum_nonneg fun a =>
      mul_nonneg (Real.exp_pos _).le (lossS_nonneg T R X hq hcorr lam θ B x hsys hx hnb _ _))
  have herr : 0 ≤ epsOf lam q m / NN q := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  -- the discarded indices
  set D : Ref → ℝ := Set.indicator {a | ¬ Retained T R X lam ζ x n a}
    (fun a : Ref => Wtail 1 ζ (toC a.1.1) * (1 + |stepVal (T.E ζ a.1.1) x d - z0|)) with hD
  have V0 : ∀ k : Z2, 0 ≤ Wtail 1 ζ (toC k) := fun k => (Real.exp_pos _).le
  have D0 : ∀ a, 0 ≤ D a := fun a =>
    Set.indicator_nonneg (fun a _ => mul_nonneg (V0 _) (by positivity)) a
  have Dn : ∀ a : Ref, ¬ Retained T R X lam ζ x n a →
      D a = Wtail 1 ζ (toC a.1.1) * (1 + |stepVal (T.E ζ a.1.1) x d - z0|) := fun a h =>
    Set.indicator_of_mem (show a ∈ {a | ¬ Retained T R X lam ζ x n a} from h) _
  have hdis : Summable D ∧ ∑' a, D a ≤ max K2 0 * ballBeta T R X lam ζ x n := by
    have h := G2 one lam q m hA t2 T R hU θ B X x n hAt d
    dsimp only at h
    rw [← hζ, ← hz0] at h
    obtain ⟨hsum, hle⟩ := h
    constructor
    · exact summable_subtype_iff_indicator.1 hsum
    · rw [hD, ← tsum_subtype]
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ)
  obtain ⟨sD, leD⟩ := hdis
  refine ⟨agree, ?_, ?_⟩
  · let ι : Z2 → Ref := fun k => ⟨(k, k), fun i => Or.inl (sub_self _)⟩
    have inj : Function.Injective ι := fun a b h => congrArg (fun c : Ref => c.1.1) h
    have hb : ∀ k, Wtail 1 ζ (toC k) * |stepVal (T.E ζ k) x d - z0| ≤ D (ι k) := by
      intro k
      by_cases h : Retained T R X lam ζ x n (ι k)
      · have h0 : stepVal (T.E ζ k) x d = z0 := aret _ h
        rw [h0, sub_self, abs_zero, mul_zero]
        exact D0 _
      · rw [Dn _ h]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (V0 k)
    have sS : Summable (fun k => Wtail 1 ζ (toC k) * |stepVal (T.E ζ k) x d - z0|) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (V0 k) (abs_nonneg _)) hb (sD.comp_injective inj)
    have hS : ∑' k, Wtail 1 ζ (toC k) * |stepVal (T.E ζ k) x d - z0|
        ≤ max K2 0 * ballBeta T R X lam ζ x n :=
      (sS.tsum_le_tsum_of_inj ι inj (fun c _ => D0 c) hb sD).trans leD
    have h1 := (G4 one lam q m hA t4 T R hU θ s hs F x z0).1 d
    dsimp only at h1
    rw [← hζ] at h1
    have S0 : 0 ≤ ∑' k, Wtail 1 ζ (toC k) * |stepVal (T.E ζ k) x d - z0| :=
      tsum_nonneg fun k => mul_nonneg (V0 k) (abs_nonneg _)
    have h2 : K4 * (σ ^ 2 * (∑' k, Wtail 1 ζ (toC k) * |stepVal (T.E ζ k) x d - z0|)
          + epsOf lam q m / NN q)
        ≤ max K4 0 * ((max K2 0 + 1)
          * (σ ^ 2 * ballBeta T R X lam ζ x n + epsOf lam q m / NN q)) := by
      refine (mul_le_mul_of_nonneg_right (le_max_left K4 0)
        (add_nonneg (mul_nonneg (sq_nonneg _) S0) herr)).trans
        (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      nlinarith [mul_le_mul_of_nonneg_left hS (sq_nonneg σ), mul_nonneg (sq_nonneg σ) hβ,
        mul_nonneg (le_max_right K2 (0 : ℝ)) herr]
    refine h1.trans (h2.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (mul_nonneg (sq_nonneg _) hβ) herr)
  · intro a ha
    have hb : ∀ b : Ref, ‖w b * (stepVal (T.E ζ b.1.1) x d - z0)‖ ≤ Cw * D b := by
      intro b
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 b)]
      by_cases h : Retained T R X lam ζ x n b
      · rw [aret b h, sub_self, abs_zero, mul_zero]
        exact mul_nonneg hCw.le (D0 b)
      · rw [Dn b h, ← mul_assoc]
        exact mul_le_mul (hwV b) (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
          (mul_nonneg hCw.le (V0 _))
    have sδ : Summable (fun b => w b * (stepVal (T.E ζ b.1.1) x d - z0)) :=
      Summable.of_norm_bounded (sD.mul_left Cw) hb
    have hE : Etil T Cst σ s one ζ x d
        = (∑' b, w b * (stepVal (T.E ζ b.1.1) x d - z0)) + z0 := by
      have H := sδ.hasSum.add (hws.mul_right z0)
      rw [one_mul] at H
      rw [hT]
      exact (H.congr_fun fun b => by ring).tsum_eq
    have hbound : |∑' b, w b * (stepVal (T.E ζ b.1.1) x d - z0)|
        ≤ Cw * max K2 0 * ballBeta T R X lam ζ x n := by
      have h1 := tsum_of_norm_bounded (sD.mul_left Cw).hasSum hb
      rw [Real.norm_eq_abs, tsum_mul_left] at h1
      rw [mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left leD hCw.le)
    have hc := (hcorr q m T hq lam θ x 0 0).2.2.1 d
    have hEr : Eref T lam ζ x a.1.1 d = z0 + corr lam q m d := by
      rw [show Eref T lam ζ x a.1.1 d = stepVal (T.E ζ a.1.1) x d + corr lam q m d from rfl, aret a ha]
    have heq : (stepVal X.E x d - Etil T Cst σ s one ζ x d) - (stepVal X.E x d - Eref T lam ζ x a.1.1 d)
        = corr lam q m d - ∑' b, w b * (stepVal (T.E ζ b.1.1) x d - z0) := by
      rw [hE, hEr]; ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    have q1 := mul_nonneg p1 (add_nonneg hβ herr)
    have q2 := mul_nonneg p2 herr
    linarith

#print axioms k2_out_holds

end FinalRotors
