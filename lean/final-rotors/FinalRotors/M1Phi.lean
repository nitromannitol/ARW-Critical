/-
Symmetry in final rotors, the cost average lemma (`phiPiece`): the function `Φ`. It is minus the weighted
mean of `(ζ - k) · (ℓ - ζ)`: the frozen sum over pairs of references is this because one of the two
weighted means vanishes, `eqCov` gives its integral, and the upper half of the weight tail bounds its bounds.
-/
import FinalRotors.M1
import FinalRotors.WtailSums

namespace FinalRotors

namespace PhiPiece

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory

private theorem w0_shift (one : Bool) (y : ℂ) (k ℓ g : Z2) :
    w0 one (y + toC g) (k + g) (ℓ + g) = w0 one y k ℓ := by
  have e : ∀ i : Fin 2, (![(y + toC g).re, (y + toC g).im] : Fin 2 → ℝ) i
      = ![y.re, y.im] i + (g i : ℝ) := by
    intro i
    fin_cases i <;> simp [toC]
  have h1 : ∀ a b c : ℤ, a + c = b + c - 1 ↔ a = b - 1 := fun a b c => by omega
  have h2 : ∀ a b c : ℤ, a + c = b + c + 1 ↔ a = b + 1 := fun a b c => by omega
  unfold w0
  simp only [e, Pi.add_apply, round_add_intCast, Int.floor_add_intCast, add_left_inj, h1, h2,
    Int.cast_add, add_sub_add_right_eq_sub]

private theorem wt_shift (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) (k ℓ g : Z2) :
    wt_a Cst σ s one (ζ + toC g) (k + g) (ℓ + g) = wt_a Cst σ s one ζ k ℓ := by
  unfold wt_a
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [add_sub_right_comm, w0_shift]

private def shiftRef (g : Z2) : Ref ≃ Ref where
  toFun a := ⟨(a.1.1 + g, a.1.2 + g), fun i => by
    have := a.2 i
    simp only [Pi.add_apply]
    omega⟩
  invFun a := ⟨(a.1.1 - g, a.1.2 - g), fun i => by
    have := a.2 i
    simp only [Pi.sub_apply]
    omega⟩
  left_inv a := Subtype.ext (by simp)
  right_inv a := Subtype.ext (by simp)

private theorem offDot_shift (ζ : ℂ) (k ℓ g : Z2) :
    offDot (ζ + toC g) (k + g, ℓ + g) = offDot ζ (k, ℓ) := by
  have e : ∀ j : Z2, toC (j + g) = toC j + toC g := fun j => by
    apply Complex.ext <;> simp [toC]
  simp only [offDot, e]
  rw [show ζ + toC g - (toC k + toC g) = ζ - toC k by ring,
    show toC ℓ + toC g + hhalf - (ζ + toC g) = toC ℓ + hhalf - ζ by ring]

private noncomputable def term (Cst σ : ℝ) (s : Scale) (one : Bool) (a : Ref) (ζ : ℂ) : ℝ :=
  wt_a Cst σ s one ζ a.1.1 a.1.2 * offDot ζ a.1

private noncomputable def Phi (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) : ℝ :=
  -∑' a : Ref, term Cst σ s one a ζ

private theorem Phi_shift (Cst σ : ℝ) (s : Scale) (one : Bool) (ζ : ℂ) (g : Z2) :
    Phi Cst σ s one (ζ + toC g) = Phi Cst σ s one ζ := by
  unfold Phi
  rw [← (shiftRef g).tsum_eq (fun a => term Cst σ s one a (ζ + toC g))]
  congr 1
  refine tsum_congr fun a => ?_
  simp only [term, shiftRef, Equiv.coe_fn_mk]
  rw [wt_shift, offDot_shift]

private theorem abs_dot_le (u v : ℂ) : |u.re * v.re + u.im * v.im| ≤ ‖u‖ * ‖v‖ := by
  have e : u.re * v.re + u.im * v.im = (u * (starRingEnd ℂ) v).re := by simp [Complex.mul_re]
  rw [e]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])

/-- The second label minus the first is a half-diagonal. -/
private theorem norm_diag_le (a : Ref) : ‖toC a.1.2 + hhalf - toC a.1.1‖ ≤ 1 := by
  have h : ∀ i, |((a.1.2 i : ℤ) : ℝ) + 1 / 2 - (a.1.1 i : ℝ)| ≤ 1 / 2 := by
    intro i
    rw [abs_le]
    rcases a.2 i with h | h
    · have e : (a.1.2 i : ℝ) - (a.1.1 i : ℝ) = 0 := by exact_mod_cast h
      constructor <;> linarith
    · have e : (a.1.2 i : ℝ) - (a.1.1 i : ℝ) = -1 := by exact_mod_cast h
      constructor <;> linarith
  have re : (toC a.1.2 + hhalf - toC a.1.1).re = (a.1.2 0 : ℝ) + 1 / 2 - a.1.1 0 := by
    simp [toC, hhalf]
  have im : (toC a.1.2 + hhalf - toC a.1.1).im = (a.1.2 1 : ℝ) + 1 / 2 - a.1.1 1 := by
    simp [toC, hhalf]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [re, im]
  linarith [h 0, h 1]

private theorem norm_second_le (ζ : ℂ) (a : Ref) :
    ‖toC a.1.2 + hhalf - ζ‖ ≤ ‖ζ - toC a.1.1‖ + 1 := by
  have e : toC a.1.2 + hhalf - ζ = (toC a.1.2 + hhalf - toC a.1.1) - (ζ - toC a.1.1) := by ring
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith [norm_diag_le a])

private theorem abs_offDot_le (ζ : ℂ) (a : Ref) :
    |offDot ζ a.1| ≤ (1 + ‖ζ - toC a.1.1‖) ^ 2 := by
  refine (abs_dot_le _ _).trans ?_
  have h0 := norm_nonneg (ζ - toC a.1.1)
  have := mul_le_mul_of_nonneg_left (norm_second_le ζ a) h0
  nlinarith

private theorem offDot_move {ζ ζ' : ℂ} (h : ‖ζ' - ζ‖ ≤ 1 / 2) (a : Ref) :
    |offDot ζ' a.1 - offDot ζ a.1| ≤ 2 * ‖ζ' - ζ‖ * (1 + ‖ζ - toC a.1.1‖) ^ 2 := by
  have e : offDot ζ' a.1 - offDot ζ a.1
      = ((ζ' - ζ).re * (toC a.1.2 + hhalf - ζ').re + (ζ' - ζ).im * (toC a.1.2 + hhalf - ζ').im)
        - ((ζ - toC a.1.1).re * (ζ' - ζ).re + (ζ - toC a.1.1).im * (ζ' - ζ).im) := by
    simp only [offDot, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    ring
  have hK : ‖ζ' - toC a.1.1‖ ≤ ‖ζ - toC a.1.1‖ + 1 / 2 := by
    have := norm_sub_le_norm_sub_add_norm_sub ζ' ζ (toC a.1.1)
    linarith
  have h0 := norm_nonneg (ζ - toC a.1.1)
  have hL := norm_second_le ζ' a
  rw [e]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_dot_le _ _) (abs_dot_le _ _)).trans ?_
  have h1 : ‖toC a.1.2 + hhalf - ζ'‖ + ‖ζ - toC a.1.1‖ ≤ 2 * (1 + ‖ζ - toC a.1.1‖) ^ 2 := by
    nlinarith
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (ζ' - ζ))
  linear_combination this

private theorem wtail_near {ζ z t : ℂ} (h : ‖z - ζ‖ ≤ 1 / 2) :
    Wtail (1 / 32) z t ≤ 2 * Wtail (1 / 32) ζ t := by
  have e : Wtail (1 / 32) z t = Wtail (1 / 32) ζ (t + (ζ - z)) := by
    unfold Wtail
    rw [show (t + (ζ - z)).re - ζ.re = t.re - z.re by rw [Complex.add_re, Complex.sub_re]; ring,
      show (t + (ζ - z)).im - ζ.im = t.im - z.im by rw [Complex.add_im, Complex.sub_im]; ring]
  rw [e]
  refine (WtailSums.shift (by norm_num) ζ t (ζ - z)).trans
    (mul_le_mul_of_nonneg_right ?_ (WtailSums.nonneg _ _ _))
  have hre : |(ζ - z).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm _).trans (by rwa [norm_sub_rev])
  have him : |(ζ - z).im| ≤ 1 / 2 :=
    (Complex.abs_im_le_norm _).trans (by rwa [norm_sub_rev])
  have h3 : Real.exp (1 / 32) ≤ 2 := by
    have h32 : |(1 / 32 : ℝ)| = 1 / 32 := abs_of_nonneg (by norm_num)
    have := Real.abs_exp_sub_one_le (x := 1 / 32) (by rw [h32]; norm_num)
    rw [h32] at this
    have := (le_abs_self _).trans this
    linarith
  exact (Real.exp_le_exp.2 (by linarith)).trans h3

/-- One term of `Φ` moves by `O(W (1 + |ζ - k|)² / σ)` per unit of distance. -/
private theorem term_move {C Cst σ : ℝ} {s : Scale} {one : Bool} (a : Ref) (hC : 0 < C)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (h0 : ∀ ζ, 0 ≤ wt_a Cst σ s one ζ a.1.1 a.1.2)
    (hd : ∀ ζ, DifferentiableAt ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) ζ)
    (hU : ∀ ζ, wt_a Cst σ s one ζ a.1.1 a.1.2
        + sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) ζ‖
          ≤ C * Wtail (1 / 32) ζ (toC a.1.1))
    {ζ ζ' : ℂ} (h : ‖ζ' - ζ‖ ≤ 1 / 2) :
    |term Cst σ s one a ζ' - term Cst σ s one a ζ|
      ≤ 10 * C / σ * ‖ζ' - ζ‖
        * (Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖ζ - toC a.1.1‖) ^ 2) := by
  have hs : σ ≤ sval σ s := by cases s <;> simp only [sval] <;> linarith
  have hW : 0 < Wtail (1 / 32) ζ (toC a.1.1) := Real.exp_pos _
  have key : ∀ z ∈ Metric.closedBall ζ ‖ζ' - ζ‖,
      ‖fderiv ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) z‖
        ≤ 2 * C * Wtail (1 / 32) ζ (toC a.1.1) / σ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (hU z).trans (mul_le_mul_of_nonneg_left (wtail_near (hz.trans h)) hC.le)
    have h2 := mul_le_mul_of_nonneg_right hs
      (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) z))
    rw [le_div_iff₀ hσ]
    have := h0 z
    linarith
  have hmem : ζ ∈ Metric.closedBall ζ ‖ζ' - ζ‖ := Metric.mem_closedBall_self (norm_nonneg _)
  have hmem' : ζ' ∈ Metric.closedBall ζ ‖ζ' - ζ‖ := by rw [Metric.mem_closedBall, dist_eq_norm]
  have mvt := (convex_closedBall ζ ‖ζ' - ζ‖).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => wt_a Cst σ s one z a.1.1 a.1.2) (fun z _ => hd z) key hmem hmem'
  rw [Real.norm_eq_abs] at mvt
  have hw : wt_a Cst σ s one ζ a.1.1 a.1.2 ≤ C * Wtail (1 / 32) ζ (toC a.1.1) := by
    have := mul_nonneg (hσ.le.trans hs)
      (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) ζ))
    have := hU ζ
    linarith
  have hg : |offDot ζ' a.1| ≤ 4 * (1 + ‖ζ - toC a.1.1‖) ^ 2 := by
    refine (abs_offDot_le ζ' a).trans ?_
    have hK : ‖ζ' - toC a.1.1‖ ≤ ‖ζ - toC a.1.1‖ + 1 / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub ζ' ζ (toC a.1.1)
      linarith
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖ζ' - toC a.1.1‖)
      (show 1 + ‖ζ' - toC a.1.1‖ ≤ 2 * (1 + ‖ζ - toC a.1.1‖) by
        linarith [norm_nonneg (ζ - toC a.1.1)]) 2
    linear_combination this
  have hdg := offDot_move h a
  have e : term Cst σ s one a ζ' - term Cst σ s one a ζ
      = (wt_a Cst σ s one ζ' a.1.1 a.1.2 - wt_a Cst σ s one ζ a.1.1 a.1.2) * offDot ζ' a.1
        + wt_a Cst σ s one ζ a.1.1 a.1.2 * (offDot ζ' a.1 - offDot ζ a.1) := by
    unfold term
    ring
  have t1 := mul_le_mul mvt hg (abs_nonneg _) (by positivity)
  have t2 := mul_le_mul hw hdg (abs_nonneg _) (by positivity)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (h0 ζ)]
  refine (add_le_add t1 t2).trans ?_
  set P : ℝ := C * ‖ζ' - ζ‖ * (Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖ζ - toC a.1.1‖) ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  have hP1 : P ≤ P / σ := by
    rw [le_div_iff₀ hσ]
    exact mul_le_of_le_one_right hP0 hσ1
  have lhs : 2 * C * Wtail (1 / 32) ζ (toC a.1.1) / σ * ‖ζ' - ζ‖
        * (4 * (1 + ‖ζ - toC a.1.1‖) ^ 2)
      + C * Wtail (1 / 32) ζ (toC a.1.1) * (2 * ‖ζ' - ζ‖ * (1 + ‖ζ - toC a.1.1‖) ^ 2)
      = 8 * (P / σ) + 2 * P := by
    rw [hP]
    ring
  have rhs : 10 * C / σ * ‖ζ' - ζ‖
        * (Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖ζ - toC a.1.1‖) ^ 2) = 10 * (P / σ) := by
    rw [hP]
    ring
  rw [lhs, rhs]
  linarith

private theorem restrict {β : Type*} [AddCommMonoid β] [TopologicalSpace β] {f : Z2 × Z2 → β}
    (h : ∀ a : Z2 × Z2, ¬ Compatible a.1 a.2 → f a = 0) {x : β} (hf : HasSum f x) :
    HasSum (fun a : Ref => f a.1) x :=
  (Subtype.val_injective.hasSum_iff fun a ha => h a fun hc => ha ⟨⟨a, hc⟩, rfl⟩).2 hf

private theorem hasSum_prod {f g : Ref → ℝ} {x y : ℝ} (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun ab : Ref × Ref => f ab.1 * g ab.2) (x * y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

end PhiPiece

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory

open PhiPiece in
theorem phiPiece_holds : phiPiece := by
  intro hup hcov Cst hCst
  obtain ⟨C, hC, hup⟩ := hup
  obtain ⟨hmeans, hcov, -⟩ := hcov
  obtain ⟨S, hS0, hS⟩ := WtailSums.sum_Ref (by norm_num : (0 : ℝ) < 1 / 32) 2
  refine ⟨10 * C * S, fun σ hσ hσ1 hcst s one => ?_⟩
  have hU := fun ζ => hup Cst σ hCst hσ hσ1 hcst s one ζ
  have hw0 : ∀ (ζ : ℂ) (a : Ref), 0 ≤ wt_a Cst σ s one ζ a.1.1 a.1.2 :=
    fun ζ a => ((hU ζ).1 _ _).1
  have hv : ∀ (ζ : ℂ) (a : Z2 × Z2), ¬ Compatible a.1 a.2 → wt_a Cst σ s one ζ a.1 a.2 = 0 :=
    fun ζ a h => ((hU ζ).1 _ _).2 h
  have htail : ∀ (ζ : ℂ) (a : Ref), wt_a Cst σ s one ζ a.1.1 a.1.2
        + sval σ s * ‖fderiv ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) ζ‖
      ≤ C * Wtail (1 / 32) ζ (toC a.1.1) :=
    fun ζ a => ((hU ζ).2.2.2.2.2 (1 / 32) (Or.inl rfl)).1 _ _
  -- the majorant
  have hm : ∀ ζ : ℂ, Summable (fun a : Ref => Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖ζ - toC a.1.1‖) ^ 2)
      ∧ ∑' a : Ref, Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖ζ - toC a.1.1‖) ^ 2 ≤ S := by
    intro ζ
    simp only [norm_sub_rev ζ]
    exact hS ζ
  have hterm : ∀ (ζ : ℂ) (a : Ref), ‖term Cst σ s one a ζ‖
      ≤ C * (Wtail (1 / 32) ζ (toC a.1.1) * (1 + ‖ζ - toC a.1.1‖) ^ 2) := by
    intro ζ a
    have hsv : 0 ≤ sval σ s := by cases s <;> simp only [sval] <;> linarith
    have hw : wt_a Cst σ s one ζ a.1.1 a.1.2 ≤ C * Wtail (1 / 32) ζ (toC a.1.1) := by
      have := mul_nonneg hsv (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z a.1.1 a.1.2) ζ))
      have := htail ζ a
      linarith
    rw [Real.norm_eq_abs, term, abs_mul, abs_of_nonneg (hw0 ζ a), ← mul_assoc]
    exact mul_le_mul hw (abs_offDot_le ζ a) (abs_nonneg _)
      (mul_nonneg hC.le (WtailSums.nonneg _ _ _))
  have hsum : ∀ ζ : ℂ, Summable (fun a : Ref => term Cst σ s one a ζ) := fun ζ =>
    Summable.of_norm_bounded ((hm ζ).1.mul_left C) (hterm ζ)
  have hbound : ∀ ζ : ℂ, |Phi Cst σ s one ζ| ≤ C * S := by
    intro ζ
    have sn : Summable fun a : Ref => ‖term Cst σ s one a ζ‖ :=
      ((hm ζ).1.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm ζ)
    rw [Phi, abs_neg, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum (hterm ζ) ((hm ζ).1.mul_left C)).trans ?_)
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hm ζ).2 hC.le
  have hCS : 0 ≤ C * S := mul_nonneg hC.le hS0
  refine ⟨Phi Cst σ s one, fun z => ⟨?_, ?_⟩, fun z => (hbound z).trans (by linarith),
    fun z z' => ?_, ?_, fun ζ => ?_⟩
  · have e : (1 : ℂ) = toC ![1, 0] := by apply Complex.ext <;> simp [toC]
    rw [e, Phi_shift]
  · have e : I = toC ![0, 1] := by apply Complex.ext <;> simp [toC]
    rw [e, Phi_shift]
  · rcases le_or_gt ‖z - z'‖ (1 / 2) with h | h
    · have h' : ‖z - z'‖ ≤ 1 / 2 := h
      have hmv : ∀ a : Ref, ‖term Cst σ s one a z - term Cst σ s one a z'‖
          ≤ 10 * C / σ * ‖z - z'‖
            * (Wtail (1 / 32) z' (toC a.1.1) * (1 + ‖z' - toC a.1.1‖) ^ 2) := fun a =>
        term_move a hC hσ hσ1 (fun ζ => hw0 ζ a) (fun ζ => (hU ζ).2.2.1 _ _) (fun ζ => htail ζ a) h'
      have maj := (hm z').1.mul_left (10 * C / σ * ‖z - z'‖)
      have sn : Summable fun a : Ref => ‖term Cst σ s one a z - term Cst σ s one a z'‖ :=
        maj.of_nonneg_of_le (fun _ => norm_nonneg _) hmv
      have e : Phi Cst σ s one z - Phi Cst σ s one z'
          = -∑' a : Ref, (term Cst σ s one a z - term Cst σ s one a z') := by
        rw [(hsum z).tsum_sub (hsum z'), Phi, Phi]
        ring
      rw [e, abs_neg, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum hmv maj).trans ?_)
      rw [tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left (hm z').2 (by positivity)).trans (le_of_eq ?_)
      ring
    · have h2 : |Phi Cst σ s one z - Phi Cst σ s one z'| ≤ 2 * (C * S) :=
        (abs_sub _ _).trans (by linarith [hbound z, hbound z'])
      have h3 : C * S ≤ C * S / σ := by
        rw [le_div_iff₀ hσ]
        exact mul_le_of_le_one_right hCS hσ1
      have h4 := mul_le_mul h3 h.le (by norm_num) (div_nonneg hCS hσ.le)
      have h5 : 0 ≤ C * S / σ * ‖z - z'‖ := mul_nonneg (div_nonneg hCS hσ.le) (norm_nonneg _)
      have e : 10 * C * S / σ * ‖z - z'‖ = 10 * (C * S / σ * ‖z - z'‖) := by ring
      rw [e]
      linarith
  · have e : (fun z : ℂ => ∑' a : Ref, term Cst σ s one a z)
        = fun z : ℂ => ∑' a : Z2 × Z2, wt_a Cst σ s one z a.1 a.2 * offDot z a := by
      funext z
      refine Subtype.val_injective.tsum_eq (f := fun a : Z2 × Z2 => wt_a Cst σ s one z a.1 a.2 * offDot z a)
        fun a ha => ?_
      have hc : Compatible a.1 a.2 := by
        by_contra h
        exact ha (by simp [hv z a h])
      exact ⟨⟨a, hc⟩, rfl⟩
    unfold Phi
    rw [integral_neg, e, (hcov Cst σ hCst hσ hσ1 hcst s one).2, neg_neg]
  · obtain ⟨K, L, hK, hL, h0⟩ : ∃ K L : ℂ,
        HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s one ζ a.1 a.2 : ℂ) * (ζ - toC a.1)) K ∧
        HasSum (fun a : Z2 × Z2 => (wt_a Cst σ s one ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ)) L ∧
        (K = 0 ∨ L = 0) := by
      obtain ⟨φ, -, -, -, -, h⟩ := hmeans Cst σ hCst hσ hσ1 hcst s
      obtain ⟨h1, h2, h3, h4⟩ := h ζ
      cases one
      · exact ⟨_, _, h3, h4, Or.inl rfl⟩
      · exact ⟨_, _, h1, h2, Or.inr rfl⟩
    have hw : HasSum (fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2) 1 :=
      restrict (f := fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2) (hv ζ) (hU ζ).2.1
    have hK' := restrict (f := fun a : Z2 × Z2 => (wt_a Cst σ s one ζ a.1 a.2 : ℂ) * (ζ - toC a.1))
      (fun a h => by simp [hv ζ a h]) hK
    have hL' := restrict
      (f := fun a : Z2 × Z2 => (wt_a Cst σ s one ζ a.1 a.2 : ℂ) * (toC a.2 + hhalf - ζ))
      (fun a h => by simp [hv ζ a h]) hL
    have Kre : HasSum (fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2 * (ζ - toC a.1.1).re) K.re := by
      simpa only [Complex.re_ofReal_mul] using Complex.hasSum_re hK'
    have Kim : HasSum (fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2 * (ζ - toC a.1.1).im) K.im := by
      simpa only [Complex.im_ofReal_mul] using Complex.hasSum_im hK'
    have Lre : HasSum (fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2
        * (toC a.1.2 + hhalf - ζ).re) L.re := by
      simpa only [Complex.re_ofReal_mul] using Complex.hasSum_re hL'
    have Lim : HasSum (fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2
        * (toC a.1.2 + hhalf - ζ).im) L.im := by
      simpa only [Complex.im_ofReal_mul] using Complex.hasSum_im hL'
    have hT := (hsum ζ).hasSum
    have all := ((((hasSum_prod hT hw).add (hasSum_prod hw hT)).sub
      ((hasSum_prod Kre Lre).add (hasSum_prod Kim Lim))).sub
      ((hasSum_prod Lre Kre).add (hasSum_prod Lim Kim))).mul_left (-(1 / 2) : ℝ)
    have val : Phi Cst σ s one ζ
        = -(1 / 2) * ((∑' a : Ref, term Cst σ s one a ζ) * 1 + 1 * (∑' a : Ref, term Cst σ s one a ζ)
          - (K.re * L.re + K.im * L.im) - (L.re * K.re + L.im * K.im)) := by
      unfold Phi
      rcases h0 with rfl | rfl <;> simp only [Complex.zero_re, Complex.zero_im] <;> ring
    rw [val]
    refine all.congr_fun fun ab => ?_
    have re : ∀ a : Ref, (ζ - toC a.1.1).re = ζ.re - a.1.1 0 := fun a => by simp [toC]
    have im : ∀ a : Ref, (ζ - toC a.1.1).im = ζ.im - a.1.1 1 := fun a => by simp [toC]
    have re' : ∀ a : Ref, (toC a.1.2 + hhalf - ζ).re = a.1.2 0 + 1 / 2 - ζ.re := fun a => by
      simp [toC, hhalf]
    have im' : ∀ a : Ref, (toC a.1.2 + hhalf - ζ).im = a.1.2 1 + 1 / 2 - ζ.im := fun a => by
      simp [toC, hhalf]
    simp only [term, offDot, mixMass, re, im, re', im']
    push_cast
    ring

end FinalRotors

#print axioms FinalRotors.phiPiece_holds
