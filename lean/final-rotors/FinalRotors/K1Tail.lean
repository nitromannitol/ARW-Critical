/-
Symmetry in final rotors: the two ends of the first half of the proof of the half-error bound.
Where the stack loss against a base reference is positive, the three products at the vertex cost `τ 𝓛`
(`k1_base_holds`), and the tail of the radius of the good ball sums over a box (`k1_tail_holds`).
-/
import FinalRotors.K1
import FinalRotors.E1Sync
import FinalRotors.R0
import FinalRotors.WtailSums

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K1Tail

/-- A function on the integers with steps of at most one moves at most as far as its argument. -/
theorem int_lip (g : ℤ → ℝ) (h : ∀ n, |g (n + 1) - g n| ≤ 1) (m n : ℤ) :
    |g n - g m| ≤ |((n - m : ℤ) : ℝ)| := by
  have up : ∀ (a : ℤ) (t : ℕ), |g (a + t) - g a| ≤ t := by
    intro a t
    induction t with
    | zero => simp
    | succ t ih =>
      have s := h (a + t)
      have e : a + ((t + 1 : ℕ) : ℤ) = a + t + 1 := by push_cast; ring
      rw [e]
      have := abs_sub_le (g (a + t + 1)) (g (a + t)) (g a)
      push_cast
      linarith
  rcases le_total m n with hmn | hmn
  · obtain ⟨t, rfl⟩ := Int.le.dest hmn
    refine (up m t).trans_eq ?_
    rw [add_sub_cancel_left, Int.cast_natCast, Nat.abs_cast]
  · obtain ⟨t, rfl⟩ := Int.le.dest hmn
    rw [abs_sub_comm]
    refine (up n t).trans_eq ?_
    rw [show n - (n + (t : ℤ)) = -(t : ℤ) by ring, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]

/-- The reference currents differ at a vertex by at most the `ℓ¹` distance of the labels. -/
theorem cur_lip {q m : Z2} (T : TorusFields q m)
    (hv : ∀ (ζ : ℂ) (x k k' : Z2), Nbr k k' →
      let C := fun d => stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d
      C = 0 ∨ UnitTurn C)
    (ζ : ℂ) (x : Z2) (d : Fin 4) (k k' : Z2) :
    |stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d| ≤ M0.nl (k' - k) := by
  have key : ∀ C : Fin 4 → ℝ, C = 0 ∨ UnitTurn C → |C d| ≤ 1 := by
    rintro C (rfl | ⟨a, b, -, ha, hb, h0⟩)
    · simp
    · by_cases da : d = a
      · rw [da, ha, abs_one]
      by_cases db : d = b
      · rw [db, hb, abs_neg, abs_one]
      · rw [h0 d da db]; simp
  have unit : ∀ k k', Nbr k k' → |stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d| ≤ 1 :=
    fun k k' h => key _ (hv ζ x k k' h)
  have h0 := int_lip (fun n => stepVal (T.E ζ ![n, k 1]) x d)
    (fun n => unit ![n, k 1] ![n + 1, k 1] ⟨0, Or.inl (by
      funext i; fin_cases i <;> simp [unitStep])⟩) (k 0) (k' 0)
  have h1 := int_lip (fun n => stepVal (T.E ζ ![k' 0, n]) x d)
    (fun n => unit ![k' 0, n] ![k' 0, n + 1] ⟨1, Or.inl (by
      funext i; fin_cases i <;> simp [unitStep])⟩) (k 1) (k' 1)
  have ek : ![k 0, k 1] = k := by funext i; fin_cases i <;> rfl
  have ek' : ![k' 0, k' 1] = k' := by funext i; fin_cases i <;> rfl
  simp only [ek, ek'] at h0 h1
  refine (abs_sub_le _ (stepVal (T.E ζ ![k' 0, k 1]) x d) _).trans ?_
  rw [add_comm]
  exact add_le_add h0 h1

/-- The distance from the nearest site against the distance from `ζ`. -/
theorem nl_le (ζ : ℂ) (k : Z2) : M0.nl (k - kstar ζ) ≤ 2 * ‖toC k - ζ‖ + 1 := by
  have h : ∀ (a : ℤ) (t : ℝ), |((a - round t : ℤ) : ℝ)| ≤ |(a : ℝ) - t| + 1 / 2 := by
    intro a t
    have h1 := abs_sub_le (a : ℝ) t (round t : ℝ)
    push_cast
    linarith [abs_sub_round t]
  have h0 := h (k 0) ζ.re
  have h1 := h (k 1) ζ.im
  have r := Complex.abs_re_le_norm (toC k - ζ)
  have i := Complex.abs_im_le_norm (toC k - ζ)
  have re : (toC k - ζ).re = (k 0 : ℝ) - ζ.re := by simp [toC]
  have im : (toC k - ζ).im = (k 1 : ℝ) - ζ.im := by simp [toC]
  have e0 : (k - kstar ζ) 0 = k 0 - round ζ.re := by simp [kstar]
  have e1 : (k - kstar ζ) 1 = k 1 - round ζ.im := by simp [kstar]
  rw [re] at r
  rw [im] at i
  unfold M0.nl
  rw [e0, e1]
  linarith

/-- The weight at the nearest site is bounded below. -/
theorem le_Wtail_kstar (ζ : ℂ) : Real.exp (-1) ≤ Wtail 1 ζ (toC (kstar ζ)) := by
  unfold Wtail
  rw [Real.exp_le_exp]
  have re : (toC (kstar ζ)).re = (round ζ.re : ℝ) := by simp [toC, kstar]
  have im : (toC (kstar ζ)).im = (round ζ.im : ℝ) := by simp [toC, kstar]
  have h0 := abs_sub_round ζ.re
  have h1 := abs_sub_round ζ.im
  rw [abs_sub_comm] at h0 h1
  rw [re, im]
  linarith

theorem abs_pdir_le (d t : Fin 4) : |pdir d t| ≤ 1 := by
  unfold pdir
  have h : ((d - t : Fin 4).val : ℝ) ≤ 4 := by exact_mod_cast (d - t : Fin 4).isLt.le
  have h0 : (0 : ℝ) ≤ ((d - t : Fin 4).val : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- At a vertex of the region whose neighbours are in it, the true current differs from a corrected
reference current by integers that add to zero. -/
theorem int_diff {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (h1 : e1_true) (h2 : e1_corr) (lam θ : ℂ)
    (B : Set Z2) (X : Sys) (hX : IsSystem B lam θ X) (x : Z2) (hx : x ∈ B) (hn : ∀ d, x + step d ∈ B)
    (k : Z2) : ∃ A : Fin 4 → ℤ, (∀ d, stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d = (A d : ℝ)) ∧
      ∑ d, A d = 0 := by
  obtain ⟨c1, -, -, c4, -⟩ := h2 q m T hq lam θ x k k
  have t := h1 q m T hq lam θ B X hX
  have m0 : x - unitStep 0 ∈ B := by
    have e : x + step 2 = x - unitStep 0 := by
      funext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
    exact e ▸ hn 2
  have m1 : x - unitStep 1 ∈ B := by
    have e : x + step 3 = x - unitStep 1 := by
      funext i; fin_cases i <;> simp [step, unitStep, sub_eq_add_neg]
    exact e ▸ hn 3
  have int : ∀ d, ∃ n : ℤ, stepVal X.E x d - stepVal (syncE T lam θ k) x d = (n : ℝ) := by
    intro d
    have neg : ∀ (i : Fin 2) (y : Z2), y ∈ B → ∃ n : ℤ, -X.E i y - -syncE T lam θ k i y = (n : ℝ) := by
      intro i y hy
      obtain ⟨n, hn⟩ := (t i y hy).1 k
      exact ⟨-n, by push_cast; linarith⟩
    fin_cases d
    · exact (t 0 x hx).1 k
    · exact (t 1 x hx).1 k
    · exact neg 0 _ m0
    · exact neg 1 _ m1
  choose A hA using int
  have hA' : ∀ d, stepVal X.E x d - Eref T lam (zetaAt T lam θ x) x k d = (A d : ℝ) := fun d => by
    rw [c1 d]; exact hA d
  refine ⟨A, hA', ?_⟩
  have s : ∑ d : Fin 4, (A d : ℝ) = 0 := by
    simp only [← hA', Finset.sum_sub_distrib]
    rw [E1Sync.sum_stepVal, hX.solenoidal x hx hn, c4, sub_zero]
  exact_mod_cast s

/-- A weighted mean of a function that grows at most linearly, with weights under the tail. -/
theorem mean_bound {S : ℝ}
    (hS : ∀ (ζ : ℂ) (C : ℝ) (f : Ref → ℝ), 0 ≤ C → (∀ a, |f a| ≤ C * (1 + ‖toC a.1.1 - ζ‖) ^ 1) →
      Summable (fun a : Ref => Wtail 1 ζ (toC a.1.1) * f a) ∧
      |∑' a : Ref, Wtail 1 ζ (toC a.1.1) * f a| ≤ C * S)
    (ζ : ℂ) (w f : Ref → ℝ) (c Cw : ℝ) (hCw : 0 ≤ Cw) (w0 : ∀ a, 0 ≤ w a)
    (wle : ∀ a, w a ≤ Cw * Wtail 1 ζ (toC a.1.1)) (w1 : HasSum w 1)
    (hf : ∀ a, |f a - c| ≤ 2 * (1 + ‖toC a.1.1 - ζ‖)) :
    Summable (fun a => w a * f a) ∧ |c - ∑' a, w a * f a| ≤ Cw * (2 * S) := by
  obtain ⟨s, le⟩ := hS ζ 2 (fun a => |f a - c|) (by norm_num) fun a => by
    rw [abs_abs, pow_one]; exact hf a
  have pt : ∀ a, |w a * (f a - c)| ≤ Cw * (Wtail 1 ζ (toC a.1.1) * |f a - c|) := by
    intro a
    rw [abs_mul, abs_of_nonneg (w0 a), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wle a) (abs_nonneg _)
  have sa : Summable fun a => |w a * (f a - c)| :=
    (s.mul_left Cw).of_nonneg_of_le (fun _ => abs_nonneg _) pt
  have sd : Summable fun a => w a * (f a - c) := sa.of_abs
  have e : (fun a => w a * f a) = fun a => w a * (f a - c) + w a * c := by
    funext a; ring
  have sw : Summable fun a => w a * f a := e ▸ sd.add (w1.summable.mul_right c)
  refine ⟨sw, ?_⟩
  have v : ∑' a, w a * f a = ∑' a, w a * (f a - c) + c := by
    rw [e, sd.tsum_add (w1.summable.mul_right c), tsum_mul_right, w1.tsum_eq, one_mul]
  rw [v, show c - (∑' a, w a * (f a - c) + c) = -∑' a, w a * (f a - c) by ring, abs_neg]
  have n : |∑' a, w a * (f a - c)| ≤ ∑' a, |w a * (f a - c)| := by
    have h := norm_tsum_le_tsum_norm (f := fun a => w a * (f a - c)) (by simpa only [Real.norm_eq_abs] using sa)
    simpa only [Real.norm_eq_abs] using h
  refine n.trans ((sa.tsum_le_tsum pt (s.mul_left Cw)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans le) hCw

/-- The stack loss against a base reference is at most `e 𝓛`, once it is at least one and the currents of
the references grow linearly. -/
theorem loss_le_calL {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (lam ζ : ℂ) (x : Z2)
    (CL : ℝ) (CL0 : 0 ≤ CL) (a0 : Ref) (ha0 : a0.1.1 = kstar ζ) (D1 : 1 ≤ lossS T R X lam ζ x a0.1.1 a0.1.2)
    (nonneg : ∀ a : Ref, 0 ≤ lossS T R X lam ζ x a.1.1 a.1.2)
    (base : ∀ d, |stepVal X.E x d - Eref T lam ζ x a0.1.1 d| ≤ 2 * CL * lossS T R X lam ζ x a0.1.1 a0.1.2)
    (near : ∀ (d : Fin 4) (a : Ref), |stepVal (T.E ζ a.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d|
      ≤ 2 * (1 + ‖toC a.1.1 - ζ‖))
    (summ : ∀ C : ℝ, 0 ≤ C → (∀ a : Ref, |lossS T R X lam ζ x a.1.1 a.1.2| ≤ C * (1 + ‖toC a.1.1 - ζ‖) ^ 2) →
      Summable fun a : Ref => Wtail 1 ζ (toC a.1.1) * lossS T R X lam ζ x a.1.1 a.1.2) :
    lossS T R X lam ζ x a0.1.1 a0.1.2 ≤ Real.exp 1 * calL T R X lam ζ x := by
  set D0 := lossS T R X lam ζ x a0.1.1 a0.1.2 with hD0
  have D00 : 0 ≤ D0 := zero_le_one.trans D1
  have four : ∀ (u v : Fin 4 → ℝ) (a b : ℝ), 0 ≤ a → (∀ d, |u d| ≤ a) → (∀ d, |v d| ≤ b) →
      |∑ d : Fin 4, u d * v d| ≤ 4 * (a * b) := by
    intro u v a b a0' hu hv'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => a * b) fun d _ => ?_).trans_eq (by simp)
    rw [abs_mul]
    exact mul_le_mul (hu d) (hv' d) (abs_nonneg _) a0'
  set P : ℝ := 2 * CL * D0 + 2 with hP
  have P2 : 2 ≤ P := by
    have : 0 ≤ 2 * CL * D0 := mul_nonneg (by linarith only [CL0]) D00
    linarith only [this, hP]
  have grow : ∀ a : Ref, |lossS T R X lam ζ x a.1.1 a.1.2|
      ≤ (4 * (P * (2 + P))) * (1 + ‖toC a.1.1 - ζ‖) ^ 2 := by
    intro a
    set r : ℝ := 1 + ‖toC a.1.1 - ζ‖ with hr
    have r1 : 1 ≤ r := le_add_of_nonneg_right (norm_nonneg _)
    have u : ∀ d, |stepVal X.E x d - Eref T lam ζ x a.1.1 d| ≤ P * r := by
      intro d
      have e : stepVal X.E x d - Eref T lam ζ x a.1.1 d
          = (stepVal X.E x d - Eref T lam ζ x a0.1.1 d)
            - (stepVal (T.E ζ a.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d) := by
        unfold Eref
        rw [ha0]; ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add (base d) (near d a)).trans ?_)
      rw [← hr, hP]
      have := mul_le_mul_of_nonneg_left r1 (mul_nonneg (by linarith only [CL0] : 0 ≤ 2 * CL) D00)
      linarith only [this]
    have v : ∀ d, |(pdir d (X.arrow x) - stepVal X.E x d / 2)
        - (pdir d (R.Ta a.1.1 a.1.2 x) - Eref T lam ζ x a.1.1 d / 2)| ≤ (2 + P) * r := by
      intro d
      have e : (pdir d (X.arrow x) - stepVal X.E x d / 2)
            - (pdir d (R.Ta a.1.1 a.1.2 x) - Eref T lam ζ x a.1.1 d / 2)
          = (pdir d (X.arrow x) - pdir d (R.Ta a.1.1 a.1.2 x))
            - (stepVal X.E x d - Eref T lam ζ x a.1.1 d) / 2 := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have h1 := (abs_sub (pdir d (X.arrow x)) (pdir d (R.Ta a.1.1 a.1.2 x))).trans
        (add_le_add (abs_pdir_le _ _) (abs_pdir_le _ _))
      have h2 := u d
      have h3 : 0 ≤ P * r := mul_nonneg (by linarith only [P2]) (by linarith only [r1])
      rw [abs_div, abs_two]
      linarith only [h1, h2, h3, r1]
    unfold lossS
    rw [abs_neg]
    refine (four _ _ _ _ (mul_nonneg (by linarith only [P2]) (by linarith only [r1])) u v).trans_eq ?_
    ring
  have sL := summ _ (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [P2])
    (by linarith only [P2]))) grow
  have one' : Wtail 1 ζ (toC a0.1.1) * D0 ≤ calL T R X lam ζ x :=
    sL.le_tsum a0 fun a _ => mul_nonneg (WtailSums.nonneg _ _ _) (nonneg a)
  have low : Real.exp (-1) ≤ Wtail 1 ζ (toC a0.1.1) := ha0 ▸ le_Wtail_kstar ζ
  have h := (mul_le_mul_of_nonneg_right low D00).trans one'
  have e : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  rwa [← mul_assoc, e, one_mul] at this

end K1Tail

open K1Tail in
/-- Where the stack loss against a base reference is positive, the three products at the vertex are at most
a constant times `σ² 𝓛`. -/
theorem k1_base_holds : k1_base := by
  intro hcr hv ⟨Cw, hCw, hw⟩ ht hc ⟨CL, hCL, hL⟩ c0 Cu Cst C hc0 hCst
  obtain ⟨K0, σ₀, hσ₀, H⟩ := hcr c0 Cu Cst C hc0 hCst
  obtain ⟨S1, S10, hS1⟩ := WtailSums.bound_Ref (γ := 1) one_pos 1
  obtain ⟨S2, -, hS2⟩ := WtailSums.bound_Ref (γ := 1) one_pos 2
  set K1 : ℝ := max K0 0 with hK1
  have K10 : 0 ≤ K1 := le_max_right _ _
  set M : ℝ := 2 * CL + 2 + Cw * (2 * S1) with hM
  have M0' : 0 ≤ M := by positivity
  set K : ℝ := (4 * M * K1 + 4 * K1 * (2 + M / 2) + 4 * K1 ^ 2) * Real.exp 1 with hK
  refine ⟨K, min σ₀ (min 1 (1 / (2 * (Cst + 1)))), lt_min hσ₀ (lt_min one_pos (by positivity)), ?_⟩
  intro σ hσ hσle
  have le0 : σ ≤ σ₀ := hσle.trans (min_le_left _ _)
  have le1 : σ ≤ 1 := hσle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have le2 : σ ≤ 1 / (2 * (Cst + 1)) := hσle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have half : Cst * σ ^ 2 ≤ 1 / 2 := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h2 : Cst * σ ≤ Cst * (1 / (2 * (Cst + 1))) := mul_le_mul_of_nonneg_left le2 hCst
    have h3 : Cst * (1 / (2 * (Cst + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hCst).trans (h2.trans h3)
  obtain ⟨Q₀, HQ⟩ := H σ hσ le0
  refine ⟨Q₀, fun one lam q m hA hQ T R hU θ B X hX x hx hn s hs F => ?_⟩
  intro ζ a0 ha0 hpos
  have hcrude := HQ one lam q m hA hQ T R hU θ s hs F x
  have q0 : q ≠ 0 := by
    intro h
    have h5 := hA.1
    have : toC q = 0 := by rw [h]; apply Complex.ext <;> simp [toC]
    rw [this, norm_zero] at h5
    linarith
  have corr1 : ∀ d, |corr lam q m d| ≤ 1 := by
    intro d
    have h := (hc q m T q0 lam θ x a0.1.1 a0.1.2).2.2.1 d
    refine h.trans ?_
    have hN : 25 ≤ NN q := by
      unfold NN
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hA.1]
    have he : epsOf lam q m ≤ 2 := by
      refine hA.2.2.2.1.trans ?_
      have : σ ^ 3 ≤ 1 := pow_le_one₀ hσ.le le1
      linarith
    rw [div_le_one (by linarith)]
    linarith
  have sv : 0 ≤ sval σ s := by
    rcases hs with rfl | rfl
    · exact hσ.le
    · exact zero_le_one
  have allow : Allowed s 1 := Or.inr ⟨rfl, by rcases hs with rfl | rfl <;> exact fun h => nomatch h⟩
  obtain ⟨wp, whs, -, -, -, wt⟩ := hw Cst σ hCst hσ le1 half s one ζ
  set w : Ref → ℝ := fun a => wt_a Cst σ s one ζ a.1.1 a.1.2 with hwdef
  have w0 : ∀ a, 0 ≤ w a := fun a => (wp _ _).1
  have wle : ∀ a : Ref, w a ≤ Cw * Wtail 1 ζ (toC a.1.1) := fun a =>
    (le_add_of_nonneg_right (mul_nonneg sv (norm_nonneg _))).trans ((wt 1 allow).1 _ _)
  have supp : ∀ f : Z2 × Z2 → ℝ, Function.support (fun a => wt_a Cst σ s one ζ a.1 a.2 * f a)
      ⊆ Set.range (Subtype.val : Ref → Z2 × Z2) := by
    intro f a ha
    refine ⟨⟨a, ?_⟩, rfl⟩
    by_contra h
    exact ha (by simp only [(wp _ _).2 h, zero_mul])
  have w1 : HasSum w 1 := by
    have h : HasSum ((fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2) ∘ (Subtype.val : Ref → Z2 × Z2)) 1 := by
      refine (Function.Injective.hasSum_iff (g := (Subtype.val : Ref → Z2 × Z2)) Subtype.val_injective
        fun a ha => ?_).2 whs
      by_contra h0
      exact ha (supp (fun _ => 1) (by simpa using h0))
    exact h
  have toRef : ∀ f : Z2 × Z2 → ℝ, ∑' a : Z2 × Z2, wt_a Cst σ s one ζ a.1 a.2 * f a = ∑' a : Ref, w a * f a.1 :=
    fun f => (Subtype.val_injective.tsum_eq (supp f)).symm
  have vertex := (hv q m T q0).1
  have lip : ∀ (d : Fin 4) (k k' : Z2), |stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d| ≤ M0.nl (k' - k) :=
    fun d k k' => cur_lip T vertex ζ x d k k'
  have near : ∀ (d : Fin 4) (a : Ref), |stepVal (T.E ζ a.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d|
      ≤ 2 * (1 + ‖toC a.1.1 - ζ‖) := by
    intro d a
    refine (lip d _ _).trans ((nl_le ζ a.1.1).trans ?_)
    linarith
  -- the loss against any reference
  have loss : ∀ a : Ref, (∃ n : ℕ, lossS T R X lam ζ x a.1.1 a.1.2 = n) ∧
      ∀ d, |stepVal X.E x d - Eref T lam ζ x a.1.1 d| ≤ CL * (1 + Real.sqrt (lossS T R X lam ζ x a.1.1 a.1.2)) := by
    intro a
    obtain ⟨A, hAd, hAs⟩ := int_diff T q0 ht hc lam θ B X hX x hx hn a.1.1
    have h := hL (X.arrow x) (R.Ta a.1.1 a.1.2 x) (fun d => stepVal X.E x d) (fun d => Eref T lam ζ x a.1.1 d)
      A hAd hAs
    refine ⟨h.1, fun d => ?_⟩
    have h3 := h.2.2 d
    rw [← hAd d] at h3
    exact h3
  set D0 := lossS T R X lam ζ x a0.1.1 a0.1.2 with hD0
  have D1 : 1 ≤ D0 := by
    obtain ⟨n, hn'⟩ := (loss a0).1
    rw [← hD0] at hn'
    rw [hn'] at hpos ⊢
    exact_mod_cast (Nat.cast_pos.1 hpos)
  have base : ∀ d, |stepVal X.E x d - Eref T lam ζ x a0.1.1 d| ≤ 2 * CL * D0 := by
    intro d
    refine ((loss a0).2 d).trans ?_
    rw [← hD0]
    have h : Real.sqrt D0 ≤ D0 := by
      rw [Real.sqrt_le_left (by linarith only [D1])]
      nlinarith only [D1]
    have := mul_le_mul_of_nonneg_left (show 1 + Real.sqrt D0 ≤ 2 * D0 by linarith only [h, D1])
      (by positivity : 0 ≤ CL)
    linarith only [this]
  -- the current
  have mean : ∀ d, Summable (fun a => w a * stepVal (T.E ζ a.1.1) x d) ∧
      |stepVal (T.E ζ (kstar ζ)) x d - ∑' a, w a * stepVal (T.E ζ a.1.1) x d| ≤ Cw * (2 * S1) := fun d =>
    mean_bound hS1 ζ w _ _ Cw hCw.le w0 wle w1 (near d)
  have eEt : ∀ d, Etil T Cst σ s one ζ x d = ∑' a : Ref, w a * stepVal (T.E ζ a.1.1) x d := fun d =>
    toRef fun a => stepVal (T.E ζ a.1) x d
  have dE : ∀ d, |stepVal X.E x d - Etil T Cst σ s one ζ x d| ≤ M * D0 := by
    intro d
    have h1 := base d
    have h2 := corr1 d
    have h3 := (mean d).2
    rw [← eEt d] at h3
    have e : stepVal X.E x d - Etil T Cst σ s one ζ x d
        = (stepVal X.E x d - Eref T lam ζ x a0.1.1 d) + corr lam q m d
          + (stepVal (T.E ζ (kstar ζ)) x d - Etil T Cst σ s one ζ x d) := by
      unfold Eref
      rw [ha0]; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have h4 : 2 + Cw * (2 * S1) ≤ (2 + Cw * (2 * S1)) * D0 := le_mul_of_one_le_right (by positivity) D1
    rw [hM]
    linarith only [h1, h2, h3, h4]
  -- the stack test
  have drf : ∀ d, |rfTrue X x d - rftil T R Cst σ s one ζ x d| ≤ (2 + M / 2) * D0 := by
    intro d
    have sp : Summable fun a : Ref => w a * pdir d (R.Ta a.1.1 a.1.2 x) := by
      refine Summable.of_abs (w1.summable.of_nonneg_of_le (fun _ => abs_nonneg _) fun a => ?_)
      rw [abs_mul, abs_of_nonneg (w0 a)]
      exact mul_le_of_le_one_right (w0 a) (abs_pdir_le _ _)
    have bp : |∑' a : Ref, w a * pdir d (R.Ta a.1.1 a.1.2 x)| ≤ 1 := by
      have le : ∀ a : Ref, ‖w a * pdir d (R.Ta a.1.1 a.1.2 x)‖ ≤ w a := by
        intro a
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w0 a)]
        exact mul_le_of_le_one_right (w0 a) (abs_pdir_le _ _)
      have h := tsum_of_norm_bounded w1 le
      rwa [Real.norm_eq_abs] at h
    have er : rftil T R Cst σ s one ζ x d
        = ∑' a : Ref, w a * pdir d (R.Ta a.1.1 a.1.2 x) - Etil T Cst σ s one ζ x d / 2 := by
      unfold rftil
      rw [toRef fun a => pdir d (R.Ta a.1 a.2 x) - stepVal (T.E ζ a.1) x d / 2, eEt d, ← tsum_div_const,
        ← sp.tsum_sub ((mean d).1.div_const 2)]
      exact tsum_congr fun a => by ring
    have e : rfTrue X x d - rftil T R Cst σ s one ζ x d
        = (pdir d (X.arrow x) - ∑' a : Ref, w a * pdir d (R.Ta a.1.1 a.1.2 x))
          - (stepVal X.E x d - Etil T Cst σ s one ζ x d) / 2 := by
      rw [er]; unfold rfTrue; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h1 := (abs_sub (pdir d (X.arrow x)) (∑' a : Ref, w a * pdir d (R.Ta a.1.1 a.1.2 x))).trans
      (add_le_add (abs_pdir_le _ _) bp)
    have h2 := dE d
    rw [abs_div, abs_two]
    linarith only [h1, h2, D1]
  -- the three products
  have τ0 : 0 ≤ K1 * σ ^ 2 := by positivity
  have dEt : ∀ d, |stepVal F.Et x d - Etil T Cst σ s one ζ x d| ≤ K1 * σ ^ 2 := fun d =>
    (hcrude d).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have dFm : ∀ d, |F.rft x d - rftil T R Cst σ s one ζ x d| ≤ K1 * σ ^ 2 := fun d =>
    (hcrude d).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have four : ∀ (u v : Fin 4 → ℝ) (a b : ℝ), 0 ≤ a → (∀ d, |u d| ≤ a) → (∀ d, |v d| ≤ b) →
      |∑ d : Fin 4, u d * v d| ≤ 4 * (a * b) := by
    intro u v a b a0' hu hv'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => a * b) fun d _ => ?_).trans_eq (by simp)
    rw [abs_mul]
    exact mul_le_mul (hu d) (hv' d) (abs_nonneg _) a0'
  have D00 : 0 ≤ D0 := by linarith
  have t1 := four _ _ _ _ (mul_nonneg M0' D00) dE dFm
  have t2 := four _ _ _ _ τ0 dEt drf
  have t3 := four _ _ _ _ τ0 dEt dFm
  have σ4 : (K1 * σ ^ 2) * (K1 * σ ^ 2) ≤ K1 ^ 2 * σ ^ 2 * D0 := by
    have h1 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le le1
    have h2 : σ ^ 2 ≤ D0 := h1.trans D1
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K1 ^ 2 * σ ^ 2)
    linarith only [this]
  have Ds : D0 ≤ Real.exp 1 * calL T R X lam ζ x :=
    loss_le_calL T R X lam ζ x CL (by positivity) a0 ha0 D1 (fun a => by
        obtain ⟨n, hn'⟩ := (loss a).1
        rw [hn']; exact Nat.cast_nonneg n) base near
      (fun C hC h => (hS2 ζ C (fun a : Ref => lossS T R X lam ζ x a.1.1 a.1.2) hC h).1)
  have τ : 0 ≤ σ ^ 2 := sq_nonneg σ
  have total : (4 * M * K1 + 4 * K1 * (2 + M / 2) + 4 * K1 ^ 2) * σ ^ 2 * D0
      ≤ K * σ ^ 2 * calL T R X lam ζ x := by
    have h := mul_le_mul_of_nonneg_left Ds
      (by positivity : 0 ≤ (4 * M * K1 + 4 * K1 * (2 + M / 2) + 4 * K1 ^ 2) * σ ^ 2)
    refine h.trans_eq ?_
    rw [hK]; ring
  refine le_trans ?_ total
  refine (add_le_add (add_le_add t1 t2) t3).trans ?_
  linarith only [σ4]

/-- The tail of the radius of the good ball sums over a box. -/
theorem k1_tail_holds : k1_tail := by
  intro hbad c0 Cu hc0
  obtain ⟨K, C1, p, hC1, σ₀, hσ₀, H⟩ := hbad c0 Cu hc0
  set g : ℕ → ℝ := fun n => (1 + (n : ℝ)) ^ p * Real.exp (n / 32) * Real.exp (-((n : ℝ) - 1) / 2) with hg
  have g0 : ∀ n, 0 ≤ g n := fun n => by positivity
  have gs : Summable g := by
    have h := (summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul p (by norm_num : (0 : ℝ) < 15 / 32))
    refine (h.mul_left (Real.exp (31 / 32))).congr fun n => ?_
    have e : Real.exp (31 / 32) * Real.exp (-(15 / 32) * ((n + 1 : ℕ) : ℝ))
        = Real.exp (n / 32) * Real.exp (-((n : ℝ) - 1) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf
    simp only [hg]
    rw [mul_assoc, ← e]
    push_cast
    ring
  refine ⟨max K 0 * ∑' n, g n, C1, hC1, σ₀, hσ₀, fun σ hσ hσle => ?_⟩
  obtain ⟨Q₀, HQ⟩ := H σ hσ hσle
  refine ⟨Q₀, fun one lam q m hA hQ T R hU Cst θ c L hL X hX Ω hΩ => ?_⟩
  have count := HQ one lam q m hA hQ T R hU Cst θ c L hL X hX
  set Y : ℝ := (DsumOf T Cst σ .thirtytwo one lam θ (fun ζ x k ℓ => lossF T X lam ζ x k ℓ)
    (boxAt c (L + 2 * C1 * ‖toC q‖))).toReal + (boxAt c L).ncard / NN q with hY
  have Y0 : 0 ≤ Y := add_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
  classical
  set Ω' : Finset Z2 := Ω.filter fun x => ∃ n, Bad T R X lam (zetaAt T lam θ x) x n with hΩ'
  set r : Z2 → ℕ := fun x =>
    if h : ∃ n, Bad T R X lam (zetaAt T lam θ x) x n then Nat.find h else 0 with hr
  have e : ∑ x ∈ Ω, tailExp T R X lam (zetaAt T lam θ x) x
      = ∑ x ∈ Ω', Real.exp (-((r x : ℝ) - 1) / 2) := by
    rw [hΩ', Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold tailExp
    by_cases h : ∃ n, Bad T R X lam (zetaAt T lam θ x) x n
    · rw [dif_pos h, if_pos h]
      simp only [hr, dif_pos h]
    · rw [dif_neg h, if_neg h]
  rw [e, Finset.sum_comp (fun n : ℕ => Real.exp (-((n : ℝ) - 1) / 2)) r]
  have level : ∀ n ∈ Ω'.image r, (Ω'.filter fun x => r x = n).card • Real.exp (-((n : ℝ) - 1) / 2)
      ≤ max K 0 * Y * g n := by
    intro n _
    have sub : ((Ω'.filter fun x => r x = n : Finset Z2) : Set Z2)
        ⊆ {x | x ∈ boxAt c L ∧ Bad T R X lam (zetaAt T lam θ x) x n} := by
      intro x hx
      rw [Finset.coe_filter] at hx
      obtain ⟨hx', hxn⟩ := hx
      rw [hΩ', Finset.mem_filter] at hx'
      obtain ⟨hxΩ, hb⟩ := hx'
      refine ⟨hΩ hxΩ, ?_⟩
      simp only [hr, dif_pos hb] at hxn
      exact hxn ▸ Nat.find_spec hb
    have fin : {x | x ∈ boxAt c L ∧ Bad T R X lam (zetaAt T lam θ x) x n}.Finite :=
      (boxAt_finite c L).subset fun x hx => hx.1
    have card : ((Ω'.filter fun x => r x = n).card : ℝ) ≤ max K 0 * (1 + n) ^ p * Real.exp (n / 32) * Y := by
      have h1 := Set.ncard_le_ncard sub fin
      rw [Set.ncard_coe_finset] at h1
      refine (Nat.cast_le.2 h1).trans ((count n).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (Real.exp_pos _).le) Y0
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (Real.exp_pos _).le).trans_eq ?_
    simp only [hg]
    ring
  refine (Finset.sum_le_sum level).trans ?_
  rw [← Finset.mul_sum, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (gs.sum_le_tsum _ fun n _ => g0 n) (le_max_right _ _)) Y0

end FinalRotors

#print axioms FinalRotors.k1_base_holds
#print axioms FinalRotors.k1_tail_holds
