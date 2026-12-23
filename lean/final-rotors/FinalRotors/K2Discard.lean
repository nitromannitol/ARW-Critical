/-
Symmetry in final rotors, the half error lemma: the indices that are not retained cost
`β₀`. Outside the ball the weights have an exponential tail; inside, references differ by one or less
in every direction, while each discarded loss is `≥ 1`.
-/
import FinalRotors.K2Near

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex

namespace K2Discard

/-- Inside the ball two references differ by at most one on each direction. -/
theorem in_ball (hk : k1_vertex) (hg : k1_groups) {q m : Z2} (T : TorusFields q m) (hq : q ≠ 0) (X : Sys)
    (lam ζ : ℂ) (x : Z2) (n : ℕ) (hm : ¬ MarkedAt T X lam ζ x n) (k : Z2) (h : InBall n (kstar ζ) k)
    (d : Fin 4) : |stepVal (T.E ζ k) x d - stepVal (T.E ζ (kstar ζ)) x d| ≤ 1 := by
  have star : InBall n (kstar ζ) (kstar ζ) := by
    unfold InBall
    simp
  have turn : ∀ k k', Nbr k k' →
      (fun d => stepVal (T.E ζ k') x d) - (fun d => stepVal (T.E ζ k) x d) = 0 ∨
        UnitTurn ((fun d => stepVal (T.E ζ k') x d) - fun d => stepVal (T.E ζ k) x d) :=
    fun k k' h => (hk q m T hq).1 ζ x k k' h
  obtain ⟨G, _, _, _, out, grp⟩ := hg n (kstar ζ) (fun k d => stepVal (T.E ζ k) x d)
    (fun d => stepVal X.E x d - corr lam q m d) turn ((hk q m T hq).2 X lam ζ x n hm)
  by_cases hd : ∃ g ∈ G, d ∈ g
  · obtain ⟨g, gG, dg⟩ := hd
    obtain ⟨r, C, one, _, two, _⟩ := grp g gG
    have c : |C d| = 1 := by
      rcases one d dg with h | h <;> simp [h]
    have val : ∀ k, InBall n (kstar ζ) k →
        stepVal (T.E ζ k) x d = r d ∨ stepVal (T.E ζ k) x d = r d + C d :=
      fun k hk => (two k hk).imp (fun h => h d dg) fun h => h d dg
    rcases val k h with h1 | h1 <;> rcases val _ star with h2 | h2 <;> rw [h1, h2]
    · simp
    · rw [sub_add_cancel_left, abs_neg, c]
    · rw [add_sub_cancel_left, c]
    · simp
  · push Not at hd
    have e : stepVal (T.E ζ k) x d = stepVal (T.E ζ (kstar ζ)) x d := out k (kstar ζ) h star d hd
    rw [e, sub_self, abs_zero]
    exact zero_le_one

/-- The stack loss grows at most quadratically in the distance. -/
theorem abs_loss {q m : Z2} (T : TorusFields q m) (R : RotorFields T) (X : Sys) (lam ζ : ℂ) (x k ℓ : Z2)
    (M : ℝ) (M5 : 5 ≤ M) (h : ∀ d, |stepVal X.E x d - Eref T lam ζ x k d| ≤ M * (1 + ‖toC k - ζ‖)) :
    |lossS T R X lam ζ x k ℓ| ≤ 4 * M ^ 2 * (1 + ‖toC k - ζ‖) ^ 2 := by
  set N := M * (1 + ‖toC k - ζ‖) with hN
  have N5 : 5 ≤ N := by
    have := mul_nonneg (by linarith : 0 ≤ M) (norm_nonneg (toC k - ζ))
    rw [hN]
    linarith
  have term : ∀ d : Fin 4, |(stepVal X.E x d - Eref T lam ζ x k d) *
      ((pdir d (X.arrow x) - stepVal X.E x d / 2) - (pdir d (R.Ta k ℓ x) - Eref T lam ζ x k d / 2))| ≤ N * N := by
    intro d
    rw [abs_mul]
    refine mul_le_mul (h d) ?_ (abs_nonneg _) (by linarith)
    have p := K2Near.abs_pdir_sub d (X.arrow x) (R.Ta k ℓ x)
    have e := h d
    rw [abs_le] at p e ⊢
    constructor <;> linarith [p.1, p.2, e.1, e.2]
  unfold lossS
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => term d).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hN]
  push_cast
  ring

end K2Discard

open K2Near K2Discard

theorem k2_discard_holds : k2_discard := by
  intro hk hg het hec hv c0 Cu _
  obtain ⟨C, C0, near⟩ := loss_facts het hec hv
  obtain ⟨S, S0, tail⟩ := WtailSums.tail_Ref (show (0 : ℝ) < 1 by norm_num) 1
  obtain ⟨S2, _, bnd⟩ := WtailSums.bound_Ref (show (0 : ℝ) < 1 by norm_num) 2
  refine ⟨2 * S + 2, 1, one_pos, fun σ σ0 σ1 => ⟨0, ?_⟩⟩
  intro one lam q m happ _ T R _ θ B X x n hB
  intro ζ d f
  obtain ⟨⟨hX, hx, hnb, a0, ha0, hl0⟩, hbad⟩ := hB
  obtain ⟨hq, small⟩ := basic happ σ0 σ1
  have hm : ¬ MarkedAt T X lam ζ x n := fun h => hbad (Or.inl h)
  have facts := fun k ℓ => near q m T R hq lam θ B X hX x hx hnb k ℓ
  have base : ∀ d, |stepVal X.E x d - stepVal (T.E ζ (kstar ζ)) x d| ≤ C + 1 := by
    intro d
    have h := (facts a0.1.1 a0.1.2).2 hl0 d
    have e : stepVal X.E x d - stepVal (T.E ζ a0.1.1) x d
        = (stepVal X.E x d - Eref T lam ζ x a0.1.1 d) + corr lam q m d := by
      unfold Eref
      ring
    rw [← ha0, e]
    exact (abs_add_le _ _).trans (add_le_add h (small d))
  have quad : ∀ a : Ref, |lossS T R X lam ζ x a.1.1 a.1.2|
      ≤ 4 * (C + 5) ^ 2 * (1 + ‖toC a.1.1 - ζ‖) ^ 2 := by
    intro a
    refine abs_loss T R X lam ζ x a.1.1 a.1.2 (C + 5) (by linarith) fun d => ?_
    have h := grow hk T hq ζ x d _ C C0 (base d) a.1.1
    have e : stepVal X.E x d - Eref T lam ζ x a.1.1 d
        = (stepVal X.E x d - stepVal (T.E ζ a.1.1) x d) - corr lam q m d := by
      unfold Eref
      ring
    have c := small d
    have n := norm_nonneg (toC a.1.1 - ζ)
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have nonneg : ∀ a : Ref, 0 ≤ lossS T R X lam ζ x a.1.1 a.1.2 := by
    intro a
    obtain ⟨j, hj⟩ := (facts a.1.1 a.1.2).1
    rw [show lossS T R X lam ζ x a.1.1 a.1.2 = j from hj]
    exact Nat.cast_nonneg _
  have disc : ∀ a : Ref, lossS T R X lam ζ x a.1.1 a.1.2 ≠ 0 → 1 ≤ lossS T R X lam ζ x a.1.1 a.1.2 := by
    intro a ha
    obtain ⟨j, hj⟩ := (facts a.1.1 a.1.2).1
    have hj' : lossS T R X lam ζ x a.1.1 a.1.2 = j := hj
    rw [hj'] at ha ⊢
    have : j ≠ 0 := fun h => ha (by rw [h, Nat.cast_zero])
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have sL := (bnd ζ (4 * (C + 5) ^ 2) (fun a => lossS T R X lam ζ x a.1.1 a.1.2) (by positivity) quad).1
  set h : Ref → ℝ := fun a => 2 * (Wtail 1 ζ (toC a.1.1) * lossS T R X lam ζ x a.1.1 a.1.2) with hh
  set out : Set Ref := {a | ¬ InBall n (kstar ζ) a.1.1} with hout
  set t : Ref → ℝ := fun a => Wtail 1 ζ (toC a.1.1) * (1 + ‖toC a.1.1 - ζ‖) ^ 1 with ht
  set g : Ref → ℝ := out.indicator fun a => 2 * t a with hgdef
  have t0 : ∀ a, 0 ≤ t a := fun a => mul_nonneg (WtailSums.nonneg _ _ _) (by positivity)
  have g0 : ∀ a, 0 ≤ g a := fun a => Set.indicator_nonneg (fun a _ => mul_nonneg zero_le_two (t0 a)) _
  have h0 : ∀ a, 0 ≤ h a := fun a =>
    mul_nonneg zero_le_two (mul_nonneg (WtailSums.nonneg _ _ _) (nonneg a))
  have sh : Summable h := sL.mul_left 2
  obtain ⟨st, bt⟩ := tail ζ n
  have st2 : Summable fun a : out => 2 * t a.1 := st.mul_left 2
  have sg : Summable g := (summable_subtype_iff_indicator (s := out)).1 st2
  have tg : ∑' a, g a ≤ 2 * S * Real.exp (-(n : ℝ) / 2) := by
    rw [hgdef, ← tsum_subtype out fun a => 2 * t a, tsum_mul_left, mul_assoc,
      show -(n : ℝ) / 2 = -(1 * (n : ℝ) / 2) by ring]
    exact mul_le_mul_of_nonneg_left bt zero_le_two
  have th : ∑' a, h a = 2 * calL T R X lam ζ x := by
    rw [hh, tsum_mul_left]
    rfl
  have f0 : ∀ a, 0 ≤ f a := fun a => mul_nonneg (WtailSums.nonneg _ _ _) (by positivity)
  have le : ∀ a, f a ≤ g a.1 + h a.1 := by
    rintro ⟨a, ha⟩
    show Wtail 1 ζ (toC a.1.1) * (1 + |stepVal (T.E ζ a.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d|)
      ≤ g a + h a
    have w := WtailSums.nonneg 1 ζ (toC a.1.1)
    by_cases hin : InBall n (kstar ζ) a.1.1
    · have one' := disc a fun hz => ha ⟨hin, hz⟩
      have two := in_ball hk hg T hq X lam ζ x n hm a.1.1 hin d
      have : Wtail 1 ζ (toC a.1.1) * (1 + |stepVal (T.E ζ a.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d|) ≤ h a := by
        refine (mul_le_mul_of_nonneg_left (show _ ≤ 2 * lossS T R X lam ζ x a.1.1 a.1.2 by linarith) w).trans
          (le_of_eq ?_)
        simp only [hh]
        ring
      linarith [g0 a]
    · have far := (abs_cur_sub hk T hq ζ x a.1.1 (kstar ζ) d).trans (nl_le ζ a.1.1)
      have e : g a = 2 * t a := Set.indicator_of_mem (show a ∈ out from hin) _
      have : Wtail 1 ζ (toC a.1.1) * (1 + |stepVal (T.E ζ a.1.1) x d - stepVal (T.E ζ (kstar ζ)) x d|) ≤ g a := by
        rw [e]
        refine (mul_le_mul_of_nonneg_left
          (show _ ≤ 2 * (1 + ‖toC a.1.1 - ζ‖) ^ 1 by rw [pow_one]; linarith) w).trans (le_of_eq ?_)
        simp only [ht]
        ring
      linarith [h0 a]
  have sgh : Summable fun a => g a + h a := sg.add sh
  have sf : Summable f := (sgh.subtype _).of_nonneg_of_le f0 le
  refine ⟨sf, ?_⟩
  have sub : ∑' a, f a ≤ ∑' a, (g a + h a) :=
    (sf.tsum_le_tsum le (sgh.subtype _)).trans
      (sgh.tsum_subtype_le (fun a => g a + h a) {a : Ref | ¬ Retained T R X lam ζ x n a}
        fun a => add_nonneg (g0 a) (h0 a))
  rw [sg.tsum_add sh, th] at sub
  have cl : 0 ≤ calL T R X lam ζ x :=
    tsum_nonneg fun a => mul_nonneg (WtailSums.nonneg _ _ _) (nonneg a)
  have ex := (Real.exp_pos (-(n : ℝ) / 2)).le
  have m1 := mul_nonneg S0 cl
  unfold ballBeta
  nlinarith

#print axioms k2_discard_holds

end FinalRotors
