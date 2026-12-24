/-
For `PerturbPiece` (line 132 of the text): a change of the step law by `e` in total variation and of
`p` by `|p - p'|` moves a run by `O(e + |p - p'|)`.
-/
import LongRange.Tree.OperatorPiece

namespace ArwLongrange
namespace StageB

variable {G : Type} [AddCommGroup G] [DecidableEq G] {P P' : G → ℝ} {δ e s r p p' : ℝ}

/-- The weights of the number of children move by at most `6 |p - p'|`. -/
private lemma binw_diff (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    (hn : n ≤ 2) : ∑ k : Fin 3, |binw p n k - binw p' n k| ≤ 6 * |p - p'| := by
  have key : ∀ a c : ℝ, |c| ≤ a → |(p - p') * c| ≤ a * |p - p'| := by
    intro a c hc
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have h0 := abs_nonneg (p - p')
  interval_cases n
  · simp [binw, Fin.sum_univ_three]
  · have a0 : |binw p 1 0 - binw p' 1 0| ≤ 1 * |p - p'| := by
      rw [show binw p 1 0 - binw p' 1 0 = (p - p') * (-1) by simp [binw]]
      exact key _ _ (by simp)
    have a1 : |binw p 1 1 - binw p' 1 1| ≤ 1 * |p - p'| := by
      rw [show binw p 1 1 - binw p' 1 1 = (p - p') * 1 by simp [binw]]
      exact key _ _ (by simp)
    have a2 : |binw p 1 2 - binw p' 1 2| = 0 := by simp [binw]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linarith
  · have a0 : |binw p 2 0 - binw p' 2 0| ≤ 2 * |p - p'| := by
      rw [show binw p 2 0 - binw p' 2 0 = (p - p') * (p + p' - 2) by
        simp [binw]
        ring]
      exact key _ _ (abs_le.2 ⟨by linarith [hp.1, hp'.1], by linarith [hp.2, hp'.2]⟩)
    have a1 : |binw p 2 1 - binw p' 2 1| ≤ 2 * |p - p'| := by
      rw [show binw p 2 1 - binw p' 2 1 = (p - p') * (2 * (1 - p - p')) by
        simp [binw]
        ring]
      exact key _ _ (abs_le.2 ⟨by linarith [hp.2, hp'.2], by linarith [hp.1, hp'.1]⟩)
    have a2 : |binw p 2 2 - binw p' 2 2| ≤ 2 * |p - p'| := by
      rw [show binw p 2 2 - binw p' 2 2 = (p - p') * (p + p') by
        simp [binw]
        ring]
      exact key _ _ (abs_le.2 ⟨by linarith [hp.1, hp'.1], by linarith [hp.2, hp'.2]⟩)
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    linarith

private lemma emitSum_diff (hs : s ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (a : Bool) {g : Bool → Fin 3 → ℝ} {M : ℝ}
    (hg : ∀ b k, |g b k| ≤ M) :
    |emitSum s p a g - emitSum s p' a g| ≤ 6 * |p - p'| * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg true 0)
  have hn : 1 + a.toNat - 0 ≤ 2 := by
    cases a <;> decide
  have inner : ∀ b : Bool,
      |∑ k : Fin 3, (bern s b * binw p (1 + a.toNat - b.toNat) k * g b k
        - bern s b * binw p' (1 + a.toNat - b.toNat) k * g b k)|
        ≤ bern s b * (6 * |p - p'| * M) := by
    intro b
    have hb : 0 ≤ bern s b := by
      cases b
      · simpa [bern] using hs.2
      · simpa [bern] using hs.1
    have h2 := binw_diff hp hp' (n := 1 + a.toNat - b.toNat) (by omega)
    have term : ∀ k : Fin 3,
        |bern s b * binw p (1 + a.toNat - b.toNat) k * g b k
          - bern s b * binw p' (1 + a.toNat - b.toNat) k * g b k|
          ≤ |binw p (1 + a.toNat - b.toNat) k - binw p' (1 + a.toNat - b.toNat) k|
            * (bern s b * M) := by
      intro k
      rw [show ∀ x y z w : ℝ, x * y * w - x * z * w = (y - z) * (x * w) by
        intros
        ring, abs_mul, abs_mul, abs_of_nonneg hb]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg b k) hb) (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => term k).trans ?_)
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right h2 (mul_nonneg hb hM)).trans (le_of_eq (by ring))
  unfold emitSum
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => inner b).trans ?_)
  rw [Fintype.sum_bool]
  refine le_of_eq ?_
  simp [bern]
  ring

private lemma visit_diff (hP : IsStepLaw P δ) (hP' : IsStepLaw P' δ)
    (he : ∑' x, |P x - P' x| ≤ e) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : |r| ≤ 2)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (m : ℕ)
    {g g' : (ℕ → TCell G) → ℝ} {M D : ℝ} (hg : ∀ t, |g t| ≤ M) (hg' : ∀ t, |g' t| ≤ M)
    (hD : ∀ t, |g t - g' t| ≤ D) (t : ℕ → TCell G) :
    |visit P s r p m g t - visit P' s r p' m g' t| ≤ 125 * (D + (e + |p - p'|) * M) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg t)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD t)
  have he0 : 0 ≤ e := (tsum_nonneg fun x => abs_nonneg _).trans he
  have hd := abs_nonneg (p - p')
  have np : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → ‖q‖ ≤ 2 := by
    intro q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1]
    linarith [hq.2]
  have hr' : ‖r‖ ≤ 2 := by rwa [Real.norm_eq_abs]
  unfold visit
  split_ifs with hm
  swap
  · refine (hD t).trans ?_
    have := mul_nonneg (add_nonneg he0 hd) hM
    linarith
  set F : G → ℝ := fun x => oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n =>
    emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩) with hF
  set F' : G → ℝ := fun x => oldSum r (lastBit t m (posOf t (m / 2) + x)) fun a n =>
    emitSum s p' a fun b k => g' (Function.update t m ⟨x, b, n, k⟩) with hF'
  have Fbd : ∀ (q : ℝ), q ∈ Set.Icc (0 : ℝ) 1 → ∀ (u : (ℕ → TCell G) → ℝ), (∀ t, |u t| ≤ M) →
      ∀ x, |oldSum r (lastBit t m (posOf t (m / 2) + x)) (fun a n =>
        emitSum s q a fun b k => u (Function.update t m ⟨x, b, n, k⟩))| ≤ 125 * M := by
    intro q hq u hu x
    rw [← Real.norm_eq_abs]
    refine (oldSum_norm hr' _ (M := 25 * M) fun a n =>
      emitSum_norm hs (np q hq) a fun b k => ?_).trans (le_of_eq (by ring))
    exact hu _
  have FF : ∀ x, |F x - F' x| ≤ 5 * (25 * D + 6 * |p - p'| * M) := by
    intro x
    have e1 : F x - F' x = oldSum r (lastBit t m (posOf t (m / 2) + x)) (fun a n =>
        (-1) * (emitSum s p' a fun b k => g' (Function.update t m ⟨x, b, n, k⟩))
          + emitSum s p a fun b k => g (Function.update t m ⟨x, b, n, k⟩)) := by
      rw [oldSum_lin]
      simp only [hF, hF']
      ring
    rw [e1, ← Real.norm_eq_abs]
    refine oldSum_norm hr' _ fun a n => ?_
    set u := fun b k => g (Function.update t m ⟨x, b, n, k⟩) with hu
    set u' := fun b k => g' (Function.update t m ⟨x, b, n, k⟩) with hu'
    have h1 : |emitSum s p a u - emitSum s p a u'| ≤ 25 * D := by
      have e2 : emitSum s p a u - emitSum s p a u'
          = emitSum s p a fun b k => (-1) * u' b k + u b k := by
        rw [emitSum_lin]
        ring
      rw [e2, ← Real.norm_eq_abs]
      refine emitSum_norm hs (np p hp) a fun b k => ?_
      rw [show (-1) * u' b k + u b k = u b k - u' b k by ring]
      exact hD _
    have h2 : |emitSum s p a u' - emitSum s p' a u'| ≤ 6 * |p - p'| * M :=
      emitSum_diff hs hp hp' a fun b k => hg' _
    have h3 := abs_sub_le (emitSum s p a u) (emitSum s p a u') (emitSum s p' a u')
    rw [Real.norm_eq_abs, show (-1) * emitSum s p' a u' + emitSum s p a u
      = emitSum s p a u - emitSum s p' a u' by ring]
    linarith
  have hPs : Summable P := hP.2.1.summable
  have hPs' : Summable P' := hP'.2.1.summable
  have sF : Summable fun x => P x * F x := by
    refine Summable.of_norm_bounded (hPs.mul_right (125 * M)) fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (hP.1 x)]
    exact mul_le_mul_of_nonneg_left (Fbd p hp g hg x) (hP.1 x)
  have sF' : Summable fun x => P' x * F' x := by
    refine Summable.of_norm_bounded (hPs'.mul_right (125 * M)) fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (hP'.1 x)]
    exact mul_le_mul_of_nonneg_left (Fbd p' hp' g' hg' x) (hP'.1 x)
  change |(∑' x, P x * F x) - ∑' x, P' x * F' x| ≤ _
  rw [← sF.tsum_sub sF']
  set c : ℝ := 5 * (25 * D + 6 * |p - p'| * M) with hc
  have hbound : HasSum (fun x => P x * c + |P x - P' x| * (125 * M))
      (1 * c + (∑' x, |P x - P' x|) * (125 * M)) :=
    (hP.2.1.mul_right c).add ((hPs.sub hPs').abs.hasSum.mul_right (125 * M))
  rw [← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hbound fun x => ?_).trans ?_
  · rw [Real.norm_eq_abs, show P x * F x - P' x * F' x
      = P x * (F x - F' x) + (P x - P' x) * F' x by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hP.1 x)]
      exact mul_le_mul_of_nonneg_left (FF x) (hP.1 x)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Fbd p' hp' g' hg' x) (abs_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right he (show 0 ≤ 125 * M by positivity)
    have h2 := mul_nonneg hd hM
    rw [hc]
    linarith

lemma visits_diff (hP : IsStepLaw P δ) (hP' : IsStepLaw P' δ)
    (he : ∑' x, |P x - P' x| ≤ e) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : |r| ≤ 2)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) (l : List ℕ)
    {g : (ℕ → TCell G) → ℝ} {B : ℝ} (hg : ∀ t, |g t| ≤ B) (t : ℕ → TCell G) :
    |visits P s r p l g t - visits P' s r p' l g t|
      ≤ l.length * 125 ^ l.length * ((e + |p - p'|) * B) := by
  have np : ∀ q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → ‖q‖ ≤ 2 := by
    intro q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1]
    linarith [hq.2]
  have hr' : ‖r‖ ≤ 2 := by rwa [Real.norm_eq_abs]
  induction l generalizing t with
  | nil => simp [visits]
  | cons m l ih =>
    have h1 : ∀ u, |visits P s r p l g u| ≤ 125 ^ l.length * B := fun u =>
      visits_norm hP hs hr' (np p hp) l hg u
    have h2 : ∀ u, |visits P' s r p' l g u| ≤ 125 ^ l.length * B := fun u =>
      visits_norm hP' hs hr' (np p' hp') l hg u
    refine (visit_diff hP hP' he hs hr hp hp' m h1 h2 ih t).trans (le_of_eq ?_)
    rw [List.length_cons, pow_succ, Nat.cast_add_one]
    ring

end StageB
end ArwLongrange
