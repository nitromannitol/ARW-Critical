/-
The count behind `TreeSecondPiece`: the closed form of one visit of the approximate value, and
linearity and positivity of a visit.
-/
import LongRange.Ident.TreeSecondCount

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

lemma emit_W (a n : Bool) (β : Bool) (x : G) :
    emitSum Q.s Q.p a (fun b k => Q.W β ⟨x, b, n, k⟩)
      = (if n then 1 else 0)
        + Q.p * (1 + (a.toNat : ℝ) - Q.s) * (Q.d + Q.P x * Q.g β + Q.pi * (Q.cst - Q.p))
        - Q.pi * Q.p ^ 3 * Q.d * (Q.s * (1 - Q.s))
        - (if a then Q.pi * (1 - Q.s) * Q.p ^ 2 else 0) := by
  cases a <;> cases n <;>
    simp [emitSum, Fin.sum_univ_three, bern, binw, Par.W, Par.A, Par.g] <;> ring

lemma av_none (β : Bool) (x : G) :
    Q.av none (fun b n k => Q.W β ⟨x, b, n, k⟩)
      = Q.d + Q.pi * Q.cst + Q.p * Q.P x * Q.g β := by
  simp only [av_eq, emit_W]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, ite_true,
    Bool.false_eq_true, ite_false, Par.cst]
  linear_combination (Q.pi * Q.p ^ 2 * (1 + Q.s * (1 - Q.s) + Q.s * (1 - Q.s) * Q.d) - 1) * d_mul Q

/-- **A coincidence with an earlier bit `a` adds `g a`**, up to `P x + pi`. -/
lemma av_some (a β : Bool) (x : G) :
    |Q.av (some a) (fun b n k => Q.W β ⟨x, b, n, k⟩) - Q.av none (fun b n k => Q.W β ⟨x, b, n, k⟩)
      - Q.g a| ≤ Q.P x + Q.pi := by
  set E : ℝ := Q.p * (1 + (a.toNat : ℝ) - Q.s) * (Q.cst - Q.p)
    - Q.p ^ 3 * Q.d * (Q.s * (1 - Q.s)) - (if a then (1 - Q.s) * Q.p ^ 2 else 0) - Q.cst with hE
  have key : Q.av (some a) (fun b n k => Q.W β ⟨x, b, n, k⟩)
      - Q.av none (fun b n k => Q.W β ⟨x, b, n, k⟩) - Q.g a
      = Q.p * ((a.toNat : ℝ) - Q.s) * Q.g β * Q.P x + E * Q.pi := by
    rw [av_none, av_eq]
    simp only [emit_W, Bool.false_eq_true, ite_false, hE, Par.g]
    cases a <;> simp <;> linear_combination (-1 : ℝ) * d_mul Q
  have h1 : |Q.p * ((a.toNat : ℝ) - Q.s) * Q.g β| ≤ 1 := by
    have : |Q.p * ((a.toNat : ℝ) - Q.s) * Q.g β| ≤ 1 / 8 * 1 * 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg Q.hp0]
      exact mul_le_mul (mul_le_mul Q.hp1 (abs_sub_s Q a) (abs_nonneg _) (by norm_num))
        (abs_g Q β) (abs_nonneg _) (by norm_num)
    linarith
  have h2 : |E| ≤ 1 := by
    have c1 := cst_bounds Q
    have c2 := p2d Q
    have c3 := su_le Q
    have h3 : |Q.p * (1 + (a.toNat : ℝ) - Q.s) * (Q.cst - Q.p)| ≤ 1 / 8 * 2 * (1 / 4) := by
      rw [abs_mul, abs_mul, abs_of_nonneg Q.hp0]
      refine mul_le_mul (mul_le_mul Q.hp1 ?_ (abs_nonneg _) (by norm_num)) ?_ (abs_nonneg _)
        (by norm_num)
      · have := abs_sub_s Q a
        rw [abs_le] at this ⊢
        constructor <;> linarith [this.1, this.2]
      · rw [abs_le]
        constructor <;> linarith [c1.1, c1.2, Q.hp0, Q.hp1]
    have h4 : 0 ≤ Q.p ^ 3 * Q.d * (Q.s * (1 - Q.s)) :=
      mul_nonneg (mul_nonneg (pow_nonneg Q.hp0 3) (d_nonneg Q)) c3.1
    have h5 : Q.p ^ 3 * Q.d * (Q.s * (1 - Q.s)) ≤ 1 / 8 := by
      have e : Q.p ^ 3 * Q.d = Q.p * (Q.p ^ 2 * Q.d) := by ring
      rw [e]
      have := mul_le_mul (mul_le_mul Q.hp1 c2.2 c2.1 (by norm_num)) c3.2 c3.1 (by norm_num)
      linarith
    have h6 : 0 ≤ (if a then (1 - Q.s) * Q.p ^ 2 else 0) ∧
        (if a then (1 - Q.s) * Q.p ^ 2 else 0) ≤ 1 / 8 := by
      have h7 : Q.p ^ 2 ≤ 1 / 64 := by nlinarith [Q.hp0, Q.hp1]
      have h8 := mul_le_mul (show 1 - Q.s ≤ 1 by linarith [Q.hs0]) h7 (sq_nonneg _) (by norm_num)
      have h9 := mul_nonneg (show 0 ≤ 1 - Q.s by linarith [Q.hs1]) (sq_nonneg Q.p)
      split_ifs <;> constructor <;> linarith
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h3.1, h3.2, h6.1, h6.2, c1.1, c1.2]
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (Q.hP0 x)]
    exact mul_le_of_le_one_left (Q.hP0 x) h1
  · rw [abs_mul, abs_of_nonneg (pi_nonneg Q)]
    exact mul_le_of_le_one_left (pi_nonneg Q) h2

/-! ## One visit of the tree -/

/-- The visit of the tree at `r = s`. -/
noncomputable def Par.vis (m : ℕ) (g : (ℕ → TCell G) → ℝ) (t : ℕ → TCell G) : ℝ :=
  visit Q.P Q.s Q.s Q.p m g t

/-- The bit which the visit of `m` reads after the step `x`. -/
def rd (t : ℕ → TCell G) (m : ℕ) (x : G) : Option Bool := lastBit t m (posOf t (m / 2) + x)

lemma vis_present {t : ℕ → TCell G} {m : ℕ} (hm : Present t m) (g : (ℕ → TCell G) → ℝ) :
    Q.vis m g t = ∑' x : G, Q.P x * Q.av (rd t m x)
      fun b n k => g (Function.update t m ⟨x, b, n, k⟩) := by
  unfold Par.vis visit
  rw [ite_eq_left hm]
  rfl

lemma vis_absent {t : ℕ → TCell G} {m : ℕ} (hm : ¬Present t m) (g : (ℕ → TCell G) → ℝ) :
    Q.vis m g t = g t := by
  unfold Par.vis visit
  rw [ite_eq_right hm]

lemma sum_av {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (t : ℕ → TCell G) (m : ℕ)
    (o : G → Option Bool) :
    Summable fun x : G => Q.P x * Q.av (o x) fun b n k => g (Function.update t m ⟨x, b, n, k⟩) := by
  obtain ⟨B, hB⟩ := hg
  exact sum_P Q (B := B) fun x => av_abs Q _ fun b n k => hB _

lemma bdd_vis {g : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (m : ℕ) : IsBdd (Q.vis m g) := by
  obtain ⟨B, hB⟩ := hg
  refine ⟨B, fun t => ?_⟩
  rw [Real.norm_eq_abs]
  by_cases hm : Present t m
  · rw [vis_present Q hm]
    have hb : ∀ x, |Q.av (rd t m x) fun b n k => g (Function.update t m ⟨x, b, n, k⟩)| ≤ B :=
      fun x => av_abs Q _ fun b n k => hB _
    have h := tsum_of_norm_bounded (f := fun x => Q.P x * Q.av (rd t m x)
      fun b n k => g (Function.update t m ⟨x, b, n, k⟩)) (Q.hP.mul_right B) fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.hP0 x)]
        exact mul_le_mul_of_nonneg_left (hb x) (Q.hP0 x)
    rwa [Real.norm_eq_abs, one_mul] at h
  · rw [vis_absent Q hm]
    exact hB t

/-- A function which does not depend on the vertex `m` is not changed by its visit. -/
lemma vis_keep {t : ℕ → TCell G} {m : ℕ} {g : (ℕ → TCell G) → ℝ}
    (h : ∀ c, g (Function.update t m c) = g t) : Q.vis m g t = g t := by
  by_cases hm : Present t m
  · simp only [vis_present Q hm, h, av_const]
    rw [tsum_mul_right, Q.hP.tsum_eq, one_mul]
  · exact vis_absent Q hm g

/-- A function of the step of `m` alone is averaged over the step law. -/
lemma vis_step {t : ℕ → TCell G} {m : ℕ} (hm : Present t m) {g : (ℕ → TCell G) → ℝ} {f : G → ℝ}
    (h : ∀ x b n k, g (Function.update t m ⟨x, b, n, k⟩) = f x) :
    Q.vis m g t = ∑' x : G, Q.P x * f x := by
  simp only [vis_present Q hm, h, av_const]

lemma vis_add {g g' : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (hg' : IsBdd g') (t : ℕ → TCell G)
    (m : ℕ) : Q.vis m (fun T => g T + g' T) t = Q.vis m g t + Q.vis m g' t := by
  by_cases hm : Present t m
  · simp only [vis_present Q hm]
    rw [← (sum_av Q hg t m _).tsum_add (sum_av Q hg' t m _)]
    exact tsum_congr fun x => by rw [av_add, mul_add]
  · simp only [vis_absent Q hm]

lemma vis_mono {g g' : (ℕ → TCell G) → ℝ} (hg : IsBdd g) (hg' : IsBdd g') (h : ∀ T, g T ≤ g' T)
    (t : ℕ → TCell G) (m : ℕ) : Q.vis m g t ≤ Q.vis m g' t := by
  by_cases hm : Present t m
  · simp only [vis_present Q hm]
    exact (sum_av Q hg t m _).tsum_le_tsum
      (fun x => mul_le_mul_of_nonneg_left (av_mono Q _ fun b n k => h _) (Q.hP0 x))
      (sum_av Q hg' t m _)
  · simp only [vis_absent Q hm]
    exact h t

end ArwLongrange.TreeSecond
