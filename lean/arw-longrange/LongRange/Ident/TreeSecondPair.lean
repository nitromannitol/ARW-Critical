/-
The count behind `TreeSecondPiece`: the visits to the two children of one vertex, to first order
in `P^{*2}(0)`, with the earlier vertices which are neither parent nor sibling as errors.
-/
import LongRange.Ident.TreeSecondVisit
import LongRange.Tree.Heap

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G] (Q : Par G)

/-- The values of the vertex with cell `⟨x, ·⟩`, under a parent whose parent stored `β`. -/
noncomputable def Par.val (β : Bool) (x : G) (o : Option Bool) : ℝ :=
  Q.av o fun b n k => Q.W β ⟨x, b, n, k⟩

lemma abs_val (β : Bool) (x : G) (o : Option Bool) : |Q.val β x o| ≤ 10 :=
  av_abs Q o fun _ _ _ => abs_W Q _ _

lemma sum_val (β : Bool) (o : G → Option Bool) :
    Summable fun x => Q.P x * Q.val β x (o x) :=
  sum_P Q fun x => abs_val Q β x (o x)

/-- The average of `val` when no earlier bit is read. -/
lemma hasSum_fresh (β : Bool) : HasSum (fun x => Q.P x * Q.val β x none) (Q.A β) := by
  have h := (Q.hP.mul_right (Q.d + Q.pi * Q.cst)).add
    ((summable_sq Q).hasSum.mul_right (Q.p * Q.g β))
  have e : 1 * (Q.d + Q.pi * Q.cst) + (∑' x, Q.P x * Q.P x) * (Q.p * Q.g β) = Q.A β := by
    unfold Par.A Par.pi
    ring
  rw [e] at h
  refine h.congr_fun fun x => ?_
  rw [Par.val, av_none]
  ring

lemma val_some (a β : Bool) (x : G) :
    |Q.val β x (some a) - Q.val β x none - Q.g a| ≤ Q.P x + Q.pi :=
  av_some Q a β x

/-- The earlier vertex which is read can be replaced outside three steps. -/
lemma sum_replace (β : Bool) {o o' : G → Option Bool} {z₁ z₂ z₃ : G}
    (h : ∀ x, x ≠ z₁ → x ≠ z₂ → x ≠ z₃ → x ≠ 0 → o x = o' x) :
    |(∑' x, Q.P x * Q.val β x (o x)) - ∑' x, Q.P x * Q.val β x (o' x)|
      ≤ 20 * (Q.P z₁ + Q.P z₂ + Q.P z₃) := by
  rw [← (sum_val Q β o).tsum_sub (sum_val Q β o'), ← Real.norm_eq_abs]
  have hz : ∀ z : G, HasSum (fun x => if x = z then 20 * Q.P z else 0) (20 * Q.P z) :=
    fun z => hasSum_ite_eq z _
  have hs := ((hz z₁).add (hz z₂)).add (hz z₃)
  rw [show 20 * Q.P z₁ + 20 * Q.P z₂ + 20 * Q.P z₃ = 20 * (Q.P z₁ + Q.P z₂ + Q.P z₃) by ring] at hs
  refine tsum_of_norm_bounded hs fun x => ?_
  have hn : ∀ z : G, 0 ≤ (if x = z then 20 * Q.P z else 0) := fun z => by
    have := Q.hP0 z
    split_ifs <;> linarith
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Q.hP0 x)]
  have h20 : Q.P x * |Q.val β x (o x) - Q.val β x (o' x)| ≤ 20 * Q.P x := by
    have := (abs_sub _ _).trans (add_le_add (abs_val Q β x (o x)) (abs_val Q β x (o' x)))
    nlinarith [Q.hP0 x]
  by_cases h1 : x = z₁
  · rw [ite_eq_left h1, ← h1]
    linarith [hn z₂, hn z₃]
  by_cases h2 : x = z₂
  · rw [ite_eq_left h2, ← h2]
    linarith [hn z₁, hn z₃]
  by_cases h3 : x = z₃
  · rw [ite_eq_left h3, ← h3]
    linarith [hn z₁, hn z₂]
  have h0 : Q.P x * |Q.val β x (o x) - Q.val β x (o' x)| = 0 := by
    by_cases h4 : x = 0
    · rw [h4, Q.hz, zero_mul]
    · rw [h x h1 h2 h3 h4, sub_self, abs_zero, mul_zero]
  rw [h0]
  linarith [hn z₁, hn z₂, hn z₃]

/-- Only the parent can be read: the first child. -/
lemma sum_first (y : G) (rb β : Bool) :
    |(∑' x, Q.P x * Q.val β x (if x = -y then some rb else none)) - (Q.A β + Q.P y * Q.g rb)|
      ≤ Q.P y * (Q.P y + Q.pi) := by
  have h : HasSum (fun x => Q.P x * (Q.val β x (if x = -y then some rb else none)
        - Q.val β x none)) (Q.P (-y) * (Q.val β (-y) (some rb) - Q.val β (-y) none)) := by
    have := hasSum_single (f := fun x => Q.P x * (Q.val β x (if x = -y then some rb else none)
        - Q.val β x none)) (-y) fun x hx => by rw [ite_eq_right hx, sub_self, mul_zero]
    rwa [ite_eq_left rfl] at this
  have h' := (hasSum_fresh Q β).add h
  have e : (∑' x, Q.P x * Q.val β x (if x = -y then some rb else none))
      = Q.A β + Q.P (-y) * (Q.val β (-y) (some rb) - Q.val β (-y) none) :=
    (h'.congr_fun fun x => by ring).tsum_eq
  have hb := val_some Q rb β (-y)
  rw [Q.hsym] at e hb
  rw [e, show ∀ a b c : ℝ, a + Q.P y * b - (a + Q.P y * c) = Q.P y * (b - c) from
    fun _ _ _ => by ring, abs_mul, abs_of_nonneg (Q.hP0 y)]
  exact mul_le_mul_of_nonneg_left hb (Q.hP0 y)

/-- The parent or the elder sibling can be read: the second child. -/
lemma sum_second (y x₁ : G) (rb β β₁ : Bool) :
    |(∑' x, Q.P x * Q.val β x (if x = x₁ then some β₁ else if x = -y then some rb else none))
        - (Q.A β + Q.P y * Q.g rb + Q.P x₁ * Q.g β₁)|
      ≤ Q.P y * (Q.P y + Q.pi) + Q.P x₁ * (Q.P x₁ + Q.pi)
        + (if x₁ = -y then 2 * Q.P y else 0) := by
  set o : G → Option Bool := fun x =>
    if x = x₁ then some β₁ else if x = -y then some rb else none with ho
  set D : G → ℝ := fun x => Q.P x * (Q.val β x (o x) - Q.val β x none) with hD
  have hD0 : ∀ x, x ≠ x₁ → x ≠ -y → D x = 0 := fun x h1 h2 => by
    simp only [hD, ho, ite_eq_right h1, ite_eq_right h2, sub_self, mul_zero]
  have hsum : Summable D := ((sum_val Q β o).sub (hasSum_fresh Q β).summable).congr fun x => by
    simp only [hD, mul_sub]
  have e : (∑' x, Q.P x * Q.val β x (o x)) = Q.A β + ∑' x, D x :=
    (((hasSum_fresh Q β).add hsum.hasSum).congr_fun fun x => by simp only [hD]; ring).tsum_eq
  change |(∑' x, Q.P x * Q.val β x (o x)) - _| ≤ _
  have h1 := val_some Q β₁ β x₁
  have hx₁ : D x₁ = Q.P x₁ * (Q.val β x₁ (some β₁) - Q.val β x₁ none) := by
    simp only [hD, ho, ite_eq_left]
  have B1 : |Q.P x₁ * (Q.val β x₁ (some β₁) - Q.val β x₁ none - Q.g β₁)|
      ≤ Q.P x₁ * (Q.P x₁ + Q.pi) := by
    rw [abs_mul, abs_of_nonneg (Q.hP0 x₁)]
    exact mul_le_mul_of_nonneg_left h1 (Q.hP0 x₁)
  have hPy := Q.hP0 y
  have hpi := pi_nonneg Q
  by_cases h : x₁ = -y
  · have hs : (∑' x, D x) = D x₁ := tsum_eq_single x₁ fun x hx => hD0 x hx (h ▸ hx)
    rw [ite_eq_left h, e, hs, hx₁]
    have B2 : |Q.P y * Q.g rb| ≤ 2 * Q.P y := by
      rw [abs_mul, abs_of_nonneg hPy, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_g Q rb) hPy
    have B3 : 0 ≤ Q.P y * (Q.P y + Q.pi) := mul_nonneg hPy (add_nonneg hPy hpi)
    rw [abs_le] at B1 B2 ⊢
    constructor <;> nlinarith [B1.1, B1.2, B2.1, B2.2]
  · have hs : (∑' x, D x) = D x₁ + D (-y) := by
      rw [tsum_eq_sum (s := {x₁, -y}) fun x hx => ?_, Finset.sum_pair h]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hD0 x hx.1 hx.2
    have hy : D (-y) = Q.P y * (Q.val β (-y) (some rb) - Q.val β (-y) none) := by
      simp only [hD, ho, ite_eq_right (Ne.symm h), ite_eq_left, Q.hsym]
    have B2 : |Q.P y * (Q.val β (-y) (some rb) - Q.val β (-y) none - Q.g rb)|
        ≤ Q.P y * (Q.P y + Q.pi) := by
      have h2 := val_some Q rb β (-y)
      rw [Q.hsym] at h2
      rw [abs_mul, abs_of_nonneg hPy]
      exact mul_le_mul_of_nonneg_left h2 hPy
    rw [ite_eq_right h, add_zero, e, hs, hx₁, hy]
    rw [abs_le] at B1 B2 ⊢
    constructor <;> nlinarith [B1.1, B1.2, B2.1, B2.2]

end ArwLongrange.TreeSecond
