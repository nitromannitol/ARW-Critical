/-
The count behind `TreeSecondPiece` (lines 301-303), at `r = s`: an explicit approximate value `W`
of a vertex of the tree with lookback `2`, and what one visit does to it.
-/
import LongRange.StageBIdent
import LongRange.Tree.Visits

namespace ArwLongrange.TreeSecond

open ArwLongrange ArwLongrange.TreeVisits

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- A symmetric step law without atom at `0`, and the densities at `r = s`, strong killing. -/
structure Par (G : Type) [AddCommGroup G] where
  P : G → ℝ
  δ : ℝ
  s : ℝ
  p : ℝ
  hP0 : ∀ x, 0 ≤ P x
  hP : HasSum P 1
  hδ : ∀ x, P x ≤ δ
  hsym : ∀ x, P (-x) = P x
  hz : P 0 = 0
  hs0 : 0 ≤ s
  hs1 : s ≤ 1
  hp0 : 0 ≤ p
  hp1 : p ≤ 1 / 8

variable (Q : Par G)

/-- The size of the tree without coincidences. -/
noncomputable def Par.d : ℝ := (1 - Q.p)⁻¹

/-- What one coincidence with an earlier bit `a` adds. -/
noncomputable def Par.g (a : Bool) : ℝ := -1 + Q.p * Q.d * ((a.toNat : ℝ) - Q.s)

/-- `P^{*2}(0)`. -/
noncomputable def Par.pi : ℝ := ∑' x, Q.P x * Q.P x

noncomputable def Par.cst : ℝ := -(Q.p ^ 2 * Q.d * (1 + Q.s * (1 - Q.s) * Q.d))

noncomputable def Par.A (b : Bool) : ℝ := Q.d + Q.pi * (Q.cst + Q.p * Q.g b)

/-- The approximate number of new vertices at and below a vertex with cell `c`, whose parent
stored the bit `β`. -/
noncomputable def Par.W (β : Bool) (c : TCell G) : ℝ :=
  (if c.new then 1 else 0) + ((c.kids : ℕ) : ℝ) * (Q.A c.bit + Q.P c.step * Q.g β)
    - (if (c.kids : ℕ) = 2 then Q.pi else 0)

/-- The average over the old bit, the new bit and the retained children. -/
noncomputable def Par.av (o : Option Bool) (F : Bool → Bool → Fin 3 → ℝ) : ℝ :=
  oldSum Q.s o fun a n => emitSum Q.s Q.p a fun b k => F b n k

/-! ## Constants -/

lemma d_mul : Q.d - Q.p * Q.d - 1 = 0 := by
  have h : (1 - Q.p) ≠ 0 := by linarith [Q.hp1]
  have := mul_inv_cancel₀ h
  unfold Par.d
  linear_combination this

lemma d_nonneg : 0 ≤ Q.d := inv_nonneg.2 (by linarith [Q.hp1])

lemma d_le : Q.d ≤ 8 / 7 := by
  have h := d_mul Q
  nlinarith [mul_le_mul_of_nonneg_right Q.hp1 (d_nonneg Q)]

lemma pd_le : Q.p * Q.d ≤ 1 / 7 := by
  have := mul_le_mul Q.hp1 (d_le Q) (d_nonneg Q) (by norm_num)
  linarith

lemma abs_sub_s (a : Bool) : |(a.toNat : ℝ) - Q.s| ≤ 1 := by
  have := Q.hs0
  have := Q.hs1
  rw [abs_le]
  cases a <;> simp <;> constructor <;> linarith

lemma abs_g (a : Bool) : |Q.g a| ≤ 2 := by
  have h1 := abs_sub_s Q a
  have h2 := pd_le Q
  have h3 : 0 ≤ Q.p * Q.d := mul_nonneg Q.hp0 (d_nonneg Q)
  have h4 : |Q.p * Q.d * ((a.toNat : ℝ) - Q.s)| ≤ 1 / 7 * 1 := by
    rw [abs_mul, abs_of_nonneg h3]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  unfold Par.g
  rw [abs_le] at h4 ⊢
  constructor <;> linarith [h4.1, h4.2]

lemma su_le : 0 ≤ Q.s * (1 - Q.s) ∧ Q.s * (1 - Q.s) ≤ 1 / 4 :=
  ⟨mul_nonneg Q.hs0 (by linarith [Q.hs1]), by nlinarith [sq_nonneg (Q.s - 1 / 2)]⟩

lemma p2d : 0 ≤ Q.p ^ 2 * Q.d ∧ Q.p ^ 2 * Q.d ≤ 1 / 56 := by
  refine ⟨mul_nonneg (sq_nonneg _) (d_nonneg Q), ?_⟩
  have := mul_le_mul Q.hp1 (pd_le Q) (mul_nonneg Q.hp0 (d_nonneg Q)) (by norm_num)
  nlinarith

lemma cst_bounds : -(1 / 40) ≤ Q.cst ∧ Q.cst ≤ 0 := by
  have h1 := p2d Q
  have h2 : 0 ≤ Q.s * (1 - Q.s) * Q.d := mul_nonneg (su_le Q).1 (d_nonneg Q)
  have h3 : Q.s * (1 - Q.s) * Q.d ≤ 2 / 7 := by
    have := mul_le_mul (su_le Q).2 (d_le Q) (d_nonneg Q) (by norm_num)
    linarith
  have h4 := mul_le_mul h1.2 (show 1 + Q.s * (1 - Q.s) * Q.d ≤ 9 / 7 by linarith) (by linarith)
    (by norm_num)
  have h5 := mul_nonneg h1.1 (show 0 ≤ 1 + Q.s * (1 - Q.s) * Q.d by linarith)
  unfold Par.cst
  constructor <;> linarith

lemma sum_P {f : G → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) : Summable fun x => Q.P x * f x := by
  refine Summable.of_norm_bounded (Q.hP.summable.mul_right B) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Q.hP0 x)]
  exact mul_le_mul_of_nonneg_left (hf x) (Q.hP0 x)

lemma P_le_one (x : G) : Q.P x ≤ 1 := le_hasSum Q.hP x fun y _ => Q.hP0 y

lemma abs_P (x : G) : |Q.P x| ≤ 1 := by
  rw [abs_of_nonneg (Q.hP0 x)]
  exact P_le_one Q x

lemma summable_sq : Summable fun x => Q.P x * Q.P x := sum_P Q (abs_P Q)

lemma pi_nonneg : 0 ≤ Q.pi := tsum_nonneg fun x => mul_nonneg (Q.hP0 x) (Q.hP0 x)

lemma pi_le : Q.pi ≤ Q.δ := by
  have h := (Q.hP.mul_right Q.δ).tsum_eq
  rw [one_mul] at h
  rw [← h]
  exact (summable_sq Q).tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left (Q.hδ x) (Q.hP0 x))
    (Q.hP.summable.mul_right _)

lemma pi_le_one : Q.pi ≤ 1 := by
  have h := Q.hP.tsum_eq
  rw [← h]
  exact (summable_sq Q).tsum_le_tsum
    (fun x => mul_le_of_le_one_right (Q.hP0 x) (P_le_one Q x)) Q.hP.summable

lemma abs_A (b : Bool) : |Q.A b| ≤ 3 / 2 := by
  have h1 := cst_bounds Q
  have h2 : |Q.p * Q.g b| ≤ 1 / 8 * 2 := by
    rw [abs_mul, abs_of_nonneg Q.hp0]
    exact mul_le_mul Q.hp1 (abs_g Q b) (abs_nonneg _) (by norm_num)
  have h3 : |Q.pi * (Q.cst + Q.p * Q.g b)| ≤ 1 * (11 / 40) := by
    rw [abs_mul, abs_of_nonneg (pi_nonneg Q)]
    refine mul_le_mul (pi_le_one Q) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := d_le Q
  have h5 := d_nonneg Q
  unfold Par.A
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

lemma abs_W (β : Bool) (c : TCell G) : |Q.W β c| ≤ 10 := by
  have h1 : |Q.P c.step * Q.g β| ≤ 1 * 2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_P Q _) (abs_g Q β) (abs_nonneg _) (by norm_num)
  have h2 : |Q.A c.bit + Q.P c.step * Q.g β| ≤ 7 / 2 :=
    (abs_add_le _ _).trans (by linarith [abs_A Q c.bit])
  have h3 : |((c.kids : ℕ) : ℝ) * (Q.A c.bit + Q.P c.step * Q.g β)| ≤ 2 * (7 / 2) := by
    rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul ?_ h2 (abs_nonneg _) (by norm_num)
    exact_mod_cast Nat.lt_succ_iff.1 c.kids.isLt
  have h4 := pi_nonneg Q
  have h5 := pi_le_one Q
  rw [abs_le] at h3 ⊢
  unfold Par.W
  split_ifs <;> constructor <;> linarith [h3.1, h3.2]

/-! ## The average over one visit -/

lemma av_eq (o : Option Bool) (F : Bool → Bool → Fin 3 → ℝ) :
    Q.av o F = match o with
      | some a => emitSum Q.s Q.p a fun b k => F b false k
      | none => Q.s * emitSum Q.s Q.p true (fun b k => F b true k)
          + (1 - Q.s) * emitSum Q.s Q.p false (fun b k => F b true k) := by
  cases o <;> rfl

lemma emit_mono (a : Bool) {F F' : Bool → Fin 3 → ℝ} (h : ∀ b k, F b k ≤ F' b k) :
    emitSum Q.s Q.p a F ≤ emitSum Q.s Q.p a F' := by
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_left (h b k) (mul_nonneg ?_ ?_)
  · have := Q.hs0
    have := Q.hs1
    cases b <;> simp [bern] <;> linarith
  · have h1 : 0 ≤ 1 - Q.p := by linarith [Q.hp1]
    have := Q.hp0
    simp only [binw]
    positivity

lemma av_mono (o : Option Bool) {F F' : Bool → Bool → Fin 3 → ℝ} (h : ∀ b n k, F b n k ≤ F' b n k) :
    Q.av o F ≤ Q.av o F' := by
  have h1 := Q.hs0
  have h2 : 0 ≤ 1 - Q.s := by linarith [Q.hs1]
  simp only [av_eq]
  cases o with
  | some a => exact emit_mono Q a fun b k => h b false k
  | none =>
    exact add_le_add (mul_le_mul_of_nonneg_left (emit_mono Q _ fun b k => h b true k) h1)
      (mul_le_mul_of_nonneg_left (emit_mono Q _ fun b k => h b true k) h2)

lemma av_const (o : Option Bool) (c : ℝ) : Q.av o (fun _ _ _ => c) = c := by
  unfold Par.av
  simp only [emitSum_const, oldSum_const]

lemma av_add (o : Option Bool) (F F' : Bool → Bool → Fin 3 → ℝ) :
    Q.av o (fun b n k => F b n k + F' b n k) = Q.av o F + Q.av o F' := by
  have e : ∀ (a : Bool) (H H' : Bool → Fin 3 → ℝ), emitSum Q.s Q.p a (fun b k => H b k + H' b k)
      = emitSum Q.s Q.p a H + emitSum Q.s Q.p a H' := fun a H H' => by
    simp only [emitSum, mul_add, Finset.sum_add_distrib]
  cases o <;> simp only [av_eq, e]
  ring

lemma av_abs_sub (o : Option Bool) {F F' : Bool → Bool → Fin 3 → ℝ} {c : ℝ}
    (h : ∀ b n k, |F b n k - F' b n k| ≤ c) : |Q.av o F - Q.av o F'| ≤ c := by
  have h1 : Q.av o F ≤ Q.av o fun b n k => F' b n k + c :=
    av_mono Q o fun b n k => by linarith [(abs_le.1 (h b n k)).2]
  have h2 : Q.av o F' ≤ Q.av o fun b n k => F b n k + c :=
    av_mono Q o fun b n k => by linarith [(abs_le.1 (h b n k)).1]
  rw [av_add, av_const] at h1 h2
  rw [abs_le]
  constructor <;> linarith

lemma av_abs (o : Option Bool) {F : Bool → Bool → Fin 3 → ℝ} {c : ℝ} (h : ∀ b n k, |F b n k| ≤ c) :
    |Q.av o F| ≤ c := by
  have := av_abs_sub Q o (F := F) (F' := fun _ _ _ => 0) (c := c) (by simpa using h)
  rwa [av_const, sub_zero] at this

/-- The new bit is independent of the old one. -/
lemma av_bit (o : Option Bool) (f : Bool → ℝ) :
    Q.av o (fun b _ _ => f b) = Q.s * f true + (1 - Q.s) * f false := by
  have e : ∀ a : Bool, emitSum Q.s Q.p a (fun b _ => f b) = Q.s * f true + (1 - Q.s) * f false := by
    intro a
    cases a <;>
      simp [emitSum, Fin.sum_univ_three, bern, binw] <;> ring
  cases o <;> simp only [av_eq, e]
  ring

end ArwLongrange.TreeSecond
