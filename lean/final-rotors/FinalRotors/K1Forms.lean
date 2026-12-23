/-
Symmetry in final rotors, the half error lemma, the two forms of the trial potential lemma and the crude bound `|Y|
+ |Z| ≲ τ`.

`k1_forms`: the stream difference across a sector is `E_k` along the direction, and the step from the vertex
to a midpoint of the potential of `rf_a` is `rf_a` on the half-edge. So `est_s` and `est_m` of the trial
fields are the two forms, once the sum over the pairs of the marginal weight is the sum over the references.

`k1_crude`: subtract the values at the references with the nearest label. Changing the label by a unit moves
the current by no more than one, and the first moment of the weights is bounded uniformly.
-/
import FinalRotors.K1
import FinalRotors.WtailSums

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K1Forms

lemma fc (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  revert e
  decide

/-! ### Lattice points in the plane -/

lemma toC_add (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

lemma toC_two (x : Z2) : toC (2 • x) = 2 * toC x := by
  rw [two_nsmul, toC_add, two_mul]

lemma stepVal_const (c : ℂ) (x : Z2) (d : Fin 4) :
    stepVal (constField c) x d = (c * (starRingEnd ℂ) (toC (step d))).re := by
  fin_cases d <;> simp [stepVal, constField, step, toC, Complex.mul_re]

lemma stepVal_E {q m : Z2} (T : TorusFields q m) (ζ : ℂ) (k x : Z2) (d : Fin 4) :
    stepVal (T.E ζ k) x d = stepVal (T.E0 k) x d
      + ((ζ - toC k) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d))).re := by
  rw [← stepVal_const _ x d]
  fin_cases d <;> simp [stepVal, TorusFields.E] <;> ring

/-! ### The growth of the currents in the label -/

lemma int_lip (g : ℤ → ℝ) (h : ∀ n, |g (n + 1) - g n| ≤ 1) (a b : ℤ) : |g b - g a| ≤ |(b : ℝ) - a| := by
  have up : ∀ a b : ℤ, a ≤ b → |g b - g a| ≤ (b : ℝ) - a := by
    intro a b hab
    induction b, hab using Int.leInduction with
    | base => simp
    | succ n _ ih =>
      have t := abs_sub_le (g (n + 1)) (g n) (g a)
      have u := h n
      push_cast
      linarith
  rcases le_total a b with hab | hab
  · exact (up a b hab).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_sub_comm (b : ℝ)]
    exact (up b a hab).trans (le_abs_self _)

lemma step_bound {q m : Z2} (hV : k1_vertex) (T : TorusFields q m) (hq : q ≠ 0) (ζ : ℂ) (x k k' : Z2)
    (h : Nbr k k') (d : Fin 4) : |stepVal (T.E ζ k') x d - stepVal (T.E ζ k) x d| ≤ 1 := by
  rcases (hV q m T hq).1 ζ x k k' h with h0 | ⟨d1, d2, -, h1, h2, h3⟩
  · have e := congrFun h0 d
    simp only [Pi.zero_apply] at e
    rw [e, abs_zero]
    exact zero_le_one
  · by_cases e1 : d = d1
    · subst e1
      exact (congrArg abs h1).le.trans abs_one.le
    · by_cases e2 : d = d2
      · subst e2
        exact (congrArg abs h2).le.trans (by simp)
      · exact (congrArg abs (h3 d e1 e2)).le.trans (by simp)

/-- The current of the label `k` differs from that of the nearest label by at most `1 + 2 |k - ζ|`. -/
lemma cur_diff {q m : Z2} (hV : k1_vertex) (T : TorusFields q m) (hq : q ≠ 0) (ζ : ℂ) (x k : Z2) (d : Fin 4) :
    |stepVal (T.E ζ k) x d - stepVal (T.E ζ (kstar ζ)) x d| ≤ 1 + 2 * ‖toC k - ζ‖ := by
  set f : Z2 → ℝ := fun j => stepVal (T.E ζ j) x d with hf
  set j : Z2 := kstar ζ with hj
  have e0 : ∀ u : ℤ, (![u, j 1] : Z2) + unitStep 0 = ![u + 1, j 1] := by
    intro u
    funext i
    fin_cases i <;> simp [unitStep]
  have e1 : ∀ u : ℤ, (![k 0, u] : Z2) + unitStep 1 = ![k 0, u + 1] := by
    intro u
    funext i
    fin_cases i <;> simp [unitStep]
  have h0 := int_lip (fun u => f ![u, j 1])
    (fun u => step_bound hV T hq ζ x _ _ ⟨0, Or.inl (e0 u).symm⟩ d) (j 0) (k 0)
  have h1 := int_lip (fun u => f ![k 0, u])
    (fun u => step_bound hV T hq ζ x _ _ ⟨1, Or.inl (e1 u).symm⟩ d) (j 1) (k 1)
  have a : (![j 0, j 1] : Z2) = j := by
    funext i
    fin_cases i <;> rfl
  have b : (![k 0, k 1] : Z2) = k := by
    funext i
    fin_cases i <;> rfl
  simp only [a] at h0
  simp only [b] at h1
  have t := abs_sub_le (f k) (f ![k 0, j 1]) (f j)
  have r0 : |(k 0 : ℝ) - j 0| ≤ ‖toC k - ζ‖ + 1 / 2 := by
    have u := abs_sub_le (k 0 : ℝ) ζ.re (j 0)
    have v : |(k 0 : ℝ) - ζ.re| ≤ ‖toC k - ζ‖ := by
      simpa [toC] using Complex.abs_re_le_norm (toC k - ζ)
    have w : |ζ.re - j 0| ≤ 1 / 2 := by simpa [hj, kstar] using abs_sub_round ζ.re
    linarith
  have r1 : |(k 1 : ℝ) - j 1| ≤ ‖toC k - ζ‖ + 1 / 2 := by
    have u := abs_sub_le (k 1 : ℝ) ζ.im (j 1)
    have v : |(k 1 : ℝ) - ζ.im| ≤ ‖toC k - ζ‖ := by
      simpa [toC] using Complex.abs_im_le_norm (toC k - ζ)
    have w : |ζ.im - j 1| ≤ 1 / 2 := by simpa [hj, kstar] using abs_sub_round ζ.im
    linarith
  show |f k - f j| ≤ _
  linarith

lemma cur_growth {q m : Z2} (hV : k1_vertex) (T : TorusFields q m) (hq : q ≠ 0) (ζ : ℂ) (x k : Z2) (d : Fin 4) :
    |stepVal (T.E ζ k) x d| ≤ (|stepVal (T.E ζ (kstar ζ)) x d| + 2) * (1 + ‖toC k - ζ‖) := by
  have a := cur_diff hV T hq ζ x k d
  have b := abs_sub_abs_le_abs_sub (stepVal (T.E ζ k) x d) (stepVal (T.E ζ (kstar ζ)) x d)
  have n := norm_nonneg (toC k - ζ)
  have p := abs_nonneg (stepVal (T.E ζ (kstar ζ)) x d)
  nlinarith [mul_nonneg p n]

lemma abs_pdir (d t : Fin 4) : |pdir d t| ≤ 3 / 4 := by
  unfold pdir
  have h : ((d - t : Fin 4).val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (d - t : Fin 4).isLt
  rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
  linarith

/-! ### The faces around a vertex -/

/-- The faces NE, NW, SW, SE of `x`, by their lower left corners. -/
def face (x : Z2) (d : Fin 4) : Z2 := x - (![![0, 0], ![1, 0], ![1, 1], ![0, 1]] : Fin 4 → Z2) d

lemma face_near (x : Z2) (d : Fin 4) : ‖toC (face x d) + hhalf - toC x‖ ≤ 2 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  fin_cases d <;> simp [face, toC, hhalf] <;> ring_nf <;> norm_num

lemma face_diff (x : Z2) (d : Fin 4) : toC (face x d) - toC (face x (d - 1)) = I * toC (step d) := by
  fin_cases d <;> apply Complex.ext <;> simp [face, toC, step]

lemma Et_face {q m : Z2} {T : TorusFields q m} {R : RotorFields T} {Cst σ C : ℝ} {s : Scale} {one : Bool}
    {lam θ : ℂ} (F : TrialFields T R Cst σ C s one lam θ) (x : Z2) (d : Fin 4) :
    F.Fs (face x d) - F.Fs (face x (d - 1)) = stepVal F.Et x d := by
  have a : face x 0 = x := by
    funext i; fin_cases i <;> simp [face]
  have b : face x 1 = x - unitStep 0 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have c : face x 2 = x - unitStep 0 - unitStep 1 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have e : face x 3 = x - unitStep 1 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have c' : x - unitStep 1 - unitStep 0 = x - unitStep 0 - unitStep 1 := sub_right_comm _ _ _
  rcases fc d with rfl | rfl | rfl | rfl
  · rw [show (0 : Fin 4) - 1 = 3 from rfl, a, e]
    simp [stepVal, TrialFields.Et]
  · rw [show (1 : Fin 4) - 1 = 0 from rfl, a, b]
    simp [stepVal, TrialFields.Et]
  · rw [show (2 : Fin 4) - 1 = 1 from rfl, b, c]
    simp [stepVal, TrialFields.Et]
  · rw [show (3 : Fin 4) - 1 = 2 from rfl, c, e]
    simp [stepVal, TrialFields.Et, c']

lemma stream_face {q m : Z2} (T : TorusFields q m) (k : Z2) (H : Z2 → ℝ) (h : IsStream q (T.E0 k) H)
    (x : Z2) (d : Fin 4) : H (face x d) - H (face x (d - 1)) = stepVal (T.E0 k) x d := by
  have a : face x 0 = x - unitStep 1 + unitStep 1 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have a' : face x 3 = x - unitStep 1 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have b : face x 0 = x - unitStep 0 + unitStep 0 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have b' : face x 1 = x - unitStep 0 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have c : face x 1 = x - unitStep 0 - unitStep 1 + unitStep 1 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have c' : face x 2 = x - unitStep 0 - unitStep 1 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have e : face x 3 = x - unitStep 0 - unitStep 1 + unitStep 0 := by
    funext i; fin_cases i <;> simp [face, unitStep]
  have s := h.2.1
  rcases fc d with rfl | rfl | rfl | rfl
  · have u := s 1 (x - unitStep 1)
    rw [← a, ← a'] at u
    rw [show (0 : Fin 4) - 1 = 3 from rfl, u]
    simp [dualRot, stepVal]
    rw [a', sub_add_cancel]
  · have u := s 0 (x - unitStep 0)
    rw [← b, ← b'] at u
    rw [show (1 : Fin 4) - 1 = 0 from rfl, ← neg_sub, u]
    simp [dualRot, stepVal]
    rw [b', sub_add_cancel]
  · have u := s 1 (x - unitStep 0 - unitStep 1)
    rw [← c, ← c'] at u
    rw [show (2 : Fin 4) - 1 = 1 from rfl, ← neg_sub, u]
    simp [dualRot, stepVal]
    rw [c', sub_add_cancel]
  · have u := s 0 (x - unitStep 0 - unitStep 1)
    rw [← e, ← c'] at u
    rw [show (3 : Fin 4) - 1 = 2 from rfl, u]
    simp [dualRot, stepVal]
    rw [c', sub_right_comm, sub_add_cancel]

/-! ### Sums over pairs -/

/-- A weight on the compatible pairs below `Cw W^1`, times a function of the first label of linear growth,
is summable over the pairs. -/
lemma summable_pairs (ζ : ℂ) (w : Z2 → Z2 → ℝ) (Cw : ℝ) (hw0 : ∀ k ℓ, 0 ≤ w k ℓ)
    (hw1 : ∀ k ℓ, ¬ Compatible k ℓ → w k ℓ = 0) (hw2 : ∀ k ℓ, w k ℓ ≤ Cw * Wtail 1 ζ (toC k))
    (g : Z2 × Z2 → ℝ) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ a, |g a| ≤ B * (1 + ‖toC a.1 - ζ‖)) :
    Summable fun a : Z2 × Z2 => w a.1 a.2 * g a := by
  have sub : Summable fun a : Ref => w a.1.1 a.1.2 * g a.1 := by
    obtain ⟨S, -, h⟩ := WtailSums.bound_Ref one_pos 1
    have s := (h ζ B (fun a : Ref => |g a.1|) hB (fun a => by rw [abs_abs, pow_one]; exact hg a.1)).1
    refine Summable.of_norm_bounded (s.mul_left Cw) fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw2 _ _) (abs_nonneg _)
  refine (Function.Injective.summable_iff (g := (Subtype.val : Ref → Z2 × Z2)) Subtype.val_injective ?_).1 sub
  intro a ha
  have : ¬ Compatible a.1 a.2 := fun c => ha ⟨⟨a, c⟩, rfl⟩
  rw [hw1 _ _ this, zero_mul]

lemma sum_marg (w : Z2 → Z2 → ℝ) (f : Z2 → ℝ) (s : Summable fun a : Z2 × Z2 => w a.1 a.2 * f a.1)
    (hw : ∀ k, Summable (w k)) : ∑' a : Z2 × Z2, w a.1 a.2 * f a.1 = ∑' k : Z2, (∑' ℓ, w k ℓ) * f k := by
  rw [s.tsum_prod' fun k => (hw k).mul_right (f k)]
  exact tsum_congr fun k => Summable.tsum_mul_right (f k) (hw k)

lemma sum_ref_eq (w : Z2 → Z2 → ℝ) (hw1 : ∀ k ℓ, ¬ Compatible k ℓ → w k ℓ = 0) (g : Z2 × Z2 → ℝ) :
    ∑' a : Ref, w a.1.1 a.1.2 * g a.1 = ∑' a : Z2 × Z2, w a.1 a.2 * g a := by
  refine tsum_subtype_eq_of_support_subset (s := {a : Z2 × Z2 | Compatible a.1 a.2})
    (f := fun a => w a.1 a.2 * g a) fun a ha => ?_
  by_contra c
  exact ha (by show w a.1 a.2 * g a = 0; rw [hw1 _ _ c, zero_mul])

lemma le_abs_const {a C X : ℝ} (h : a ≤ C * X) (hX : 0 ≤ X) : a ≤ |C| * X :=
  h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hX)

/-! ### The two forms -/

lemma forms : k1_forms := by
  intro hE hV hW c0 Cu Cst C _ hCst
  obtain ⟨Cw, -, hw⟩ := hW
  refine ⟨|C|, min 1 (1 / (2 * Cst + 2)), lt_min one_pos (by positivity), fun σ hσ hσle => ⟨0, ?_⟩⟩
  intro one lam q m hA _ T R _ θ s hs F x z0 ζ Y Z err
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
  obtain ⟨wpos, wsum, -, -, -, wtail⟩ := hw Cst σ hCst hσ σ1 hh s one ζ
  set w : Z2 → Z2 → ℝ := fun k ℓ => wt_a Cst σ s one ζ k ℓ with hwdef
  have w0 : ∀ k ℓ, 0 ≤ w k ℓ := fun k ℓ => (wpos k ℓ).1
  have w1 : ∀ k ℓ, ¬ Compatible k ℓ → w k ℓ = 0 := fun k ℓ => (wpos k ℓ).2
  have w2 : ∀ k ℓ, w k ℓ ≤ Cw * Wtail 1 ζ (toC k) := by
    intro k ℓ
    have t := (wtail 1 hγ).1 k ℓ
    have := mul_nonneg hsv (norm_nonneg (fderiv ℝ (fun z => wt_a Cst σ s one z k ℓ) ζ))
    simp only [hwdef]
    linarith
  have wk : ∀ k, Summable (w k) := by
    intro k
    exact wsum.summable.comp_injective (i := fun ℓ : Z2 => (k, ℓ)) fun a b e => (Prod.ext_iff.1 e).2
  have err0 : 0 ≤ err := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  set f : Z2 → Fin 4 → ℝ := fun k d => stepVal (T.E ζ k) x d with hf
  set B : Fin 4 → ℝ := fun d => |f (kstar ζ) d| + 2 with hBdef
  have B0 : ∀ d, 0 ≤ B d := fun d => by positivity
  have grow : ∀ k d, |f k d| ≤ B d * (1 + ‖toC k - ζ‖) := fun k d => cur_growth hV T hq ζ x k d
  -- the stream of each reference
  have sF : ∀ d, Summable fun a : Z2 × Z2 => w a.1 a.2 * f a.1 d := fun d =>
    summable_pairs ζ w Cw w0 w1 w2 (fun a => f a.1 d) (B d) (B0 d) fun a => grow a.1 d
  have Et_eq : ∀ d, Etil T Cst σ s one ζ x d = ∑' k : Z2, (∑' ℓ, w k ℓ) * f k d := fun d =>
    sum_marg w (fun k => f k d) (sF d) wk
  have sM : ∀ d, Summable fun k : Z2 => (∑' ℓ, w k ℓ) * f k d := by
    intro d
    have := (sF d).prod
    exact this.congr fun k => Summable.tsum_mul_right (f k d) (wk k)
  choose H hH using fun k => (hE q m T hq).1 k
  set tm : Z2 → Z2 → Z2 → ℝ := fun k p p' => H k p' - H k p
      + ((toC k - ζ) * (starRingEnd ℂ) (I * (toC p' - toC p) / toC q)).re with htm
  have tm_add : ∀ k p p' p'', tm k p p'' = tm k p p' + tm k p' p'' := by
    intro k p p' p''
    have e : I * (toC p'' - toC p) / toC q
        = I * (toC p' - toC p) / toC q + I * (toC p'' - toC p') / toC q := by ring
    simp only [htm]
    rw [e, map_add, mul_add, Complex.add_re]
    ring
  have tm_face : ∀ k d, tm k (face x (d - 1)) (face x d) = f k d := by
    intro k d
    simp only [htm, hf]
    rw [stream_face T k (H k) (hH k) x d, face_diff, stepVal_E]
    congr 2
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_div₀, map_neg]
    ring
  have est : ∀ p p' z, ‖toC p + hhalf - toC x‖ ≤ 2 → ‖toC p' + hhalf - toC x‖ ≤ 2 →
      |F.Fs p' - F.Fs p - ∑' k, (∑' ℓ, w k ℓ) * tm k p p'|
        ≤ |C| * (σ ^ 2 * (∑' k : Z2, Wtail 1 ζ (toC k) * |tm k p p' - z|) + err) := by
    intro p p' z h h'
    refine le_abs_const (F.est_s H hH x p p' h h' z 1 hγ) (add_nonneg (mul_nonneg (sq_nonneg _) ?_) err0)
    exact tsum_nonneg fun k => mul_nonneg (WtailSums.nonneg _ _ _) (abs_nonneg _)
  -- the potential on vertices and midpoints
  choose U hU using fun a : Ref => (hE q m T hq).2 R a.1.1 a.1.2 a.2
  set um : Ref → MidPos → MidPos → ℝ := fun a p p' => U a p' - U a p
      + ((toC a.1.2 + hhalf - ζ) * (starRingEnd ℂ) ((toC p'.1 - toC p.1) / (2 * toC q))).re with hum
  have um_add : ∀ a p p' p'', um a p p'' = um a p p' + um a p' p'' := by
    intro a p p' p''
    have e : (toC p''.1 - toC p.1) / (2 * toC q)
        = (toC p'.1 - toC p.1) / (2 * toC q) + (toC p''.1 - toC p'.1) / (2 * toC q) := by ring
    simp only [hum]
    rw [e, map_add, mul_add, Complex.add_re]
    ring
  set r : Z2 × Z2 → Fin 4 → ℝ := fun a d => pdir d (R.Ta a.1 a.2 x) - f a.1 d / 2 with hr
  have um_half : ∀ (a : Ref) d, um a (vpos x) (mpos x d) = r a.1 d := by
    intro a d
    have e : toC (mpos x d).1 - toC (vpos x).1 = toC (step d) := by
      show toC (2 • x + step d) - toC (2 • x) = _
      rw [toC_add]
      ring
    have k : (toC a.1.2 + hhalf - ζ) * (starRingEnd ℂ) (toC (step d) / (2 * toC q))
        = (toC a.1.2 + hhalf - toC a.1.1) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d)) / 2
          - (ζ - toC a.1.1) / (starRingEnd ℂ) (toC q) * (starRingEnd ℂ) (toC (step d)) / 2 := by
      rw [map_div₀, map_mul, map_ofNat]
      ring
    simp only [hum, hr, hf]
    rw [(hU a).2 x d, (hU a).1 x, e, k, stepVal_E, Complex.sub_re, Complex.div_ofNat_re,
      Complex.div_ofNat_re, halfStep]
    ring
  have near_v : ‖toC (vpos x).1 / 2 - toC x‖ ≤ 2 := by
    have : toC (vpos x).1 / 2 - toC x = 0 := by
      show toC (2 • x) / 2 - toC x = 0
      rw [toC_two]
      ring
    rw [this, norm_zero]
    norm_num
  have near_m : ∀ d, ‖toC (mpos x d).1 / 2 - toC x‖ ≤ 2 := by
    intro d
    have : toC (mpos x d).1 / 2 - toC x = toC (step d) / 2 := by
      show toC (2 • x + step d) / 2 - toC x = _
      rw [toC_add, toC_two]
      ring
    rw [this]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    fin_cases d <;> simp [toC, step] <;> norm_num
  have estm : ∀ p p' z, ‖toC p.1 / 2 - toC x‖ ≤ 2 → ‖toC p'.1 / 2 - toC x‖ ≤ 2 →
      |F.Fm p' - F.Fm p - ∑' a : Ref, w a.1.1 a.1.2 * um a p p'|
        ≤ |C| * (σ ^ 2 * (∑' a : Ref, Wtail 1 ζ (toC a.1.1) * |um a p p' - z|) + err) := by
    intro p p' z h h'
    refine le_abs_const (F.est_m U hU x p p' h h' z 1 hγ) (add_nonneg (mul_nonneg (sq_nonneg _) ?_) err0)
    exact tsum_nonneg fun a => mul_nonneg (WtailSums.nonneg _ _ _) (abs_nonneg _)
  have sr : ∀ d, Summable fun a : Ref => w a.1.1 a.1.2 * r a.1 d := by
    intro d
    refine (summable_pairs ζ w Cw w0 w1 w2 (fun a => r a d) (B d + 1) (add_nonneg (B0 d) zero_le_one)
      fun a => ?_).comp_injective Subtype.val_injective
    have p := abs_pdir d (R.Ta a.1 a.2 x)
    have g := grow a.1 d
    have t := abs_sub (pdir d (R.Ta a.1 a.2 x)) (f a.1 d / 2)
    rw [abs_div, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] at t
    have n := norm_nonneg (toC a.1 - ζ)
    have b := mul_nonneg (B0 d) n
    have c := mul_nonneg (B0 d) (add_nonneg zero_le_one n)
    have e : (B d + 1) * (1 + ‖toC a.1 - ζ‖) = B d * (1 + ‖toC a.1 - ζ‖) + (1 + ‖toC a.1 - ζ‖) := by ring
    simp only [hr]
    linarith
  have rftil_eq : ∀ d, rftil T R Cst σ s one ζ x d = ∑' a : Ref, w a.1.1 a.1.2 * r a.1 d := fun d =>
    (sum_ref_eq w w1 fun a => r a d).symm
  refine ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d d' => ?_⟩
  · have h := est (face x (d - 1)) (face x d) z0 (face_near _ _) (face_near _ _)
    simp only [tm_face, Et_face] at h
    rw [← Et_eq] at h
    exact h
  · have h := est (face x (d - 1)) (face x (d + 1)) z0 (face_near _ _) (face_near _ _)
    have e : ∀ k, tm k (face x (d - 1)) (face x (d + 1)) = f k d + f k (d + 1) := by
      intro k
      have u := tm_face k (d + 1)
      rw [add_sub_cancel_right] at u
      rw [tm_add k _ (face x d), tm_face, u]
    have a := Et_face F x d
    have b := Et_face F x (d + 1)
    rw [add_sub_cancel_right] at b
    have l : F.Fs (face x (d + 1)) - F.Fs (face x (d - 1)) = stepVal F.Et x d + stepVal F.Et x (d + 1) := by
      rw [← a, ← b]
      ring
    have m : ∑' k : Z2, (∑' ℓ, w k ℓ) * (f k d + f k (d + 1))
        = Etil T Cst σ s one ζ x d + Etil T Cst σ s one ζ x (d + 1) := by
      rw [Et_eq, Et_eq, ← (sM d).tsum_add (sM (d + 1))]
      exact tsum_congr fun k => mul_add _ _ _
    simp only [e] at h
    rw [l, m] at h
    have y : Y d + Y (d + 1) = stepVal F.Et x d + stepVal F.Et x (d + 1)
        - (Etil T Cst σ s one ζ x d + Etil T Cst σ s one ζ x (d + 1)) := by
      simp only [Y]
      ring
    rw [y]
    exact h
  · have h := estm (vpos x) (mpos x d) z0 near_v (near_m d)
    simp only [um_half] at h
    rw [← rftil_eq] at h
    exact h
  · have h := estm (mpos x d') (mpos x d) z0 (near_m d') (near_m d)
    have e : ∀ a : Ref, um a (mpos x d') (mpos x d) = r a.1 d - r a.1 d' := by
      intro a
      have u := um_add a (vpos x) (mpos x d') (mpos x d)
      rw [um_half, um_half] at u
      linarith
    have m : ∑' a : Ref, w a.1.1 a.1.2 * (r a.1 d - r a.1 d')
        = rftil T R Cst σ s one ζ x d - rftil T R Cst σ s one ζ x d' := by
      rw [rftil_eq, rftil_eq, ← (sr d).tsum_sub (sr d')]
      exact tsum_congr fun a => mul_sub _ _ _
    simp only [e] at h
    rw [m] at h
    have z : Z d - Z d' = F.Fm (mpos x d) - F.Fm (mpos x d')
        - (rftil T R Cst σ s one ζ x d - rftil T R Cst σ s one ζ x d') := by
      simp only [Z, TrialFields.rft]
      ring
    rw [z]
    exact h

/-! ### The crude bound -/

lemma crude : k1_crude := by
  intro hF hV _ c0 Cu Cst C hc0 hCst
  obtain ⟨K, σ₀, hσ₀, h⟩ := hF c0 Cu Cst C hc0 hCst
  obtain ⟨S, S0, hS⟩ := WtailSums.bound_Z2 one_pos 1
  obtain ⟨S', S0', hS'⟩ := WtailSums.bound_Ref one_pos 1
  refine ⟨|K| * (2 * S + 2 * S' + 1), min σ₀ 1, lt_min hσ₀ one_pos, fun σ hσ hσle => ?_⟩
  obtain ⟨Q₀, hQ⟩ := h σ hσ (hσle.trans (min_le_left _ _))
  refine ⟨Q₀, ?_⟩
  intro one lam q m hA hq0 T R hU θ s hs F x d ζ
  have hq : q ≠ 0 := by
    intro e
    have := hA.1
    rw [e] at this
    have z : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [z, norm_zero] at this
    linarith
  have σ1 : σ ≤ 1 := hσle.trans (min_le_right _ _)
  set err := epsOf lam q m / NN q with herr
  have err0 : 0 ≤ err := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  have err1 : err ≤ σ ^ 2 := by
    have N : (25 : ℝ) ≤ NN q := by
      unfold NN
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [hA.1]
    have e : epsOf lam q m ≤ 2 * σ ^ 3 := hA.2.2.2.1
    have c : σ ^ 3 ≤ σ ^ 2 := pow_le_pow_of_le_one hσ.le σ1 (by norm_num)
    rw [herr, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left N (sq_nonneg σ)]
  have fin : ∀ a X T' : ℝ, a ≤ K * (σ ^ 2 * X + err) → 0 ≤ X → X ≤ T' → T' ≤ 2 * S + 2 * S' →
      a ≤ |K| * (2 * S + 2 * S' + 1) * σ ^ 2 := by
    intro a X T' h1 h2 h3 h4
    have p : 0 ≤ σ ^ 2 * X + err := add_nonneg (mul_nonneg (sq_nonneg _) h2) err0
    refine (le_abs_const h1 p).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg σ)]
  have H := hQ one lam q m hA hq0 T R hU θ s hs F x
  constructor
  · have a := (H (stepVal (T.E ζ (kstar ζ)) x d)).1 d
    have b := hS ζ 2 (fun k => |stepVal (T.E ζ k) x d - stepVal (T.E ζ (kstar ζ)) x d|) (by norm_num)
      (fun k => by
        rw [abs_abs, pow_one]
        have := cur_diff hV T hq ζ x k d
        linarith [norm_nonneg (toC k - ζ)])
    refine fin _ _ (2 * S) a (tsum_nonneg fun k => mul_nonneg (WtailSums.nonneg _ _ _) (abs_nonneg _))
      ((le_abs_self _).trans b.2) (by linarith)
  · have a := (H (rfRef T R ζ x (kstar ζ) (kstar ζ) d)).2.2.1 d
    have b := hS' ζ 2 (fun a : Ref => |rfRef T R ζ x a.1.1 a.1.2 d - rfRef T R ζ x (kstar ζ) (kstar ζ) d|)
      (by norm_num) (fun a => by
        rw [abs_abs, pow_one]
        have c := cur_diff hV T hq ζ x a.1.1 d
        have p := abs_pdir d (R.Ta a.1.1 a.1.2 x)
        have p' := abs_pdir d (R.Ta (kstar ζ) (kstar ζ) x)
        have n := norm_nonneg (toC a.1.1 - ζ)
        unfold rfRef
        rw [abs_le] at c p p' ⊢
        constructor <;> linarith [c.1, c.2, p.1, p.2, p'.1, p'.2])
    refine fin _ _ (2 * S') a (tsum_nonneg fun a => mul_nonneg (WtailSums.nonneg _ _ _) (abs_nonneg _))
      ((le_abs_self _).trans b.2) (by linarith)

end K1Forms

theorem k1_forms_holds : k1_forms := K1Forms.forms

theorem k1_crude_holds : k1_crude := K1Forms.crude

end FinalRotors

#print axioms FinalRotors.k1_forms_holds
#print axioms FinalRotors.k1_crude_holds
