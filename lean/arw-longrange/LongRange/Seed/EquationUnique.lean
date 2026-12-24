/-
For `z > 0` the equation `eq:q` has at most one solution with values in `[0, 1]`. For two solutions
`f`, `g` let `D(l)` be the difference of the products of `1 - f` and of `1 - g` over a list `l` of
states. Then `D(l) = e^(-z W(l)) K D(l)`, where `K` passes to the list of all child states, so it
preserves constants; and `D(l) = 0` if `W(l) = 0`, since a solution vanishes where nothing is
pending. Hence `|D| ≤ e^(-z m)` for every `m`.

Text: line 146.
-/
import LongRange.StageBSeed
import LongRange.Seed.SmallQIter

open Filter
open scoped Topology

namespace ArwLongrange
namespace StageB
namespace EquationAux

open TorusLimit OrderAux

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h : ℕ} {P : G → ℝ} {δ s r p : ℝ}

/-- The child states of the root of `T`. -/
private def childList (T : ℕ → TCell G) : List (TState G h) :=
  if ((T 1).kids : ℕ) = 0 then []
  else if ((T 1).kids : ℕ) = 1 then [childState h T 0]
  else [childState h T 0, childState h T 1]

/-- The kernel from a list of states to the list of all their child states. -/
private noncomputable def genOp (P : G → ℝ) (s r p : ℝ) :
    List (TState G h) → (List (TState G h) → ℝ) → ℝ
  | [], F => F []
  | t :: l, F => visits P s r p (List.range' (2 ^ h) (2 ^ h))
      (fun T => genOp P s r p l fun l' => F (childList T ++ l')) t.tree

private noncomputable def oneOp (P : G → ℝ) (s r p : ℝ) (a : TState G h → ℝ) (t : TState G h) :
    ℝ :=
  visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => ((childList T).map a).prod) t.tree

private lemma visits_const_mul (l : List ℕ) (c : ℝ) (g : (ℕ → TCell G) → ℝ) (T : ℕ → TCell G) :
    visits P s r p l (fun u => c * g u) T = c * visits P s r p l g T := by
  induction l generalizing T with
  | nil => rfl
  | cons m l ih =>
    simp only [visits, visit, ih]
    split_ifs
    · have em : ∀ (a : Bool) (v : Bool → Fin 3 → ℝ),
          emitSum s p a (fun b k => c * v b k) = c * emitSum s p a v := fun a v => by
        simp only [emitSum, Finset.mul_sum, mul_left_comm]
      have om : ∀ (o : Option Bool) (v : Bool → Bool → ℝ),
          oldSum r o (fun a n => c * v a n) = c * oldSum r o v := fun o v => by
        cases o <;> simp only [oldSum]
        ring
      simp only [em, om, mul_left_comm _ c]
      exact tsum_mul_left
    · rfl

private lemma genOp_const_mul (l : List (TState G h)) (c : ℝ) (F : List (TState G h) → ℝ) :
    genOp P s r p l (fun l' => c * F l') = c * genOp P s r p l F := by
  induction l generalizing F with
  | nil => rfl
  | cons t l ih => simp only [genOp, ih, visits_const_mul]

private lemma genOp_bound (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : List (TState G h))
    {F : List (TState G h) → ℝ} {B : ℝ} (hF : ∀ l, ‖F l‖ ≤ B) : ‖genOp P s r p l F‖ ≤ B := by
  induction l generalizing F with
  | nil => exact hF []
  | cons t l ih =>
    have hB : 0 ≤ B := (norm_nonneg _).trans (hF [])
    have hX : ∀ T : ℕ → TCell G, ‖genOp P s r p l fun l' => F (childList T ++ l')‖ ≤ B :=
      fun T => ih fun _ => hF _
    have up := visits_mono hP hs hr hp (List.range' (2 ^ h) (2 ^ h)) (g' := fun _ => B) hX
      (fun _ => (Real.norm_of_nonneg hB).le)
      (fun T => (le_abs_self _).trans (hX T)) t.tree
    have low := visits_mono hP hs hr hp (List.range' (2 ^ h) (2 ^ h)) (g := fun _ => -B)
      (fun _ => (norm_neg B).trans_le (Real.norm_of_nonneg hB).le) hX
      (fun T => (abs_le.1 (hX T)).1) t.tree
    rw [SmallQ.visits_const hP] at up low
    exact abs_le.2 ⟨low, up⟩

private lemma genOp_sub (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) (l : List (TState G h))
    {F F' : List (TState G h) → ℝ} {B : ℝ} (hF : ∀ l, ‖F l‖ ≤ B) (hF' : ∀ l, ‖F' l‖ ≤ B) :
    genOp P s r p l (fun l' => F l' - F' l') = genOp P s r p l F - genOp P s r p l F' := by
  induction l generalizing F F' with
  | nil => rfl
  | cons t l ih =>
    have e : (fun T : ℕ → TCell G =>
          genOp P s r p l fun l' => F (childList T ++ l') - F' (childList T ++ l'))
        = fun T => (genOp P s r p l fun l' => F (childList T ++ l'))
          - genOp P s r p l fun l' => F' (childList T ++ l') :=
      funext fun T => ih (fun _ => hF _) (fun _ => hF' _)
    simp only [genOp, e]
    exact visits_sub hP hs hr hp _ (fun T => genOp_bound hP hs hr hp l fun _ => hF _)
      (fun T => genOp_bound hP hs hr hp l fun _ => hF' _) _

/-- On a product over the list the kernel factors. -/
private lemma genOp_prod (l : List (TState G h)) (a : TState G h → ℝ) :
    genOp P s r p l (fun l' => (l'.map a).prod) = (l.map (oneOp P s r p a)).prod := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [genOp, List.map_append, List.prod_append, genOp_const_mul, ih, List.map_cons,
      List.prod_cons, oneOp]
    simp only [mul_comm _ (l.map _).prod, visits_const_mul]

omit [AddCommGroup G] [DecidableEq G] in
private lemma norm_le_one {q : TState G h → ℝ} (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1)
    (t : TState G h) : ‖q t‖ ≤ 1 :=
  (Real.norm_of_nonneg (hq t).1).trans_le (hq t).2

private lemma diff_eq (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : TState G h → ℝ} (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1)
    (t : TState G h) : meanOp P s r p q t - pairOp P s r p q q t
      = visits P s r p (List.range' (2 ^ h) (2 ^ h)) (fun T => kidSum q T - pairKid q T)
          t.tree := by
  have b1 : ∀ T : ℕ → TCell G, ‖kidSum q T‖ ≤ 2 := fun T =>
    (norm_kidSum_le (𝕜 := ℝ) (norm_le_one hq) T).trans_eq one_add_one_eq_two
  have b2 : ∀ T : ℕ → TCell G, ‖pairKid q T‖ ≤ 2 := fun T =>
    (kids_order (fun u => (hq u).1) (fun _ => le_rfl) (fun u => (hq u).2) T).2.1.trans one_le_two
  exact (visits_sub hP hs hr hp _ b1 b2 _).symm

private lemma oneOp_eq (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {q : TState G h → ℝ}
    (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) (t : TState G h) :
    oneOp P s r p (fun u => 1 - q u) t = 1 - (meanOp P s r p q t - pairOp P s r p q q t) := by
  have e : (fun T : ℕ → TCell G => ((childList (h := h) T).map fun u => 1 - q u).prod)
      = fun T => 1 - (kidSum q T - pairKid q T) := by
    funext T
    unfold childList kidSum pairKid
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    generalize (T 1).kids = k
    fin_cases k <;> simp
    ring
  have b : ∀ T : ℕ → TCell G, ‖kidSum q T - pairKid q T‖ ≤ 1 := fun T => by
    have K := kids_order (fun u => (hq u).1) (fun _ => le_rfl) (fun u => (hq u).2) T
    rw [Real.norm_of_nonneg K.2.2.1]
    exact K.2.2.2.2
  rw [diff_eq hP hs hr hp hq, oneOp, e, visits_sub hP hs hr hp _ (g := fun _ => (1 : ℝ))
    (B := 1) (by simp) b, SmallQ.visits_const hP]

/-- **For `z > 0` there is at most one solution of `eq:q`.** -/
lemma solution_unique (hh : 1 ≤ h) (hP : IsStepLaw P δ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hp : p ∈ Set.Icc (0 : ℝ) 1) {z : ℝ} (hz : 0 < z)
    {f g : TState G h → ℝ} (hf : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ t, g t ∈ Set.Icc (0 : ℝ) 1) (ef : ∀ t, f t = stepZ P s r p z f t)
    (eg : ∀ t, g t = stepZ P s r p z g t) (t : TState G h) : f t = g t := by
  have H : Small s r p := by
    refine ⟨hs, ?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le]
    · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set W : List (TState G h) → ℕ := fun l => (l.map frontier).sum with hW
  set A : (TState G h → ℝ) → List (TState G h) → ℝ :=
    fun q l => (l.map fun u => 1 - q u).prod with hA
  have prodW : ∀ q : TState G h → ℝ, (∀ t, q t ∈ Set.Icc (0 : ℝ) 1) →
      (∀ t, q t = stepZ P s r p z q t) → ∀ l,
      A q l = Real.exp (-(z * W l)) * genOp P s r p l (A q) := by
    intro q hq eq l
    simp only [hA, genOp_prod]
    induction l with
    | nil => simp [hW]
    | cons u l ih =>
      have e1 : 1 - q u = Real.exp (-(z * frontier u))
          * oneOp P s r p (fun v => 1 - q v) u := by
        rw [oneOp_eq hP hs hr hp hq]
        conv_lhs => rw [eq u]
        unfold stepZ
        ring
      have e2 : Real.exp (-(z * W (u :: l)))
          = Real.exp (-(z * frontier u)) * Real.exp (-(z * W l)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [hW, List.map_cons, List.sum_cons, Nat.cast_add]
        ring
      simp only [List.map_cons, List.prod_cons]
      rw [ih, e1, e2]
      ring
  have bA : ∀ q : TState G h → ℝ, (∀ t, q t ∈ Set.Icc (0 : ℝ) 1) →
      ∀ l, A q l ∈ Set.Icc (0 : ℝ) 1 := by
    intro q hq l
    induction l with
    | nil => exact ⟨zero_le_one, le_rfl⟩
    | cons u l ih =>
      have h1 : 0 ≤ 1 - q u := sub_nonneg.2 (hq u).2
      simp only [hA, List.map_cons, List.prod_cons] at ih ⊢
      exact ⟨mul_nonneg h1 ih.1,
        (mul_le_of_le_one_left ih.1 (sub_le_self _ (hq u).1)).trans ih.2⟩
  have zero : ∀ q : TState G h → ℝ, (∀ t, q t ∈ Set.Icc (0 : ℝ) 1) →
      (∀ t, q t = stepZ P s r p z q t) → ∀ u : TState G h, frontier u = 0 → q u = 0 := by
    intro q hq eq u hu
    refine le_antisymm (SmallQ.smallQ_of_empty hh hP H hq (fun v hv => ?_) u hu) (hq u).1
    rw [← diff_eq hP hs hr hp hq]
    conv_lhs => rw [eq v]
    simp [stepZ, hv]
  have decay : ∀ m : ℕ, ∀ l, ‖A f l - A g l‖ ≤ Real.exp (-z) ^ m := by
    intro m
    induction m with
    | zero =>
      intro l
      rw [pow_zero, Real.norm_eq_abs, abs_le]
      have a := bA f hf l
      have b := bA g hg l
      exact ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    | succ m ih =>
      intro l
      by_cases h0 : W l = 0
      · have e : A f l = A g l := by
          refine congrArg List.prod (List.map_congr_left fun u hu => ?_)
          have hu0 : frontier u = 0 := List.sum_eq_zero_iff.1 h0 _ (List.mem_map_of_mem hu)
          rw [zero f hf ef u hu0, zero g hg eg u hu0]
        rw [e, sub_self, norm_zero]
        positivity
      have nA : ∀ q : TState G h → ℝ, (∀ t, q t ∈ Set.Icc (0 : ℝ) 1) → ∀ l, ‖A q l‖ ≤ 1 :=
        fun q hq l => (Real.norm_of_nonneg (bA q hq l).1).trans_le (bA q hq l).2
      have e : A f l - A g l
          = Real.exp (-(z * W l)) * genOp P s r p l (fun l' => A f l' - A g l') := by
        rw [genOp_sub hP hs hr hp l (nA f hf) (nA g hg), mul_sub, ← prodW f hf ef,
          ← prodW g hg eg]
      have he : Real.exp (-(z * W l)) ≤ Real.exp (-z) := by
        have : (1 : ℝ) ≤ W l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        exact Real.exp_le_exp.2 (neg_le_neg (le_mul_of_one_le_right hz.le this))
      rw [e, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, pow_succ']
      exact mul_le_mul he (genOp_bound hP hs hr hp l ih) (norm_nonneg _) (Real.exp_pos _).le
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-z)).le
    (Real.exp_lt_one_iff.2 (neg_neg_of_pos hz))
  have h0 := ge_of_tendsto' lim fun m => decay m [t]
  have e : A f [t] - A g [t] = g t - f t := by
    simp [hA]
  rw [e, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0.symm

end EquationAux
end StageB
end ArwLongrange
