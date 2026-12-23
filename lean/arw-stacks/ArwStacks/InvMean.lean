/-
For part 2 of `le:inverse`.  The exploration looks only below its counts.  The first `M` letters
of every site form a finite product space; there a letter on which a function does not depend may
be averaged out, and `exp (θ X - θ² σ²)` has mean at most one.
-/
import ArwStacks.InvCut

open MeasureTheory
open scoped ENNReal Classical

namespace ArwStacks

universe u v

namespace InvT

open ArwStacks.Inv

variable {W : Type u} [Fintype W] [DecidableEq W] {L : W → Type v}
  [∀ i, Fintype (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, MeasurableSingletonClass (L i)]

/-! ### The exploration looks only below its counts -/

omit [Fintype W] [(i : W) → Fintype (L i)] [∀ (i : W), MeasurableSingletonClass (L i)] in
lemma run_le_succ (s : Rule L) (f : Fut L) (n : ℕ) (i : W) : run s f n i ≤ run s f (n + 1) i := by
  simp only [run]
  cases s f (run s f n) with
  | none => exact le_rfl
  | some j =>
    simp only [Option.elim]
    rw [Function.update_apply]
    split
    · rename_i h
      rw [h]
      omega
    · exact le_rfl

lemma run_congr {s : Rule L} (had : Adapted s) {f f' : Fut L} {n : ℕ}
    (h : ∀ i k, k < run s f n i → f i k = f' i k) : run s f' n = run s f n := by
  have key : ∀ m ≤ n, run s f' m = run s f m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have e := ih (by omega)
      have hs : s f (run s f m) = s f' (run s f m) :=
        had f f' _ fun i k hk => h i k (lt_of_lt_of_le hk
          (monotone_nat_of_le_succ (f := fun j => run s f j i) (fun j => run_le_succ s f j i)
            (show m ≤ n by omega)))
      simp only [run, e, hs]
  exact key n le_rfl

omit [DecidableEq W] [(i : W) → Fintype (L i)] [∀ (i : W), MeasurableSingletonClass (L i)] in
lemma tot_congr (X : ∀ i, L i → ℝ) {f f' : Fut L} {r : W → ℕ}
    (h : ∀ i k, k < r i → f i k = f' i k) : tot X f r = tot X f' r :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k hk => by
    rw [h i k (Finset.mem_range.1 hk)]

omit [(i : W) → Fintype (L i)] [∀ (i : W), MeasurableSingletonClass (L i)] in
lemma tot_update (X : ∀ i, L i → ℝ) (f : Fut L) (r : W → ℕ) (i : W) :
    tot X f (Function.update r i (r i + 1)) = tot X f r + X i (f i (r i)) := by
  have h : ∀ j, ∑ k ∈ Finset.range (Function.update r i (r i + 1) j), X j (f j k)
      = ∑ k ∈ Finset.range (r j), X j (f j k) + if j = i then X i (f i (r i)) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Finset.sum_range_succ, ite_eq_left rfl]
    · rw [Function.update_of_ne hj, ite_eq_right hj, add_zero]
  unfold tot
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma weighted_update (σ : W → ℝ) (r : W → ℕ) (i : W) :
    ∑ j, (Function.update r i (r i + 1) j : ℝ) * σ j = ∑ j, (r j : ℝ) * σ j + σ i := by
  have h : ∀ j, (Function.update r i (r i + 1) j : ℝ) * σ j
      = (r j : ℝ) * σ j + if j = i then σ i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ite_eq_left rfl]
      push_cast
      ring
    · rw [Function.update_of_ne hj, ite_eq_right hj, add_zero]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Finitely many letters -/

/-- The first `M` letters at every site. -/
abbrev Cfg (L : W → Type v) (M : ℕ) := ∀ c : W × Fin M, L c.1

def proj (M : ℕ) (f : Fut L) : Cfg L M := fun c => f c.1 c.2

noncomputable def fill [∀ i, Nonempty (L i)] (M : ℕ) (a : Cfg L M) : Fut L := fun i k =>
  if h : k < M then a (i, ⟨k, h⟩) else Classical.choice inferInstance

noncomputable def wt (net : Net W L) {M : ℕ} (a : Cfg L M) : ℝ :=
  ∏ c : W × Fin M, (net.p c.1 (a c)).toReal

omit [DecidableEq W] [(i : W) → Fintype (L i)] [∀ (i : W), MeasurableSingletonClass (L i)] in
lemma wt_nonneg (net : Net W L) {M : ℕ} (a : Cfg L M) : 0 ≤ wt net a :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

omit [Fintype W] [DecidableEq W] [∀ (i : W), MeasurableSingletonClass (L i)] in
lemma sum_p (net : Net W L) (i : W) : ∑ a, (net.p i a).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun a _ => (net.p i).apply_ne_top a, ← tsum_fintype
    (L := SummationFilter.unconditional _), PMF.tsum_coe, ENNReal.toReal_one]

lemma sum_wt (net : Net W L) (M : ℕ) : ∑ a : Cfg L M, wt net a = 1 := by
  unfold wt
  rw [← Fintype.prod_sum fun (c : W × Fin M) (x : L c.1) => (net.p c.1 x).toReal]
  exact Finset.prod_eq_one fun c _ => sum_p net c.1

omit [DecidableEq W] in
lemma futLaw_point (net : Net W L) (M : ℕ) (a : Cfg L M) :
    futLaw net (proj M ⁻¹' {a}) = ENNReal.ofReal (wt net a) := by
  have e : proj M ⁻¹' {a} = Set.univ.pi fun i =>
      Set.pi (Finset.range M : Set ℕ) fun k => {x : L i | ∀ h : k < M, x = a (i, ⟨k, h⟩)} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    constructor
    · intro h i k _ hk
      exact congrFun h (i, ⟨k, hk⟩)
    · intro h
      funext c
      exact h c.1 c.2 (Finset.mem_coe.2 (Finset.mem_range.2 c.2.isLt)) c.2.isLt
  unfold wt
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg, e, futLaw,
    Measure.infinitePi_eq_pi, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.infinitePi_pi _ fun k _ => (Set.toFinite _).measurableSet, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 : {x : L i | ∀ h : (k : ℕ) < M, x = a (i, ⟨k, h⟩)} = {a (i, k)} := by
    ext x
    exact ⟨fun h => h k.isLt, fun h _ => h⟩
  rw [h1, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

lemma futLaw_cfg (net : Net W L) (M : ℕ) (E : Finset (Cfg L M)) :
    futLaw net (proj M ⁻¹' (E : Set (Cfg L M))) = ENNReal.ofReal (∑ a ∈ E, wt net a) := by
  have hm : Measurable (proj (L := L) M) :=
    Measurable.of_eval fun c => (measurable_pi_apply (c.2 : ℕ)).comp (measurable_pi_apply c.1)
  rw [← sum_measure_preimage_singleton E fun a _ => hm (measurableSet_singleton a),
    ENNReal.ofReal_sum_of_nonneg fun a _ => wt_nonneg net a]
  exact Finset.sum_congr rfl fun a _ => futLaw_point net M a

/-- A letter on which `G` does not depend may be averaged out. -/
lemma average (net : Net W L) {M : ℕ} (c : W × Fin M) (G : Cfg L M → ℝ)
    (hG : ∀ a b, G (Function.update a c b) = G a) (h : L c.1 → ℝ) :
    ∑ a, wt net a * G a * h (a c) = (∑ a, wt net a * G a) * ∑ b, (net.p c.1 b).toReal * h b := by
  have hinv : Function.Involutive
      fun q : Cfg L M × L c.1 => (Function.update q.1 c q.2, q.1 c) := by
    intro q
    simp
  have hw : ∀ (a : Cfg L M) (b : L c.1),
      wt net (Function.update a c b) * (net.p c.1 (a c)).toReal
        = wt net a * (net.p c.1 b).toReal := by
    intro a b
    unfold wt
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase Finset.univ (fun c' => (net.p c'.1 (a c')).toReal)
        (Finset.mem_univ c), Function.update_self]
    have : ∏ c' ∈ Finset.univ.erase c, (net.p c'.1 (Function.update a c b c')).toReal
        = ∏ c' ∈ Finset.univ.erase c, (net.p c'.1 (a c')).toReal :=
      Finset.prod_congr rfl fun c' hc' => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc')]
    rw [this]
    ring
  calc ∑ a, wt net a * G a * h (a c)
      = ∑ q : Cfg L M × L c.1, wt net q.1 * (net.p c.1 q.2).toReal * G q.1 * h (q.1 c) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_p, mul_one]
    _ = ∑ q : Cfg L M × L c.1, wt net q.1 * (net.p c.1 q.2).toReal * G q.1 * h q.2 := by
        rw [← Equiv.sum_comp (hinv.toPerm _)
          fun q : Cfg L M × L c.1 => wt net q.1 * (net.p c.1 q.2).toReal * G q.1 * h (q.1 c)]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Function.Involutive.coe_toPerm, Function.update_self]
        rw [hw, hG]
    _ = (∑ a, wt net a * G a) * ∑ b, (net.p c.1 b).toReal * h b := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### One letter -/

lemma mgf_le (net : Net W L) (i : W) (X : L i → ℝ) (θ : ℝ)
    (hmean : ∑ a, (net.p i a).toReal * X a = 0) (hb : ∀ a, |θ * X a| ≤ 1) :
    ∑ a, (net.p i a).toReal
      * Real.exp (θ * X a - θ ^ 2 * ∑ b, (net.p i b).toReal * X b ^ 2) ≤ 1 := by
  set σ := ∑ b, (net.p i b).toReal * X b ^ 2 with hσ
  have h1 : ∑ a, (net.p i a).toReal * Real.exp (θ * X a) ≤ Real.exp (θ ^ 2 * σ) := by
    have h2 : ∀ a, (net.p i a).toReal * Real.exp (θ * X a)
        ≤ (net.p i a).toReal + θ * ((net.p i a).toReal * X a)
          + θ ^ 2 * ((net.p i a).toReal * X a ^ 2) := by
      intro a
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hb a))).2
      have h4 := mul_le_mul_of_nonneg_left
        (show Real.exp (θ * X a) ≤ 1 + θ * X a + (θ * X a) ^ 2 by linarith)
        (ENNReal.toReal_nonneg (a := net.p i a))
      linarith
    refine (Finset.sum_le_sum fun a _ => h2 a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hmean, sum_p, ← hσ, mul_zero, add_zero, add_comm]
    exact Real.add_one_le_exp _
  have h5 : ∀ a, (net.p i a).toReal * Real.exp (θ * X a - θ ^ 2 * σ)
      = (net.p i a).toReal * Real.exp (θ * X a) * Real.exp (-(θ ^ 2 * σ)) := by
    intro a
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [Finset.sum_congr rfl fun a _ => h5 a, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end InvT

end ArwStacks
