/-
With independent uniform instructions, forward toppling has the law of the stabilization of the
chain, and `ends` is the probability that forward toppling stops at the given pattern.
-/
import Thermodynamic.Sandpile.Forward
import ArwStacks.ChainLaw

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} [NeZero d] {V : Finset (Site d)}

/-- Independent uniform letters at every site. -/
noncomputable def stackLaw (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    Measure (V → ℕ → Fin d × Bool) :=
  Measure.infinitePi fun _ => Measure.infinitePi fun _ : ℕ =>
    (PMF.uniformOfFintype (Fin d × Bool)).toMeasure

instance : IsProbabilityMeasure (stackLaw d V) := by
  unfold stackLaw
  infer_instance

omit [NeZero d] in
lemma measurable_drop2 (i : V) : Measurable (drop2 i) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun n => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [drop2, Function.update_self]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [drop2, Function.update_of_ne hj]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

omit [NeZero d] in
lemma measurable_fwd (k : ℕ) (m : V → ℕ) : Measurable fun e => fwd k m e := by
  induction k generalizing m with
  | zero => exact measurable_const
  | succ k ih =>
    by_cases h : ∃ i, 2 ≤ m i
    · simp only [fwd, dite_eq_left h]
      have hF : Measurable fun p : ((Fin d × Bool) × (Fin d × Bool)) × (V → ℕ → Fin d × Bool) =>
          fwd k (topple h.choose p.1.1 p.1.2 m) p.2 :=
        measurable_from_prod_countable_right fun ab => ih (topple h.choose ab.1 ab.2 m)
      exact hF.comp ((((measurable_pi_apply 0).comp (measurable_pi_apply _)).prodMk
        ((measurable_pi_apply 1).comp (measurable_pi_apply _))).prodMk (measurable_drop2 _))
    · simp only [fwd, dite_eq_right h]
      exact measurable_const

/-- One more letter in front at the site `i` keeps the law. -/
private lemma cons_stack (i : V) :
    MeasurePreserving
      (fun q : (Fin d × Bool) × (V → ℕ → Fin d × Bool) =>
        Function.update q.2 i (Chain.cons q.1 (q.2 i)))
      ((PMF.uniformOfFintype (Fin d × Bool)).toMeasure.prod (stackLaw d V)) (stackLaw d V) :=
  Chain.site_preserving
    (fun _ : V => Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure)
    _ i _ (Chain.cons_preserving _)

lemma run_apply (k : ℕ) (m y : V → ℕ) : stackLaw d V {e | fwd k m e = y} = run k m y := by
  induction k generalizing m with
  | zero =>
    by_cases h : m = y
    · subst h
      simp [fwd, run]
    · simp [fwd, run, h, Ne.symm h]
  | succ k ih =>
    by_cases h : ∃ i, 2 ≤ m i
    swap
    · have hrun : ∀ n, run n m = PMF.pure m := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => simp [run, step, h, ihn]
      rw [hrun]
      by_cases hy : m = y
      · subst hy
        simp [fwd, h]
      · simp [fwd, h, hy, Ne.symm hy]
    set i := h.choose with hi
    set p := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hp
    set Ψ := fun q : (Fin d × Bool) × (Fin d × Bool) × (V → ℕ → Fin d × Bool) =>
      Function.update (Function.update q.2.2 i (Chain.cons q.2.1 (q.2.2 i))) i
        (Chain.cons q.1 (Function.update q.2.2 i (Chain.cons q.2.1 (q.2.2 i)) i)) with hΨ
    have hpres : MeasurePreserving Ψ (p.prod (p.prod (stackLaw d V))) (stackLaw d V) :=
      (cons_stack i).comp ((MeasurePreserving.id p).prod (cons_stack i))
    have hS : MeasurableSet {e : V → ℕ → Fin d × Bool | fwd (k + 1) m e = y} :=
      measurable_fwd (k + 1) m (measurableSet_singleton y)
    have hpre : Ψ ⁻¹' {e | fwd (k + 1) m e = y}
        = {q | fwd k (topple i q.1 q.2.1 m) q.2.2 = y} := by
      ext q
      have h0 : Ψ q i 0 = q.1 := by simp [hΨ, Chain.cons]
      have h1 : Ψ q i 1 = q.2.1 := by simp [hΨ, Chain.cons]
      have h2 : drop2 i (Ψ q) = q.2.2 := by
        funext j n
        rcases eq_or_ne j i with rfl | hj
        · simp [drop2, hΨ, Chain.cons]
        · simp [drop2, hΨ, Function.update_of_ne hj]
      have hf : fwd (k + 1) m (Ψ q)
          = fwd k (topple i (Ψ q i 0) (Ψ q i 1) m) (drop2 i (Ψ q)) := by
        simp only [fwd, dite_eq_left h, ← hi]
      rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hf, h0, h1, h2]
    have hT : MeasurableSet {q : (Fin d × Bool) × (Fin d × Bool) × (V → ℕ → Fin d × Bool) |
        fwd k (topple i q.1 q.2.1 m) q.2.2 = y} := hpre ▸ hpres.measurable hS
    have hL : stackLaw d V {e | fwd (k + 1) m e = y}
        = ∑ a, ∑ b, run k (topple i a b m) y * p {b} * p {a} := by
      rw [← hpres.measure_preimage hS.nullMeasurableSet, hpre, Measure.prod_apply hT,
        lintegral_fintype]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Measure.prod_apply (measurable_prodMk_left hT), lintegral_fintype,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by
        rw [← ih]
        rfl
    have hstep : step m = (PMF.uniformOfFintype ((Fin d × Bool) × (Fin d × Bool))).map
        fun ab => topple i ab.1 ab.2 m := by
      simp only [step, dite_eq_left h, ← hi]
    rw [hL, run, hstep, PMF.bind_map, PMF.bind_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_prod (Fin d × Bool), Nat.cast_mul,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
      Function.comp_apply]
    ring

omit [NeZero d] in
lemma fwd_stable_le {k k' : ℕ} (h : k ≤ k') (m : V → ℕ) (e : V → ℕ → Fin d × Bool)
    (hs : ∀ j, fwd k m e j ≤ 1) : fwd k' m e = fwd k m e := by
  induction k', h using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [fwd_stable n m e (by rw [ih]; exact hs), ih]

omit [NeZero d] in
lemma conf_le_one (y : V → Bool) (j : V) : conf y j ≤ 1 := by
  unfold conf
  split_ifs <;> omega

omit [NeZero d] in
lemma conf_injective : Function.Injective (conf : (V → Bool) → V → ℕ) := by
  intro x y h
  funext j
  have := congrFun h j
  unfold conf at this
  cases hx : x j <;> cases hy : y j <;> simp_all

omit [NeZero d] in
/-- The events of having stopped at `y` increase with the number of topplings. -/
lemma monotone_stopped (m : V → ℕ) (y : V → Bool) :
    Monotone fun k => {e : V → ℕ → Fin d × Bool | fwd k m e = conf y} := by
  intro k k' h e he
  have he' : fwd k m e = conf y := he
  exact (fwd_stable_le h m e fun j => he' ▸ conf_le_one y j).trans he'

lemma ends_eq (m : V → ℕ) (y : V → Bool) :
    ends m y = (stackLaw d V (⋃ k, {e | fwd k m e = conf y})).toReal := by
  rw [(monotone_stopped m y).measure_iUnion, ENNReal.toReal_iSup fun _ => measure_ne_top _ _]
  unfold ends
  simp only [run_apply]

end ArwThermodynamic.Sandpile
