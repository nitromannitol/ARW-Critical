/-
The run on the letters and bits of positive index keeps the mean of the law of the finite chain:
the law satisfies the same one-step equation.
-/
import ArwStacks.ChainStop
import ArwStacks.ChainLaw
import ArwMonotonicity.Abelian

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Chain

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

omit [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma jump_sum (i : V) (g : Option V → ℝ) :
    ∑ a, (net.p i a).toReal * g (net.head i a)
      = ∑ j, net.P i j * g (some j) + (1 - ∑ j, net.P i j) * g none := by
  set q : Option V → ℝ := fun o => ∑ a, if net.head i a = o then (net.p i a).toReal else 0 with hq
  have h1 : ∀ g : Option V → ℝ, ∑ a, (net.p i a).toReal * g (net.head i a) = ∑ o, q o * g o := by
    intro g
    simp only [hq, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have htot : ∑ a, (net.p i a).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun a _ => (net.p i).apply_ne_top a,
      ← tsum_fintype (L := .unconditional _), (net.p i).tsum_coe, ENNReal.toReal_one]
  have h2 := h1 fun _ => 1
  simp only [mul_one, htot, Fintype.sum_option] at h2
  have h3 : ∀ j, q (some j) = net.P i j := fun j => rfl
  simp only [h3] at h2
  rw [h1, Fintype.sum_option, show q none = 1 - ∑ j, net.P i j by linarith]
  simp only [h3]
  ring

/-- The law of the finite chain satisfies the one-step equation of the run. -/
lemma law_harmonic (N : Data V) (hN : Admissible N) (hP : net.P = N.P) (x : V → Bool)
    (η : Conf V) (i : V) (hi : 0 < actives (η i)) :
    let J := ∑ a, (net.p i a).toReal * lawFrom N (moveTo η i (net.head i a)) x
    lawFrom N η x = if actives (η i) = 1 then
      N.lam i / (1 + N.lam i) * lawFrom N (attempt η i) x + (1 - N.lam i / (1 + N.lam i)) * J
      else J := by
  intro J
  have hh : topple N i (fun ζ => lawFrom N ζ x) η = lawFrom N η x := by
    rw [show (fun ζ => lawFrom N ζ x) = stab N Finset.univ (fun ζ => if pattern ζ = x then 1 else 0)
      from funext fun ζ => lawFrom_eq_stab hN ζ x]
    exact (harmonic_stab hN _ η i (Finset.mem_univ i) hi).trans (lawFrom_eq_stab hN η x).symm
  have hJ : J = ∑ j, N.P i j * lawFrom N (jump η i j) x
      + (1 - ∑ j, N.P i j) * lawFrom N (leave η i) x := by
    rw [← hP]
    exact jump_sum net i fun o => lawFrom N (moveTo η i o) x
  unfold topple at hh
  rw [← hJ] at hh
  change N.lam i / (1 + N.lam i) * _ + (1 - N.lam i / (1 + N.lam i)) * J = _ at hh
  split_ifs with h1
  · exact hh.symm
  have hs : attempt η i = η := by
    obtain ⟨k, hk⟩ : ∃ k, η i = some k := by
      cases hc : η i with
      | none => simp [hc, actives] at hi
      | some k => exact ⟨k, rfl⟩
    have : sleepTry (some k) = some k := by
      match k, (show k ≠ 1 by simpa [hk, actives] using h1) with
      | 0, _ => rfl
      | n + 2, _ => rfl
    rw [attempt, hk, this, ← hk, Function.update_eq_self]
  rw [hs] at hh
  have hlt : N.lam i / (1 + N.lam i) < 1 := by
    have := hN.lam_pos i
    rw [div_lt_one (by linarith)]
    linarith
  exact mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (by linear_combination -hh)

omit [Fintype V] in
lemma shift_cons {β : V → Type*} (i : V) (b : β i) (x : ∀ i, ℕ → β i) :
    shiftAt i (consAt i b x) = x := by
  funext j k
  rcases eq_or_ne j i with rfl | hj <;> simp [shiftAt, consAt, *]

/-- The next letter at `i` is uniform over the unread ones, and independent of them. -/
lemma jump_mean (s : V → ℝ) (i : V) (η : Conf V) (n : ℕ) (F : Conf V → ℝ≥0∞) :
    ∫⁻ ω, F ((next net)^[n] (moveTo η i (net.head i (ω.1 i 0)), adv net i (ω.1 i 0) ω)).1
        ∂fwdLaw net s
      = ∑ a, net.p i a *
          ∫⁻ ω, F ((next net)^[n] (moveTo η i (net.head i a), ω)).1 ∂fwdLaw net s := by
  let G : A i × Fwd A → ℝ≥0∞ := fun q =>
    F ((next net)^[n] (moveTo η i (net.head i q.1), adv net i q.1 q.2)).1
  have hG : Measurable G := measurable_from_prod_countable_right fun a =>
    (measurable_run net n (moveTo η i (net.head i a)) F).comp (measurable_adv net i a)
  have hlet : Measurable fun ω : Fwd A => ω.1 i 0 := by fun_prop
  have h := (consDirs_preserving net s i).lintegral_comp (hG.comp (hlet.prodMk measurable_id))
  have e : ∀ (a : A i) (ω : Fwd A), G ((consAt i a ω.1) i 0, (consAt i a ω.1, ω.2))
      = F ((next net)^[n] (moveTo η i (net.head i a), bitShift (net.head i a) ω)).1 := by
    intro a ω
    have h0 : consAt i a ω.1 i 0 = a := by simp [consAt]
    simp only [G, h0, adv, shift_cons]
    rfl
  refine h.symm.trans ?_
  simp only [Function.comp_def, id_eq, e]
  have hm : ∀ a, Measurable fun ω : Fwd A =>
      F ((next net)^[n] (moveTo η i (net.head i a), ω)).1 := fun a => measurable_run net n _ F
  rw [lintegral_prod (fun q : A i × Fwd A =>
      F ((next net)^[n] (moveTo η i (net.head i q.1), bitShift (net.head i q.1) q.2)).1)
    (measurable_from_prod_countable_right fun a =>
      (hm a).comp (bitShift_preserving net s (net.head i a)).measurable).aemeasurable, lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm,
    (bitShift_preserving net s (net.head i a)).lintegral_comp (hm a)]

/-- The run keeps the mean of the law of the finite chain. -/
lemma mean_run (N : Data V) (hN : Admissible N) (hP : net.P = N.P) (x : V → Bool) (n : ℕ)
    (η : Conf V) :
    ∫⁻ ω, ENNReal.ofReal (lawFrom N ((next net)^[n] (η, ω)).1 x)
        ∂fwdLaw net (fun i => N.lam i / (1 + N.lam i))
      = ENNReal.ofReal (lawFrom N η x) := by
  set s : V → ℝ := fun i => N.lam i / (1 + N.lam i) with hs
  set F : Conf V → ℝ≥0∞ := fun ζ => ENNReal.ofReal (lawFrom N ζ x) with hF
  show ∫⁻ ω, F ((next net)^[n] (η, ω)).1 ∂fwdLaw net s = F η
  induction n generalizing η with
  | zero => simp
  | succ n ih =>
    by_cases h : ∃ i, 0 < actives (η i)
    swap
    · have e : ∀ ω : Fwd A, next net (η, ω) = (η, ω) := fun ω => dite_eq_right h
      simp only [Function.iterate_succ_apply, e]
      exact ih η
    have e : ∀ ω : Fwd A, next net (η, ω) = act net h.choose (η, ω) := fun ω => dite_eq_left h
    have hG : Measurable fun ω => F ((next net)^[n] (act net h.choose (η, ω))).1 := by
      simpa only [Function.iterate_succ_apply, e] using measurable_run net (n + 1) η F
    simp only [Function.iterate_succ_apply, e]
    have hi := h.choose_spec
    generalize h.choose = i at hi hG ⊢
    have hJ : ∫⁻ ω, F ((next net)^[n]
          (moveTo η i (net.head i (ω.1 i 0)), adv net i (ω.1 i 0) ω)).1 ∂fwdLaw net s
        = ENNReal.ofReal
            (∑ a, (net.p i a).toReal * lawFrom N (moveTo η i (net.head i a)) x) := by
      rw [jump_mean, ENNReal.ofReal_sum_of_nonneg fun a _ =>
        mul_nonneg ENNReal.toReal_nonneg (lawFrom_nonneg hN _ x)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [ih, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((net.p i).apply_ne_top a)]
    have hL := law_harmonic net N hN hP x η i hi
    dsimp only at hL
    by_cases h1 : actives (η i) = 1
    swap
    · rw [ite_eq_right h1] at hL
      simp only [act, h1, false_and, ite_false]
      rw [hJ, ← hL]
    rw [ite_eq_left h1] at hL
    have hsleep : actives (attempt η i i) = 0 := by
      cases hc : η i with
      | none => simp [hc, actives] at h1
      | some k =>
        obtain rfl : k = 1 := by simpa [hc, actives] using h1
        simp [attempt, hc, sleepTry, actives]
    -- draw the bit of `i` anew
    rw [← (setBit_preserving net s i).lintegral_comp hG, lintegral_prod]
    swap
    · exact (hG.comp (setBit_preserving net s i).measurable).aemeasurable
    rw [lintegral_fintype, Fintype.sum_bool]
    have hb : ∀ (b : Bool) (ω : Fwd A), consAt (β := fun _ => Bool) i b
        (shiftAt (β := fun _ => Bool) i ω.2) i 0 = b := fun b ω => by simp [consAt]
    have htrue : ∫⁻ ω, F ((next net)^[n] (act net i (η, (ω.1, consAt (β := fun _ => Bool) i true
        (shiftAt (β := fun _ => Bool) i ω.2))))).1 ∂fwdLaw net s = F (attempt η i) := by
      rw [← ih]
      refine lintegral_congr fun ω => ?_
      simp only [act, h1, hb, and_self, ite_true]
      rw [run_setBit net n _ ω i hsleep]
    have hfalse : ∫⁻ ω, F ((next net)^[n] (act net i (η, (ω.1, consAt (β := fun _ => Bool) i false
        (shiftAt (β := fun _ => Bool) i ω.2))))).1 ∂fwdLaw net s = ENNReal.ofReal
          (∑ a, (net.p i a).toReal * lawFrom N (moveTo η i (net.head i a)) x) := by
      rw [← hJ]
      refine lintegral_congr fun ω => ?_
      simp only [act, hb, Bool.false_eq_true, and_false, ite_false]
      rcases eq_or_ne (net.head i (ω.1 i 0)) (some i) with ho | ho
      · simp only [adv, ho, Option.elim_some, shift_cons]
      have hact : actives (moveTo η i (net.head i (ω.1 i 0)) i) = 0 := by
        rw [moveTo_apply, ite_eq_right ho]
        simp [leave, h1]
        rfl
      have hc : adv net i (ω.1 i 0) (ω.1, consAt (β := fun _ => Bool) i false
            (shiftAt (β := fun _ => Bool) i ω.2))
          = ((adv net i (ω.1 i 0) ω).1, consAt (β := fun _ => Bool) i false
            (shiftAt (β := fun _ => Bool) i (adv net i (ω.1 i 0) ω).2)) := by
        refine Prod.ext rfl ?_
        simp only [adv]
        cases hm : net.head i (ω.1 i 0) with
        | none => rfl
        | some j =>
          have hj : j ≠ i := fun hh => ho (by rw [hm, hh])
          funext l k
          rcases eq_or_ne l j with rfl | h2
          · simp [shiftAt, consAt, hj, hj.symm]
          · rcases eq_or_ne l i with rfl | h3 <;> simp [shiftAt, consAt, *]
      rw [hc, run_setBit net n _ _ i hact]
    have hs1 : s i ≤ 1 := by
      have := hN.lam_pos i
      rw [hs]
      exact (div_le_one (by linarith)).2 (by linarith)
    have hs0 : 0 ≤ s i := by
      have := hN.lam_pos i
      positivity
    have ht : (coin (s i)).toMeasure {true} = ENNReal.ofReal (s i) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact min_eq_left (ENNReal.ofReal_le_one.2 hs1)
    have hf : (coin (s i)).toMeasure {false} = ENNReal.ofReal (1 - s i) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        ENNReal.ofReal_sub _ hs0, ENNReal.ofReal_one]
      exact congrArg (fun t => 1 - t) (min_eq_left (ENNReal.ofReal_le_one.2 hs1))
    simp only
    rw [htrue, hfalse, ht, hf, hF]
    simp only
    rw [mul_comm, ← ENNReal.ofReal_mul hs0, mul_comm (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (sub_nonneg.2 hs1), ← ENNReal.ofReal_add
        (mul_nonneg hs0 (lawFrom_nonneg hN _ x))
        (mul_nonneg (sub_nonneg.2 hs1) (Finset.sum_nonneg fun a _ =>
          mul_nonneg ENNReal.toReal_nonneg (lawFrom_nonneg hN _ x))), ← hL]

end Chain

end ArwStacks
