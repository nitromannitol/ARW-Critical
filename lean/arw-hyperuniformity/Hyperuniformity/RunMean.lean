/-
Along the run of the chain on the unread letters and bits, the product of the weights of the letters
read so far times the weighted law of the present state keeps its mean.
-/
import Hyperuniformity.LabelledSteps
import ArwStacks.ChainMean

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open ArwMonotonicity ArwStacks

namespace ArwLower

namespace Sys

variable (S : Sys) (r : ∀ i, S.A i → ℝ≥0∞)

local instance : MeasurableSpace (Conf S.V) := ⊤
local instance : DiscreteMeasurableSpace (Conf S.V) := ⟨fun _ => trivial⟩

lemma runW_succ (n : ℕ) (c : Conf S.V × Chain.Fwd S.A) :
    S.runW r (n + 1) c = S.letterW r c * S.runW r n (Chain.next S.net c) := by
  unfold runW
  rw [Finset.prod_range_succ', mul_comm]
  rfl

lemma runW_of_stable (n : ℕ) (c : Conf S.V × Chain.Fwd S.A) (hc : Stable c.1) :
    S.runW r n c = 1 := by
  have h1 : S.letterW r c = 1 := dite_eq_right fun ⟨i, hi⟩ => by
    rw [hc i] at hi
    exact lt_irrefl 0 hi
  induction n with
  | zero => simp [runW]
  | succ n ih => rw [S.runW_succ, Chain.next_stable S.net c hc, h1, ih, one_mul]

private lemma measurable_letterW : Measurable (S.letterW r) := by
  refine measurable_from_prod_countable_right fun η => ?_
  by_cases h : ∃ i, 0 < actives (η i)
  swap
  · have e : ∀ ω : Chain.Fwd S.A, S.letterW r (η, ω) = 1 := fun ω => dite_eq_right h
    simp only [e]
    exact measurable_const
  have e : ∀ ω : Chain.Fwd S.A, S.letterW r (η, ω)
      = if actives (η h.choose) = 1 ∧ ω.2 h.choose 0 = true then 1
        else r h.choose (ω.1 h.choose 0) := fun ω => dite_eq_left h
  simp only [e]
  generalize h.choose = i
  have hb : Measurable fun ω : Chain.Fwd S.A => ω.2 i 0 := by fun_prop
  have hl : Measurable fun ω : Chain.Fwd S.A => ω.1 i 0 := by fun_prop
  exact Measurable.ite ((MeasurableSet.const _).inter (hb (measurableSet_singleton true)))
    measurable_const ((measurable_of_finite (r i)).comp hl)

/-- The weight of the first `n` instructions times the weighted law of the state after them. -/
private noncomputable def runH (y : S.V → Bool) (n : ℕ) (c : Conf S.V × Chain.Fwd S.A) : ℝ≥0∞ :=
  S.runW r n c * S.wlaw r ((Chain.next S.net)^[n] c).1 y

private lemma runH_succ (y : S.V → Bool) (n : ℕ) (c : Conf S.V × Chain.Fwd S.A) :
    S.runH r y (n + 1) c = S.letterW r c * S.runH r y n (Chain.next S.net c) := by
  rw [runH, runH, S.runW_succ, Function.iterate_succ_apply, mul_assoc]

private lemma measurable_runH (y : S.V → Bool) (n : ℕ) (η : Conf S.V) :
    Measurable fun ω : Chain.Fwd S.A => S.runH r y n (η, ω) := by
  have h : Measurable (S.runH r y n) := by
    refine Measurable.mul ?_ ?_
    · exact Finset.measurable_prod _ fun k _ =>
        (S.measurable_letterW r).comp ((Chain.measurable_next S.net).iterate k)
    · exact (measurable_of_countable fun ζ => S.wlaw r ζ y).comp
        (measurable_fst.comp ((Chain.measurable_next S.net).iterate n))
  exact h.comp (measurable_const.prodMk measurable_id)

/-- The first bit of a site with no active particle does not enter the weights. -/
private lemma runW_agree (i : S.V) (n : ℕ) (η : Conf S.V) (ω ω' : Chain.Fwd S.A)
    (hi : actives (η i) = 0) (h1 : ω.1 = ω'.1) (h2 : ∀ j k, (j = i → k ≠ 0) → ω.2 j k = ω'.2 j k) :
    S.runW r n (η, ω) = S.runW r n (η, ω') := by
  induction n generalizing η ω ω' with
  | zero => simp [runW]
  | succ n ih =>
    by_cases h : ∃ j, 0 < actives (η j)
    swap
    · have hs : Stable η := fun j => Nat.eq_zero_of_not_pos fun hj => h ⟨j, hj⟩
      rw [S.runW_of_stable r _ (η, ω) hs, S.runW_of_stable r _ (η, ω') hs]
    have e : ∀ w : Chain.Fwd S.A, Chain.next S.net (η, w) = Chain.act S.net h.choose (η, w) :=
      fun w => dite_eq_left h
    have ew : ∀ w : Chain.Fwd S.A, S.letterW r (η, w)
        = if actives (η h.choose) = 1 ∧ w.2 h.choose 0 = true then 1
          else r h.choose (w.1 h.choose 0) := fun w => dite_eq_left h
    rw [S.runW_succ, S.runW_succ, e, e, ew, ew]
    have hl := h.choose_spec
    generalize h.choose = l at hl ⊢
    have hli : i ≠ l := by
      rintro rfl
      omega
    have hb : ω.2 l 0 = ω'.2 l 0 := h2 l 0 fun hh => absurd hh.symm hli
    rw [← h1, ← hb]
    refine congrArg _ ?_
    unfold Chain.act
    simp only [← h1, ← hb]
    split_ifs
    · refine ih _ ω ω' ?_ h1 h2
      simpa [attempt, Function.update_of_ne hli] using hi
    cases ho : S.net.head l (ω.1 l 0) with
    | none =>
      refine ih _ _ _ ?_ (by simp [Chain.adv, h1]) (by simpa [Chain.adv, ho] using h2)
      simpa [Chain.moveTo, leave, Function.update_of_ne hli] using hi
    | some m =>
      rcases eq_or_ne m i with rfl | hmi
      · have : Chain.adv S.net l (ω.1 l 0) ω = Chain.adv S.net l (ω.1 l 0) ω' := by
          refine Prod.ext (by simp [Chain.adv, h1]) ?_
          simp only [Chain.adv, ho, Option.elim_some]
          funext j k
          rcases eq_or_ne j m with rfl | hj
          · simpa [Chain.shiftAt] using h2 j (k + 1) (fun _ => Nat.succ_ne_zero k)
          · simpa [Chain.shiftAt, Function.update_of_ne hj] using h2 j k (fun hh => absurd hh hj)
        rw [this]
      · refine ih _ _ _ ?_ (by simp [Chain.adv, h1]) (fun j k hjk => ?_)
        · simpa [Chain.moveTo_apply, hmi, leave, Function.update_of_ne hli] using hi
        · simp only [Chain.adv, ho, Option.elim_some]
          rcases eq_or_ne j m with rfl | hj
          · simpa [Chain.shiftAt] using h2 j (k + 1) (fun _ => Nat.succ_ne_zero k)
          · simpa [Chain.shiftAt, Function.update_of_ne hj] using h2 j k hjk

private lemma runH_setBit (y : S.V → Bool) (n : ℕ) (η : Conf S.V) (ω : Chain.Fwd S.A) (i : S.V)
    (hi : actives (η i) = 0) (b : Bool) :
    S.runH r y n (η, (ω.1, Chain.consAt (β := fun _ => Bool) i b
        (Chain.shiftAt (β := fun _ => Bool) i ω.2)))
      = S.runH r y n (η, ω) := by
  unfold runH
  rw [Chain.run_setBit S.net n η ω i hi b]
  congr 1
  refine S.runW_agree r i n η _ ω hi rfl fun j k hjk => ?_
  rcases eq_or_ne j i with rfl | hj
  · cases k with
    | zero => exact absurd rfl (hjk rfl)
    | succ k => simp [Chain.consAt, Chain.shiftAt]
  · simp [Chain.consAt, Chain.shiftAt, Function.update_of_ne hj]

/-- The next letter at `i` has the law `p i` and is independent of the stacks after the jump. -/
private lemma adv_mean (i : S.V) (G : S.A i → Chain.Fwd S.A → ℝ≥0∞) (hG : ∀ a, Measurable (G a)) :
    ∫⁻ ω, G (ω.1 i 0) (Chain.adv S.net i (ω.1 i 0) ω) ∂Chain.fwdLaw S.net S.s
      = ∑ a, S.net.p i a * ∫⁻ ω, G a ω ∂Chain.fwdLaw S.net S.s := by
  let K : S.A i × Chain.Fwd S.A → ℝ≥0∞ := fun q => G q.1 (Chain.adv S.net i q.1 q.2)
  have hK : Measurable K := measurable_from_prod_countable_right fun a =>
    (hG a).comp (Chain.measurable_adv S.net i a)
  have hlet : Measurable fun ω : Chain.Fwd S.A => ω.1 i 0 := by fun_prop
  have h := (Chain.consDirs_preserving S.net S.s i).lintegral_comp
    (hK.comp (hlet.prodMk measurable_id))
  have e : ∀ (a : S.A i) (ω : Chain.Fwd S.A),
      K ((Chain.consAt i a ω.1) i 0, (Chain.consAt i a ω.1, ω.2))
        = G a (Chain.bitShift (S.net.head i a) ω) := by
    intro a ω
    have h0 : Chain.consAt i a ω.1 i 0 = a := by simp [Chain.consAt]
    simp only [K, h0, Chain.adv, Chain.shift_cons]
    rfl
  refine h.symm.trans ?_
  simp only [Function.comp_def, id_eq, e]
  rw [lintegral_prod (fun q : S.A i × Chain.Fwd S.A =>
      G q.1 (Chain.bitShift (S.net.head i q.1) q.2))
    (measurable_from_prod_countable_right fun a =>
      (hG a).comp (Chain.bitShift_preserving S.net S.s (S.net.head i a)).measurable).aemeasurable,
    lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm,
    (Chain.bitShift_preserving S.net S.s (S.net.head i a)).lintegral_comp (hG a)]

end Sys

open Sys

theorem pieceL3b_holds : PieceL3b := by
  intro hL1 S r hr η y n
  let _ : MeasurableSpace (Conf S.V) := ⊤
  change ∫⁻ ω, S.runH r y n (η, ω) ∂Chain.fwdLaw S.net S.s = S.wlaw r η y
  induction n generalizing η with
  | zero => simp [runH, runW]
  | succ n ih =>
    by_cases h : ∃ i, 0 < actives (η i)
    swap
    · have hs : Stable η := fun j => Nat.eq_zero_of_not_pos fun hj => h ⟨j, hj⟩
      have e : ∀ ω : Chain.Fwd S.A, S.runH r y (n + 1) (η, ω) = S.wlaw r η y := by
        intro ω
        have hfix : Function.IsFixedPt (Chain.next S.net) (η, ω) :=
          Chain.next_stable S.net (η, ω) hs
        rw [runH, S.runW_of_stable r _ (η, ω) hs, hfix.iterate, one_mul]
      simp only [e, lintegral_const, measure_univ, mul_one]
    have hstep := (hL1 S r hr η y).2.2 h
    have e : ∀ ω : Chain.Fwd S.A, Chain.next S.net (η, ω) = Chain.act S.net h.choose (η, ω) :=
      fun ω => dite_eq_left h
    have ew : ∀ ω : Chain.Fwd S.A, S.letterW r (η, ω)
        = if actives (η h.choose) = 1 ∧ ω.2 h.choose 0 = true then 1
          else r h.choose (ω.1 h.choose 0) := fun ω => dite_eq_left h
    have hF := S.measurable_runH r y (n + 1) η
    have eF : ∀ ω : Chain.Fwd S.A, S.runH r y (n + 1) (η, ω)
        = (if actives (η h.choose) = 1 ∧ ω.2 h.choose 0 = true then 1
            else r h.choose (ω.1 h.choose 0))
          * S.runH r y n (Chain.act S.net h.choose (η, ω)) := fun ω => by
      rw [S.runH_succ, e, ew]
    have hi := h.choose_spec
    generalize h.choose = i at hi hstep eF
    set J : Chain.Fwd S.A → ℝ≥0∞ := fun ω => r i (ω.1 i 0) * S.runH r y n
      (Chain.moveTo η i (S.net.head i (ω.1 i 0)), Chain.adv S.net i (ω.1 i 0) ω) with hJdef
    have hJ : ∫⁻ ω, J ω ∂Chain.fwdLaw S.net S.s
        = ∑ a, S.net.p i a * r i a * S.wlaw r (Chain.moveTo η i (S.net.head i a)) y := by
      have := S.adv_mean i (fun a ω => r i a * S.runH r y n
        (Chain.moveTo η i (S.net.head i a), ω))
        (fun a => (S.measurable_runH r y n _).const_mul _)
      refine this.trans (Finset.sum_congr rfl fun a _ => ?_)
      rw [lintegral_const_mul _ (S.measurable_runH r y n _), ih, mul_assoc]
    by_cases h1 : actives (η i) = 1
    swap
    · rw [ite_eq_right h1] at hstep
      rw [hstep, ← hJ]
      refine lintegral_congr fun ω => ?_
      rw [eF, ite_eq_right fun hc => h1 hc.1]
      simp only [hJdef, Chain.act, h1, false_and, ite_false]
    rw [ite_eq_left h1] at hstep
    have hsleep : actives (attempt η i i) = 0 := by
      cases hc : η i with
      | none => simp [hc, actives] at h1
      | some k =>
        obtain rfl : k = 1 := by simpa [hc, actives] using h1
        simp [attempt, hc, sleepTry, actives]
    -- draw the bit of `i` anew
    rw [← (Chain.setBit_preserving S.net S.s i).lintegral_comp hF, lintegral_prod]
    swap
    · exact (hF.comp (Chain.setBit_preserving S.net S.s i).measurable).aemeasurable
    rw [lintegral_fintype, Fintype.sum_bool]
    have hb : ∀ (b : Bool) (ω : Chain.Fwd S.A), Chain.consAt (β := fun _ => Bool) i b
        (Chain.shiftAt (β := fun _ => Bool) i ω.2) i 0 = b := fun b ω => by simp [Chain.consAt]
    have htrue : ∫⁻ ω, S.runH r y (n + 1) (η, (ω.1, Chain.consAt (β := fun _ => Bool) i true
        (Chain.shiftAt (β := fun _ => Bool) i ω.2))) ∂Chain.fwdLaw S.net S.s
        = S.wlaw r (attempt η i) y := by
      rw [← ih]
      refine lintegral_congr fun ω => ?_
      rw [eF]
      simp only [Chain.act, h1, hb, and_self, ite_true, one_mul]
      exact S.runH_setBit r y n _ ω i hsleep true
    have hfalse : ∫⁻ ω, S.runH r y (n + 1) (η, (ω.1, Chain.consAt (β := fun _ => Bool) i false
        (Chain.shiftAt (β := fun _ => Bool) i ω.2))) ∂Chain.fwdLaw S.net S.s
        = ∑ a, S.net.p i a * r i a * S.wlaw r (Chain.moveTo η i (S.net.head i a)) y := by
      rw [← hJ]
      refine lintegral_congr fun ω => ?_
      rw [eF]
      simp only [Chain.act, hb, Bool.false_eq_true, and_false, ite_false, hJdef]
      refine congrArg _ ?_
      rcases eq_or_ne (S.net.head i (ω.1 i 0)) (some i) with ho | ho
      · simp only [Chain.adv, ho, Option.elim_some, Chain.shift_cons]
      have hact : actives (Chain.moveTo η i (S.net.head i (ω.1 i 0)) i) = 0 := by
        rw [Chain.moveTo_apply, ite_eq_right ho]
        simp [leave, h1]
        rfl
      have hc : Chain.adv S.net i (ω.1 i 0) (ω.1, Chain.consAt (β := fun _ => Bool) i false
            (Chain.shiftAt (β := fun _ => Bool) i ω.2))
          = ((Chain.adv S.net i (ω.1 i 0) ω).1, Chain.consAt (β := fun _ => Bool) i false
            (Chain.shiftAt (β := fun _ => Bool) i (Chain.adv S.net i (ω.1 i 0) ω).2)) := by
        refine Prod.ext rfl ?_
        simp only [Chain.adv]
        cases hm : S.net.head i (ω.1 i 0) with
        | none => rfl
        | some j =>
          have hj : j ≠ i := fun hh => ho (by rw [hm, hh])
          funext l k
          rcases eq_or_ne l j with rfl | h2
          · simp [Chain.shiftAt, Chain.consAt, hj, hj.symm]
          · rcases eq_or_ne l i with rfl | h3 <;> simp [Chain.shiftAt, Chain.consAt, *]
      rw [hc]
      exact S.runH_setBit r y n _ _ i hact false
    have ht : (coin (S.s i)).toMeasure {true} = ENNReal.ofReal (S.s i) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact min_eq_left (ENNReal.ofReal_le_one.2 (S.s_lt i).le)
    have hf : (coin (S.s i)).toMeasure {false} = ENNReal.ofReal (1 - S.s i) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change 1 - min (ENNReal.ofReal (S.s i)) 1 = _
      rw [min_eq_left (ENNReal.ofReal_le_one.2 (S.s_lt i).le),
        ENNReal.ofReal_sub _ (S.s_pos i).le, ENNReal.ofReal_one]
    rw [htrue, hfalse, ht, hf, hstep, mul_comm, mul_comm (∑ a, _)]

end ArwLower
