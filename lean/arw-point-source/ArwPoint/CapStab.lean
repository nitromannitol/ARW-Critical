/-
Measurability of the truncated stabilization, the probabilities of the instructions, and the piece:
the truncated stabilization is finite, attained by a capped list, monotone and measurable.
-/
import ArwPoint.CapLists
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwPoint

variable {d : ℕ}

/-! ### Measurability -/

lemma measurableSet_entry_eq (y : Site d) (j : ℕ) (a : Instr d) :
    MeasurableSet {i : Site d → ℕ → Instr d | i y j = a} := by
  have h : MeasurableSet ({a} : Set (Instr d)) := .of_discrete
  exact ((measurable_pi_apply (X := fun _ : ℕ => Instr d) j).comp
    (measurable_pi_apply (X := fun _ : Site d => ℕ → Instr d) y)) h

lemma measurable_jumpsOut (h : Site d → ℕ) (x : Site d) (n : ℕ) :
    Measurable fun i : Site d → ℕ → Instr d => jumpsOut d (h, i) x n := by
  unfold jumpsOut
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_entry_eq x j none).compl measurable_const measurable_const

lemma measurable_jumpsTo (h : Site d → ℕ) (y x : Site d) (n : ℕ) :
    Measurable fun i : Site d → ℕ → Instr d => jumpsTo d (h, i) y x n := by
  unfold jumpsTo
  simp only [Finset.card_filter]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_ measurable_const
    measurable_const
  have e : {i : Site d → ℕ → Instr d | ∃ p, i y j = some p ∧ nbr y p = x}
      = ⋃ p : Fin d × Bool, ⋃ (_ : nbr y p = x), {i | i y j = some p} := by
    ext i
    simp [and_comm]
  change MeasurableSet {i : Site d → ℕ → Instr d | ∃ p, i y j = some p ∧ nbr y p = x}
  rw [e]
  exact .iUnion fun p => .iUnion fun _ => measurableSet_entry_eq y j _

lemma measurable_partCount (h : Site d → ℕ) (u : Site d → ℕ) (x : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => partCount d (h, i) u x := by
  unfold partCount
  exact (measurable_const.add (Finset.measurable_fun_sum _ fun y _ =>
    measurable_jumpsTo h y x (u y))).sub (measurable_jumpsOut h x (u x))

lemma measurableSet_act (h : Site d → ℕ) (u : Site d → ℕ) (x : Site d) :
    MeasurableSet {i : Site d → ℕ → Instr d | Act (h, i) u x} := by
  have hs : MeasurableSet {i : Site d → ℕ → Instr d | Slept (h, i) x (u x)} := by
    have e : {i : Site d → ℕ → Instr d | Slept (h, i) x (u x)}
        = ⋃ m, ⋃ (_ : u x = m + 1), {i | i x m = none} := by
      ext i
      simp [Slept]
    rw [e]
    exact .iUnion fun m => .iUnion fun _ => measurableSet_entry_eq x m none
  have hp := measurable_partCount h u x
  exact (measurableSet_lt measurable_const hp).inter
    (hs.inter (hp (measurableSet_singleton 1))).compl

lemma measurableSet_capLegal (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ)
    (l : List (Site d)) :
    MeasurableSet {i : Site d → ℕ → Instr d | CapLegal d V K (h, i) l} := by
  induction l using List.reverseRecOn with
  | nil => simp [capLegal_nil]
  | append_singleton l a ih =>
    have e : {i : Site d → ℕ → Instr d | CapLegal d V K (h, i) (l ++ [a])}
        = {i | CapLegal d V K (h, i) l} ∩ ({_i | a ∈ V} ∩
          ({i | Act (h, i) (fun y => l.count y) a} ∩ {i | jumpsOut d (h, i) a (l.count a) < K})) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, capLegal_snoc]
      exact and_congr_right fun hl => by rw [active_iff hl.1]
    rw [e]
    exact ih.inter ((MeasurableSet.const _).inter ((measurableSet_act h _ a).inter
      (measurableSet_lt (measurable_jumpsOut h a _) measurable_const)))

lemma measurable_capCount (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ) (x : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => capCount d V K (h, i) x := by
  have hp := measurableSet_capLegal (d := d) V K h
  have hle : ∀ a : ℕ∞, MeasurableSet {i : Site d → ℕ → Instr d | capCount d V K (h, i) x ≤ a} := by
    intro a
    have e : {i : Site d → ℕ → Instr d | capCount d V K (h, i) x ≤ a}
        = ⋂ l, ({i | CapLegal d V K (h, i) l}ᶜ ∪ {_i | (l.count x : ℕ∞) ≤ a}) := by
      ext i
      simp only [capCount, Set.mem_ofPred_eq, iSup_le_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact .iInter fun l => (hp l).compl.union (.const _)
  refine measurable_to_countable' fun b => ?_
  have e : (fun i : Site d → ℕ → Instr d => capCount d V K (h, i) x) ⁻¹' {b}
      = {i | capCount d V K (h, i) x ≤ b} \
        ⋃ (a : ℕ∞) (_ : a < b), {i | capCount d V K (h, i) x ≤ a} := by
    ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun h => ⟨h.le, fun a ha => h ▸ ha⟩,
      fun h => le_antisymm h.1 (not_lt.1 fun hc => lt_irrefl _ (h.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (.iUnion fun a => .iUnion fun _ => hle a)

lemma measurable_capJumps (V : Finset (Site d)) (K : ℕ) (h : Site d → ℕ) (x : Site d) :
    Measurable fun i : Site d → ℕ → Instr d => capJumps d V K (h, i) x := by
  have h2 : Measurable fun p : ℕ × (Site d → ℕ → Instr d) => jumpsOut d (h, p.2) x p.1 :=
    measurable_from_prod_countable_right fun n => measurable_jumpsOut h x n
  have h1 : Measurable fun i : Site d → ℕ → Instr d => (capCount d V K (h, i) x).toNat :=
    (measurable_of_countable ENat.toNat).comp (measurable_capCount V K h x)
  exact h2.comp (h1.prodMk measurable_id)

/-! ### The instructions -/

lemma instrLaw_none (lam : ℝ) :
    instrLaw d lam {none} = ENNReal.ofReal (lam / (1 + lam)) := by
  unfold instrLaw
  simp [Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := ({none} : Set (Instr d))))]

lemma instrLaw_some (lam : ℝ) (p : Fin d × Bool) :
    instrLaw d lam {some p} = ENNReal.ofReal (1 / ((1 + lam) * (2 * d))) := by
  unfold instrLaw
  simp only [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := ({some p} : Set (Instr d))))]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

/-- Almost surely every list of instructions has infinitely many jumps. -/
lemma ae_infinite_jumps {lam : ℝ} (hd : 1 ≤ d) (hlam : 0 < lam) :
    ∀ᵐ ins ∂instrMeasure d lam, ∀ y : Site d, {j | ins y j ≠ none}.Infinite := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  set ν : Measure (ℕ → Instr d) := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hν
  have hlt : instrLaw d lam {none} < 1 := by
    rw [instrLaw_none, ENNReal.ofReal_lt_one, div_lt_one (by linarith)]
    linarith
  have hmiss : ∀ n : ℕ, ν {w | ∀ j, n ≤ j → w j = none} = 0 := by
    intro n
    have hle : ∀ m : ℕ, ν {w | ∀ j, n ≤ j → w j = none} ≤ instrLaw d lam {none} ^ m := by
      intro m
      have hsub : {w : ℕ → Instr d | ∀ j, n ≤ j → w j = none}
          ⊆ Set.pi (Finset.Ico n (n + m)) fun _ => {none} :=
        fun w hw j hj => hw j (Finset.mem_Ico.1 hj).1
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [hν, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), Finset.prod_const,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
      zero_le
  have hone : ∀ᵐ w ∂ν, {j | w j ≠ none}.Infinite := by
    have h : ∀ᵐ w ∂ν, ∀ n : ℕ, ∃ j, n ≤ j ∧ w j ≠ none := by
      refine ae_all_iff.2 fun n => ?_
      rw [ae_iff]
      exact measure_mono_null (fun w hw j hj => by_contra fun e => hw ⟨j, hj, e⟩) (hmiss n)
    filter_upwards [h] with w hw
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    obtain ⟨j, hj, e⟩ := hw (a + 1)
    exact ⟨j, e, hj⟩
  exact ae_all_iff.2 fun y =>
    (measurePreserving_eval_infinitePi (fun _ : Site d => ν) y).quasiMeasurePreserving.ae hone

/-! ### The piece -/

theorem CapStab_holds : CapStab := by
  intro d _ V K h ins hinf
  obtain ⟨l, hl, hc⟩ := exists_capCount (V := V) (K := K) (h := h) hinf
  refine ⟨fun x => ?_, ⟨l, hl, fun x => (hc x).symm⟩, ?_, ?_⟩
  · unfold capJumps
    rw [hc x]
    exact ⟨ENat.natCast_ne_top _, cap_jumps_le hl x⟩
  · intro W h' hVW hh x
    refine iSup₂_le fun l' hl' => ?_
    obtain ⟨m, hm, hle⟩ := cap_join hVW hh (capLegal_nil W K (h', ins)) hl'
    refine le_trans (Nat.cast_le.2 (hle x))
      (le_iSup₂ (f := fun (l : List (Site d)) (_ : CapLegal d W K (h', ins) l) =>
        (l.count x : ℕ∞)) _ hm)
  · exact Measurable.of_eval fun x => measurable_capCount V K h x

end ArwPoint
