/-
The non-sleep directions of the instruction lists are independent uniform directions.
For one list, the chance that the first `n` jumps are a given word satisfies
`x = q x + r y`, by looking at the first instruction: `q` the chance of a sleep,
`r` the chance of the first letter of the word, `y` the chance of the rest of the word.
-/
import ArwPoint.StatementsA
import ArwDensity.BoxPush

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma measurable_tail :
    Measurable fun (f : ℕ → Instr d) (j : ℕ) => f (j + 1) :=
  Measurable.of_eval fun j => measurable_pi_apply (j + 1)

private lemma measurableSet_entry (j : ℕ) (a : Instr d) :
    MeasurableSet {f : ℕ → Instr d | f j = a} := by
  have h : MeasurableSet ({a} : Set (Instr d)) := .of_discrete
  exact measurable_pi_apply (X := fun _ : ℕ => Instr d) j h

/-- The non-sleep directions of one list, in order. -/
private noncomputable def jumpSeq [NeZero d] (f : ℕ → Instr d) : ℕ → Fin d × Bool :=
  fun k => (f (Nat.nth (fun j => f j ≠ none) k)).getD (0, true)

private lemma arrowLaw_singleton (p : Fin d × Bool) :
    arrowLaw d {p} = ENNReal.ofReal (1 / (2 * d)) := by
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private lemma arrowLaw_prob [NeZero d] : IsProbabilityMeasure (arrowLaw d) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨?_⟩
  unfold arrowLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  congr 1
  push_cast
  field_simp

private lemma measurable_nth (k : ℕ) :
    Measurable fun f : ℕ → Instr d => Nat.nth (fun j => f j ≠ none) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hS : ∀ i, MeasurableSet
        {f : ℕ → Instr d | f i ≠ none ∧ ∀ k' < k, Nat.nth (fun j => f j ≠ none) k' < i} := by
      intro i
      refine MeasurableSet.inter ?_ ?_
      · exact (measurableSet_entry i none).compl
      · have : {f : ℕ → Instr d | ∀ k' < k, Nat.nth (fun j => f j ≠ none) k' < i}
            = ⋂ k', ⋂ (_ : k' < k), (fun f : ℕ → Instr d => Nat.nth (fun j => f j ≠ none) k') ⁻¹'
              Set.Iio i := by
          ext f
          simp
        change MeasurableSet {f : ℕ → Instr d | ∀ k' < k, Nat.nth (fun j => f j ≠ none) k' < i}
        rw [this]
        exact .iInter fun k' => .iInter fun h => ih k' h .of_discrete
    refine measurable_to_countable' fun j => ?_
    have key : ∀ (S : Set ℕ) (j : ℕ),
        sInf S = j ↔ (j ∈ S ∧ ∀ i < j, i ∉ S) ∨ (j = 0 ∧ ∀ i, i ∉ S) := by
      intro S j
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h, eq_comm]
      · constructor
        · rintro rfl
          exact .inl ⟨Nat.sInf_mem h, fun i hi => Nat.notMem_of_lt_sInf hi⟩
        · rintro (⟨hj, hlt⟩ | ⟨_, hne⟩)
          · exact le_antisymm (Nat.sInf_le hj)
              (not_lt.1 fun hc => hlt _ hc (Nat.sInf_mem h))
          · exact absurd h.choose_spec (hne _)
    have : (fun f : ℕ → Instr d => Nat.nth (fun j => f j ≠ none) k) ⁻¹' {j}
        = ({f | f j ≠ none ∧ ∀ k' < k, Nat.nth (fun j => f j ≠ none) k' < j}
            ∩ ⋂ i, ⋂ (_ : i < j),
              {f | f i ≠ none ∧ ∀ k' < k, Nat.nth (fun j => f j ≠ none) k' < i}ᶜ)
          ∪ ({_f | j = 0}
            ∩ ⋂ i, {f | f i ≠ none ∧ ∀ k' < k, Nat.nth (fun j => f j ≠ none) k' < i}ᶜ) := by
      ext f
      rw [Set.mem_preimage, Set.mem_singleton_iff, Nat.nth_eq_sInf, key]
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
    rw [this]
    exact ((hS j).inter (.iInter fun i => .iInter fun _ => (hS i).compl)).union
      ((MeasurableSet.const _).inter (.iInter fun i => (hS i).compl))

private lemma measurable_jumpSeq [NeZero d] : Measurable (jumpSeq (d := d)) := by
  refine Measurable.of_eval fun k => ?_
  have h1 : Measurable fun p : (ℕ → Instr d) × ℕ => p.1 p.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have h2 : Measurable fun o : Instr d => o.getD (0, true) := .of_discrete
  exact h2.comp (h1.comp (measurable_id.prodMk (measurable_nth k)))

/-- The direction of the `k`-th jump of one list is a measurable function of the list. -/
theorem measurable_jumpDir [NeZero d] (k : ℕ) :
    Measurable fun f : ℕ → Instr d => (f (Nat.nth (fun j => f j ≠ none) k)).getD (0, true) :=
  (measurable_pi_apply k).comp measurable_jumpSeq

/-- A sleep in front changes nothing; a jump in front becomes the first letter. -/
private lemma jumpSeq_shift [NeZero d] (f : ℕ → Instr d)
    (h : {j | f (j + 1) ≠ none}.Infinite) (k : ℕ) :
    jumpSeq f (k + if f 0 ≠ none then 1 else 0) = jumpSeq (fun j => f (j + 1)) k := by
  set j := Nat.nth (fun j => f (j + 1) ≠ none) k with hj
  have hpj : f (j + 1) ≠ none := Nat.nth_mem_of_infinite h k
  have hc : Nat.count (fun i => f i ≠ none) (j + 1) = k + if f 0 ≠ none then 1 else 0 := by
    rw [Nat.count_succ', hj, Nat.count_nth_of_infinite h]
  have : Nat.nth (fun i => f i ≠ none) (k + if f 0 ≠ none then 1 else 0) = j + 1 := by
    rw [← hc]
    exact Nat.nth_count (p := fun i => f i ≠ none) hpj
  simp only [jumpSeq, this, ← hj]

/-- One instruction in front of an independent list. -/
private lemma measure_cons (ν : Measure (Instr d)) [IsProbabilityMeasure ν] (a : Instr d)
    (C : Set (ℕ → Instr d)) (hC : MeasurableSet C) :
    (Measure.infinitePi fun _ : ℕ => ν) {f | f 0 = a ∧ (fun j => f (j + 1)) ∈ C}
      = ν {a} * (Measure.infinitePi fun _ : ℕ => ν) C := by
  set μ := Measure.infinitePi fun _ : ℕ => ν with hμ
  set cons : Instr d × (ℕ → Instr d) → ℕ → Instr d := fun p n => Nat.casesOn n p.1 p.2 with hcons
  have hm : Measurable cons := by
    refine Measurable.of_eval fun n => ?_
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd
  have hmap : (ν.prod μ).map cons = μ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hpre : cons ⁻¹' Set.pi s t
        = (if 0 ∈ s then t 0 else Set.univ) ×ˢ
          Set.pi (s.preimage Nat.succ Nat.succ_injective.injOn) (fun n => t (n + 1)) := by
      ext ⟨x, g⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_preimage, Finset.mem_coe]
      constructor
      · refine fun H => ⟨?_, fun n hn => H _ hn⟩
        split_ifs with h0
        · exact H 0 h0
        · trivial
      · rintro ⟨H0, H⟩ n hn
        cases n with
        | zero => rwa [ite_eq_left hn] at H0
        | succ n => exact H n hn
    rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i), hpre, Measure.prod_prod, hμ,
      Measure.infinitePi_pi _ (fun n _ => ht (n + 1))]
    have hrest : ∏ n ∈ s.preimage Nat.succ Nat.succ_injective.injOn, ν (t (n + 1))
        = ∏ i ∈ s, if i = 0 then 1 else ν (t i) := by
      rw [← Finset.prod_preimage Nat.succ s Nat.succ_injective.injOn
        (fun i => if i = 0 then 1 else ν (t i))]
      · exact Finset.prod_congr rfl fun n _ => by simp
      · intro x _ hx
        cases x with
        | zero => simp
        | succ n => exact absurd ⟨n, rfl⟩ hx
    have hfirst : ν (if 0 ∈ s then t 0 else Set.univ) = ∏ i ∈ s, if i = 0 then ν (t i) else 1 := by
      rw [Finset.prod_ite_eq' s 0 fun i => ν (t i)]
      split_ifs <;> simp
    rw [hrest, hfirst, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  have hpre : cons ⁻¹' {f | f 0 = a ∧ (fun j => f (j + 1)) ∈ C} = {a} ×ˢ C := by
    ext ⟨x, g⟩
    rfl
  have hE : MeasurableSet {f : ℕ → Instr d | f 0 = a ∧ (fun j => f (j + 1)) ∈ C} :=
    (measurableSet_entry 0 a).inter (measurable_tail hC)
  conv_lhs => rw [← hmap]
  rw [Measure.map_apply hm hE, hpre, Measure.prod_prod]

private lemma ae_infinite (ν : Measure (Instr d)) [IsProbabilityMeasure ν] (hν : ν {none} < 1) :
    ∀ᵐ f ∂Measure.infinitePi (fun _ : ℕ => ν), {j | f j ≠ none}.Infinite := by
  have h0 : ∀ k : ℕ, (Measure.infinitePi fun _ : ℕ => ν) {f | ∀ j, k ≤ j → f j = none} = 0 := by
    intro k
    have hle : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => ν) {f | ∀ j, k ≤ j → f j = none}
        ≤ ν {none} ^ n := by
      intro n
      have hsub : {f : ℕ → Instr d | ∀ j, k ≤ j → f j = none}
          ⊆ Set.pi (Finset.Ico k (k + n)) fun _ => {none} := by
        intro f hf j hj
        exact hf j (Finset.mem_Ico.1 hj).1
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _), Finset.prod_const,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hν) hle)
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ k, {f | ∀ j, k ≤ j → f j = none}) ?_ (measure_iUnion_null h0)
  intro f hf
  obtain ⟨k, hk⟩ := (Set.not_infinite.1 hf).bddAbove
  refine Set.mem_iUnion.2 ⟨k + 1, fun j hj => ?_⟩
  by_contra h
  exact absurd (hk h) (by omega)

private lemma jumpSeq_word [NeZero d] (lam : ℝ) (hlam : 0 < lam) (n : ℕ)
    (w : Fin n → Fin d × Bool) :
    (Measure.infinitePi fun _ : ℕ => instrLaw d lam).real {f | ∀ k : Fin n, jumpSeq f k = w k}
      = (1 / (2 * d)) ^ n := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have := isProbabilityMeasure_instrLaw d lam hd1 hlam
  set ν := instrLaw d lam with hν
  set μ := Measure.infinitePi fun _ : ℕ => ν with hμ
  have hsing : ∀ a : Instr d, ν.real {a} = (if none = a then lam / (1 + lam) else 0)
      + ∑ p, if some p = a then 1 / ((1 + lam) * (2 * d)) else 0 := by
    intro a
    rw [hν, instrLaw_real hd1 hlam]
    simp only [Set.mem_singleton_iff]
  have hq : ν.real {none} = lam / (1 + lam) := by simp [hsing]
  have hr : ∀ p : Fin d × Bool, ν.real {some p} = 1 / ((1 + lam) * (2 * d)) := by
    intro p
    simp [hsing]
  have hq1 : ν {none} < 1 := by
    rw [← ofReal_measureReal (measure_ne_top _ _), hq, ENNReal.ofReal_lt_one,
      div_lt_one (by linarith)]
    linarith
  have hC : ∀ (m : ℕ) (v : Fin m → Fin d × Bool),
      MeasurableSet {f : ℕ → Instr d | ∀ k : Fin m, jumpSeq f k = v k} := by
    intro m v
    have : {f : ℕ → Instr d | ∀ k : Fin m, jumpSeq f k = v k}
        = ⋂ k : Fin m, (fun f => jumpSeq f k) ⁻¹' {v k} := by
      ext f
      simp
    rw [this]
    exact .iInter fun k => (measurable_pi_apply (k : ℕ)).comp measurable_jumpSeq
      (measurableSet_singleton _)
  induction n with
  | zero => simp
  | succ n ih =>
    set A := {f : ℕ → Instr d | ∀ k : Fin (n + 1), jumpSeq f k = w k} with hA
    set B := {f : ℕ → Instr d | ∀ k : Fin n, jumpSeq f k = w k.succ} with hB
    set E1 := {f : ℕ → Instr d | f 0 = none ∧ (fun j => f (j + 1)) ∈ A} with hE1
    set E2 := {f : ℕ → Instr d | f 0 = some (w 0) ∧ (fun j => f (j + 1)) ∈ B} with hE2
    have hsplit : A =ᵐ[μ] (E1 ∪ E2 : Set (ℕ → Instr d)) := by
      have htail : ∀ᵐ f ∂μ, {j | f (j + 1) ≠ none}.Infinite := by
        filter_upwards [ae_infinite ν hq1] with f hf
        refine Set.infinite_of_forall_exists_gt fun a => ?_
        obtain ⟨b, hb, hab⟩ := hf.exists_gt (a + 1)
        have hb1 : b - 1 + 1 = b := by omega
        exact ⟨b - 1, by simpa only [Set.mem_ofPred_eq, hb1] using hb, by omega⟩
      filter_upwards [htail] with f hf
      refine propext ?_
      change f ∈ A ↔ f ∈ E1 ∨ f ∈ E2
      have hs := jumpSeq_shift f hf
      rcases h0 : f 0 with _ | p
      · have : jumpSeq f = jumpSeq fun j => f (j + 1) := by
          funext k
          simpa [h0] using hs k
        simp [hA, hE1, hE2, h0, this]
      · have hfirst : jumpSeq f 0 = p := by
          have : Nat.nth (fun j => f j ≠ none) 0 = 0 :=
            Nat.nth_zero_of_zero (by simp [h0])
          simp [jumpSeq, this, h0]
        have hrest : ∀ k, jumpSeq f (k + 1) = jumpSeq (fun j => f (j + 1)) k := by
          intro k
          simpa [h0] using hs k
        simp [hA, hB, hE1, hE2, h0, Fin.forall_fin_succ, hfirst, hrest]
    have hdisj : Disjoint E1 E2 := by
      refine Set.disjoint_left.2 fun f h1 h2 => ?_
      have := h1.1.symm.trans h2.1
      simp at this
    have hE2m : MeasurableSet E2 :=
      (measurableSet_entry 0 _).inter (measurable_tail (hC n _))
    have h1 : μ.real E1 = lam / (1 + lam) * μ.real A := by
      rw [← hq, measureReal_def, measureReal_def, measureReal_def, hE1, hμ,
        measure_cons ν none A (hC _ _), ENNReal.toReal_mul]
    have h2 : μ.real E2 = 1 / ((1 + lam) * (2 * d)) * μ.real B := by
      rw [← hr (w 0), measureReal_def, measureReal_def, measureReal_def, hE2, hμ,
        measure_cons ν _ B (hC _ _), ENNReal.toReal_mul]
    have key : μ.real A = lam / (1 + lam) * μ.real A + 1 / ((1 + lam) * (2 * d)) * μ.real B := by
      conv_lhs => rw [measureReal_congr hsplit, measureReal_union hdisj hE2m, h1, h2]
    have hBv : μ.real B = (1 / (2 * d)) ^ n := ih (fun k => w k.succ)
    have h1l : (1 + lam) ≠ 0 := by positivity
    rw [hBv] at key
    rw [pow_succ]
    field_simp at key ⊢
    linear_combination key

private lemma jumpSeq_map [NeZero d] (lam : ℝ) (hlam : 0 < lam) :
    (Measure.infinitePi fun _ : ℕ => instrLaw d lam).map jumpSeq
      = Measure.infinitePi fun _ : ℕ => arrowLaw d := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd1 hlam
  have := arrowLaw_prob (d := d)
  set μ := Measure.infinitePi fun _ : ℕ => instrLaw d lam with hμ
  have hfin : ∀ n : ℕ, μ.map (fun f (k : Fin n) => jumpSeq f k)
      = Measure.pi fun _ : Fin n => arrowLaw d := by
    intro n
    have hm : Measurable fun f : ℕ → Instr d => fun k : Fin n => jumpSeq f k :=
      Measurable.of_eval fun k => (measurable_pi_apply (k : ℕ)).comp measurable_jumpSeq
    refine Measure.ext_of_singleton fun w => ?_
    have hpre : (fun f (k : Fin n) => jumpSeq f k) ⁻¹' {w}
        = {f : ℕ → Instr d | ∀ k : Fin n, jumpSeq f k = w k} := by
      ext f
      simp [funext_iff]
    rw [Measure.map_apply hm (measurableSet_singleton w), hpre, Measure.pi_singleton,
      ← ofReal_measureReal (measure_ne_top _ _), hμ, jumpSeq_word lam hlam,
      ENNReal.ofReal_pow (by positivity)]
    simp [arrowLaw_singleton]
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n := ⟨_, s.subset_range_sup_succ⟩
  have hm : Measurable fun f : ℕ → Instr d => fun k : Fin n => jumpSeq f k :=
    Measurable.of_eval fun k => (measurable_pi_apply (k : ℕ)).comp measurable_jumpSeq
  set t' : ℕ → Set (Fin d × Bool) := fun i => if i ∈ s then t i else Set.univ with ht'
  have hpre : jumpSeq ⁻¹' Set.pi s t
      = (fun f (k : Fin n) => jumpSeq f k) ⁻¹' Set.univ.pi fun k : Fin n => t' k := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies, ht']
    constructor
    · intro H k
      split_ifs with h
      · exact H _ h
      · trivial
    · intro H i hi
      have := H ⟨i, Finset.mem_range.1 (hn hi)⟩
      rwa [ite_eq_left hi] at this
  rw [Measure.map_apply measurable_jumpSeq (.pi s.countable_toSet fun i _ => ht i), hpre,
    ← Measure.map_apply hm (.univ_pi fun _ => .of_discrete), hfin, Measure.pi_pi,
    Fin.prod_univ_eq_prod_range (fun i => arrowLaw d (t' i)), ← Finset.prod_subset hn]
  · exact Finset.prod_congr rfl fun i hi => by simp [ht', hi]
  · intro i _ hi
    simp [ht', hi]

theorem ArrowPush_holds : ArrowPush := by
  intro d _ lam hlam
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have := isProbabilityMeasure_instrLaw d lam hd1 hlam
  have hm : Measurable fun (ω : Site d → ℕ → Instr d) (y : Site d) => jumpSeq (ω y) :=
    Measurable.of_eval fun y => measurable_jumpSeq.comp (measurable_pi_apply y)
  refine ⟨hm, ?_⟩
  change (Measure.infinitePi fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam).map
    (fun ω y => jumpSeq (ω y)) = arrowMeasure d
  rw [Measure.infinitePi_map_pi (fun _ : Site d => Measure.infinitePi fun _ : ℕ => instrLaw d lam)
    (f := fun _ : Site d => jumpSeq) (fun _ => measurable_jumpSeq), jumpSeq_map lam hlam]
  rfl

end ArwPoint
