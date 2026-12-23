import ExtremalInterval.Pieces
import ArwDensity.StackProb

/-!
The levels of one stack are good independently, each with probability `2 lam / (1 + 2 lam)`.

The stack is its first instruction followed by an independent copy of itself. A jump to the right
changes no level, a jump to the left moves every level up by one, and a sleep makes level `0` good.
-/

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private theorem meas_instr (s : Set (Instr 1)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_top

private theorem meas_eq (k : ℕ) (a : Instr 1) : MeasurableSet {σ : ℕ → Instr 1 | σ k = a} := by
  have h : Measurable fun σ : ℕ → Instr 1 => σ k := measurable_pi_apply k
  exact h (meas_instr {a})

private theorem meas_good (l : ℕ) : MeasurableSet {σ : ℕ → Instr 1 | Good σ l} := by
  have hc : ∀ k, Measurable fun σ : ℕ → Instr 1 => lefts σ k := fun k => by
    simp only [lefts, Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ =>
      Measurable.ite (meas_eq j _) measurable_const measurable_const
  have : {σ : ℕ → Instr 1 | Good σ l} = ⋃ k, {σ | σ k = none} ∩ {σ | lefts σ k = l} := by
    ext σ; simp [Good]
  rw [this]
  exact MeasurableSet.iUnion fun k => (meas_eq k none).inter (hc k (measurableSet_singleton l))

private theorem meas_noGood (S : Finset ℕ) :
    MeasurableSet {σ : ℕ → Instr 1 | ∀ l ∈ S, ¬Good σ l} := by
  have : {σ : ℕ → Instr 1 | ∀ l ∈ S, ¬Good σ l} = ⋂ l ∈ S, {σ | Good σ l}ᶜ := by
    ext σ; simp
  rw [this]
  exact MeasurableSet.biInter S.countable_toSet fun l _ => (meas_good l).compl

/-! ## The first instruction and the rest -/

private def cons (a : Instr 1) (τ : ℕ → Instr 1) : ℕ → Instr 1 := fun k => Nat.casesOn k a τ

private theorem meas_cons : Measurable fun p : Instr 1 × (ℕ → Instr 1) => cons p.1 p.2 :=
  Measurable.of_eval fun k => by
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

private theorem siteLaw_eq_cons (lam : ℝ) [IsProbabilityMeasure (instrLaw 1 lam)] :
    siteLaw lam = ((instrLaw 1 lam).prod (siteLaw lam)).map fun p => cons p.1 p.2 := by
  unfold siteLaw
  refine (Measure.eq_infinitePi _ fun s t ht => ?_).symm
  have hpre : (fun p : Instr 1 × (ℕ → Instr 1) => cons p.1 p.2) ⁻¹' Set.pi s t
      = (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (s.preimage Nat.succ Nat.succ_injective.injOn) (fun k => t (k + 1)) := by
    ext ⟨a, τ⟩
    simp only [Set.mem_preimage, Set.mem_pi, SetLike.mem_coe, Set.mem_prod, Finset.coe_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) hk⟩
      split
      · next h0 => exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ k hk
      cases k with
      | zero => rw [ite_eq_left hk] at h0; exact h0
      | succ k => exact h1 k hk
  have hprod : ∏ i ∈ s, instrLaw 1 lam (t i)
      = instrLaw 1 lam (if 0 ∈ s then t 0 else Set.univ)
        * ∏ k ∈ s.preimage Nat.succ Nat.succ_injective.injOn, instrLaw 1 lam (t (k + 1)) := by
    have h1 := Finset.prod_preimage Nat.succ s Nat.succ_injective.injOn
      (fun i => if i = 0 then 1 else instrLaw 1 lam (t i)) (fun x _ hx => by
        cases x with
        | zero => rfl
        | succ x => exact absurd ⟨x, rfl⟩ hx)
    simp only [Nat.succ_eq_add_one, Nat.add_one_ne_zero, ite_false] at h1
    have h2 : instrLaw 1 lam (if 0 ∈ s then t 0 else Set.univ)
        = ∏ i ∈ s, if i = 0 then instrLaw 1 lam (t i) else 1 := by
      rw [Finset.prod_ite_eq']
      split <;> simp
    rw [h2, h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split <;> simp
  rw [Measure.map_apply meas_cons (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.prod_prod, hprod]
  rw [Measure.infinitePi_pi _ (fun k _ => ht (k + 1))]

private theorem lefts_cons (a : Instr 1) (τ : ℕ → Instr 1) (k : ℕ) :
    lefts (cons a τ) (k + 1) = lefts τ k + if a = some (0, false) then 1 else 0 := by
  simp only [lefts, Finset.card_filter]
  exact Finset.sum_range_succ' _ k

private theorem good_cons (a : Instr 1) (τ : ℕ → Instr 1) (l : ℕ) :
    Good (cons a τ) l ↔ (a = none ∧ l = 0) ∨
      ∃ k, τ k = none ∧ lefts τ k + (if a = some (0, false) then 1 else 0) = l := by
  constructor
  · rintro ⟨k, hk, hl⟩
    cases k with
    | zero => exact Or.inl ⟨hk, by rw [← hl]; rfl⟩
    | succ k => exact Or.inr ⟨k, hk, by rw [← hl, lefts_cons]⟩
  · rintro (⟨ha, rfl⟩ | ⟨k, hk, hl⟩)
    · exact ⟨0, ha, rfl⟩
    · exact ⟨k + 1, hk, by rw [lefts_cons, hl]⟩

/-! ## The levels -/

private theorem siteLaw_split (lam : ℝ) [IsProbabilityMeasure (instrLaw 1 lam)]
    [IsProbabilityMeasure (siteLaw lam)] (A : Set (ℕ → Instr 1)) (hA : MeasurableSet A) :
    siteLaw lam A = ENNReal.ofReal (lam / (1 + lam)) * siteLaw lam (cons none ⁻¹' A)
      + (ENNReal.ofReal (1 / ((1 + lam) * 2)) * siteLaw lam (cons (some (0, true)) ⁻¹' A)
        + ENNReal.ofReal (1 / ((1 + lam) * 2)) * siteLaw lam (cons (some (0, false)) ⁻¹' A)) := by
  conv_lhs => rw [siteLaw_eq_cons lam]
  have hm : Measurable fun a : Instr 1 => siteLaw lam (cons a ⁻¹' A) :=
    fun _ _ => meas_instr _
  rw [Measure.map_apply meas_cons hA, Measure.prod_apply (meas_cons hA)]
  change ∫⁻ a, siteLaw lam (cons a ⁻¹' A) ∂instrLaw 1 lam = _
  unfold instrLaw
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_finsetSum_measure,
    lintegral_dirac' _ hm]
  simp only [lintegral_smul_measure, lintegral_dirac' _ hm, smul_eq_mul, Fintype.sum_prod_type,
    Fin.sum_univ_one, Fintype.sum_bool, Nat.cast_one, mul_one]

private theorem noGood_law (lam : ℝ) (hlam : 0 < lam) [IsProbabilityMeasure (instrLaw 1 lam)]
    [IsProbabilityMeasure (siteLaw lam)] (N : ℕ) : ∀ S : Finset ℕ, (∀ l ∈ S, l < N) →
    (siteLaw lam).real {σ | ∀ l ∈ S, ¬Good σ l} = (1 - pG lam) ^ S.card := by
  induction N with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => Nat.not_lt_zero l (hS l hl)
    subst this
    simp
  | succ N ih =>
    intro S hS
    set S' := S.preimage Nat.succ Nat.succ_injective.injOn with hS'
    have hmem : ∀ m, m ∈ S' ↔ m + 1 ∈ S := fun m => Finset.mem_preimage
    have hy := ih S' fun l hl => Nat.lt_of_succ_lt_succ (hS _ ((hmem l).1 hl))
    have hR : cons (some (0, true)) ⁻¹' {σ | ∀ l ∈ S, ¬Good σ l} = {σ | ∀ l ∈ S, ¬Good σ l} := by
      ext τ
      have : ∀ l, Good (cons (some (0, true)) τ) l ↔ Good τ l := fun l => by
        rw [good_cons]; simp [Good]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
    have hL : cons (some (0, false)) ⁻¹' {σ | ∀ l ∈ S, ¬Good σ l}
        = {σ | ∀ l ∈ S', ¬Good σ l} := by
      ext τ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, good_cons, reduceCtorEq, false_and, false_or,
        ite_true]
      constructor
      · exact fun h m hm ⟨k, hk, hl⟩ => h (m + 1) ((hmem m).1 hm) ⟨k, hk, by rw [hl]⟩
      · rintro h l hl ⟨k, hk, rfl⟩
        exact h (lefts τ k) ((hmem _).2 hl) ⟨k, hk, rfl⟩
    have hN : cons none ⁻¹' {σ | ∀ l ∈ S, ¬Good σ l}
        = if 0 ∈ S then ∅ else {σ | ∀ l ∈ S, ¬Good σ l} := by
      have : ∀ τ l, Good (cons none τ) l ↔ l = 0 ∨ Good τ l := fun τ l => by
        rw [good_cons]; simp [Good]
      split
      · next h0 =>
        exact Set.eq_empty_of_forall_notMem fun τ h => h 0 h0 ((this τ 0).2 (Or.inl rfl))
      · next h0 =>
        ext τ
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, this, not_or]
        exact ⟨fun h l hl => (h l hl).2, fun h l hl => ⟨fun e => h0 (e ▸ hl), h l hl⟩⟩
    have hsplit := congrArg ENNReal.toReal (siteLaw_split lam _ (meas_noGood S))
    rw [hR, hL, hN] at hsplit
    have h1 : 0 ≤ lam / (1 + lam) := by positivity
    have h2 : 0 ≤ 1 / ((1 + lam) * 2) := by positivity
    have hfin : ∀ (c : ℝ) (B : Set (ℕ → Instr 1)), ENNReal.ofReal c * siteLaw lam B ≠ ∞ :=
      fun c B => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    rw [ENNReal.toReal_add (hfin _ _) (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩),
      ENNReal.toReal_add (hfin _ _) (hfin _ _)] at hsplit
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
      ← measureReal_def] at hsplit
    rw [hy] at hsplit
    have hcard : S'.card = (S.erase 0).card := by
      rw [← Finset.card_image_of_injective S' Nat.succ_injective]
      congr 1
      ext l
      cases l with
      | zero => simp
      | succ l => simp [hmem]
    have hq : 1 - pG lam = 1 / (1 + 2 * lam) := by
      unfold pG
      have : 1 + 2 * lam ≠ 0 := by positivity
      field_simp
      ring
    have h3 : 1 + lam ≠ 0 := by positivity
    have h4 : 1 + 2 * lam ≠ 0 := by positivity
    split at hsplit
    · next h0 =>
      rw [← Finset.card_erase_add_one h0, ← hcard, pow_succ, hq]
      rw [hq] at hsplit
      rw [measureReal_empty, mul_zero, zero_add] at hsplit
      field_simp at hsplit ⊢
      linear_combination hsplit
    · next h0 =>
      rw [Finset.erase_eq_of_notMem h0] at hcard
      rw [← hcard]
      field_simp at hsplit
      linear_combination hsplit

/-! ## Jumps occur again and again -/

private theorem frequently_jump (lam : ℝ) (hlam : 0 < lam) [IsProbabilityMeasure (instrLaw 1 lam)]
    (b : Bool) : ∀ᵐ σ ∂siteLaw lam, {k | σ k = some (0, b)}.Infinite := by
  set a : Instr 1 := some (0, b) with ha
  have hpos : instrLaw 1 lam {a} ≠ 0 := by
    have hq : 0 < ENNReal.ofReal (1 / ((1 + lam) * (2 * (1 : ℕ)))) :=
      ENNReal.ofReal_pos.2 (by positivity)
    refine (hq.trans_le ?_).ne'
    unfold instrLaw
    rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply]
    refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ ((0 : Fin 1), b))))
    rw [Measure.smul_apply, ha,
      Measure.dirac_apply_of_mem (Set.mem_singleton (some ((0 : Fin 1), b))), smul_eq_mul, mul_one]
  have hc : instrLaw 1 lam {a}ᶜ < 1 := by
    rw [prob_compl_eq_one_sub (meas_instr {a})]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos
  have key : ∀ N, ∀ᵐ σ ∂siteLaw lam, ∃ k, N ≤ k ∧ σ k = a := fun N => by
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc)
      fun M => ?_) zero_le
    have : siteLaw lam (Set.pi (Finset.Ico N (N + M)) fun _ => {a}ᶜ)
        = instrLaw 1 lam {a}ᶜ ^ M := by
      unfold siteLaw
      rw [Measure.infinitePi_pi _ (fun _ _ => meas_instr _), Finset.prod_const, Nat.card_Ico,
        Nat.add_sub_cancel_left]
    rw [← this]
    exact measure_mono fun σ h k hk e => h ⟨k, (Finset.mem_Ico.1 hk).1, e⟩
  filter_upwards [ae_all_iff.2 key] with σ h
  exact Set.infinite_of_forall_exists_gt fun N =>
    let ⟨k, hk, e⟩ := h (N + 1)
    ⟨k, e, hk⟩

theorem pBlockLaw_holds : pBlockLaw := by
  intro lam hlam
  have : IsProbabilityMeasure (instrLaw 1 lam) := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have : IsProbabilityMeasure (siteLaw lam) := by unfold siteLaw; infer_instance
  refine ⟨?_, fun S => noGood_law lam hlam (S.sup id + 1) S fun l hl =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)⟩
  filter_upwards [frequently_jump lam hlam false, frequently_jump lam hlam true] with σ hl hr
  have count : ∀ (b : Bool), {k | σ k = some (0, b)}.Infinite → ∀ m, ∃ k,
      ((Finset.range k).filter fun j => σ j = some (0, b)).card = m := fun b h m =>
    ⟨Nat.nth (fun j => σ j = some (0, b)) m, by
      rw [← Nat.count_eq_card_filter_range]
      exact Nat.count_nth_of_infinite h m⟩
  exact ⟨count false hl, count true hr⟩

end ArwExtremal
