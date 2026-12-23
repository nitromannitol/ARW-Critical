import ExtremalInterval.Pieces
import ArwDensity.StackProb

/-!
The probability that the sweep leaves no particle at a site.

The allowance after a site is a function of `(R, W)` before it and of the stack of the site, which
is independent of `(R, W)`. The first good level from the top `R + W` has the geometric law, so the
allowance has the law of the chain driven by independent geometric numbers.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-! ## Measurability -/

private theorem meas_natSInf {α : Type*} [MeasurableSpace α] {P : α → ℕ → Prop}
    (h : ∀ k, MeasurableSet {a | P a k}) : Measurable fun a => sInf {k | P a k} := by
  refine measurable_to_countable' fun n => ?_
  have : (fun a => sInf {k | P a k}) ⁻¹' {n}
      = ({a | P a n} ∩ ⋂ m ∈ Finset.range n, {a | P a m}ᶜ)
        ∪ ({_a | n = 0} ∩ ⋂ m, {a | P a m}ᶜ) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range]
    constructor
    · intro hn
      by_cases hne : {k | P a k}.Nonempty
      · left
        rw [← hn]
        exact ⟨Nat.sInf_mem hne, fun m hm => Nat.notMem_of_lt_sInf hm⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne, Nat.sInf_empty] at hn
        exact Or.inr ⟨hn.symm, fun m (hm : m ∈ {k | P a k}) => by rwa [hne] at hm⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact le_antisymm (Nat.sInf_le h1)
          (le_csInf ⟨n, h1⟩ fun m hm => not_lt.1 fun hmn => h2 m hmn hm)
      · rw [show {k | P a k} = ∅ from Set.eq_empty_of_forall_notMem h2, Nat.sInf_empty]
  rw [this]
  exact ((h n).inter (MeasurableSet.biInter (Finset.range n).countable_toSet
    fun m _ => (h m).compl)).union
      ((MeasurableSet.const _).inter (MeasurableSet.iInter fun m => (h m).compl))

private theorem meas_at_eq (k : ℕ) (a : Instr 1) : MeasurableSet {σ : ℕ → Instr 1 | σ k = a} := by
  have h : Measurable fun σ : ℕ → Instr 1 => σ k := measurable_pi_apply k
  exact h (show MeasurableSet ({a} : Set (Instr 1)) from MeasurableSpace.measurableSet_top)

private theorem meas_lefts (k : ℕ) : Measurable fun σ : ℕ → Instr 1 => lefts σ k := by
  simp only [lefts, Finset.card_filter]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (meas_at_eq j _) measurable_const measurable_const

private theorem meas_rights (k : ℕ) : Measurable fun σ : ℕ → Instr 1 => rights σ k := by
  simp only [rights, Finset.card_filter]
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (meas_at_eq j _) measurable_const measurable_const

private theorem meas_sl (h : ℕ) : Measurable fun σ : ℕ → Instr 1 => sl σ h :=
  Measurable.ite ((MeasurableSet.const _).inter (meas_at_eq _ _)) measurable_const measurable_const

private theorem meas_good (l : ℕ) : MeasurableSet {σ : ℕ → Instr 1 | Good σ l} := by
  have : {σ : ℕ → Instr 1 | Good σ l} = ⋃ k, {σ | σ k = none} ∩ {σ | lefts σ k = l} := by
    ext σ; simp [Good]
  rw [this]
  exact MeasurableSet.iUnion fun k =>
    (meas_at_eq k none).inter (meas_lefts k (measurableSet_singleton l))

/-- A function read at a measurable time. -/
private theorem meas_at {F : ℕ → (ℕ → Instr 1) → ℕ} (hF : ∀ k, Measurable (F k))
    {K : (ℕ → Instr 1) → ℕ} (hK : Measurable K) : Measurable fun σ => F (K σ) σ :=
  (measurable_from_prod_countable_right hF : Measurable fun p : ℕ × (ℕ → Instr 1) => F p.1 p.2).comp
    (hK.prodMk measurable_id)

private theorem meas_pickH (r w : ℕ) : Measurable fun σ : ℕ → Instr 1 => pickH σ r w := by
  classical
  have hsup : Measurable fun σ : ℕ → Instr 1 => sSup {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l} := by
    have e : (fun σ : ℕ → Instr 1 => sSup {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l})
        = fun σ => sInf {n | ∀ l, r ≤ l → l ≤ r + w → Good σ l → l ≤ n} := by
      funext σ
      have h : ∃ n, ∀ l ∈ {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l}, l ≤ n := ⟨r + w, fun l hl => hl.2.1⟩
      have h' : {n | ∀ l, r ≤ l → l ≤ r + w → Good σ l → l ≤ n}
          = {n | ∀ l ∈ {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l}, l ≤ n} := by
        ext n
        exact ⟨fun H l hl => H l hl.1 hl.2.1 hl.2.2, fun H l a b c => H l ⟨a, b, c⟩⟩
      rw [h', Nat.sSup_def h, Nat.sInf_def (s := {n | ∀ l ∈ {l | r ≤ l ∧ l ≤ r + w ∧ Good σ l},
        l ≤ n}) h]
    rw [e]
    refine meas_natSInf fun n => ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (meas_good l).imp (MeasurableSet.const _)
  unfold pickH
  refine Measurable.ite ?_ ((meas_natSInf fun k => ?_).add_const 1)
    (meas_natSInf fun k => meas_lefts k (measurableSet_singleton _))
  · simp only [Set.ofPred_exists, Set.ofPred_and]
    exact MeasurableSet.iUnion fun l =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (meas_good l))
  · exact (meas_at_eq k none).inter (measurableSet_eq_fun (meas_lefts k) hsup)

/-- One step of the sweep, as a function of the state and of the stack. -/
private noncomputable def next (s : ℕ × ℕ) (σ : ℕ → Instr 1) : ℕ × ℕ :=
  (rights σ (pickH σ s.1 s.2),
    lefts σ (pickH σ s.1 s.2) + sl σ (pickH σ s.1 s.2) - s.1)

private theorem meas_state {β : Type*} [MeasurableSpace β] {F : ℕ × ℕ → (ℕ → Instr 1) → β}
    (hF : ∀ s, Measurable (F s)) {S : (ℕ → ℕ → Instr 1) → ℕ × ℕ} (hS : Measurable S) (j : ℕ) :
    Measurable fun τ => F (S τ) (τ j) :=
  (measurable_from_prod_countable_right hF :
    Measurable fun p : (ℕ × ℕ) × (ℕ → Instr 1) => F p.1 p.2).comp
      (hS.prodMk (measurable_pi_apply j))

private theorem meas_sweep : ∀ j, Measurable fun τ : ℕ → ℕ → Instr 1 => sweep τ j
  | 0 => measurable_const
  | j + 1 => by
    refine meas_state (F := next) (fun s => ?_) (meas_sweep j) j
    exact (meas_at meas_rights (meas_pickH _ _)).prodMk
      (((meas_at meas_lefts (meas_pickH _ _)).add (meas_at meas_sl (meas_pickH _ _))).sub_const _)

private theorem sweep_dep (x y : ℕ → ℕ → Instr 1) :
    ∀ j, (∀ i < j, x i = y i) → sweep x j = sweep y j
  | 0, _ => rfl
  | j + 1, h => by
    change next (sweep x j) (x j) = next (sweep y j) (y j)
    rw [sweep_dep x y j fun i hi => h i (hi.trans j.lt_succ_self), h j j.lt_succ_self]

/-! ## The next term of an independent sequence -/

private theorem iid_next {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (ν : Measure α) [IsProbabilityMeasure ν] (j : ℕ)
    (V : (ℕ → α) → β) (hV : Measurable V) (hdep : ∀ x y, (∀ i < j, x i = y i) → V x = V y)
    (H : β → α → ℝ≥0∞) (hH : ∀ b, Measurable (H b)) :
    ∫⁻ x, H (V x) (x j) ∂Measure.infinitePi (fun _ : ℕ => ν)
      = ∫⁻ x, ∫⁻ a, H (V x) a ∂ν ∂Measure.infinitePi (fun _ : ℕ => ν) := by
  classical
  set μ := Measure.infinitePi (fun _ : ℕ => ν) with hμ
  have : Nonempty α := nonempty_of_isProbabilityMeasure ν
  obtain ⟨a0⟩ := this
  have hind : IndepFun V (fun x : ℕ → α => x j) μ := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ a => a)
      fun _ => measurable_id).indepFun_finset (Finset.range j) {j} (by simp)
      fun i => measurable_pi_apply i
    let ext : (Finset.range j → α) → ℕ → α := fun v i =>
      if h : i ∈ Finset.range j then v ⟨i, h⟩ else a0
    have hext : Measurable ext := Measurable.of_eval fun i => by
      by_cases hi : i ∈ Finset.range j
      · simp only [ext, dite_eq_left hi]; exact measurable_pi_apply _
      · simp only [ext, dite_eq_right hi]; exact measurable_const
    have h' := h.comp (hV.comp hext)
      (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset ℕ)))
    have e : (V ∘ ext) ∘ (fun x (i : Finset.range j) => x i) = V := by
      funext x
      exact hdep _ _ fun i hi => by simp [ext, hi]
    rwa [e] at h'
  have hm : Measurable fun p : β × α => H p.1 p.2 := measurable_from_prod_countable_right hH
  have hmap : μ.map (fun x => (V x, x j)) = (μ.map V).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable
      (measurable_pi_apply j).aemeasurable).1 hind, hμ,
      (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j).map_eq]
  have h1 := lintegral_map (μ := μ) hm (hV.prodMk (measurable_pi_apply j))
  rw [hmap, lintegral_prod _ hm.aemeasurable, lintegral_map hm.lintegral_prod_right' hV] at h1
  exact h1.symm

/-! ## The geometric law -/

private theorem geo_tail (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1) (m : ℕ) :
    ∑' n, ENNReal.ofReal (p * (1 - p) ^ (n + m)) = ENNReal.ofReal ((1 - p) ^ m) := by
  have hq : (0 : ℝ) ≤ 1 - p := by linarith
  have e : ∀ n, ENNReal.ofReal (p * (1 - p) ^ (n + m))
      = ENNReal.ofReal (p * (1 - p) ^ m) * ENNReal.ofReal (1 - p) ^ n := fun n => by
    rw [← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_mul (mul_nonneg h0.le (pow_nonneg hq m)),
      pow_add]
    ring_nf
  have hsub : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq, sub_sub_cancel]
  rw [tsum_congr e, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub,
    mul_comm p, ENNReal.ofReal_mul (pow_nonneg hq m), mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h0).ne' ENNReal.ofReal_ne_top, mul_one]

private theorem geo_prob (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1) : IsProbabilityMeasure (geoLaw p) := by
  constructor
  unfold geoLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simpa using geo_tail p h0 h1 0

private theorem tsum_split (g : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑' n, g n = ∑ d ∈ Finset.range m, g d + ∑' n, g (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, Finset.sum_range_succ, add_assoc,
      tsum_eq_zero_add' (f := fun n => g (n + m)) ENNReal.summable, zero_add]
    simp only [Nat.add_right_comm _ 1 m, Nat.add_assoc]

private theorem tsum_step (a f : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (w : ℕ) (h : ∑' n, a (n + (w + 1)) = c) :
    ∑' n, a n * f (step w n) = ∑ d ∈ Finset.range (w + 1), a d * f (w + 1 - d) + c * f w := by
  have e1 : ∀ d ∈ Finset.range (w + 1), a d * f (step w d) = a d * f (w + 1 - d) := fun d hd => by
    have hd' : step w d = w + 1 - d := ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))
    rw [hd']
  have e2 : ∀ n, a (n + (w + 1)) * f (step w (n + (w + 1))) = a (n + (w + 1)) * f w := fun n => by
    have hn : step w (n + (w + 1)) = w := ite_eq_right (by omega)
    rw [hn]
  rw [tsum_split (fun n => a n * f (step w n)) (w + 1), Finset.sum_congr rfl e1, tsum_congr e2,
    ENNReal.tsum_mul_right, h]

private theorem geo_step (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1) (f : ℕ → ℝ≥0∞) (w : ℕ) :
    ∫⁻ n, f (step w n) ∂geoLaw p
      = ∑ d ∈ Finset.range (w + 1), ENNReal.ofReal (p * (1 - p) ^ d) * f (w + 1 - d)
        + ENNReal.ofReal ((1 - p) ^ (w + 1)) * f w := by
  unfold geoLaw
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  exact tsum_step (fun n => ENNReal.ofReal (p * (1 - p) ^ n)) f _ w (geo_tail p h0 h1 (w + 1))

/-! ## The first good level from the top -/

/-- The top `d` levels of `[r, r + w]` are not good. -/
private def bad (r w d : ℕ) : Set (ℕ → Instr 1) := {σ | ∀ e < d, ¬Good σ (r + w - e)}

private theorem meas_bad (r w d : ℕ) : MeasurableSet (bad r w d) := by
  unfold bad
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => (meas_good _).compl

private theorem law_bad (hB : BlockLawClaim) (lam : ℝ) (hlam : 0 < lam)
    [IsProbabilityMeasure (siteLaw lam)] (r w d : ℕ) (hd : d ≤ w + 1) :
    siteLaw lam (bad r w d) = ENNReal.ofReal ((1 - pG lam) ^ d) := by
  have e : bad r w d = {σ | ∀ l ∈ (Finset.range d).image (fun e => r + w - e), ¬Good σ l} := by
    ext σ
    simp [bad]
  have hc : ((Finset.range d).image fun e => r + w - e).card = d := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb (hab : r + w - a = r + w - b)
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    omega
  have h := (hB lam hlam).2 ((Finset.range d).image fun e => r + w - e)
  rw [← e, hc] at h
  rw [← h, ofReal_measureReal]

/-- The new allowance. -/
private noncomputable def phi (s : ℕ × ℕ) (σ : ℕ → Instr 1) : ℕ :=
  open Classical in
  if ∃ d ≤ s.2, Good σ (s.1 + s.2 - d) then s.2 + 1 - sInf {d | Good σ (s.1 + s.2 - d)} else s.2

private theorem meas_phi (s : ℕ × ℕ) : Measurable (phi s) := by
  classical
  unfold phi
  refine Measurable.ite ?_ ((meas_natSInf fun d => meas_good _).const_sub _) measurable_const
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact MeasurableSet.iUnion fun d => (MeasurableSet.const _).inter (meas_good _)

private theorem law_phi (hB : BlockLawClaim) (lam : ℝ) (hlam : 0 < lam)
    [IsProbabilityMeasure (siteLaw lam)] (h0 : 0 < pG lam) (h1 : pG lam ≤ 1) (f : ℕ → ℝ≥0∞)
    (s : ℕ × ℕ) :
    ∫⁻ σ, f (phi s σ) ∂siteLaw lam = ∫⁻ n, f (step s.2 n) ∂geoLaw (pG lam) := by
  classical
  obtain ⟨r, w⟩ := s
  have hq : (0 : ℝ) ≤ 1 - pG lam := by linarith
  have pt : ∀ σ, f (phi (r, w) σ)
      = ∑ d ∈ Finset.range (w + 1),
          (bad r w d \ bad r w (d + 1)).indicator (fun _ => f (w + 1 - d)) σ
        + (bad r w (w + 1)).indicator (fun _ => f w) σ := by
    intro σ
    unfold phi
    split
    · next h =>
      obtain ⟨d, hd, hg⟩ := h
      set d0 := sInf {d | Good σ (r + w - d)} with hd0
      have hg0 : Good σ (r + w - d0) := Nat.sInf_mem (s := {d | Good σ (r + w - d)}) ⟨d, hg⟩
      have hmin : ∀ e < d0, ¬Good σ (r + w - e) := fun e he => Nat.notMem_of_lt_sInf he
      have hle : d0 ≤ w := (Nat.sInf_le (s := {d | Good σ (r + w - d)}) hg).trans hd
      have hmem : ∀ e, σ ∈ bad r w e ↔ e ≤ d0 := fun e =>
        ⟨fun H => not_lt.1 fun hlt => H d0 hlt hg0, fun he k hk => hmin k (hk.trans_le he)⟩
      rw [Set.indicator_of_notMem (fun H => by have := (hmem _).1 H; omega), add_zero,
        Finset.sum_eq_single d0]
      · rw [Set.indicator_of_mem]
        exact ⟨(hmem _).2 le_rfl, fun H => by have := (hmem _).1 H; omega⟩
      · intro e _ hne
        refine Set.indicator_of_notMem (fun H => hne ?_) _
        have a := (hmem _).1 H.1
        have b := mt (hmem (e + 1)).2 H.2
        omega
      · exact fun H => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hle)) H
    · next h =>
      have hmem : ∀ e ≤ w + 1, σ ∈ bad r w e := fun e he k hk hg =>
        h ⟨k, by omega, hg⟩
      rw [Set.indicator_of_mem (hmem _ le_rfl), Finset.sum_eq_zero, zero_add]
      intro e he
      exact Set.indicator_of_notMem
        (fun H => H.2 (hmem _ (by have := Finset.mem_range.1 he; omega))) _
  have hdiff : ∀ d ∈ Finset.range (w + 1),
      siteLaw lam (bad r w d \ bad r w (d + 1))
        = ENNReal.ofReal (pG lam * (1 - pG lam) ^ d) := by
    intro d hd
    have hd' := Finset.mem_range.1 hd
    have hsub : bad r w (d + 1) ⊆ bad r w d := fun σ H e he => H e (he.trans d.lt_succ_self)
    rw [measure_sdiff hsub (meas_bad _ _ _).nullMeasurableSet (measure_ne_top _ _),
      law_bad hB lam hlam r w d (by omega), law_bad hB lam hlam r w (d + 1) (by omega),
      ← ENNReal.ofReal_sub _ (pow_nonneg hq _)]
    congr 1
    ring
  have hm : ∀ d, Measurable fun σ =>
      (bad r w d \ bad r w (d + 1)).indicator (fun _ => f (w + 1 - d)) σ := fun d =>
    measurable_const.indicator ((meas_bad _ _ _).diff (meas_bad _ _ _))
  rw [lintegral_congr pt, lintegral_add_left (Finset.measurable_sum _ fun d _ => hm d),
    lintegral_finsetSum _ fun d _ => hm d, geo_step _ h0 h1,
    lintegral_indicator_const (meas_bad _ _ _), law_bad hB lam hlam r w _ le_rfl]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [lintegral_indicator_const ((meas_bad _ _ _).diff (meas_bad _ _ _)), hdiff d hd, mul_comm]
  · rw [mul_comm]

/-! ## The sweep -/

/-- What `SweepSpecClaim` says, in terms of `phi` and `bad`. -/
private theorem one_step (hS : SweepSpecClaim) (τ : ℕ → ℕ → Instr 1) (hr : ∀ j, Rich (τ j))
    (j : ℕ) :
    (sweep τ (j + 1)).2 = phi (sweep τ j) (τ j) ∧
      (sl (τ j) (pickH (τ j) (sweep τ j).1 (sweep τ j).2) = 0 ↔
        τ j ∈ bad (sweep τ j).1 (sweep τ j).2 ((sweep τ j).2 + 1)) := by
  classical
  obtain ⟨-, -, -, hyes, hno⟩ := hS τ hr j
  set R := (sweep τ j).1 with hR
  set W := (sweep τ j).2 with hW
  have hphi : phi (sweep τ j) (τ j)
      = if ∃ d ≤ W, Good (τ j) (R + W - d) then W + 1 - sInf {d | Good (τ j) (R + W - d)}
        else W := rfl
  rw [hphi]
  by_cases h : ∃ d ≤ W, Good (τ j) (R + W - d)
  · obtain ⟨d, hd, hg⟩ := h
    have hg0 : Good (τ j) (R + W - sInf {d | Good (τ j) (R + W - d)}) :=
      Nat.sInf_mem (s := {d | Good (τ j) (R + W - d)}) ⟨d, hg⟩
    have hle : sInf {d | Good (τ j) (R + W - d)} ≤ W :=
      (Nat.sInf_le (s := {d | Good (τ j) (R + W - d)}) hg).trans hd
    obtain ⟨e1, e2⟩ := hyes _ hle hg0 fun e he => Nat.notMem_of_lt_sInf he
    rw [ite_eq_left (⟨d, hd, hg⟩ : ∃ d ≤ W, Good (τ j) (R + W - d)), e2]
    exact ⟨e1, ⟨fun e => absurd e one_ne_zero,
      fun H => absurd hg (H d (Nat.lt_succ_of_le hd))⟩⟩
  · have hn : ∀ d ≤ W, ¬Good (τ j) (R + W - d) := fun d hd hg => h ⟨d, hd, hg⟩
    obtain ⟨e1, e2⟩ := hno hn
    rw [ite_eq_right h, e2]
    exact ⟨e1, ⟨fun _ d hd => hn d (Nat.lt_succ_iff.1 hd), fun _ => rfl⟩⟩

private theorem chain_meas : ∀ j, Measurable fun g : ℕ → ℕ => chain g j
  | 0 => measurable_const
  | j + 1 =>
    (measurable_of_countable fun p : ℕ × ℕ => step p.1 p.2).comp
      ((chain_meas j).prodMk (measurable_pi_apply j))

private theorem chain_dep (x y : ℕ → ℕ) : ∀ j, (∀ i < j, x i = y i) → chain x j = chain y j
  | 0, _ => rfl
  | j + 1, h => by
    change step (chain x j) (x j) = step (chain y j) (y j)
    rw [chain_dep x y j fun i hi => h i (hi.trans j.lt_succ_self), h j j.lt_succ_self]

private theorem ae_rich (hB : BlockLawClaim) (lam : ℝ) (hlam : 0 < lam)
    [IsProbabilityMeasure (siteLaw lam)] :
    ∀ᵐ τ ∂Measure.infinitePi (fun _ : ℕ => siteLaw lam), ∀ i, Rich (τ i) :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => siteLaw lam) i).quasiMeasurePreserving.ae
      (hB lam hlam).1

private theorem allowance_law (hB : BlockLawClaim) (hS : SweepSpecClaim) (lam : ℝ)
    (hlam : 0 < lam) [IsProbabilityMeasure (siteLaw lam)] [IsProbabilityMeasure (geoLaw (pG lam))]
    (h0 : 0 < pG lam) (h1 : pG lam ≤ 1) (j : ℕ) : ∀ f : ℕ → ℝ≥0∞,
    ∫⁻ τ, f (sweep τ j).2 ∂Measure.infinitePi (fun _ : ℕ => siteLaw lam)
      = ∫⁻ g, f (chain g j) ∂geoSeq (pG lam) := by
  unfold geoSeq
  induction j with
  | zero =>
    intro f
    simp [sweep, chain]
  | succ j ih =>
    intro f
    have a : ∫⁻ τ, f (sweep τ (j + 1)).2 ∂Measure.infinitePi (fun _ : ℕ => siteLaw lam)
        = ∫⁻ τ, f (phi (sweep τ j) (τ j)) ∂Measure.infinitePi (fun _ : ℕ => siteLaw lam) :=
      lintegral_congr_ae ((ae_rich hB lam hlam).mono fun τ hr => by
        simp only [(one_step hS τ hr j).1])
    have b := iid_next (siteLaw lam) j (fun τ => sweep τ j) (meas_sweep j)
      (fun x y h => sweep_dep x y j h) (fun s σ => f (phi s σ))
      (fun s => (measurable_of_countable f).comp (meas_phi s))
    have c := iid_next (geoLaw (pG lam)) j (fun g => chain g j) (chain_meas j)
      (fun x y h => chain_dep x y j h) (fun w n => f (step w n))
      (fun _ => measurable_of_countable _)
    rw [a, b]
    simp only [law_phi hB lam hlam h0 h1 f]
    rw [ih fun w => ∫⁻ n, f (step w n) ∂geoLaw (pG lam), ← c]
    rfl

theorem pLostLaw_holds : pLostLaw := by
  intro hB hS lam hlam j
  have : IsProbabilityMeasure (instrLaw 1 lam) := isProbabilityMeasure_instrLaw 1 lam le_rfl hlam
  have : IsProbabilityMeasure (siteLaw lam) := by unfold siteLaw; infer_instance
  have h0 : 0 < pG lam := div_pos (by positivity) (by positivity)
  have h1 : pG lam ≤ 1 := by
    unfold pG
    rw [div_le_one (by positivity)]
    linarith
  have := geo_prob (pG lam) h0 h1
  have hq : (0 : ℝ) ≤ 1 - pG lam := by linarith
  let L : ℕ × ℕ → (ℕ → Instr 1) → Prop := fun s σ => sl σ (pickH σ s.1 s.2) = 0
  have hL : MeasurableSet {τ : ℕ → ℕ → Instr 1 | L (sweep τ j) (τ j)} :=
    meas_state (F := fun s σ => sl σ (pickH σ s.1 s.2))
      (fun s => meas_at meas_sl (meas_pickH _ _)) (meas_sweep j) j (measurableSet_singleton 0)
  have hinner : Measurable innerStacks := Measurable.of_eval fun i => measurable_pi_apply _
  have hmap : (instrMeasure lam).map innerStacks
      = Measure.infinitePi (fun _ : ℕ => siteLaw lam) := by
    have hinj : Function.Injective fun i : ℕ => site ((i : ℤ) + 1) := fun a b hab => by
      have := congrFun hab 0
      simp only [site] at this
      omega
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site 1 => siteLaw lam) hinj
  refine ⟨hinner hL, ?_⟩
  have hset : (instrMeasure lam) {I | Lost I j}
      = Measure.infinitePi (fun _ : ℕ => siteLaw lam) {τ | L (sweep τ j) (τ j)} := by
    rw [← hmap, Measure.map_apply hinner hL]
    rfl
  have hval : Measure.infinitePi (fun _ : ℕ => siteLaw lam) {τ | L (sweep τ j) (τ j)}
      = ∫⁻ g, ENNReal.ofReal ((1 - pG lam) ^ (chain g j + 1)) ∂geoSeq (pG lam) := by
    have a : Measure.infinitePi (fun _ : ℕ => siteLaw lam) {τ | L (sweep τ j) (τ j)}
        = ∫⁻ τ, (bad (sweep τ j).1 (sweep τ j).2 ((sweep τ j).2 + 1)).indicator 1 (τ j)
          ∂Measure.infinitePi (fun _ : ℕ => siteLaw lam) := by
      rw [← lintegral_indicator_one hL]
      refine lintegral_congr_ae ((ae_rich hB lam hlam).mono fun τ hr => ?_)
      have := (one_step hS τ hr j).2
      change _ = (bad (sweep τ j).1 (sweep τ j).2 ((sweep τ j).2 + 1)).indicator 1 (τ j)
      by_cases h : L (sweep τ j) (τ j)
      · rw [Set.indicator_of_mem (show τ ∈ {τ | L (sweep τ j) (τ j)} from h),
          Set.indicator_of_mem (this.1 h)]
        rfl
      · rw [Set.indicator_of_notMem (show τ ∉ {τ | L (sweep τ j) (τ j)} from h),
          Set.indicator_of_notMem (mt this.2 h)]
    have b := iid_next (siteLaw lam) j (fun τ => sweep τ j) (meas_sweep j)
      (fun x y h => sweep_dep x y j h)
      (fun s σ => (bad s.1 s.2 (s.2 + 1)).indicator 1 σ)
      (fun s => measurable_one.indicator (meas_bad _ _ _))
    rw [a, b]
    simp only [lintegral_indicator_one (meas_bad _ _ _), law_bad hB lam hlam _ _ _ le_rfl]
    exact allowance_law hB hS lam hlam h0 h1 j fun w => ENNReal.ofReal ((1 - pG lam) ^ (w + 1))
  have hf : Measurable fun g : ℕ → ℕ => (1 - pG lam) ^ (chain g j + 1) :=
    (measurable_of_countable fun w : ℕ => (1 - pG lam) ^ (w + 1)).comp (chain_meas j)
  rw [measureReal_def, hset, hval, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun g => pow_nonneg hq _) hf.aestronglyMeasurable]

end ArwExtremal
