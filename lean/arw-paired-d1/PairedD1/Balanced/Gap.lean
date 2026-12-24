/-
Line 833: the difference of the two ends of the shot is geometric on `{1, 2, ...}` of mean
`n + 1` (`GapStmt`).

The gaps between successive left jumps at one site are independent geometric variables, across
index zero too: an event about finitely many gaps fixes the arrows of one interval and nothing
else.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

/-! ### One row of arrows -/

noncomputable def GapStmt_row : Measure (ℤ → Bool) :=
  Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure

instance : IsProbabilityMeasure GapStmt_row := by unfold GapStmt_row; infer_instance

def GapStmt_Good (e : ℤ → Bool) : Prop :=
  e 0 = false ∧ ∀ δ : ℤ, ∃ q : ℤ, e q = false ∧ ArwStacks.count e {false} q = δ

theorem GapStmt_count_zero (e : ℤ → Bool) : ArwStacks.count e {false} 0 = 0 := by
  simp [ArwStacks.count]

theorem GapStmt_sum_split (f : ℤ → ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ k ∈ Finset.Ioc a c, f k = ∑ k ∈ Finset.Ioc a b, f k + ∑ k ∈ Finset.Ioc b c, f k := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hab hbc]

theorem GapStmt_count_step (e : ℤ → Bool) (q : ℤ) :
    ArwStacks.count e {false} q = ArwStacks.count e {false} (q - 1) + (if e q = false then 1 else 0) := by
  have h1 : Finset.Ioc (q - 1) q = {q} := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
  unfold ArwStacks.count
  simp only [Set.mem_singleton_iff]
  rcases le_or_gt q 0 with hq | hq
  · rw [Finset.Ioc_eq_empty (show ¬ (0 : ℤ) < q by omega),
      Finset.Ioc_eq_empty (show ¬ (0 : ℤ) < q - 1 by omega),
      GapStmt_sum_split _ (show q - 1 ≤ q by omega) hq, h1]
    simp only [Finset.sum_empty, Finset.sum_singleton]
    ring
  · rw [Finset.Ioc_eq_empty (show ¬ q < (0 : ℤ) by omega),
      Finset.Ioc_eq_empty (show ¬ q - 1 < (0 : ℤ) by omega),
      GapStmt_sum_split _ (show (0 : ℤ) ≤ q - 1 by omega) (show q - 1 ≤ q by omega),
      h1]
    simp only [Finset.sum_empty, Finset.sum_singleton, sub_zero]

theorem GapStmt_count_mono (e : ℤ → Bool) : Monotone (ArwStacks.count e {false}) := by
  refine monotone_int_of_le_succ fun q => ?_
  rw [GapStmt_count_step e (q + 1), add_sub_cancel_right]
  split_ifs <;> omega

theorem GapStmt_count_lt (e : ℤ → Bool) {q q' : ℤ} (h : q < q') (he : e q' = false) :
    ArwStacks.count e {false} q < ArwStacks.count e {false} q' := by
  have h1 := GapStmt_count_mono e (show q ≤ q' - 1 by omega)
  rw [GapStmt_count_step e q', ite_eq_left he]
  omega

theorem GapStmt_unique (e : ℤ → Bool) {q q' : ℤ} (he : e q = false) (he' : e q' = false)
    (h : ArwStacks.count e {false} q = ArwStacks.count e {false} q') : q = q' := by
  rcases lt_trichotomy q q' with hl | hl | hl
  · exact absurd h (GapStmt_count_lt e hl he').ne
  · exact hl
  · exact absurd h (GapStmt_count_lt e hl he).ne'

theorem GapStmt_leftIdx_eq (e : ℤ → Bool) {q δ : ℤ} (he : e q = false)
    (h : ArwStacks.count e {false} q = δ) : leftIdx e δ = q := by
  have hq : ∃ q : ℤ, e q = false ∧ ArwStacks.count e {false} q = δ := ⟨q, he, h⟩
  unfold leftIdx
  rw [dite_eq_left hq]
  exact GapStmt_unique e hq.choose_spec.1 he (hq.choose_spec.2.trans h.symm)

theorem GapStmt_leftIdx_spec {e : ℤ → Bool} (hg : GapStmt_Good e) (δ : ℤ) :
    e (leftIdx e δ) = false ∧ ArwStacks.count e {false} (leftIdx e δ) = δ := by
  obtain ⟨q, hq, hc⟩ := hg.2 δ
  rw [GapStmt_leftIdx_eq e hq hc]
  exact ⟨hq, hc⟩

noncomputable def GapStmt_gap (e : ℤ → Bool) (k : ℤ) : ℕ :=
  (leftIdx e (k + 1) - leftIdx e k - 1).toNat

theorem GapStmt_leftIdx_succ {e : ℤ → Bool} (hg : GapStmt_Good e) (k : ℤ) :
    leftIdx e (k + 1) = leftIdx e k + GapStmt_gap e k + 1 := by
  have h : leftIdx e k < leftIdx e (k + 1) := by
    by_contra hc
    have := GapStmt_count_mono e (not_lt.1 hc)
    rw [(GapStmt_leftIdx_spec hg _).2, (GapStmt_leftIdx_spec hg _).2] at this
    omega
  unfold GapStmt_gap
  omega

theorem GapStmt_leftIdx_add {e : ℤ → Bool} (hg : GapStmt_Good e) (δ : ℤ) (m : ℕ) :
    leftIdx e (δ + m) = leftIdx e δ + m + ∑ i : Fin m, (GapStmt_gap e (δ + (i : ℕ)) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show δ + ((m + 1 : ℕ) : ℤ) = δ + m + 1 by push_cast; ring,
      GapStmt_leftIdx_succ hg, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    ring

/-! ### Measurability -/

theorem GapStmt_meas_count (q : ℤ) : Measurable fun e : ℤ → Bool => ArwStacks.count e {false} q := by
  unfold ArwStacks.count
  refine Measurable.sub ?_ ?_ <;>
  · refine Finset.measurable_fun_sum _ fun k _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurable_pi_apply (X := fun _ : ℤ => Bool) k (measurableSet_singleton false)

theorem GapStmt_meas_arrow (q : ℤ) : MeasurableSet {e : ℤ → Bool | e q = false} :=
  measurable_pi_apply (X := fun _ : ℤ => Bool) q (measurableSet_singleton false)

theorem GapStmt_meas_hit (q δ : ℤ) :
    MeasurableSet {e : ℤ → Bool | e q = false ∧ ArwStacks.count e {false} q = δ} :=
  (GapStmt_meas_arrow q).inter (GapStmt_meas_count q (measurableSet_singleton δ))

theorem GapStmt_meas_good : MeasurableSet {e : ℤ → Bool | GapStmt_Good e} := by
  have h : {e : ℤ → Bool | GapStmt_Good e}
      = {e | e 0 = false} ∩ ⋂ δ : ℤ, ⋃ q : ℤ, {e | e q = false ∧ ArwStacks.count e {false} q = δ} := by
    ext e; simp [GapStmt_Good]
  rw [h]
  exact (GapStmt_meas_arrow 0).inter
    (MeasurableSet.iInter fun δ => MeasurableSet.iUnion fun q => GapStmt_meas_hit q δ)

theorem GapStmt_meas_leftIdx (δ : ℤ) : Measurable fun e : ℤ → Bool => leftIdx e δ := by
  refine measurable_to_countable' fun q => ?_
  have h : (fun e : ℤ → Bool => leftIdx e δ) ⁻¹' {q}
      = {e | e q = false ∧ ArwStacks.count e {false} q = δ} ∪
        ({_e | q = 0} ∩ ⋂ q' : ℤ, {e | e q' = false ∧ ArwStacks.count e {false} q' = δ}ᶜ) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · intro hq
      by_cases hex : ∃ q : ℤ, e q = false ∧ ArwStacks.count e {false} q = δ
      · obtain ⟨q', h1, h2⟩ := hex
        rw [GapStmt_leftIdx_eq e h1 h2] at hq
        subst hq
        exact Or.inl ⟨h1, h2⟩
      · refine Or.inr ⟨?_, fun q' hq' => hex ⟨q', hq'⟩⟩
        rw [← hq]
        unfold leftIdx
        rw [dite_eq_right hex]
    · rintro (⟨h1, h2⟩ | ⟨h0, hn⟩)
      · exact GapStmt_leftIdx_eq e h1 h2
      · unfold leftIdx
        rw [dite_eq_right (fun ⟨q', hq'⟩ => hn q' hq'), h0]
  rw [h]
  exact (GapStmt_meas_hit q δ).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun q' => (GapStmt_meas_hit q' δ).compl))

theorem GapStmt_meas_gap (k : ℤ) : Measurable fun e : ℤ → Bool => GapStmt_gap e k :=
  (measurable_of_countable fun p : ℤ × ℤ => (p.1 - p.2 - 1).toNat).comp
    ((GapStmt_meas_leftIdx (k + 1)).prodMk (GapStmt_meas_leftIdx k))

/-! ### The law of finitely many gaps -/

/-- Position of the `i`-th of the left jumps fixed by the gaps `g`; the `A`-th is at zero. -/
def GapStmt_pos (g : ℕ → ℕ) (A i : ℕ) : ℤ :=
  (∑ j ∈ Finset.range i, ((g j : ℤ) + 1)) - ∑ j ∈ Finset.range A, ((g j : ℤ) + 1)

theorem GapStmt_pos_succ (g : ℕ → ℕ) (A i : ℕ) :
    GapStmt_pos g A (i + 1) = GapStmt_pos g A i + g i + 1 := by
  unfold GapStmt_pos; rw [Finset.sum_range_succ]; ring

theorem GapStmt_pos_self (g : ℕ → ℕ) (A : ℕ) : GapStmt_pos g A A = 0 := sub_self _

theorem GapStmt_pos_mono (g : ℕ → ℕ) (A : ℕ) : StrictMono (GapStmt_pos g A) :=
  strictMono_nat_of_lt_succ fun i => by rw [GapStmt_pos_succ]; omega

/-- A point between the first and the last position is one of them, or lies strictly between two
successive ones. -/
theorem GapStmt_between (g : ℕ → ℕ) (A N : ℕ) (x : ℤ) (h0 : GapStmt_pos g A 0 ≤ x)
    (hN : x ≤ GapStmt_pos g A N) :
    (∃ i ≤ N, GapStmt_pos g A i = x) ∨
      ∃ i < N, GapStmt_pos g A i < x ∧ x < GapStmt_pos g A (i + 1) := by
  induction N with
  | zero => exact Or.inl ⟨0, le_rfl, le_antisymm h0 hN⟩
  | succ N ih =>
    rcases le_or_gt x (GapStmt_pos g A N) with h | h
    · rcases ih h with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
      · exact Or.inl ⟨i, by omega, e⟩
      · exact Or.inr ⟨i, by omega, e⟩
    · rcases hN.lt_or_eq with h' | h'
      · exact Or.inr ⟨N, by omega, h, h'⟩
      · exact Or.inl ⟨N + 1, le_rfl, h'.symm⟩

theorem GapStmt_cyl (g : ℕ → ℕ) (A N : ℕ) (hA : A ≤ N) {e : ℤ → Bool} (hg : GapStmt_Good e) :
    (∀ i < N, GapStmt_gap e ((i : ℤ) - A) = g i) ↔
      ∀ x ∈ Finset.Icc (GapStmt_pos g A 0) (GapStmt_pos g A N),
        (e x = false ↔ ∃ i ≤ N, GapStmt_pos g A i = x) := by
  have hmono := GapStmt_pos_mono g A
  constructor
  · intro h
    have hdiff : ∀ i ≤ N, leftIdx e ((i : ℤ) - A) - GapStmt_pos g A i
        = leftIdx e (((0 : ℕ) : ℤ) - A) - GapStmt_pos g A 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [← ih (by omega), show ((i + 1 : ℕ) : ℤ) - A = (i : ℤ) - A + 1 by push_cast; ring,
          GapStmt_leftIdx_succ hg, GapStmt_pos_succ, h i (by omega)]
        ring
    have hz : leftIdx e 0 = 0 := GapStmt_leftIdx_eq e hg.1 (GapStmt_count_zero e)
    have hpos : ∀ i ≤ N, leftIdx e ((i : ℤ) - A) = GapStmt_pos g A i := by
      intro i hi
      have h1 := hdiff i hi
      have h2 := hdiff A hA
      rw [sub_self, hz, GapStmt_pos_self, sub_zero] at h2
      rw [← h2] at h1
      omega
    intro x hx
    rw [Finset.mem_Icc] at hx
    constructor
    · intro hex
      rcases GapStmt_between g A N x hx.1 hx.2 with h' | ⟨i, hi, hlt, hgt⟩
      · exact h'
      · rw [← hpos i (by omega)] at hlt
        rw [← hpos (i + 1) (by omega),
          show ((i + 1 : ℕ) : ℤ) - A = (i : ℤ) - A + 1 by push_cast; ring] at hgt
        have h1 := GapStmt_count_lt e hlt hex
        have h2 := GapStmt_count_lt e hgt (GapStmt_leftIdx_spec hg _).1
        rw [(GapStmt_leftIdx_spec hg _).2] at h1 h2
        omega
    · rintro ⟨i, hi, rfl⟩
      rw [← hpos i hi]
      exact (GapStmt_leftIdx_spec hg _).1
  · intro h
    have hfalse : ∀ i ≤ N, e (GapStmt_pos g A i) = false := fun i hi =>
      (h _ (Finset.mem_Icc.2 ⟨hmono.monotone (Nat.zero_le _), hmono.monotone hi⟩)).2
        ⟨i, hi, rfl⟩
    have hstep : ∀ i < N, ArwStacks.count e {false} (GapStmt_pos g A (i + 1))
        = ArwStacks.count e {false} (GapStmt_pos g A i) + 1 := by
      intro i hi
      have hflat : ∀ y : ℤ, GapStmt_pos g A i ≤ y → y < GapStmt_pos g A (i + 1) →
          ArwStacks.count e {false} y = ArwStacks.count e {false} (GapStmt_pos g A i) := by
        intro y hy
        induction y, hy using Int.leInduction with
        | base => intro _; rfl
        | succ y hy ih =>
          intro hlt
          rw [GapStmt_count_step e (y + 1), add_sub_cancel_right, ih (by omega), ite_eq_right, add_zero]
          intro hf
          have hmem : y + 1 ∈ Finset.Icc (GapStmt_pos g A 0) (GapStmt_pos g A N) := by
            rw [Finset.mem_Icc]
            have h1 := hmono.monotone (Nat.zero_le i)
            have h2 := hmono.monotone (show i + 1 ≤ N by omega)
            omega
          obtain ⟨j, _, hj⟩ := (h _ hmem).1 hf
          have h1 : i < j := hmono.lt_iff_lt.1 (by omega)
          have h2 : j < i + 1 := hmono.lt_iff_lt.1 (by omega)
          omega
      have hlt : GapStmt_pos g A i < GapStmt_pos g A (i + 1) := hmono (Nat.lt_succ_self i)
      rw [GapStmt_count_step e (GapStmt_pos g A (i + 1)), ite_eq_left (hfalse (i + 1) (by omega)),
        hflat (GapStmt_pos g A (i + 1) - 1) (by omega) (by omega)]
    have hcount : ∀ i ≤ N, ArwStacks.count e {false} (GapStmt_pos g A i) - (i : ℤ)
        = ArwStacks.count e {false} (GapStmt_pos g A 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        rw [← ih (by omega), hstep i (by omega)]
        push_cast
        ring
    have hc : ∀ i ≤ N, ArwStacks.count e {false} (GapStmt_pos g A i) = (i : ℤ) - A := by
      intro i hi
      have h1 := hcount i hi
      have h2 := hcount A hA
      rw [GapStmt_pos_self, GapStmt_count_zero] at h2
      omega
    intro i hi
    have h1 : leftIdx e ((i : ℤ) - A) = GapStmt_pos g A i :=
      GapStmt_leftIdx_eq e (hfalse i (by omega)) (hc i (by omega))
    have h2 : leftIdx e ((i : ℤ) - A + 1) = GapStmt_pos g A (i + 1) := by
      refine GapStmt_leftIdx_eq e (hfalse (i + 1) (by omega)) ?_
      rw [hc (i + 1) (by omega)]
      push_cast
      ring
    unfold GapStmt_gap
    rw [h1, h2, GapStmt_pos_succ]
    omega

theorem GapStmt_row_cyl (hae : ∀ᵐ e ∂GapStmt_row, GapStmt_Good e) (g : ℕ → ℕ) (A N : ℕ)
    (hA : A ≤ N) :
    GapStmt_row {e | ∀ i < N, GapStmt_gap e ((i : ℤ) - A) = g i}
      = ∏ i ∈ Finset.range N, (2⁻¹ : ℝ≥0∞) ^ (g i + 1) := by
  classical
  set I := Finset.Icc (GapStmt_pos g A 0) (GapStmt_pos g A N) with hI
  set b : ℤ → Bool := fun x => !decide (∃ i ≤ N, GapStmt_pos g A i = x) with hb
  have hset : GapStmt_row {e | ∀ i < N, GapStmt_gap e ((i : ℤ) - A) = g i}
      = GapStmt_row (Set.pi (I : Set ℤ) fun x => {b x}) := by
    refine measure_congr ?_
    filter_upwards [hae] with e he
    refine propext ?_
    change (∀ i < N, GapStmt_gap e ((i : ℤ) - A) = g i) ↔ e ∈ Set.pi (I : Set ℤ) fun x => {b x}
    rw [GapStmt_cyl g A N hA he, Set.mem_pi]
    refine forall_congr' fun x => ?_
    rw [Finset.mem_coe, ← hI]
    refine imp_congr_right fun _ => ?_
    simp only [hb, Set.mem_singleton_iff]
    by_cases hx : ∃ i ≤ N, GapStmt_pos g A i = x
    · simp [hx]
    · simp [hx]
  have h0 : (0 : ℤ) ∈ I := by
    rw [hI, Finset.mem_Icc, ← GapStmt_pos_self g A]
    exact ⟨(GapStmt_pos_mono g A).monotone (Nat.zero_le _), (GapStmt_pos_mono g A).monotone hA⟩
  rw [hset, GapStmt_row, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ← Finset.mul_prod_erase I _ h0]
  have hb0 : b 0 = false := by
    have : ∃ i ≤ N, GapStmt_pos g A i = 0 := ⟨A, hA, GapStmt_pos_self g A⟩
    simp [hb, this]
  have hat0 : (arrowPMF 0).toMeasure {b 0} = 1 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hb0]
    simp [arrowPMF]
  have hother : ∀ x ∈ I.erase 0, (arrowPMF x).toMeasure {b x} = 2⁻¹ := by
    intro x hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have h12 : min (ENNReal.ofReal (1 / 2)) 1 = 2⁻¹ := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
      exact min_eq_left (ENNReal.inv_le_one.2 one_le_two)
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), arrowPMF, ite_eq_right hx0, coin,
      PMF.ofFintype_apply]
    cases b x
    · simp only [Bool.cond_false, h12, ENNReal.one_sub_inv_two]
    · simp only [Bool.cond_true, h12]
  rw [hat0, one_mul, Finset.prod_congr rfl hother, Finset.prod_const,
    Finset.prod_pow_eq_pow_sum, Finset.card_erase_of_mem h0, hI, Int.card_Icc]
  congr 1
  have h1 : GapStmt_pos g A N - GapStmt_pos g A 0
      = ((∑ i ∈ Finset.range N, (g i + 1) : ℕ) : ℤ) := by
    unfold GapStmt_pos
    push_cast
    simp
  omega

/-! ### Geometric variables -/

/-- Geometric on `{0, 1, ...}` with mean `1`. -/
noncomputable def GapStmt_geo : Measure ℕ :=
  Measure.sum fun g => (2⁻¹ : ℝ≥0∞) ^ (g + 1) • Measure.dirac g

theorem GapStmt_geo_lintegral (f : ℕ → ℝ≥0∞) :
    ∫⁻ g, f g ∂GapStmt_geo = ∑' g, (2⁻¹ : ℝ≥0∞) ^ (g + 1) * f g := by
  rw [GapStmt_geo, lintegral_sum_measure]
  refine tsum_congr fun g => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem GapStmt_geo_singleton (a : ℕ) : GapStmt_geo {a} = (2⁻¹ : ℝ≥0∞) ^ (a + 1) := by
  rw [← lintegral_indicator_one (measurableSet_singleton a), GapStmt_geo_lintegral,
    tsum_eq_single a]
  · simp
  · intro g hg
    simp [hg]

instance : IsProbabilityMeasure GapStmt_geo := by
  constructor
  rw [← lintegral_one, GapStmt_geo_lintegral]
  simp only [mul_one, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem GapStmt_row_gaps (hae : ∀ᵐ e ∂GapStmt_row, GapStmt_Good e) (δ : ℤ) (m : ℕ) :
    GapStmt_row.map (fun e (i : Fin m) => GapStmt_gap e (δ + (i : ℕ)))
      = Measure.pi fun _ : Fin m => GapStmt_geo := by
  set A : ℕ := (-δ).toNat with hA
  set N : ℕ := A + (δ + m).natAbs + m with hN
  set V : (ℤ → Bool) → Fin N → ℕ := fun e i => GapStmt_gap e ((i : ℕ) - (A : ℤ)) with hV
  have hVm : ∀ i : Fin N, Measurable fun e => V e i := fun i => GapStmt_meas_gap _
  have hVmeas : Measurable V := measurable_pi_iff.2 hVm
  have hlaw : GapStmt_row.map V = Measure.pi fun _ : Fin N => GapStmt_geo := by
    refine Measure.ext_of_singleton fun g => ?_
    set g' : ℕ → ℕ := fun i => if h : i < N then g ⟨i, h⟩ else 0 with hg'
    have hpre : V ⁻¹' {g} = {e | ∀ i < N, GapStmt_gap e ((i : ℤ) - A) = g' i} := by
      ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff, hV]
      constructor
      · intro h i hi
        simpa only [hg', dite_eq_left hi] using h ⟨i, hi⟩
      · intro h i
        simpa only [hg', dite_eq_left i.2] using h i.1 i.2
    rw [Measure.map_apply hVmeas (measurableSet_singleton _), hpre,
      GapStmt_row_cyl hae g' A N (by omega), Measure.pi_singleton,
      ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [GapStmt_geo_singleton]
    simp [hg']
  have hmarg : ∀ i : Fin N, GapStmt_row.map (fun e => V e i) = GapStmt_geo := by
    intro i
    have h : GapStmt_row.map (fun e => V e i) = (GapStmt_row.map V).map (Function.eval i) := by
      rw [Measure.map_map (measurable_pi_apply i) hVmeas]; rfl
    rw [h, hlaw, Measure.pi_map_eval]
    simp
  have hind : iIndepFun (fun (i : Fin N) e => V e i) GapStmt_row := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hVm i).aemeasurable)]
    simp only [hmarg]
    exact hlaw
  have hmem : ∀ i : Fin m, (δ + (i : ℕ) + A).toNat < N := by
    intro i
    have := i.2
    omega
  set ι : Fin m → Fin N := fun i => ⟨(δ + (i : ℕ) + A).toNat, hmem i⟩ with hι
  have hinj : Function.Injective ι := by
    intro i k h
    simp only [hι, Fin.mk.injEq] at h
    exact Fin.ext (by omega)
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hVm (ι i)).aemeasurable)).1
    (hind.precomp hinj)
  simp only [hmarg] at h2
  have he : (fun e (i : Fin m) => GapStmt_gap e (δ + (i : ℕ))) = fun e i => V e (ι i) := by
    funext e i
    simp only [hV, hι]
    congr 1
    omega
  rw [he]
  exact h2

/-- `P(G_1 + ... + G_m ≥ s)`. -/
noncomputable def GapStmt_T (m s : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin m => GapStmt_geo) {g | s ≤ ∑ i, g i}

theorem GapStmt_T_le (m s : ℕ) : GapStmt_T m s ≤ 1 := prob_le_one

theorem GapStmt_T_zero (m : ℕ) : GapStmt_T m 0 = 1 := by
  simp [GapStmt_T]

theorem GapStmt_T_nil (s : ℕ) : GapStmt_T 0 (s + 1) = 0 := by
  simp [GapStmt_T]

theorem GapStmt_T_cons (m s : ℕ) :
    GapStmt_T (m + 1) s = ∑' g, (2⁻¹ : ℝ≥0∞) ^ (g + 1) * GapStmt_T m (s - g) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => GapStmt_geo) 0
  set S : Set (ℕ × (Fin m → ℕ)) := {p | s ≤ p.1 + ∑ i, p.2 i} with hS
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ) 0) ⁻¹' S
      = {g | s ≤ ∑ i, g i} := by
    ext g
    rw [Set.mem_preimage, hS, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Fin.sum_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
  have hSm : MeasurableSet S := S.to_countable.measurableSet
  rw [GapStmt_T, ← hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply hSm,
    GapStmt_geo_lintegral]
  refine tsum_congr fun g => ?_
  congr 1
  unfold GapStmt_T
  congr 1
  ext h
  simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq]
  omega

theorem GapStmt_T_rec (m s : ℕ) :
    GapStmt_T (m + 1) (s + 1) = 2⁻¹ * GapStmt_T m (s + 1) + 2⁻¹ * GapStmt_T (m + 1) s := by
  rw [GapStmt_T_cons m (s + 1), tsum_eq_zero_add' ENNReal.summable, GapStmt_T_cons m s,
    ← ENNReal.tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun g => ?_
    rw [Nat.add_sub_add_right, pow_succ' _ (g + 1), mul_assoc]

/-- A geometric number `D ≥ 1` of geometric variables: the thinning identity. -/
theorem GapStmt_mix (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (s : ℕ) :
    ∑' m : ℕ, (1 - r) * r ^ m * (GapStmt_T (m + 1) s).toReal = (1 / (2 - r)) ^ s := by
  set t : ℕ → ℕ → ℝ := fun m s => (GapStmt_T m s).toReal with ht
  set w : ℕ → ℝ := fun m => (1 - r) * r ^ m with hw
  have hfin : ∀ m s, GapStmt_T m s ≠ ⊤ := fun m s =>
    ((GapStmt_T_le m s).trans_lt ENNReal.one_lt_top).ne
  have t0 : ∀ m s, 0 ≤ t m s := fun m s => ENNReal.toReal_nonneg
  have t1 : ∀ m s, t m s ≤ 1 := fun m s => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (GapStmt_T_le m s)
    simpa [ht] using this
  have w0 : ∀ m, 0 ≤ w m := fun m => mul_nonneg (by linarith) (pow_nonneg hr0 _)
  have wsum : Summable w := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have w1 : ∑' m, w m = 1 := by
    rw [hw, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    exact mul_inv_cancel₀ (by linarith)
  have hsum : ∀ (a : ℕ → ℕ) (s : ℕ), Summable fun m => w m * t (a m) s := fun a s =>
    Summable.of_nonneg_of_le (fun m => mul_nonneg (w0 _) (t0 _ _))
      (fun m => mul_le_of_le_one_right (w0 _) (t1 _ _)) wsum
  change ∑' m, w m * t (m + 1) s = _
  induction s with
  | zero =>
    have : ∀ m, t (m + 1) 0 = 1 := fun m => by simp [ht, GapStmt_T_zero]
    simp only [this, mul_one, pow_zero, w1]
  | succ s ih =>
    have hrec : ∀ m, t (m + 1) (s + 1) = 2⁻¹ * t m (s + 1) + 2⁻¹ * t (m + 1) s := by
      intro m
      simp only [ht]
      rw [GapStmt_T_rec, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (hfin _ _)
      · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) (hfin _ _)
    have h1 : ∑' m, w m * t (m + 1) (s + 1)
        = 2⁻¹ * (∑' m, w m * t m (s + 1)) + 2⁻¹ * ∑' m, w m * t (m + 1) s := by
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← ((hsum (fun m => m) (s + 1)).mul_left _).tsum_add ((hsum (fun m => m + 1) s).mul_left _)]
      refine tsum_congr fun m => ?_
      rw [hrec]; ring
    have h2 : ∑' m, w m * t m (s + 1) = r * ∑' m, w m * t (m + 1) (s + 1) := by
      rw [(hsum (fun m => m) (s + 1)).tsum_eq_zero_add, ← tsum_mul_left]
      have : t 0 (s + 1) = 0 := by simp [ht, GapStmt_T_nil]
      rw [this, mul_zero, zero_add]
      refine tsum_congr fun m => ?_
      simp only [hw, pow_succ]; ring
    rw [h2, ih] at h1
    have h3 : (2 - r) ≠ 0 := by linarith
    rw [pow_succ, eq_comm, mul_one_div, div_eq_iff h3]
    linear_combination (-2 : ℝ) * h1

/-! ### The rows of the line -/

noncomputable def GapStmt_rows : Measure (ℤ → ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ => GapStmt_row

instance : IsProbabilityMeasure GapStmt_rows := by unfold GapStmt_rows; infer_instance

theorem GapStmt_lawLeft_fst (lam : Model) : (lawLeft lam).map Prod.fst = GapStmt_rows := by
  unfold lawLeft GapStmt_rows GapStmt_row
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem GapStmt_rows_eval (s : ℤ) : GapStmt_rows.map (fun x => x s) = GapStmt_row :=
  Measure.infinitePi_map_eval _ s

theorem GapStmt_row_good (𝓜 : Set Model) (h : GoodAE 𝓜) (lam : Model) (hlam : lam ∈ 𝓜) :
    ∀ᵐ e ∂GapStmt_row, GapStmt_Good e := by
  have hm : Measurable fun ω : LineEnv => ω.1 0 := (measurable_pi_apply 0).comp measurable_fst
  have hlaw : (lawLeft lam).map (fun ω : LineEnv => ω.1 0) = GapStmt_row := by
    rw [← GapStmt_rows_eval 0, ← GapStmt_lawLeft_fst lam,
      Measure.map_map (measurable_pi_apply 0) measurable_fst]
    rfl
  rw [← hlaw, ae_map_iff hm.aemeasurable GapStmt_meas_good]
  filter_upwards [h lam hlam] with ω hω
  exact ⟨hω.1 0, hω.2.1 0⟩

/-- `δ_{i+1}` of line 817, on the rows of arrows. -/
noncomputable def GapStmt_d (h h' : ℤ → ℤ) (j : ℤ) (x : ℤ → ℤ → Bool) : ℕ → ℤ
  | 0 => j
  | i + 1 => leftIdx (x (i + 1)) (GapStmt_d h h' j x i) - GapStmt_d h h' j x i
      + fluxAt h h' 0 j (i + 1)

theorem GapStmt_d_eq (h h' : ℤ → ℤ) (j : ℤ) (ω : LineEnv) (i : ℕ) :
    dlt h h' 0 j j ω i = GapStmt_d h h' j ω.1 i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [dlt, GapStmt_d, ih, zero_add]

theorem GapStmt_d_congr (h h' : ℤ → ℤ) (j : ℤ) (x y : ℤ → ℤ → Bool) (i : ℕ)
    (hxy : ∀ s : ℤ, 0 < s → s ≤ i → x s = y s) : GapStmt_d h h' j x i = GapStmt_d h h' j y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [GapStmt_d]
    rw [ih (fun s h1 h2 => hxy s h1 (by push_cast; omega)),
      hxy (i + 1) (by omega) (by push_cast; omega)]

theorem GapStmt_d_meas (h h' : ℤ → ℤ) (j : ℤ) (i : ℕ) :
    Measurable fun x => GapStmt_d h h' j x i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hl : Measurable fun p : ℤ × (ℤ → Bool) => leftIdx p.2 p.1 :=
      measurable_from_prod_countable_right fun δ => GapStmt_meas_leftIdx δ
    simp only [GapStmt_d]
    exact ((hl.comp (ih.prodMk (measurable_pi_apply _))).sub ih).add_const _

/-- The difference of the two shots. -/
noncomputable def GapStmt_D (h h' : ℤ → ℤ) (j : ℤ) (x : ℤ → ℤ → Bool) (i : ℕ) : ℤ :=
  GapStmt_d h h' (j + 1) x i - GapStmt_d h h' j x i

theorem GapStmt_D_meas (h h' : ℤ → ℤ) (j : ℤ) (i : ℕ) :
    Measurable fun x => GapStmt_D h h' j x i :=
  (GapStmt_d_meas h h' (j + 1) i).sub (GapStmt_d_meas h h' j i)

theorem GapStmt_D_succ (h h' : ℤ → ℤ) (j : ℤ) (x : ℤ → ℤ → Bool) (i m : ℕ)
    (hg : GapStmt_Good (x (i + 1))) (hm : GapStmt_D h h' j x i = m) :
    GapStmt_D h h' j x (i + 1)
      = 1 + ∑ k : Fin m, (GapStmt_gap (x (i + 1)) (GapStmt_d h h' j x i + (k : ℕ)) : ℤ) := by
  have h1 : GapStmt_d h h' (j + 1) x i = GapStmt_d h h' j x i + m := by
    unfold GapStmt_D at hm; omega
  have h2 : fluxAt h h' 0 (j + 1) (i + 1) = fluxAt h h' 0 j (i + 1) + 1 := by
    unfold fluxAt; ring
  unfold GapStmt_D
  simp only [GapStmt_d]
  rw [h1, h2, GapStmt_leftIdx_add hg]
  ring

theorem GapStmt_indep (i : ℕ) (h h' : ℤ → ℤ) (j : ℤ) :
    IndepFun (fun x => (GapStmt_d h h' j x i, (GapStmt_D h h' j x i).toNat))
      (fun x : ℤ → ℤ → Bool => x (i + 1)) GapStmt_rows := by
  classical
  have hI : iIndepFun (fun (s : ℤ) (x : ℤ → ℤ → Bool) => x s) GapStmt_rows := by
    unfold GapStmt_rows
    exact iIndepFun_infinitePi (P := fun _ : ℤ => GapStmt_row) (X := fun _ e => e)
      (fun _ => measurable_id)
  set S : Finset ℤ := Finset.Ioc 0 (i : ℤ) with hS
  set T : Finset ℤ := {(i : ℤ) + 1} with hT
  have hST : Disjoint S T := by
    rw [hT, Finset.disjoint_singleton_right, hS, Finset.mem_Ioc]
    omega
  have h2 := hI.indepFun_finset S T hST (fun s => measurable_pi_apply s)
  set ext : (S → ℤ → Bool) → ℤ → ℤ → Bool :=
    fun v s => if hs : s ∈ S then v ⟨s, hs⟩ else fun _ => false with hext
  have hextm : Measurable ext := by
    refine measurable_pi_iff.2 fun s => ?_
    by_cases hs : s ∈ S
    · simp only [hext, dite_eq_left hs]; exact measurable_pi_apply _
    · simp only [hext, dite_eq_right hs]; exact measurable_const
  have hagree : ∀ (x : ℤ → ℤ → Bool) (l : ℤ),
      GapStmt_d h h' l (ext fun s : S => x s) i = GapStmt_d h h' l x i := by
    intro x l
    refine GapStmt_d_congr h h' l _ _ i fun s h1 h2 => ?_
    have hs : s ∈ S := by rw [hS, Finset.mem_Ioc]; exact ⟨h1, h2⟩
    simp only [hext, dite_eq_left hs]
  set φ : (S → ℤ → Bool) → ℤ × ℕ :=
    fun v => (GapStmt_d h h' j (ext v) i, (GapStmt_D h h' j (ext v) i).toNat) with hφ
  have hφm : Measurable φ :=
    ((GapStmt_d_meas h h' j i).comp hextm).prodMk
      ((measurable_of_countable Int.toNat).comp ((GapStmt_D_meas h h' j i).comp hextm))
  have hψm : Measurable fun v : T → ℤ → Bool =>
      v ⟨(i : ℤ) + 1, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
  have h3 := h2.comp hφm hψm
  have e1 : (φ ∘ fun x (s : S) => x s)
      = fun x => (GapStmt_d h h' j x i, (GapStmt_D h h' j x i).toNat) := by
    funext x
    simp only [hφ, Function.comp, GapStmt_D, hagree]
  rw [e1] at h3
  exact h3

/-- The tail of the difference: geometric on `{1, 2, ...}` of mean `i + 1`. -/
theorem GapStmt_tail (h h' : ℤ → ℤ) (j : ℤ) (hae : ∀ᵐ e ∂GapStmt_row, GapStmt_Good e) (i : ℕ) :
    (∀ᵐ x ∂GapStmt_rows, 0 < GapStmt_D h h' j x i) ∧
      ∀ s : ℕ, GapStmt_rows.real {x | (s : ℤ) < GapStmt_D h h' j x i}
        = ((i : ℝ) / (i + 1)) ^ s := by
  have hrows : ∀ᵐ x ∂GapStmt_rows, ∀ s : ℤ, GapStmt_Good (x s) := by
    rw [ae_all_iff]
    intro s
    refine ae_of_ae_map (f := fun x : ℤ → ℤ → Bool => x s)
      (measurable_pi_apply s).aemeasurable ?_
    rw [GapStmt_rows_eval]
    exact hae
  induction i with
  | zero =>
    have h1 : ∀ x, GapStmt_D h h' j x 0 = 1 := fun x => by
      simp [GapStmt_D, GapStmt_d]
    refine ⟨ae_of_all _ fun x => by rw [h1]; norm_num, fun s => ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [h1]
    · have : {x : ℤ → ℤ → Bool | (s : ℤ) < GapStmt_D h h' j x 0} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => ?_
        rw [Set.mem_ofPred_eq, h1] at hx
        omega
      simp [this, zero_pow hs.ne']
  | succ i ih =>
    obtain ⟨hpos, htail⟩ := ih
    have hsucc : ∀ᵐ x ∂GapStmt_rows, GapStmt_D h h' j x (i + 1)
        = 1 + ∑ k : Fin (GapStmt_D h h' j x i).toNat,
          (GapStmt_gap (x (i + 1)) (GapStmt_d h h' j x i + (k : ℕ)) : ℤ) := by
      filter_upwards [hrows, hpos] with x hx hp
      exact GapStmt_D_succ h h' j x i _ (hx _) (by omega)
    have hpos' : ∀ᵐ x ∂GapStmt_rows, 0 < GapStmt_D h h' j x (i + 1) := by
      filter_upwards [hsucc] with x hx
      rw [hx]
      have : (0 : ℤ) ≤ ∑ k : Fin (GapStmt_D h h' j x i).toNat,
          (GapStmt_gap (x (i + 1)) (GapStmt_d h h' j x i + (k : ℕ)) : ℤ) :=
        Finset.sum_nonneg fun k _ => Int.natCast_nonneg _
      omega
    refine ⟨hpos', fun s => ?_⟩
    set Z : (ℤ → ℤ → Bool) → ℤ × ℕ :=
      fun x => (GapStmt_d h h' j x i, (GapStmt_D h h' j x i).toNat) with hZ
    set X : (ℤ → ℤ → Bool) → ℤ → Bool := fun x => x (i + 1) with hX
    have hZm : Measurable Z :=
      (GapStmt_d_meas h h' j i).prodMk
        ((measurable_of_countable Int.toNat).comp (GapStmt_D_meas h h' j i))
    have hXm : Measurable X := measurable_pi_apply _
    set B : Set ((ℤ × ℕ) × (ℤ → Bool)) :=
      {p | s ≤ ∑ k : Fin p.1.2, GapStmt_gap p.2 (p.1.1 + (k : ℕ))} with hB
    have hBm : MeasurableSet B := by
      have hf : Measurable fun p : (ℤ × ℕ) × (ℤ → Bool) =>
          ∑ k : Fin p.1.2, GapStmt_gap p.2 (p.1.1 + (k : ℕ)) :=
        measurable_from_prod_countable_right fun z => by
          change Measurable fun y : ℤ → Bool => ∑ k : Fin z.2, GapStmt_gap y (z.1 + (k : ℕ))
          exact Finset.measurable_fun_sum Finset.univ fun k _ => GapStmt_meas_gap _
      exact hf (measurableSet_Ici (a := s))
    have h1 : GapStmt_rows {x | (s : ℤ) < GapStmt_D h h' j x (i + 1)}
        = GapStmt_rows ((fun x => (Z x, X x)) ⁻¹' B) := by
      refine measure_congr ?_
      filter_upwards [hsucc] with x hx
      refine propext ?_
      change (s : ℤ) < GapStmt_D h h' j x (i + 1) ↔
        s ≤ ∑ k : Fin (GapStmt_D h h' j x i).toNat,
          GapStmt_gap (x (i + 1)) (GapStmt_d h h' j x i + (k : ℕ))
      rw [hx, ← Nat.cast_sum]
      omega
    have h2 : GapStmt_rows ((fun x => (Z x, X x)) ⁻¹' B)
        = ∫⁻ x, GapStmt_T (GapStmt_D h h' j x i).toNat s ∂GapStmt_rows := by
      have hind := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hXm.aemeasurable).1
        (GapStmt_indep i h h' j)
      rw [← Measure.map_apply (hZm.prodMk hXm) hBm, hind]
      have hXlaw : GapStmt_rows.map X = GapStmt_row := GapStmt_rows_eval _
      rw [hXlaw, Measure.prod_apply hBm,
        lintegral_map (measurable_measure_prodMk_left hBm) hZm]
      refine lintegral_congr fun x => ?_
      set z := Z x with hz
      have hgm : Measurable fun e (k : Fin z.2) => GapStmt_gap e (z.1 + (k : ℕ)) :=
        measurable_pi_iff.2 fun k => GapStmt_meas_gap _
      have hsm : MeasurableSet {g : Fin z.2 → ℕ | s ≤ ∑ k, g k} :=
        (Set.to_countable _).measurableSet
      have := Measure.map_apply (μ := GapStmt_row) hgm hsm
      rw [GapStmt_row_gaps hae] at this
      exact this.symm
    have hN : Measurable fun x => (GapStmt_D h h' j x i).toNat :=
      (measurable_of_countable Int.toNat).comp (GapStmt_D_meas h h' j i)
    set ν : Measure ℕ := GapStmt_rows.map fun x => (GapStmt_D h h' j x i).toNat with hν
    have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
    have h3 : ∫⁻ x, GapStmt_T (GapStmt_D h h' j x i).toNat s ∂GapStmt_rows
        = ∑' m, GapStmt_T m s * ν {m} := by
      rw [← lintegral_countable' (μ := ν) fun m => GapStmt_T m s, hν,
        lintegral_map (measurable_of_countable _) hN]
    set r : ℝ := (i : ℝ) / (i + 1) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      rw [hr, div_lt_one (by positivity)]
      linarith
    have hν0 : ν {0} = 0 := by
      rw [hν, Measure.map_apply hN (measurableSet_singleton _), measure_eq_zero_iff_ae_notMem]
      filter_upwards [hpos] with x hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    have hνm : ∀ m : ℕ, (ν {m + 1}).toReal = (1 - r) * r ^ m := by
      intro m
      have hm : ∀ a : ℕ, MeasurableSet {x | (a : ℤ) < GapStmt_D h h' j x i} := fun a =>
        GapStmt_D_meas h h' j i (measurableSet_Ioi (a := (a : ℤ)))
      have hpre : (fun x => (GapStmt_D h h' j x i).toNat) ⁻¹' {m + 1}
          = {x | (m : ℤ) < GapStmt_D h h' j x i}
            \ {x | ((m + 1 : ℕ) : ℤ) < GapStmt_D h h' j x i} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        push_cast
        omega
      have hsub : {x | ((m + 1 : ℕ) : ℤ) < GapStmt_D h h' j x i}
          ⊆ {x | (m : ℤ) < GapStmt_D h h' j x i} := fun x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        push_cast at hx
        omega
      change ν.real {m + 1} = _
      rw [hν, map_measureReal_apply hN (measurableSet_singleton _), hpre,
        measureReal_sdiff hsub (hm _), htail, htail, pow_succ]
      ring
    have h4 : (∑' m, GapStmt_T m s * ν {m}).toReal
        = ∑' m : ℕ, (1 - r) * r ^ m * (GapStmt_T (m + 1) s).toReal := by
      rw [tsum_eq_zero_add' ENNReal.summable, hν0, mul_zero, zero_add,
        ENNReal.tsum_toReal_eq]
      · refine tsum_congr fun m => ?_
        rw [ENNReal.toReal_mul, hνm, mul_comm]
      · intro m
        exact ENNReal.mul_ne_top ((GapStmt_T_le _ _).trans_lt ENNReal.one_lt_top).ne
          (measure_ne_top _ _)
    rw [measureReal_def, h1, h2, h3, h4, GapStmt_mix r hr0 hr1]
    congr 1
    have h5 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h6 : 2 - r = ((i : ℝ) + 2) / (i + 1) := by
      rw [hr]; field_simp; ring
    rw [h6, one_div_div]
    push_cast
    ring

theorem GapStmt_holds (𝓜 : Set Model) : GapStmt 𝓜 := by
  intro hgood lam hlam n j h h'
  have hae := GapStmt_row_good 𝓜 hgood lam hlam
  obtain ⟨hpos, htail⟩ := GapStmt_tail h h' j hae n
  have e : ∀ ω : LineEnv, shootEnd n (j + 1) h h' ω - shootEnd n j h h' ω
      = GapStmt_D h h' j ω.1 n := by
    intro ω
    simp only [shootEnd, GapStmt_d_eq, GapStmt_D]
  simp only [e]
  refine ⟨?_, fun s => ?_⟩
  · rw [← GapStmt_lawLeft_fst lam] at hpos
    exact ae_of_ae_map measurable_fst.aemeasurable hpos
  · have hm : MeasurableSet {x | (s : ℤ) < GapStmt_D h h' j x n} :=
      GapStmt_D_meas h h' j n (measurableSet_Ioi (a := (s : ℤ)))
    have h1 : lawLeft lam {ω | (s : ℤ) < GapStmt_D h h' j ω.1 n}
        = GapStmt_rows {x | (s : ℤ) < GapStmt_D h h' j x n} := by
      rw [← GapStmt_lawLeft_fst lam, Measure.map_apply measurable_fst hm]
      rfl
    rw [h1, ← htail, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end ArwHyper
