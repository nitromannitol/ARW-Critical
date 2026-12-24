/- The exponential bound for the counted jumps of a trial with `L` processed vertices. Line 165. -/
import LongRange.Seed.OpenFlags

open MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped ENNReal

namespace ArwLongrange.StageB.Open

variable {d : ℕ} (ν : Measure (BoxMark d)) [IsProbabilityMeasure ν] (l : ℝ)

/-- The factor of one child: `e^l` if it is kept, `e^(-1)` if its jump is counted. -/
noncomputable def score (m : BoxMark d) : ℝ≥0∞ :=
  if m.2.2.1 = 0 then ENNReal.ofReal (Real.exp l)
  else if m.2.2.1 = 1 then ENNReal.ofReal (Real.exp (-1)) else 1

/-- `exp (l * vertices - counted jumps)`. -/
noncomputable def weight (s : Exploration d × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * ((s.1.1.length + s.1.2.length : ℕ) : ℝ) - s.2))

noncomputable def factor (ω : List (Fin 2) → BoxMark d) (s : Exploration d × ℕ) : ℝ≥0∞ :=
  match s.1.2 with
  | [] => 1
  | (w, x) :: _ => ((children w (number ω s.1.1 w x)).map fun a => score l (ω a)).prod

lemma prod_score (ω : List (Fin 2) → BoxMark d) (L : List (List (Fin 2))) :
    (L.map fun a => score l (ω a)).prod = ENNReal.ofReal (Real.exp
      (l * ((L.filter fun a => decide ((ω a).2.2.1 = 0)).length : ℝ)
        - ((L.filter fun a => decide ((ω a).2.2.1 = 1)).length : ℝ))) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, score]
    by_cases h0 : (ω a).2.2.1 = 0
    · have h1 : (ω a).2.2.1 ≠ 1 := by rw [h0]; decide
      rw [ite_eq_left h0, List.filter_cons_of_pos (by simpa using h0),
        List.filter_cons_of_neg (by simpa using h1), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, List.length_cons]
      congr 2
      push_cast
      ring
    · by_cases h1 : (ω a).2.2.1 = 1
      · rw [ite_eq_right h0, ite_eq_left h1, List.filter_cons_of_neg (by simpa using h0),
          List.filter_cons_of_pos (by simpa using h1), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, List.length_cons]
        congr 2
        push_cast
        ring
      · rw [ite_eq_right h0, ite_eq_right h1, one_mul, List.filter_cons_of_neg (by simpa using h0),
          List.filter_cons_of_neg (by simpa using h1)]

lemma weight_step (ω : List (Fin 2) → BoxMark d) (s : Exploration d × ℕ) :
    weight l (boxStep ω s) = weight l s * factor l ω s := by
  obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩ := s
  · exact (mul_one _).symm
  rw [boxStep_cons]
  simp only [factor]
  rw [prod_score, weight, weight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [List.length_cons, List.length_append, List.length_map]
  push_cast
  ring

lemma lintegral_prod_score (L : List (List (Fin 2))) (hL : L.Nodup) :
    ∫⁻ ω, (L.map fun a => score l (ω a)).prod ∂Measure.infinitePi (fun _ : List (Fin 2) => ν)
      = (∫⁻ m, score l m ∂ν) ^ L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
    simp only [List.map_cons, List.prod_cons]
    have key := lintegral_coords_mul ν {a} L.toFinset
      (Finset.disjoint_singleton_left.2 (by simpa using ha))
      (fun ω => score l (ω a)) (fun ω => (L.map fun b => score l (ω b)).prod)
      (fun ω ω' h => by rw [h a (Finset.mem_singleton_self a)])
      (fun ω ω' h => by
        rw [List.map_congr_left fun b hb => by rw [h b (List.mem_toFinset.2 hb)]])
    rw [key, ih hL, List.length_cons, pow_succ']
    exact congrArg (· * _) ((measurePreserving_eval_infinitePi (fun _ : List (Fin 2) => ν)
      a).lintegral_comp (Measurable.of_discrete (f := score l)))

lemma measurableSet_state (n : ℕ) (s : Exploration d × ℕ) :
    MeasurableSet {ω : List (Fin 2) → BoxMark d | state ω n = s} := by
  classical
  have h : Measurable fun ω : List (Fin 2) → BoxMark d => decide (state ω n = s) := by
    refine measurable_of_coords (seen s.1.1) _ fun ω ω' hω => decide_eq_decide.2 ⟨fun e => ?_,
      fun e => ?_⟩
    · rw [state_congr ω ω' n (by rw [e]; exact hω), e]
    · rw [state_congr ω' ω n (by rw [e]; exact fun a ha => (hω a ha).symm), e]
  have := h (measurableSet_singleton true)
  simpa [Set.preimage] using this

/-- The children of the next vertex are fresh, whatever happened before. -/
lemma lintegral_factor (h1 : ∫⁻ m, score l m ∂ν ≤ 1) (n : ℕ) (s : Exploration d × ℕ) :
    ∫⁻ ω, {ω | state ω n = s}.indicator (factor l · s) ω
        ∂Measure.infinitePi (fun _ : List (Fin 2) => ν)
      ≤ Measure.infinitePi (fun _ : List (Fin 2) => ν) {ω | state ω n = s} := by
  classical
  set μ := Measure.infinitePi fun _ : List (Fin 2) => ν with hμ
  by_cases hs : ∃ ω₀ : List (Fin 2) → BoxMark d, state ω₀ n = s
  swap
  · have e : {ω : List (Fin 2) → BoxMark d | state ω n = s} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => hs ⟨ω, h⟩
    simp [e]
  obtain ⟨ω₀, h₀⟩ := hs; have hg : Good s.1 := h₀ ▸ good_state ω₀ n
  obtain ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩ := s
  · exact (lintegral_indicator_one (measurableSet_state _ _)).le
  set s : Exploration d × ℕ := ((done, (w, x) :: rest), c) with hsdef
  have hwseen : w ∈ seen done := mem_seen.2 (hg.2 w (by simp [hsdef]))
  set E : ℕ → Set (List (Fin 2) → BoxMark d) :=
    fun j => {ω | state ω n = s ∧ number ω done w x = j} with hE
  have hEdep : ∀ j, ∀ ω ω' : List (Fin 2) → BoxMark d, (∀ a ∈ seen done, ω a = ω' a) →
      (ω ∈ E j → ω' ∈ E j) := fun j ω ω' h ⟨e, en⟩ => by
    refine ⟨by rw [state_congr ω ω' n (by rw [e]; exact h), e], ?_⟩
    rw [← en]
    simp only [number, h w hwseen]
  have hEm : ∀ j, MeasurableSet (E j) := fun j => by
    have hn : Measurable fun ω : List (Fin 2) → BoxMark d => number ω done w x :=
      measurable_of_coords {w} _ fun ω ω' h => by
        simp only [number, h w (Finset.mem_singleton_self w)]
    exact (measurableSet_state n s).inter (hn (measurableSet_singleton j))
  set P : ℕ → (List (Fin 2) → BoxMark d) → ℝ≥0∞ :=
    fun j ω => ((children w j).map fun a => score l (ω a)).prod with hP
  have hPdep : ∀ j, ∀ ω ω' : List (Fin 2) → BoxMark d, (∀ a ∈ (children w j).toFinset, ω a = ω' a) →
      P j ω = P j ω' := fun j ω ω' h => by
    simp only [hP]
    rw [List.map_congr_left fun a ha => by rw [h a (List.mem_toFinset.2 ha)]]
  have hPm : ∀ j, Measurable (P j) := fun j => measurable_of_coords _ _ (hPdep j)
  have hsplit : (fun ω => {ω | state ω n = s}.indicator (factor l · s) ω)
      = fun ω => ∑ j ∈ Finset.range 3, (E j).indicator 1 ω * P j ω := by
    funext ω
    by_cases h : state ω n = s
    · have hnum : number ω done w x ∈ Finset.range 3 :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (number_le _ _ _ _))
      rw [Set.indicator_of_mem (show ω ∈ {ω | state ω n = s} from h),
        Finset.sum_eq_single_of_mem _ hnum]
      · rw [Set.indicator_of_mem (show ω ∈ E (number ω done w x) from ⟨h, rfl⟩), Pi.one_apply,
          one_mul]
        rfl
      · intro j _ hj
        rw [Set.indicator_of_notMem (show ω ∉ E j from fun e => hj e.2.symm), zero_mul]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | state ω n = s} from h)]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [Set.indicator_of_notMem (show ω ∉ E j from fun e => h e.1), zero_mul]
  have hterm : ∀ j ∈ Finset.range 3, ∫⁻ ω, (E j).indicator 1 ω * P j ω ∂μ ≤ μ (E j) := by
    intro j hj
    have hj2 : j ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    have hdis : Disjoint (seen done) (children w j).toFinset :=
      Finset.disjoint_right.2 fun a ha => by
        obtain ⟨i, rfl⟩ := mem_children (List.mem_toFinset.1 ha)
        exact (child_fresh hg i).1
    have key := lintegral_coords_mul ν (seen done) (children w j).toFinset hdis
      ((E j).indicator 1) (P j) (fun ω ω' h => by
        simp only [Set.indicator_apply]
        exact if_congr ⟨hEdep j ω ω' h, hEdep j ω' ω fun a ha => (h a ha).symm⟩ rfl rfl)
      (hPdep j)
    rw [key, lintegral_indicator_one (hEm j), hP,
      lintegral_prod_score ν l _ (children_nodup hj2)]
    exact mul_le_of_le_one_right' (pow_le_one₀ zero_le h1)
  rw [hsplit]
  refine (lintegral_finsetSum _ fun j _ =>
    (measurable_one.indicator (hEm j)).mul (hPm j)).trans_le ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [← measure_biUnion_finset (fun i _ j _ hij => Set.disjoint_left.2 fun ω hi hj =>
    hij (hi.2.symm.trans hj.2)) fun j _ => hEm j]
  congr 1
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  exact ⟨fun ⟨_, _, e⟩ => e.1,
    fun e => ⟨_, Nat.lt_succ_of_le (number_le ω done w x), e, rfl⟩⟩

lemma lintegral_weight (h1 : ∫⁻ m, score l m ∂ν ≤ 1) (n : ℕ) :
    ∫⁻ ω, weight l (state ω n) ∂Measure.infinitePi (fun _ : List (Fin 2) => ν)
      ≤ ENNReal.ofReal (Real.exp l) := by
  set μ := Measure.infinitePi fun _ : List (Fin 2) => ν with hμ
  induction n with
  | zero => simp [state, weight]
  | succ n ih =>
    refine le_trans ?_ ih
    have split : ∀ (ω : List (Fin 2) → BoxMark d) (g : Exploration d × ℕ → ℝ≥0∞),
        g (state ω n) = ∑' s, {ω | state ω n = s}.indicator (fun _ => g s) ω := fun ω g => by
      rw [tsum_eq_single (state ω n) fun s hs => Set.indicator_of_notMem (fun e => hs e.symm) _]
      exact (Set.indicator_of_mem (show ω ∈ {ω' | state ω' n = state ω n} from rfl)
        fun _ => g (state ω n)).symm
    have e1 : ∀ ω : List (Fin 2) → BoxMark d, weight l (state ω (n + 1))
        = ∑' s, weight l s * {ω | state ω n = s}.indicator (factor l · s) ω := fun ω => by
      rw [state_succ, weight_step, split ω fun s => weight l s * factor l ω s]
      refine tsum_congr fun s => ?_
      by_cases h : state ω n = s <;> simp [h]
    have hfm : ∀ s : Exploration d × ℕ, Measurable fun ω => factor l ω s := by
      rintro ⟨⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩, c⟩
      · exact measurable_const
      refine measurable_of_coords (insert w (children w 2).toFinset) _ fun ω ω' h => ?_
      have hw := h w (Finset.mem_insert_self _ _)
      have hn : number ω done w x = number ω' done w x := by simp only [number, hw]
      simp only [factor, hn]
      refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      rw [h _ (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2
        ⟨i, List.mem_range.2 (lt_of_lt_of_le (List.mem_range.1 hi) (number_le ω' done w x)), rfl⟩)))]
    simp only [e1]
    rw [lintegral_tsum fun s => (((hfm s).indicator (measurableSet_state n s)).const_mul
      _).aemeasurable]
    have e2 : ∫⁻ ω, weight l (state ω n) ∂μ = ∑' s, weight l s * μ {ω | state ω n = s} := by
      simp only [fun ω => split ω (weight l)]
      rw [lintegral_tsum fun s =>
        (measurable_const.indicator (measurableSet_state n s)).aemeasurable]
      exact tsum_congr fun s => lintegral_indicator_const (measurableSet_state n s) _
    rw [e2]
    refine ENNReal.tsum_le_tsum fun s => ?_
    rw [lintegral_const_mul _ ((hfm s).indicator (measurableSet_state n s))]
    exact mul_le_mul_right (lintegral_factor ν l h1 n s) _

/-- **A trial which processes `L` vertices has fewer than `m` counted jumps with probability at most
`exp (m - l (L - 1))`.** -/
lemma few (h1 : ∫⁻ a, score l a ∂ν ≤ 1) (hl : 0 ≤ l) (L m : ℕ) :
    Measure.infinitePi (fun _ : List (Fin 2) => ν)
        {ω | L ≤ (state ω L).1.1.length ∧ (state ω L).2 < m}
      ≤ ENNReal.ofReal (Real.exp (m - l * ((L : ℝ) - 1))) := by
  set μ := Measure.infinitePi fun _ : List (Fin 2) => ν with hμ
  have hw : Measurable fun ω : List (Fin 2) → BoxMark d => weight l (state ω L) := by
    have : (fun ω : List (Fin 2) → BoxMark d => weight l (state ω L))
        = fun ω => ∑' s, {ω | state ω L = s}.indicator (fun _ => weight l s) ω := by
      funext ω
      rw [tsum_eq_single (state ω L) fun s hs => Set.indicator_of_notMem (fun e => hs e.symm) _]
      exact (Set.indicator_of_mem (show ω ∈ {ω' | state ω' L = state ω L} from rfl)
        fun _ => weight l (state ω L)).symm
    rw [this]
    exact Measurable.tsum fun s => measurable_const.indicator (measurableSet_state L s)
  set c := ENNReal.ofReal (Real.exp (l * L - m)) with hc
  have hsub : {ω | L ≤ (state ω L).1.1.length ∧ (state ω L).2 < m}
      ⊆ {ω : List (Fin 2) → BoxMark d | c ≤ weight l (state ω L)} := by
    rintro ω ⟨h2, h3⟩
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (sub_le_sub
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (h2.trans (Nat.le_add_right _ _))) hl)
      (Nat.cast_le.2 h3.le)))
  have key : c * μ {ω | L ≤ (state ω L).1.1.length ∧ (state ω L).2 < m}
      ≤ ENNReal.ofReal (Real.exp l) :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      ((mul_meas_ge_le_lintegral₀ hw.aemeasurable c).trans (lintegral_weight ν l h1 L))
  have e : ENNReal.ofReal (Real.exp l) = c * ENNReal.ofReal (Real.exp (m - l * ((L : ℝ) - 1))) := by
    rw [hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  rw [e] at key
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).1 key

end ArwLongrange.StageB.Open
