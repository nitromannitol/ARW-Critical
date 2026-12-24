import HighDimSeeded.UpperTrials

/-!
Proofs of the three statements on the pruning and the losses of one trial from the statements of
`UpperTrials.lean`, with the lemmas they share.
-/

set_option autoImplicit false

namespace ArwHighDim.Seeded

section TrialShared

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

instance instProbMarksLaw (d : ℕ) (lam r p : ℝ) : IsProbabilityMeasure (marksLaw d lam r p) := by
  unfold marksLaw; infer_instance

/-! ## The density is near `s` and the eigenvalue is at least `1` -/

theorem tauOf_tendsto : Tendsto (fun d => tauOf d) atTop (𝓝 0) := by
  have h2 : Tendsto (fun d : ℕ => 2 * (d : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h2

theorem tauOf_pos {d : ℕ} (hd : 0 < d) : 0 < tauOf d := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold tauOf; positivity

theorem near_and_one_le (hP : PerronGoal) (hR : RhRootGoal) (lam : ℝ) (hlam : 0 < lam) (h : ℕ)
    (hh : 4 ≤ h) (k : ℕ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hek : ∀ᶠ d in atTop, tauOf d ^ k ≤ e d ∧ e d ≤ tauOf d) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ d in atTop, |rh d lam h + e d - sOf lam| ≤ ρ ∧
      rh d lam h + e d ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ γ V, PerronData lam h d (rh d lam h + e d) γ V → 1 ≤ γ ∧ γ ≤ 1 + 2 * e d := by
  obtain ⟨hrh, -, hder⟩ := hR lam hlam h hh
  obtain ⟨ρ', d₀, hρ', γp, Vp, hex, huniq, -⟩ := hP lam hlam h hh
  have hr : Tendsto (fun d => rh d lam h + e d) atTop (𝓝 (sOf lam)) := by
    simpa using hrh.add he
  have hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ d in atTop, |rh d lam h + e d - sOf lam| ≤ δ := by
    intro δ hδ
    filter_upwards [hr.eventually (Metric.closedBall_mem_nhds _ hδ)] with d hd
    simpa [Real.dist_eq] using hd
  have hepos : ∀ᶠ d in atTop, 0 < e d := by
    filter_upwards [hek, eventually_gt_atTop 0] with d hd hd0
    exact lt_of_lt_of_le (pow_pos (tauOf_pos hd0) k) hd.1
  have hdata : ∀ᶠ d in atTop, e d ≠ 0 ∧ PerronData lam h d (rh d lam h + e d)
      (γp d (rh d lam h + e d)) (Vp d (rh d lam h + e d)) := by
    filter_upwards [hepos, hnear ρ' hρ', eventually_ge_atTop d₀] with d h1 h2 h3
    exact ⟨h1.ne', hex d h3 _ h2⟩
  have hlim := hder e _ _ he hdata
  have h1 : ∀ᶠ d in atTop, 0 < (γp d (rh d lam h + e d) - 1) / e d :=
    hlim.eventually (lt_mem_nhds one_pos)
  have h2' : ∀ᶠ d in atTop, (γp d (rh d lam h + e d) - 1) / e d < 2 :=
    hlim.eventually (gt_mem_nhds one_lt_two)
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hIcc : ∀ᶠ d in atTop, rh d lam h + e d ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hr.eventually (Icc_mem_nhds hs0 hs1)] with d hd
    exact hd
  filter_upwards [hnear ρ hρ, hnear ρ' hρ', eventually_ge_atTop d₀, h1, hepos, h2', hIcc]
    with d h2 h3 h4 h5 h6 h7 h8
  refine ⟨h2, h8, fun γ V hγ => ?_⟩
  rw [huniq d h4 _ h3 γ V hγ]
  have := (div_pos_iff_of_pos_right h6).1 h5
  have := (div_lt_iff₀ h6).1 h7
  constructor <;> linarith

/-! ## Measurability: the events read finitely many marks -/

theorem gen_mono {j k : ℕ} (hjk : j ≤ k) : gen j ≤ gen k := by
  unfold gen
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right (by omega)

theorem parent_le (k : ℕ) : parent k ≤ k := by unfold parent; omega

theorem iterate_parent_le (m k : ℕ) : parent^[m] k ≤ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (parent_le _) ih

theorem pos_congr {d : ℕ} {ω ω' : Marks d} :
    ∀ k : ℕ, (∀ j ≤ k, ω j = ω' j) → pos ω k = pos ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => simp [pos]
    | k + 1 =>
      have hp : parent (k + 1) < k + 1 := by unfold parent; omega
      rw [pos, pos, hk (k + 1) le_rfl, ih _ hp fun j hj => hk j (le_trans hj hp.le)]

theorem data_congr {d : ℕ} (seed : Bool) (h : ℕ∞) {ω ω' : Marks d} :
    ∀ k : ℕ, (∀ j ≤ k, ω j = ω' j) → data seed h ω k = data seed h ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hprior : (((Finset.range k).attach.filter fun j =>
          (data seed h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
          ⟨Subtype.val, Subtype.val_injective⟩) =
        (((Finset.range k).attach.filter fun j =>
          (data seed h ω' j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω' j.1 = pos ω' k).map
          ⟨Subtype.val, Subtype.val_injective⟩) := by
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      have hj : j.1 < k := Finset.mem_range.1 j.2
      have hjk : ∀ i ≤ j.1, ω i = ω' i := fun i hi => hk i (le_trans hi hj.le)
      rw [ih j.1 hj hjk, pos_congr j.1 hjk, pos_congr k hk]
    have hmax : ∀ (s : Finset ℕ), (∀ j ∈ s, j < k) → ∀ hs : s.Nonempty, ω (s.max' hs) = ω' (s.max' hs) :=
      fun s hs hne => hk _ (hs _ (s.max'_mem hne)).le
    rw [data.eq_1 seed h ω k, data.eq_1 seed h ω' k]
    simp only []
    rw [← hprior]
    refine Prod.ext ?_ ?_
    · dsimp only
      split
      · rfl
      · rename_i hk0
        have hp : parent k < k := by unfold parent; omega
        rw [ih _ hp fun j hj => hk j (le_trans hj hp.le), hk k le_rfl, hk _ hp.le]
    · dsimp only
      split
      · rename_i hne
        rw [hmax _ (fun j hj => ?_) hne]
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hj
        exact Finset.mem_range.1 a.2
      · rw [hk k le_rfl]

theorem alive_congr {d : ℕ} (h : ℕ) {b : ℕ} {ω ω' : Fin b → Marks d} {n : ℕ}
    (H : ∀ i k, gen k ≤ n → ω i k = ω' i k) (i : Fin b) (v : ℕ) (hv : gen v ≤ n) :
    AliveT h ω i v ↔ AliveT h ω' i v := by
  have : data false (h : ℕ∞) (ω i) v = data false (h : ℕ∞) (ω' i) v :=
    data_congr _ _ v fun j hj => H i j (le_trans (gen_mono hj) hv)
  simp only [AliveT, Alive, this]

theorem tpos_congr {d b : ℕ} (x : Fin b → Site d) {ω ω' : Fin b → Marks d} {n : ℕ}
    (H : ∀ i k, gen k ≤ n → ω i k = ω' i k) (i : Fin b) (v : ℕ) (hv : gen v ≤ n) :
    tpos x ω i v = tpos x ω' i v := by
  unfold tpos
  rw [pos_congr v fun j hj => H i j (le_trans (gen_mono hj) hv)]

theorem gen_lt_of_le {k n : ℕ} (hk : gen k ≤ n) : k < 2 ^ (n + 1) := by
  unfold gen at hk
  have h1 := (Nat.log2_lt (n := k + 1) (k := n + 1) (by omega)).1 (by omega)
  omega

/-- An event which reads the marks of the generations up to `n` only is measurable. -/
theorem measurableSet_of_congr {d b n : ℕ} {S : Set (Fin b → Marks d)}
    (H : ∀ ω ω' : Fin b → Marks d, (∀ i k, gen k ≤ n → ω i k = ω' i k) → ω ∈ S → ω' ∈ S) :
    MeasurableSet S := by
  let f : (Fin b → Marks d) → (Fin b × Fin (2 ^ (n + 1)) → Mark d) := fun ω p => ω p.1 p.2.1
  have hf : Measurable f :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1)
  have hS : S = f ⁻¹' (f '' S) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image f S) ?_
    rintro ω ⟨ω', hω', he⟩
    refine H ω' ω (fun i k hk => ?_) hω'
    exact congrFun he (i, ⟨k, gen_lt_of_le hk⟩)
  rw [hS]
  exact hf (Set.to_countable _).measurableSet

/-! ## The number of endpoints and its second moment -/

theorem gen_of_mem_genSet {n k : ℕ} (hk : k ∈ genSet n) : gen k = n := by
  unfold genSet at hk
  rw [Finset.mem_Ico] at hk
  unfold gen
  rw [Nat.log2_eq_log_two]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega

open scoped Classical in
/-- The number of vertices of generation `n` of one tree. -/
noncomputable def aliveN {d : ℕ} (h n : ℕ) (ω : Marks d) : ℕ :=
  ((genSet n).filter fun k => Alive false (h : ℕ∞) ω k).card

/-- The number of vertices of generation `n` of all trees. -/
noncomputable def totalN {d b : ℕ} (h n : ℕ) (ω : Fin b → Marks d) : ℝ :=
  ∑ i, (aliveN h n (ω i) : ℝ)

theorem countE_le_card {d b : ℕ} (n : ℕ) (P : (Fin b → Marks d) → Fin b × ℕ → Prop)
    (ω : Fin b → Marks d) : countE n P ω ≤ b * (genSet n).card := by
  classical
  unfold countE
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp

open scoped Classical in
theorem countE_le_totalN {d b : ℕ} (h n : ℕ) (P : (Fin b → Marks d) → Fin b × ℕ → Prop)
    (ω : Fin b → Marks d) (hP : ∀ z : Fin b × ℕ, P ω z → AliveT h ω z.1 z.2) :
    (countE n P ω : ℝ) ≤ totalN h n ω := by
  have h1 : countE n P ω ≤ ∑ i, aliveN h n (ω i) := by
    unfold countE aliveN
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hz : P ω (i, k)
    · have : Alive false (h : ℕ∞) (ω i) k := hP _ hz
      simp [hz, this]
    · simp [hz]
  unfold totalN
  exact_mod_cast h1

theorem integrable_countE {d b : ℕ} {lam r : ℝ} (n : ℕ)
    (P : (Fin b → Marks d) → Fin b × ℕ → Prop)
    (hP : ∀ z : Fin b × ℕ, z.2 ∈ genSet n → MeasurableSet {ω | P ω z}) :
    Integrable (fun ω => (countE n P ω : ℝ)) (bLaw d b lam r) := by
  classical
  have : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  have hm : Measurable fun ω => (countE n P ω : ℝ) := by
    have he : (fun ω => (countE n P ω : ℝ)) = fun ω =>
        ∑ z ∈ (Finset.univ : Finset (Fin b)) ×ˢ genSet n, if P ω z then (1 : ℝ) else 0 := by
      funext ω
      unfold countE
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [he]
    refine Finset.measurable_sum _ fun z hz => ?_
    exact Measurable.ite (hP z (Finset.mem_product.1 hz).2) measurable_const measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable ((b * (genSet n).card : ℕ) : ℝ)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_natCast]
  exact_mod_cast countE_le_card n P ω

theorem measurableSet_alive {d b : ℕ} (h n : ℕ) (i : Fin b) (k : ℕ) (hk : gen k ≤ n) :
    MeasurableSet {ω : Fin b → Marks d | AliveT h ω i k} :=
  measurableSet_of_congr (n := n) fun _ _ H hω => (alive_congr h H i k hk).1 hω

theorem measurable_aliveN_coord {d b : ℕ} (h n : ℕ) (i : Fin b) :
    Measurable fun ω : Fin b → Marks d => (aliveN h n (ω i) : ℝ) := by
  classical
  have he : (fun ω : Fin b → Marks d => (aliveN h n (ω i) : ℝ)) = fun ω =>
      ∑ k ∈ genSet n, if AliveT h ω i k then (1 : ℝ) else 0 := by
    funext ω
    unfold aliveN AliveT
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [he]
  refine Finset.measurable_sum _ fun k hk => ?_
  exact Measurable.ite (measurableSet_alive h n i k (gen_of_mem_genSet hk).le)
    measurable_const measurable_const

theorem measurable_aliveN {d : ℕ} (h n : ℕ) :
    Measurable fun ω : Marks d => (aliveN h n ω : ℝ) := by
  have hg : Measurable fun (ω : Marks d) (_ : Fin 1) => ω :=
    measurable_pi_iff.2 fun _ => measurable_id
  have h1 := (measurable_aliveN_coord (d := d) (b := 1) h n 0).comp hg
  exact h1

theorem aliveN_le {d : ℕ} (h n : ℕ) (ω : Marks d) : aliveN h n ω ≤ (genSet n).card := by
  classical
  unfold aliveN
  exact Finset.card_filter_le _ _

/-- `E N² ≤ b² C (n+1) γ^(2n)`. -/
theorem second_total (hS : SecondMomentGoal) (lam : ℝ) (hlam : 0 < lam) (h : ℕ) (hh : 4 ≤ h) :
    ∃ (C ρ : ℝ) (d₀ : ℕ), 0 < C ∧ 0 < ρ ∧ ∀ d, d₀ ≤ d → ∀ r, |r - sOf lam| ≤ ρ →
      ∀ γ V, PerronData lam h d r γ V → 1 ≤ γ → ∀ n b : ℕ,
        Integrable (fun ω => totalN (b := b) h n ω ^ 2) (bLaw d b lam r) ∧
        (∫ ω, totalN h n ω ^ 2 ∂bLaw d b lam r) ≤ (b : ℝ) ^ 2 * C * (n + 1) * (γ ^ n) ^ 2 := by
  classical
  obtain ⟨C, ρ, d₀, hρ, H⟩ := hS lam hlam h hh
  refine ⟨max C 1, ρ, d₀, lt_of_lt_of_le one_pos (le_max_right _ _), hρ, ?_⟩
  intro d hd r hr γ V hV hγ n b
  have hμ : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  have hbound : ∀ (ω : Fin b → Marks d), 0 ≤ totalN h n ω ∧
      totalN h n ω ≤ b * (genSet n).card := by
    intro ω
    refine ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
    have : ∑ i : Fin b, (aliveN h n (ω i) : ℝ) ≤ ∑ _i : Fin b, ((genSet n).card : ℝ) :=
      Finset.sum_le_sum fun i _ => by exact_mod_cast aliveN_le h n (ω i)
    simpa [totalN] using this
  have hmeas : Measurable fun ω : Fin b → Marks d => totalN h n ω :=
    Finset.measurable_sum _ fun i _ => measurable_aliveN_coord h n i
  have hint : Integrable (fun ω => totalN (b := b) h n ω ^ 2) (bLaw d b lam r) := by
    refine Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable
      (((b : ℝ) * (genSet n).card) ^ 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hbound ω).1 (hbound ω).2 2
  refine ⟨hint, ?_⟩
  have hone : ∀ i : Fin b,
      Integrable (fun ω : Fin b → Marks d => (aliveN h n (ω i) : ℝ) ^ 2) (bLaw d b lam r) ∧
      (∫ ω : Fin b → Marks d, (aliveN h n (ω i) : ℝ) ^ 2 ∂bLaw d b lam r)
        ≤ max C 1 * (n + 1) * (γ ^ n) ^ 2 := by
    intro i
    have hi : Integrable (fun ω : Fin b → Marks d => (aliveN h n (ω i) : ℝ) ^ 2)
        (bLaw d b lam r) := by
      refine Integrable.of_bound
        ((measurable_aliveN_coord h n i).pow_const 2).aestronglyMeasurable
        (((genSet n).card : ℝ) ^ 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast aliveN_le h n (ω i)) 2
    refine ⟨hi, ?_⟩
    have hmp : MeasurePreserving (fun ω : Fin b → Marks d => ω i) (bLaw d b lam r)
        (marksLaw d lam r 1) := by
      have : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
      unfold bLaw
      exact measurePreserving_eval (μ := fun _ : Fin b => marksLaw d lam r 1) i
    have hf : Measurable fun ω : Marks d => ((aliveN h n ω : ℝ≥0∞)) ^ 2 := by
      have hm2 : Measurable fun ω : Marks d => (aliveN h n ω : ℝ) := measurable_aliveN h n
      have he : (fun ω : Marks d => ((aliveN h n ω : ℝ≥0∞)) ^ 2)
          = fun ω => ENNReal.ofReal ((aliveN h n ω : ℝ)) ^ 2 := by
        funext ω; rw [ENNReal.ofReal_natCast]
      rw [he]
      exact (ENNReal.measurable_ofReal.comp hm2).pow_const 2
    have hl : (∫⁻ ω : Fin b → Marks d, ((aliveN h n (ω i) : ℝ≥0∞)) ^ 2 ∂bLaw d b lam r)
        ≤ ENNReal.ofReal (C * (n + 1) * γ ^ (2 * n)) := by
      rw [hmp.lintegral_comp hf]
      exact H d hd r hr γ V hV hγ n
    have hn : (0 : ℝ) ≤ max C 1 * (n + 1) * (γ ^ n) ^ 2 := by
      have : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
      positivity
    have hl' : (∫⁻ ω : Fin b → Marks d, ENNReal.ofReal ((aliveN h n (ω i) : ℝ) ^ 2)
        ∂bLaw d b lam r) ≤ ENNReal.ofReal (max C 1 * (n + 1) * (γ ^ n) ^ 2) := by
      have he : (fun ω : Fin b → Marks d => ENNReal.ofReal ((aliveN h n (ω i) : ℝ) ^ 2))
          = fun ω => ((aliveN h n (ω i) : ℝ≥0∞)) ^ 2 := by
        funext ω; rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [he]
      refine le_trans hl (ENNReal.ofReal_le_ofReal ?_)
      rw [← pow_mul, mul_comm n 2]
      have hγ0 : (0 : ℝ) ≤ γ ^ (2 * n) := pow_nonneg (le_trans zero_le_one hγ) _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hγ0
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hn hl'
  have hcs : ∀ ω : Fin b → Marks d,
      totalN h n ω ^ 2 ≤ (b : ℝ) * ∑ i, (aliveN h n (ω i) : ℝ) ^ 2 := by
    intro ω
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin b)))
      (f := fun i => (aliveN h n (ω i) : ℝ))
    simpa [totalN] using this
  have hsum : Integrable (fun ω : Fin b → Marks d => ∑ i, (aliveN h n (ω i) : ℝ) ^ 2)
      (bLaw d b lam r) := integrable_finsetSum _ fun i _ => (hone i).1
  calc (∫ ω, totalN h n ω ^ 2 ∂bLaw d b lam r)
      ≤ ∫ ω : Fin b → Marks d, (b : ℝ) * ∑ i, (aliveN h n (ω i) : ℝ) ^ 2 ∂bLaw d b lam r :=
        integral_mono hint (hsum.const_mul _) hcs
    _ = (b : ℝ) * ∑ i : Fin b, ∫ ω : Fin b → Marks d, (aliveN h n (ω i) : ℝ) ^ 2
          ∂bLaw d b lam r := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => (hone i).1]
    _ ≤ (b : ℝ) * ∑ _i : Fin b, max C 1 * (n + 1) * (γ ^ n) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hone i).2) (Nat.cast_nonneg _)
    _ = (b : ℝ) ^ 2 * max C 1 * (n + 1) * (γ ^ n) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The loss on a rare event, by the second moment (Cauchy-Schwarz in the form
`2 N 1_S ≤ t N² + 1_S / t`). -/
theorem rare_part {d b : ℕ} {lam r : ℝ} (h n : ℕ) (S : Set (Fin b → Marks d))
    (hS : MeasurableSet S) (t : ℝ) (ht : 0 < t)
    (hint : Integrable (fun ω => totalN (b := b) h n ω ^ 2) (bLaw d b lam r)) :
    Integrable (fun ω => S.indicator (totalN h n) ω) (bLaw d b lam r) ∧
    (∫ ω, S.indicator (totalN h n) ω ∂bLaw d b lam r)
      ≤ t / 2 * (∫ ω, totalN h n ω ^ 2 ∂bLaw d b lam r) + (bLaw d b lam r).real S / (2 * t) := by
  have : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  have hmeas : Measurable fun ω : Fin b → Marks d => totalN h n ω :=
    Finset.measurable_sum _ fun i _ => measurable_aliveN_coord h n i
  have h1 : Integrable (fun ω => t / 2 * totalN (b := b) h n ω ^ 2) (bLaw d b lam r) :=
    hint.const_mul _
  have h2 : Integrable (fun ω => S.indicator (fun _ => 1 / (2 * t)) ω) (bLaw d b lam r) :=
    (integrable_const _).indicator hS
  have hle : ∀ ω, S.indicator (totalN h n) ω
      ≤ t / 2 * totalN h n ω ^ 2 + S.indicator (fun _ => 1 / (2 * t)) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      have key : 0 ≤ (t * totalN h n ω - 1) ^ 2 / (2 * t) := by positivity
      have e : (t * totalN h n ω - 1) ^ 2 / (2 * t)
          = t / 2 * totalN h n ω ^ 2 + 1 / (2 * t) - totalN h n ω := by
        field_simp
        ring
      linarith
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, add_zero]
      positivity
  have hn0 : ∀ ω : Fin b → Marks d, 0 ≤ totalN h n ω := fun ω =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hi : Integrable (fun ω => S.indicator (totalN h n) ω) (bLaw d b lam r) := by
    refine Integrable.mono' (h1.add h2) (hmeas.indicator hS).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun ω _ => hn0 ω) ω)]
    exact hle ω
  refine ⟨hi, ?_⟩
  refine le_trans (integral_mono hi (h1.add h2) hle) (le_of_eq ?_)
  rw [integral_add' h1 h2, integral_const_mul, integral_indicator_const _ hS, smul_eq_mul]
  ring

/-- With `P(S) ≤ τ^(k+1)` and `n ≤ K τ^(-k)` the rare part is below `η b γ^n`. -/
theorem rare_small {d b : ℕ} {lam r : ℝ} (h n k : ℕ) (S : Set (Fin b → Marks d))
    (hS : MeasurableSet S) (C η γ K : ℝ) (hC : 0 < C) (hη : 0 < η) (hγ : 1 ≤ γ) (hK : 1 ≤ K)
    (hb : 0 < b) (hd : 0 < d)
    (hint : Integrable (fun ω => totalN (b := b) h n ω ^ 2) (bLaw d b lam r))
    (h2 : (∫ ω, totalN h n ω ^ 2 ∂bLaw d b lam r) ≤ (b : ℝ) ^ 2 * C * (n + 1) * (γ ^ n) ^ 2)
    (hP : (bLaw d b lam r).real S ≤ tauOf d ^ (k + 1))
    (hn : (n : ℝ) * tauOf d ^ k ≤ K) (hsmall : tauOf d ≤ η ^ 2 / (2 * C * K)) :
    Integrable (fun ω => S.indicator (totalN h n) ω) (bLaw d b lam r) ∧
    (∫ ω, S.indicator (totalN h n) ω ∂bLaw d b lam r) ≤ η * b * γ ^ n := by
  have hΓ : 0 < γ ^ n := pow_pos (lt_of_lt_of_le one_pos hγ) n
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hτ : 0 < tauOf d := tauOf_pos hd
  have hτ1 : tauOf d ≤ 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    unfold tauOf
    rw [div_le_one (by positivity)]
    linarith
  set t : ℝ := η / (b * C * (n + 1) * γ ^ n) with ht_def
  have ht : 0 < t := by positivity
  obtain ⟨hi, hle⟩ := rare_part h n S hS t ht hint
  refine ⟨hi, le_trans hle ?_⟩
  have hA : t / 2 * (∫ ω, totalN h n ω ^ 2 ∂bLaw d b lam r) ≤ η * b * γ ^ n / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq ?_)
    rw [ht_def]
    field_simp
  have hPn : (bLaw d b lam r).real S * (n + 1) ≤ 2 * K * tauOf d := by
    refine le_trans (mul_le_mul_of_nonneg_right hP hn1.le) ?_
    have hk1 : tauOf d ^ k ≤ 1 := pow_le_one₀ hτ.le hτ1
    have : tauOf d ^ k * (n + 1) ≤ 2 * K := by
      have : tauOf d ^ k * (n + 1) = n * tauOf d ^ k + tauOf d ^ k := by ring
      rw [this]; linarith
    calc tauOf d ^ (k + 1) * (n + 1) = tauOf d * (tauOf d ^ k * (n + 1)) := by ring
      _ ≤ tauOf d * (2 * K) := mul_le_mul_of_nonneg_left this hτ.le
      _ = 2 * K * tauOf d := by ring
  have hPn' : (bLaw d b lam r).real S * (n + 1) * C ≤ η ^ 2 := by
    have h3 : 2 * K * tauOf d * C ≤ η ^ 2 := by
      have hpos : 0 < 2 * C * K := by
        have : 0 < K := lt_of_lt_of_le one_pos hK
        positivity
      have := (le_div_iff₀ hpos).1 hsmall
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right hPn hC.le) h3
  have hB : (bLaw d b lam r).real S / (2 * t) ≤ η * b * γ ^ n / 2 := by
    have : (bLaw d b lam r).real S / (2 * t)
        = ((bLaw d b lam r).real S * (n + 1) * C) * (b * γ ^ n) / (2 * η) := by
      rw [ht_def]
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right hPn' (mul_nonneg hbR.le hΓ.le)
    refine le_trans h4 (le_of_eq ?_)
    ring
  linarith

/-! ## The common assembly -/

theorem measurableSet_of_congr1 {d n : ℕ} {S : Set (Marks d)}
    (H : ∀ ω ω' : Marks d, (∀ k, gen k ≤ n → ω k = ω' k) → ω ∈ S → ω' ∈ S) : MeasurableSet S := by
  have h1 : MeasurableSet ((fun ω : Fin 1 → Marks d => ω 0) ⁻¹' S) :=
    measurableSet_of_congr (b := 1) (n := n) fun ω ω' he hω => H (ω 0) (ω' 0) (he 0) hω
  have h2 := (Measurable.of_eval (f := fun (ω : Marks d) (_ : Fin 1) => ω)
    fun _ => measurable_id) h1
  exact h2

/-! ## Every step has length at most one, almost surely -/

theorem ae_step_unit (d : ℕ) : ∀ᵐ y : Site d ∂stepLaw d, ∑ c, (y c).natAbs ≤ 1 := by
  unfold stepLaw
  split
  · refine Measure.ae_smul_measure ?_ _
    rw [← Measure.sum_fintype, Measure.ae_sum_iff]
    intro e
    rw [ae_dirac_eq]
    simp only [Filter.eventually_pure]
    unfold nbr
    rw [Finset.sum_eq_single e.1]
    · simp only [Function.update_self, Pi.zero_apply, zero_add]
      split <;> simp
    · intro c _ hc
      simp [Function.update_of_ne hc]
    · simp
  · rw [ae_dirac_eq]
    simp

theorem ae_unitSteps (d : ℕ) (lam r p : ℝ) : ∀ᵐ ω ∂marksLaw d lam r p, UnitSteps ω := by
  unfold UnitSteps
  simp only [dist1, Pi.zero_apply, sub_zero]
  rw [ae_all_iff]
  intro k
  have h1 : ∀ᵐ m ∂markLaw d lam r p, ∑ c, (m.1 c).natAbs ≤ 1 := by
    unfold markLaw
    exact Measure.quasiMeasurePreserving_fst.ae (ae_step_unit d)
  unfold marksLaw
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) k).quasiMeasurePreserving.ae
    h1

theorem ae_unitSteps_b (d b : ℕ) (lam r : ℝ) :
    ∀ᵐ ω ∂bLaw d b lam r, ∀ i, UnitSteps (ω i) := by
  have hμ1 : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
  rw [ae_all_iff]
  intro i
  unfold bLaw
  exact (measurePreserving_eval (μ := fun _ : Fin b => marksLaw d lam r 1) i).quasiMeasurePreserving.ae
    (ae_unitSteps d lam r 1)

/-- If every endpoint which `P` counts lies in one of finitely many events which are rare for the
whole trial, or in one of finitely many events which are rare for its tree, then the loss is small. -/
theorem loss_of_parts (hP : PerronGoal) (hR : RhRootGoal) (hS : SecondMomentGoal)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : (k h d n b : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ →
      (Fin b → Site d) → (Fin b → Marks d) → Fin b × ℕ → Prop)
    (Q : ι → (h d n b : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ →
      (Fin b → Site d) → (Fin b → Marks d) → Prop)
    (hQ : ∀ f, FarSetting (Q f))
    (N : κ → (h d n : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ → Site d →
      Marks d → ℕ → Prop)
    (hN : ∀ f, NearBound (N f))
    (hQm : ∀ (f : ι) (h d n b : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
      (ω ω' : Fin b → Marks d), (∀ i k, gen k ≤ n → ω i k = ω' i k) →
      Q f h d n b F U w L x ω → Q f h d n b F U w L x ω')
    (hNm : ∀ (f : κ) (h d n : ℕ) (F U : Set (Site d)) (w : ℝ × ℝ) (L : ℝ) (x : Site d)
      (ω ω' : Marks d), (∀ k, gen k ≤ n → ω k = ω' k) → ∀ z ∈ genSet n,
      N f h d n F U w L x ω z → N f h d n F U w L x ω' z)
    (hmeas : ∀ (k h d n b : ℕ) (F U : Set (Site d)) (w w' : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d)
      (z : Fin b × ℕ), z.2 ∈ genSet n → MeasurableSet {ω | P k h d n b F U w w' L x ω z})
    (hcover : ∀ (k h d n b : ℕ), 3 ≤ k → 4 ∣ h → 1000 * (k + 3) ≤ h → 4 * Sh h ≤ n →
      ∀ (F U : Set (Site d)) (w w' : ℝ × ℝ) (L : ℝ) (x : Fin b → Site d), 1 ≤ L →
      (∀ i j, i ≠ j → Sh h < dist1 (x i) (x j)) → (∀ i, x i ∉ F) →
      (∀ i, ∀ y ∈ U, Sh h < dist1 (x i) y) → (∀ i, nrm (proj2 (x i) - w) ≤ L) →
      w' ∈ targets w L → ∀ (ω : Fin b → Marks d), (∀ i, UnitSteps (ω i)) →
      ∀ (z : Fin b × ℕ), z.2 ∈ genSet n → P k h d n b F U w w' L x ω z →
        AliveT h ω z.1 z.2 ∧ ((∃ f, Q f h d n b F U w L x ω) ∨
          ∃ f, N f h d n F U w L (x z.1) (ω z.1) z.2)) :
    LossSetting P := by
  classical
  intro lam hlam k h hk h4 hh K R₀ η hK hR₀ hη e he hek
  have hh6 : 6000 ≤ h := by omega
  have hh4 : 4 ≤ h := by omega
  obtain ⟨C2, ρ, d₂, hC2, hρ, H2⟩ := second_total hS lam hlam h hh4
  choose C hC hCb using fun f => hN f lam hlam h hh6
  set η' : ℝ := η / (2 * (Fintype.card ι + 1)) with hη'_def
  have hη' : 0 < η' := by positivity
  have hfar : ∀ᶠ d in atTop, ∀ f, _ :=
    eventually_all.2 fun f => hQ f lam hlam k h hk h4 hh K R₀ hK hR₀ e he hek
  have hτsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ d in atTop, tauOf d ≤ δ := fun δ hδ =>
    tauOf_tendsto.eventually (ge_mem_nhds hδ)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hnear0 : ∀ᶠ d : ℕ in atTop, 2 * (∑ f, C f) / η ≤ d :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hfar, near_and_one_le hP hR lam hlam h hh4 k e he hek ρ hρ,
    eventually_ge_atTop d₂, eventually_ge_atTop (2 ^ (h + 1)), eventually_ge_atTop (4 * Sh h),
    hek, hτsmall (η' ^ 2 / (2 * C2 * K)) (by positivity), hnear0]
    with d hdfar hdr hd2 hdh hdS hde hdτ hdC
  intro n L b r γ V hV F U w x hx1 hx2 hx3 hx4 hx5 hfin hcard w' hw'
  have hd0 : 0 < d := lt_of_lt_of_le (Nat.two_pow_pos _) hdh
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hτ : 0 < tauOf d := tauOf_pos hd0
  have he0 : 0 < e d := lt_of_lt_of_le (pow_pos hτ k) hde.1
  obtain ⟨hrρ, hr01, hγ'⟩ := hdr
  have hγ : 1 ≤ γ := (hγ' γ V hV).1
  -- `n` is large and at most `K D^k`
  have hdn : d ≤ n := by
    have h1 : (d : ℝ) ≤ K / e d := by
      rw [le_div_iff₀ he0]
      have h2 : (d : ℝ) * tauOf d = 1 / 2 := by
        unfold tauOf; field_simp
      have h3 : (d : ℝ) * e d ≤ d * tauOf d := mul_le_mul_of_nonneg_left hde.2 hdR.le
      linarith
    exact Nat.le_floor h1
  have hnS : 4 * Sh h ≤ n := le_trans hdS hdn
  have hL : 1 ≤ L := by
    show 1 ≤ Real.sqrt (n / d)
    rw [Real.one_le_sqrt, le_div_iff₀ hdR, one_mul]
    exact_mod_cast hdn
  have hb : 0 < b := by
    refine Nat.ceil_pos.2 (mul_pos hR₀ ?_)
    exact_mod_cast lt_of_lt_of_le hd0 hdn
  have hnτ : (n : ℝ) * tauOf d ^ k ≤ K := by
    have h1 : (n : ℝ) ≤ K / e d := Nat.floor_le (by positivity)
    rw [le_div_iff₀ he0] at h1
    exact le_trans (mul_le_mul_of_nonneg_left hde.1 (Nat.cast_nonneg _)) h1
  have hμ : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  have hμ1 : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
  -- the far events
  obtain ⟨hint2, h2nd⟩ := H2 d hd2 r hrρ γ V hV hγ n b
  set S : ι → Set (Fin b → Marks d) := fun f => {ω | Q f h d n b F U w L x ω} with hS_def
  have hSm : ∀ f, MeasurableSet (S f) := fun f =>
    measurableSet_of_congr (n := n) fun ω ω' H hω => hQm f h d n b F U w L x ω ω' H hω
  have hrare : ∀ f, Integrable (fun ω => (S f).indicator (totalN h n) ω) (bLaw d b lam r) ∧
      (∫ ω, (S f).indicator (totalN h n) ω ∂bLaw d b lam r) ≤ η' * b * γ ^ n := by
    intro f
    exact rare_small h n k (S f) (hSm f) C2 η' γ K hC2 hη' hγ hK hb hd0 hint2 h2nd
      (hdfar f γ V hV F U w x hx1 hx2 hx3 hx4 hx5 hfin hcard) hnτ hdτ
  -- the near events
  have hone : ∀ (f : κ) (i : Fin b),
      Integrable (fun ω : Fin b → Marks d => (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ))
        (bLaw d b lam r) ∧
      (∫ ω : Fin b → Marks d, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ) ∂bLaw d b lam r)
        ≤ C f * γ ^ n / d := by
    intro f i
    set g : Marks d → ℕ := nearN n h (N f h d n F U w L (x i)) with hg_def
    have hgm : Measurable fun ω : Marks d => (g ω : ℝ) := by
      have he' : (fun ω : Marks d => (g ω : ℝ)) = fun ω => ∑ z ∈ genSet n,
          if Alive false h ω z ∧ N f h d n F U w L (x i) ω z then (1 : ℝ) else 0 := by
        funext ω
        simp only [hg_def, nearN]
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [he']
      refine Finset.measurable_sum _ fun z hz => ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      refine measurableSet_of_congr1 (n := n) fun ω ω' H hω => ⟨?_, ?_⟩
      · have hz' := (gen_of_mem_genSet hz).le
        have hd' : data false (h : ℕ∞) ω z = data false (h : ℕ∞) ω' z :=
          data_congr _ _ z fun j hj => H j (le_trans (gen_mono hj) hz')
        have := hω.1
        unfold Alive at this ⊢
        rwa [← hd']
      · exact hNm f h d n F U w L (x i) ω ω' H z hz hω.2
    have hmp : MeasurePreserving (fun ω : Fin b → Marks d => ω i) (bLaw d b lam r)
        (marksLaw d lam r 1) := by
      unfold bLaw
      exact measurePreserving_eval (μ := fun _ : Fin b => marksLaw d lam r 1) i
    have hle : ∀ ω : Marks d, (g ω : ℝ) ≤ (genSet n).card := fun ω => by
      exact_mod_cast Finset.card_filter_le _ _
    have hi : Integrable (fun ω : Fin b → Marks d => (g (ω i) : ℝ)) (bLaw d b lam r) := by
      refine Integrable.of_bound (hgm.comp (measurable_pi_apply i)).aestronglyMeasurable
        ((genSet n).card : ℝ) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_natCast]
      exact hle _
    refine ⟨hi, ?_⟩
    have hgm' : Measurable fun ω : Marks d => (g ω : ℝ≥0∞) := by
      have : (fun ω : Marks d => (g ω : ℝ≥0∞)) = fun ω => ENNReal.ofReal (g ω : ℝ) := by
        funext ω; rw [ENNReal.ofReal_natCast]
      rw [this]
      exact ENNReal.measurable_ofReal.comp hgm
    have hl : (∫⁻ ω : Fin b → Marks d, ENNReal.ofReal (g (ω i) : ℝ) ∂bLaw d b lam r)
        ≤ ENNReal.ofReal (C f * γ ^ n / d) := by
      have : (fun ω : Fin b → Marks d => ENNReal.ofReal (g (ω i) : ℝ))
          = fun ω => (g (ω i) : ℝ≥0∞) := by
        funext ω; rw [ENNReal.ofReal_natCast]
      rw [this, hmp.lintegral_comp hgm']
      exact hCb f d hdh r hr01 γ V hV hγ F U w (x i) (hx2 i) (hx4 i) n hL
    have hn0 : 0 ≤ C f * γ ^ n / d := by
      have := (hC f).le
      have : (0 : ℝ) ≤ γ := le_trans zero_le_one hγ
      positivity
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Nat.cast_nonneg _)
      hi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hn0 hl
  -- the covering
  set G : (Fin b → Marks d) → ℝ := fun ω => (∑ f, (S f).indicator (totalN h n) ω) +
    ∑ f, ∑ i, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ) with hG_def
  have htot0 : ∀ ω : Fin b → Marks d, 0 ≤ totalN h n ω := fun ω =>
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hpt : ∀ ω : Fin b → Marks d, (∀ i, UnitSteps (ω i)) →
      (countE n (P k h d n b F U w w' L x) ω : ℝ) ≤ G ω := by
    intro ω hu
    have hcov := hcover k h d n b hk h4 hh hnS F U w w' L x hL hx1 hx2 hx3 hx5 hw' ω hu
    have hfar0 : ∀ f, 0 ≤ (S f).indicator (totalN h n) ω := fun f =>
      Set.indicator_nonneg (fun ω _ => htot0 ω) ω
    have hnear1 : 0 ≤ ∑ f, ∑ i, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    by_cases hex : ∃ f, ω ∈ S f
    · obtain ⟨f, hf⟩ := hex
      have h1 : (countE n (P k h d n b F U w w' L x) ω : ℝ) ≤ totalN h n ω := by
        have h2 : countE n (P k h d n b F U w w' L x) ω
            = countE n (fun ω z => z.2 ∈ genSet n ∧ P k h d n b F U w w' L x ω z) ω := by
          unfold countE
          congr 1
          ext z
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (Finset.mem_product.1 h1).2, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
        rw [h2]
        exact countE_le_totalN h n _ ω fun z hz => (hcov z hz.1 hz.2).1
      have h3 : totalN h n ω ≤ ∑ f, (S f).indicator (totalN h n) ω := by
        have := Finset.single_le_sum (f := fun f => (S f).indicator (totalN h n) ω)
          (fun f _ => hfar0 f) (Finset.mem_univ f)
        rwa [Set.indicator_of_mem hf] at this
      simp only [hG_def]
      linarith
    · have h1 : countE n (P k h d n b F U w w' L x) ω
          ≤ ∑ f, ∑ i, nearN n h (N f h d n F U w L (x i)) (ω i) := by
        rw [Finset.sum_comm]
        unfold countE nearN
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun z hz => ?_
        by_cases hPz : P k h d n b F U w w' L x ω (i, z)
        · rw [ite_eq_left hPz]
          obtain ⟨ha, hor⟩ := hcov (i, z) hz hPz
          rcases hor with ⟨f, hf⟩ | ⟨f, hf⟩
          · exact absurd ⟨f, hf⟩ hex
          · have : (1 : ℕ) = if Alive false h (ω i) z ∧ N f h d n F U w L (x i) (ω i) z
                then 1 else 0 := by
              rw [ite_eq_left ⟨ha, hf⟩]
            refine le_trans (le_of_eq this) ?_
            exact Finset.single_le_sum (f := fun f =>
              if Alive false h (ω i) z ∧ N f h d n F U w L (x i) (ω i) z then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
        · rw [ite_eq_right hPz]
          exact Nat.zero_le _
      have h2 : (countE n (P k h d n b F U w w' L x) ω : ℝ)
          ≤ ∑ f, ∑ i, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ) := by
        exact_mod_cast h1
      have h3 : 0 ≤ ∑ f, (S f).indicator (totalN h n) ω := Finset.sum_nonneg fun f _ => hfar0 f
      simp only [hG_def]
      linarith
  have hfi : Integrable (fun ω => ∑ f, (S f).indicator (totalN h n) ω) (bLaw d b lam r) :=
    integrable_finsetSum _ fun f _ => (hrare f).1
  have hni : Integrable (fun ω : Fin b → Marks d =>
      ∑ f, ∑ i, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ)) (bLaw d b lam r) :=
    integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun i _ => (hone f i).1
  have hGi : Integrable G (bLaw d b lam r) := hfi.add hni
  have hPi : Integrable (fun ω => (countE n (P k h d n b F U w w' L x) ω : ℝ)) (bLaw d b lam r) :=
    integrable_countE n _ fun z hz => hmeas k h d n b F U w w' L x z hz
  refine le_trans (integral_mono_ae hPi hGi ((ae_unitSteps_b d b lam r).mono hpt)) ?_
  have hbγ : (0 : ℝ) ≤ b * γ ^ n :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one hγ) _)
  have hF : (∫ ω, ∑ f, (S f).indicator (totalN h n) ω ∂bLaw d b lam r) ≤ η / 2 * (b * γ ^ n) := by
    rw [integral_finsetSum _ fun f _ => (hrare f).1]
    refine le_trans (Finset.sum_le_sum fun f _ => (hrare f).2) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (Fintype.card ι : ℝ) * η' ≤ η / 2 := by
      rw [hη'_def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [hη.le]
    have := mul_le_mul_of_nonneg_right h1 hbγ
    linarith
  have hN' : (∫ ω : Fin b → Marks d,
      ∑ f, ∑ i, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ) ∂bLaw d b lam r)
      ≤ η / 2 * (b * γ ^ n) := by
    rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun i _ => (hone f i).1]
    have h1 : ∀ f, (∫ ω : Fin b → Marks d,
        ∑ i, (nearN n h (N f h d n F U w L (x i)) (ω i) : ℝ) ∂bLaw d b lam r)
        ≤ C f * (b * γ ^ n) / d := by
      intro f
      rw [integral_finsetSum _ fun i _ => (hone f i).1]
      refine le_trans (Finset.sum_le_sum fun i _ => (hone f i).2) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    refine le_trans (Finset.sum_le_sum fun f _ => h1 f) ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hdR]
    have h2 : (∑ f, C f) ≤ η / 2 * d := by
      rw [div_le_iff₀ hη] at hdC
      linarith
    have := mul_le_mul_of_nonneg_right h2 hbγ
    linarith
  show (∫ ω, G ω ∂bLaw d b lam r) ≤ η * b * γ ^ n
  simp only [hG_def]
  rw [integral_add hfi hni]
  linarith

end TrialShared

section TrialCongruence

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

/-! ## Ancestors -/

theorem gen_parent (k : ℕ) : gen (parent k) = gen k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · unfold gen parent
    rw [show (k - 1) / 2 + 1 = (k + 1) / 2 by omega, Nat.log2_eq_log_two, Nat.log2_eq_log_two,
      Nat.log_div_base]

theorem gen_iterate (m k : ℕ) : gen (parent^[m] k) = gen k - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', gen_parent, ih]
    omega

theorem below_trans {u v t : ℕ} (h1 : Below u v) (h2 : Below v t) : Below u t := by
  refine ⟨le_trans h1.1 h2.1, ?_⟩
  have e : gen t - gen u = (gen v - gen u) + (gen t - gen v) := by
    have := h1.1
    have := h2.1
    omega
  rw [e, Function.iterate_add_apply, h2.2, h1.2]

theorem top_eq_iterate (h v : ℕ) : top (h : ℕ∞) v = parent^[min h (gen v)] v := by
  unfold top
  have : min (h : ℕ∞) (gen v : ℕ∞) = ((min h (gen v) : ℕ) : ℕ∞) := by
    rcases le_total h (gen v) with hle | hle
    · rw [min_eq_left hle, min_eq_left (Nat.cast_le.2 hle)]
    · rw [min_eq_right hle, min_eq_right (Nat.cast_le.2 hle)]
  rw [this, ENat.toNat_natCast]

/-- Two vertices which are not in one subtree of depth `h` have their common ancestors at least `h`
generations up. -/
theorem le_of_not_below_top {h v v' a : ℕ} (hv : h ≤ gen v) (hb : ¬ Below (top (h : ℕ∞) v) v')
    (h1 : Below a v) (h2 : Below a v') : h ≤ gen v - gen a := by
  by_contra hc
  apply hb
  refine below_trans ?_ h2
  have ht : top (h : ℕ∞) v = parent^[h] v := by rw [top_eq_iterate, min_eq_left hv]
  have hg : gen (top (h : ℕ∞) v) = gen v - h := by rw [ht, gen_iterate]
  have ha := h1.1
  refine ⟨by omega, ?_⟩
  have e : gen a - gen (top (h : ℕ∞) v) + (gen v - gen a) = h := by omega
  have h3 : parent^[gen a - gen (top (h : ℕ∞) v)] a
      = parent^[gen a - gen (top (h : ℕ∞) v)] (parent^[gen v - gen a] v) := by rw [h1.2]
  rw [h3, ← Function.iterate_add_apply, e, ht]

/-! ## The projected distance -/

theorem coord_le_dist1 {d : ℕ} (y u : Site d) (i : Fin d) :
    |(y i : ℝ) - (u i : ℝ)| ≤ (dist1 y u : ℝ) := by
  have h1 : (y i - u i).natAbs ≤ dist1 y u :=
    Finset.single_le_sum (f := fun i => (y i - u i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 := (Nat.cast_le (α := ℝ)).2 h1
  rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at h2

theorem nrm_proj2_le_add {d : ℕ} (y u : Site d) (w : ℝ × ℝ) :
    nrm (proj2 u - w) ≤ nrm (proj2 y - w) + (dist1 y u : ℝ) := by
  unfold nrm proj2
  split
  · rename_i hd
    have key : ∀ (i : Fin d) (c : ℝ),
        |(u i : ℝ) - c| ≤ |(y i : ℝ) - c| + (dist1 y u : ℝ) := by
      intro i c
      have h1 := coord_le_dist1 y u i
      have h2 := abs_sub_le (u i : ℝ) (y i : ℝ) c
      rw [abs_sub_comm (u i : ℝ) (y i : ℝ)] at h2
      linarith
    simp only [Prod.fst_sub, Prod.snd_sub]
    refine max_le (le_trans (key ⟨0, by omega⟩ _) ?_) (le_trans (key ⟨1, by omega⟩ _) ?_)
    · exact add_le_add (le_max_left _ _) le_rfl
    · exact add_le_add (le_max_right _ _) le_rfl
  · exact le_add_of_nonneg_right (Nat.cast_nonneg _)

@[simp] theorem dist1_self {d : ℕ} (x : Site d) : dist1 x x = 0 := by
  simp [dist1]

/-! ## The events of the trial depend on the marks up to the generation `n` -/

section Congr

variable {d b h n : ℕ} {F U : Set (Site d)} {w w' : ℝ × ℝ} {L : ℝ} {x : Fin b → Site d}
  {ω ω' : Fin b → Marks d}

theorem endpoint_congr (H : ∀ i k, gen k ≤ n → ω i k = ω' i k) {z : Fin b × ℕ}
    (hE : Endpoint h n L x w w' ω z) : Endpoint h n L x w w' ω' z := by
  obtain ⟨h1, h2, h3, h4⟩ := hE
  refine ⟨h1, (alive_congr h H _ _ h1.le).1 h2, ?_, fun m hm => ?_⟩
  · rwa [← tpos_congr x H _ _ h1.le]
  · have hg : gen (parent^[m] z.2) ≤ n := by rw [gen_iterate]; omega
    rw [← tpos_congr x H _ _ hg]
    exact h4 m hm

theorem badV_congr (H : ∀ i k, gen k ≤ n → ω i k = ω' i k) {i : Fin b} {v : ℕ} (hv : gen v ≤ n)
    (hB : BadV h F U w L x ω i v) : BadV h F U w L x ω' i v := by
  rcases hB with h1 | ⟨i', v', ha, hp, ho, hb⟩
  · left
    rwa [← tpos_congr x H i v hv]
  · right
    have hv' : gen v' ≤ n := by
      rcases ho with h0 | ⟨h0, -⟩ <;> omega
    refine ⟨i', v', (alive_congr h H i' v' hv').1 ha, ?_, ho, hb⟩
    rw [← tpos_congr x H i' v' hv', ← tpos_congr x H i v hv]
    exact hp

theorem interiorOK_congr (H : ∀ i k, gen k ≤ n → ω i k = ω' i k) {z : Fin b × ℕ}
    (hI : InteriorOK h n F U w L x ω z) : InteriorOK h n F U w L x ω' z := by
  intro a ha h1 h2 a' hg ht hal hbad
  have hg' : gen a' ≤ n := by omega
  exact hI a ha h1 h2 a' hg ht ((alive_congr h H _ _ hg').2 hal)
    (badV_congr (fun i k hk => (H i k hk).symm) hg' hbad)

theorem endOK_congr (H : ∀ i k, gen k ≤ n → ω i k = ω' i k) {z : Fin b × ℕ} (hz : gen z.2 ≤ n)
    (hE : EndOK h n F U w L x ω z) : EndOK h n F U w L x ω' z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hE
  have ez : tpos x ω z.1 z.2 = tpos x ω' z.1 z.2 := tpos_congr x H _ _ hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [← ez]
  · rwa [← ez]
  · intro i' v' hv' ha hne
    rw [← ez, ← tpos_congr x H i' v' hv']
    exact h3 i' v' hv' ((alive_congr h H i' v' hv').2 ha) hne
  · intro i' v' hv' ha hd
    rw [← ez, ← tpos_congr x H i' v' hv'] at hd
    exact h4 i' v' hv' ((alive_congr h H i' v' hv').2 ha) hd
  · refine le_trans (Set.encard_le_encard ?_) h5
    rintro y ⟨hy, hd⟩
    rw [← ez] at hd
    refine ⟨?_, hd⟩
    rcases hy with hF | ⟨i', v', hv', ha, he⟩
    · exact Or.inl hF
    · refine Or.inr ⟨i', v', hv', (alive_congr h H i' v' hv'.le).2 ha, ?_⟩
      rw [tpos_congr x H i' v' hv'.le]
      exact he

theorem farHit_congr (R m : ℕ → ℕ) (H : ∀ i k, gen k ≤ n → ω i k = ω' i k)
    (hQ : farHit R m h d n b F U w L x ω) : farHit R m h d n b F U w L x ω' := by
  obtain ⟨i, v, h1, h2, h3, y, h4, h5, h6⟩ := hQ
  refine ⟨i, v, h1, h2, (alive_congr h H i v h2).1 h3, y, h4, h5, ?_⟩
  rwa [← tpos_congr x H i v h2]

theorem farCross_congr (R m : ℕ → ℕ) (H : ∀ i k, gen k ≤ n → ω i k = ω' i k)
    (hQ : farCross R m h d n b F U w L x ω) : farCross R m h d n b F U w L x ω' := by
  obtain ⟨i, i', v, v', h1, h2, h3, h4, h5, h6, h7⟩ := hQ
  refine ⟨i, i', v, v', h1, h2, h3, h4, (alive_congr h H i v h3).1 h5,
    (alive_congr h H i' v' h4).1 h6, ?_⟩
  rwa [← tpos_congr x H i v h3, ← tpos_congr x H i' v' h4]

theorem farSame_congr (R m : ℕ → ℕ) (H : ∀ i k, gen k ≤ n → ω i k = ω' i k)
    (hQ : farSame R m h d n b F U w L x ω) : farSame R m h d n b F U w L x ω' := by
  obtain ⟨i, v, v', h1, h2, h3, h4, h5, h6⟩ := hQ
  have h3' : gen v' ≤ n := le_trans h3 h2
  refine ⟨i, v, v', h1, h2, h3, (alive_congr h H i v h2).1 h4, (alive_congr h H i v' h3').1 h5, ?_⟩
  rwa [← tpos_congr x H i v h2, ← tpos_congr x H i v' h3']

end Congr

end TrialCongruence

section LossInteriorAssembly

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

/-! ## With unit steps a vertex of generation `j` is within distance `j` of the root -/

theorem sum_natAbs_pos_le {d : ℕ} {ω : Marks d} (hu : UnitSteps ω) :
    ∀ k : ℕ, ∑ c, (pos ω k c).natAbs ≤ gen k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [pos]
    | m + 1 =>
      have hp : parent (m + 1) < m + 1 := by unfold parent; omega
      have h1 := ih _ hp
      have h2 := hu (m + 1)
      simp only [dist1, Pi.zero_apply, sub_zero] at h2
      have h3 : 1 ≤ gen (m + 1) := by
        have := gen_mono (show 1 ≤ m + 1 by omega)
        have e : gen 1 = 1 := by decide
        omega
      rw [gen_parent] at h1
      have h4 : ∑ c, (pos ω (m + 1) c).natAbs
          ≤ ∑ c, (pos ω (parent (m + 1)) c).natAbs + ∑ c, ((ω (m + 1)).1 c).natAbs := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        rw [pos, Pi.add_apply]
        exact Int.natAbs_add_le _ _
      omega

theorem dist1_tpos_le {d b : ℕ} (x : Fin b → Site d) {ω : Fin b → Marks d} {i : Fin b}
    (hu : UnitSteps (ω i)) (v : ℕ) : dist1 (x i) (tpos x ω i v) ≤ gen v := by
  refine le_trans (le_of_eq ?_) (sum_natAbs_pos_le hu v)
  unfold dist1 tpos
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Pi.add_apply, show x i c - (x i c + pos (ω i) v c) = -(pos (ω i) v c) by ring,
    Int.natAbs_neg]

theorem dist1_comm {d : ℕ} (x y : Site d) : dist1 x y = dist1 y x := by
  unfold dist1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

theorem dist1_triangle {d : ℕ} (x y z : Site d) : dist1 x z ≤ dist1 x y + dist1 y z := by
  unfold dist1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [show x c - z c = (x c - y c) + (y c - z c) by ring]
  exact Int.natAbs_add_le _ _

/-- Within the first `h` generations the consulted subtree is the whole tree. -/
theorem below_top_of_gen_le {h v : ℕ} (hv : gen v ≤ h) (v' : ℕ) : Below (top (h : ℕ∞) v) v' := by
  have h0 : ∀ k : ℕ, gen k = 0 → k = 0 := by
    intro k hk
    by_contra hc
    have := gen_mono (show 1 ≤ k by omega)
    have e : gen 1 = 1 := by decide
    omega
  have ht : top (h : ℕ∞) v = 0 := by
    refine h0 _ ?_
    rw [top_eq_iterate, gen_iterate, min_eq_right hv]
    omega
  have hg0 : gen 0 = 0 := by decide
  rw [ht]
  refine ⟨by omega, h0 _ ?_⟩
  rw [gen_iterate]
  omega

/-! ## The assembly -/

/-- The four events which are rare for the whole trial. -/
def interiorFar : Fin 4 → (h d n b : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ →
    (Fin b → Site d) → (Fin b → Marks d) → Prop :=
  ![farHit (fun _ => 0) Hh, farHit Hh (fun h => 4 * Hh h), farCross (fun _ => 0) Hh,
    farSame (fun _ => 0) (fun h => h)]

/-- The two events which are rare for one tree. -/
def interiorNear : Fin 2 → (h d n : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ →
    Site d → Marks d → ℕ → Prop :=
  ![nearHitP, nearEdgeP]

theorem lossInterior_of_pieces (hfresh : FreshStepStmt) (hdesc : DescBoundStmt)
    (hhit : HitFarStmt) (hcross : CrossFarStmt) (hsame : SameFarStmt) (hnearHit : NearHitStmt)
    (hnearEdge : NearEdgeStmt) (hvstep : VStepStmt) (hvlaw : VLawStmt) : LossInteriorStmt := by
  intro hpoint htree hroot hperron hsecond
  have H1 := hhit hfresh hpoint hsecond hperron hroot
  have H2 := hcross hfresh hpoint hsecond hperron hroot
  have H3 := hsame hfresh hpoint hsecond hperron hroot
  have hD := hdesc hvstep hvlaw htree
  have H4 := hnearHit hD
  have H5 := hnearEdge hfresh hD
  have R1 : Radii (fun _ => 0) Hh := fun h => by simp only [Sh, Hh]; omega
  have R2 : Radii Hh (fun h => 4 * Hh h) := fun h => by simp only [Sh, Hh]; omega
  have R4 : Radii (fun _ => 0) (fun h => h) := fun h => by simp only [Sh, Hh]; omega
  refine loss_of_parts hperron hroot hsecond (ι := Fin 4) (κ := Fin 2) _ interiorFar ?_
    interiorNear ?_ ?_ ?_ ?_ ?_
  · intro f
    fin_cases f
    · exact H1 _ _ R1
    · exact H1 _ _ R2
    · exact H2 _ _ R1
    · exact H3 _ _ R4
  · intro f
    fin_cases f
    · exact H4
    · exact H5
  · intro f h d n b F U w L x ω ω' H hQ
    fin_cases f
    · exact farHit_congr (F := F) (U := U) (w := w) (L := L) (fun _ => 0) Hh H hQ
    · exact farHit_congr (F := F) (U := U) (w := w) (L := L) Hh (fun h => 4 * Hh h) H hQ
    · exact farCross_congr (F := F) (U := U) (w := w) (L := L) (fun _ => 0) Hh H hQ
    · exact farSame_congr (F := F) (U := U) (w := w) (L := L) (fun _ => 0) (fun h => h) H hQ
  · intro f h d n F U w L x ω ω' H z hz hN
    have hz' := (gen_of_mem_genSet hz).le
    have e : ∀ k, gen k ≤ n → pos ω k = pos ω' k := fun k hk =>
      pos_congr k fun j hj => H j (le_trans (gen_mono hj) hk)
    fin_cases f
    · obtain ⟨j, hj, a', ha, ht, hF⟩ :
          ∃ j ≤ min (Hh h) n, ∃ a', gen a' = j ∧ top h a' = top h (parent^[n - j] z) ∧
            x + pos ω a' ∈ F := by exact hN
      have hg : gen a' ≤ n := by omega
      exact ⟨j, hj, a', ha, ht, by rwa [← e a' hg]⟩
    · obtain ⟨hp, j, hj, a', ha, ht, hF⟩ :
          (∀ m ≤ n, nrm (proj2 (x + pos ω (parent^[m] z)) - w) ≤ 27 * L) ∧
            ∃ j ≤ n, ∃ a', gen a' = j ∧ top h a' = top h (parent^[n - j] z) ∧
              28 * L < nrm (proj2 (x + pos ω a') - w) := by exact hN
      have hg : gen a' ≤ n := by omega
      refine ⟨fun m hm => ?_, j, hj, a', ha, ht, by rwa [← e a' hg]⟩
      have hgm : gen (parent^[m] z) ≤ n := by rw [gen_iterate]; omega
      rw [← e _ hgm]
      exact hp m hm
  · intro k h d n b F U w w' L x z hz
    refine measurableSet_of_congr (n := n) fun ω ω' H hω => ?_
    obtain ⟨hE, hI⟩ := hω
    have H' : ∀ i k, gen k ≤ n → ω' i k = ω i k := fun i k hk => (H i k hk).symm
    exact ⟨endpoint_congr H hE, fun hc => hI (interiorOK_congr H' hc)⟩
  · intro k h d n b _ _ _ hnS F U w w' L x hL hx1 _ hx3 _ _ ω hu z _ hP
    obtain ⟨⟨hzn, hza, -, hzp⟩, hI⟩ := hP
    refine ⟨hza, ?_⟩
    by_contra hcon
    have hfar : ∀ f, ¬ interiorFar f h d n b F U w L x ω := fun f hf => hcon (Or.inl ⟨f, hf⟩)
    have hnr : ∀ f, ¬ interiorNear f h d n F U w L (x z.1) (ω z.1) z.2 := fun f hf =>
      hcon (Or.inr ⟨f, hf⟩)
    have q0 : ¬ farHit (fun _ => 0) Hh h d n b F U w L x ω := hfar 0
    have q1 : ¬ farHit Hh (fun h => 4 * Hh h) h d n b F U w L x ω := hfar 1
    have q2 : ¬ farCross (fun _ => 0) Hh h d n b F U w L x ω := hfar 2
    have q3 : ¬ farSame (fun _ => 0) (fun h => h) h d n b F U w L x ω := hfar 3
    have p0 : ¬ nearHitP h d n F U w L (x z.1) (ω z.1) z.2 := hnr 0
    have p1 : ¬ nearEdgeP h d n F U w L (x z.1) (ω z.1) z.2 := hnr 1
    have eH : Hh h = 100 * h := rfl
    have eS : Sh h = 10 * Hh h := rfl
    apply hI
    intro a ha _ han a' hg ht hal hbad
    have ea : a = parent^[n - gen a] z.2 := by
      have := ha.2
      rw [hzn] at this
      exact this.symm
    have htop : top (h : ℕ∞) a' = top (h : ℕ∞) (parent^[n - gen a] z.2) := by rw [ht, ← ea]
    have han' : gen a' ≤ n := by omega
    -- the member of the group stays within `28L`
    have hin : nrm (proj2 (tpos x ω z.1 a') - w) ≤ 28 * L := by
      refine not_lt.1 fun hout => p1 ⟨hzp, gen a, han.le, a', hg, htop, hout⟩
    have hS0 : (0 : ℝ) ≤ (Sh h : ℝ) := Nat.cast_nonneg _
    have hin' : nrm (proj2 (tpos x ω z.1 a') - w) ≤ 28 * L + 2 * Sh h := by linarith
    rcases hbad with (h1 | h1 | ⟨u, hu', hd⟩) | ⟨i', v', hal', hpos, hord, hnot⟩
    · linarith
    · -- a used site
      by_cases hj : gen a ≤ Hh h
      · exact p0 ⟨gen a, le_min hj han.le, a', hg, htop, h1⟩
      · exact q0 ⟨z.1, a', by omega, han', hal, _, Or.inl h1, hin', by simp⟩
    · -- near the reserved set
      have h1 := hx3 z.1 u hu'
      have h2 := dist1_triangle (x z.1) (tpos x ω z.1 a') u
      have h3 := dist1_tpos_le x (hu z.1) a'
      refine q1 ⟨z.1, a', by (try dsimp only); omega, han', hal, u, Or.inr hu', ?_, hd⟩
      have h4 := nrm_proj2_le_add (tpos x ω z.1 a') u w
      have h5 : (dist1 (tpos x ω z.1 a') u : ℝ) ≤ (Sh h : ℝ) := by
        exact_mod_cast le_trans hd (show Hh h ≤ Sh h by omega)
      linarith
    · -- an earlier vertex
      have hv' : gen v' ≤ gen a' := by
        rcases hord with h0 | ⟨h0, -⟩ <;> omega
      have hd0 : dist1 (tpos x ω z.1 a') (tpos x ω i' v') ≤ 0 := by rw [hpos]; simp
      by_cases hi : i' = z.1
      · subst hi
        have hnb : ¬ Below (top (h : ℕ∞) a') v' := fun hb => hnot ⟨rfl, hb⟩
        have hh : h ≤ gen a' := by
          by_contra hc
          exact hnb (below_top_of_gen_le (by omega) v')
        exact q3 ⟨z.1, a', v', fun c h1 h2 => le_of_not_below_top hh hnb h1 h2, han', hv', hal,
          hal', hd0⟩
      · have h1 := hx1 z.1 i' (Ne.symm hi)
        have h2 := dist1_triangle (x z.1) (tpos x ω z.1 a') (x i')
        have h3 := dist1_tpos_le x (hu z.1) a'
        have h4 := dist1_tpos_le x (hu i') v'
        rw [dist1_comm (tpos x ω z.1 a') (x i')] at h2
        rw [hpos] at h4
        exact q2 ⟨z.1, i', a', v', Ne.symm hi, by omega, han', by omega, hal, hal', hd0⟩

end LossInteriorAssembly

section LossEndAssembly

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

/-- The seven events which are rare for the whole trial. -/
def endFar : Fin 7 → (h d n b : ℕ) → (Set (Site d)) → (Set (Site d)) → (ℝ × ℝ) → ℝ →
    (Fin b → Site d) → (Fin b → Marks d) → Prop :=
  ![farHit (fun _ => 0) Hh, farHit Hh (fun h => 4 * Hh h), farHit Sh (fun h => 4 * Sh h),
    farCross (fun _ => 0) Hh, farSame (fun _ => 0) (fun h => h),
    farCross Sh (fun h => 4 * Sh h), farSame Sh (fun h => 4 * Sh h)]

theorem lossEnd_of_pieces (hclose : CloseCountStmt) (hfresh : FreshStepStmt)
    (hdesc : DescBoundStmt) (hhit : HitFarStmt) (hcross : CrossFarStmt) (hsame : SameFarStmt)
    (hnear : NearEndStmt) (hvstep : VStepStmt) (hvlaw : VLawStmt) : LossEndStmt := by
  intro hpoint htree hsecond hroot hperron
  have H1 := hhit hfresh hpoint hsecond hperron hroot
  have H2 := hcross hfresh hpoint hsecond hperron hroot
  have H3 := hsame hfresh hpoint hsecond hperron hroot
  have H4 := hnear hfresh (hdesc hvstep hvlaw htree)
  have R1 : Radii (fun _ => 0) Hh := fun h => by simp only [Sh, Hh]; omega
  have R2 : Radii Hh (fun h => 4 * Hh h) := fun h => by simp only [Sh, Hh]; omega
  have R3 : Radii Sh (fun h => 4 * Sh h) := fun h => by simp only [Sh, Hh]; omega
  have R4 : Radii (fun _ => 0) (fun h => h) := fun h => by simp only [Sh, Hh]; omega
  refine loss_of_parts hperron hroot hsecond (ι := Fin 7) (κ := Unit) _ endFar ?_
    (fun _ => nearEndP) (fun _ => H4) ?_ ?_ ?_ ?_
  · intro f
    fin_cases f
    · exact H1 _ _ R1
    · exact H1 _ _ R2
    · exact H1 _ _ R3
    · exact H2 _ _ R1
    · exact H3 _ _ R4
    · exact H2 _ _ R3
    · exact H3 _ _ R3
  · intro f h d n b F U w L x ω ω' H hQ
    fin_cases f
    · exact farHit_congr (F := F) (U := U) (w := w) (L := L) (fun _ => 0) Hh H hQ
    · exact farHit_congr (F := F) (U := U) (w := w) (L := L) Hh (fun h => 4 * Hh h) H hQ
    · exact farHit_congr (F := F) (U := U) (w := w) (L := L) Sh (fun h => 4 * Sh h) H hQ
    · exact farCross_congr (F := F) (U := U) (w := w) (L := L) (fun _ => 0) Hh H hQ
    · exact farSame_congr (F := F) (U := U) (w := w) (L := L) (fun _ => 0) (fun h => h) H hQ
    · exact farCross_congr (F := F) (U := U) (w := w) (L := L) Sh (fun h => 4 * Sh h) H hQ
    · exact farSame_congr (F := F) (U := U) (w := w) (L := L) Sh (fun h => 4 * Sh h) H hQ
  · rintro - h d n F U w L x ω ω' H z hz ⟨v', h1, h2, h3, h4, h5⟩
    have hz' := (gen_of_mem_genSet hz).le
    have e : ∀ k, gen k ≤ n → pos ω k = pos ω' k := fun k hk =>
      pos_congr k fun j hj => H j (le_trans (gen_mono hj) hk)
    have ea : data false (h : ℕ∞) ω v' = data false (h : ℕ∞) ω' v' :=
      data_congr _ _ v' fun j hj => H j (le_trans (gen_mono hj) h2)
    refine ⟨v', h1, h2, h3, ?_, ?_⟩
    · unfold Alive at h4 ⊢
      rwa [← ea]
    · rw [← e v' h2, ← e z hz']
      exact h5
  · intro k h d n b F U w w' L x z hz
    have hz' := (gen_of_mem_genSet hz).le
    refine measurableSet_of_congr (n := n) fun ω ω' H hω => ?_
    obtain ⟨hE, hI, hN⟩ := hω
    have H' : ∀ i k, gen k ≤ n → ω' i k = ω i k := fun i k hk => (H i k hk).symm
    exact ⟨endpoint_congr H hE, interiorOK_congr H hI, fun hc => hN (endOK_congr H' hz' hc)⟩
  · intro k h d n b _ _ _ hnS F U w w' L x hL _ _ _ _ _ ω _ z _ hP
    obtain ⟨⟨hzn, hza, -, hzp⟩, -, hN⟩ := hP
    refine ⟨hza, ?_⟩
    by_contra hcon
    have hfar : ∀ f, ¬ endFar f h d n b F U w L x ω := fun f hf => hcon (Or.inl ⟨f, hf⟩)
    have hnr : ¬ nearEndP h d n F U w L (x z.1) (ω z.1) z.2 := fun hf => hcon (Or.inr ⟨(), hf⟩)
    have q0 : ¬ farHit (fun _ => 0) Hh h d n b F U w L x ω := hfar 0
    have q1 : ¬ farHit Hh (fun h => 4 * Hh h) h d n b F U w L x ω := hfar 1
    have q2 : ¬ farHit Sh (fun h => 4 * Sh h) h d n b F U w L x ω := hfar 2
    have q3 : ¬ farCross (fun _ => 0) Hh h d n b F U w L x ω := hfar 3
    have q4 : ¬ farSame (fun _ => 0) (fun h => h) h d n b F U w L x ω := hfar 4
    have q5 : ¬ farCross Sh (fun h => 4 * Sh h) h d n b F U w L x ω := hfar 5
    have q6 : ¬ farSame Sh (fun h => 4 * Sh h) h d n b F U w L x ω := hfar 6
    have eH : Hh h = 100 * h := rfl
    have eS : Sh h = 10 * Hh h := rfl
    have hHS : Hh h ≤ Sh h := by omega
    have hn0 : nrm (proj2 (tpos x ω z.1 z.2) - w) ≤ 27 * L := by
      simpa using hzp 0 (Nat.zero_le _)
    have hnear' : ∀ (u : Site d) (R : ℕ), dist1 (tpos x ω z.1 z.2) u ≤ R → R ≤ Sh h →
        nrm (proj2 u - w) ≤ 28 * L + 2 * Sh h := by
      intro u R hu hR
      have h1 := nrm_proj2_le_add (tpos x ω z.1 z.2) u w
      have h2 : (dist1 (tpos x ω z.1 z.2) u : ℝ) ≤ (Sh h : ℝ) := by exact_mod_cast le_trans hu hR
      have h3 : (0 : ℝ) ≤ (Sh h : ℝ) := Nat.cast_nonneg _
      linarith
    have hself : nrm (proj2 (tpos x ω z.1 z.2) - w) ≤ 28 * L + 2 * Sh h :=
      hnear' _ 0 (by simp) (Nat.zero_le _)
    -- the endpoint is not forbidden
    have c1 : ¬ Forbid h F U w L (tpos x ω z.1 z.2) := by
      rintro (h1 | h1 | ⟨u, hu, hd⟩)
      · linarith
      · exact q0 ⟨z.1, z.2, by omega, hzn.le, hza, _, Or.inl h1, hself, by simp⟩
      · exact q1 ⟨z.1, z.2, by (try dsimp only); omega, hzn.le, hza, u, Or.inr hu, hnear' u _ hd hHS, hd⟩
    -- no used site is within `S`
    have c2 : ∀ y ∈ F ∪ U, Sh h < dist1 (tpos x ω z.1 z.2) y := by
      intro y hy
      by_contra hle
      have hle' := not_lt.1 hle
      exact q2 ⟨z.1, z.2, by (try dsimp only); omega, hzn.le, hza, y, hy, hnear' y _ hle' le_rfl, hle'⟩
    -- no other vertex stands on the endpoint
    have c3 : ∀ (i' : Fin b) (v' : ℕ), gen v' ≤ n → AliveT h ω i' v' → (i', v') ≠ z →
        tpos x ω i' v' ≠ tpos x ω z.1 z.2 := by
      intro i' v' hv' ha hne heq
      have hd : dist1 (tpos x ω z.1 z.2) (tpos x ω i' v') ≤ 0 := by rw [heq]; simp
      by_cases hi : i' = z.1
      · subst hi
        by_cases hb : Below (top h z.2) v'
        · refine hnr ⟨v', fun he => hne (Prod.ext rfl he), hv', hb, ha, ?_⟩
          exact add_left_cancel (a := x z.1) heq
        · exact q4 ⟨z.1, z.2, v', fun a h1 h2 => le_of_not_below_top (by (try dsimp only); omega) hb h1 h2,
            hzn.le, by omega, hza, ha, hd⟩
      · exact q3 ⟨z.1, i', z.2, v', Ne.symm hi, by omega, hzn.le, hv', hza, ha, hd⟩
    -- the vertices within `S` are close relatives
    have c4 : ∀ (i' : Fin b) (v' : ℕ), gen v' ≤ n → AliveT h ω i' v' →
        dist1 (tpos x ω z.1 z.2) (tpos x ω i' v') ≤ Sh h →
          i' = z.1 ∧ ∃ a, Below a z.2 ∧ Below a v' ∧
            (gen z.2 - gen a) + (gen v' - gen a) ≤ 8 * Sh h := by
      intro i' v' hv' ha hd
      by_cases hi : i' = z.1
      · refine ⟨hi, ?_⟩
        subst hi
        by_contra hno
        refine q6 ⟨z.1, z.2, v', fun a h1 h2 => ?_, hzn.le, by omega, hza, ha, hd⟩
        have h3 : ¬ (gen z.2 - gen a) + (gen v' - gen a) ≤ 8 * Sh h := fun h3 =>
          hno ⟨a, h1, h2, h3⟩
        have h4 := h2.1
        show 4 * Sh h ≤ gen z.2 - gen a
        omega
      · exact absurd ⟨z.1, i', z.2, v', Ne.symm hi, by (try dsimp only); omega, hzn.le, hv', hza, ha, hd⟩ q5
    -- so the used sites near the endpoint are the positions of close relatives
    apply hN
    refine ⟨c1, c2, c3, c4, ?_⟩
    have hsub : {y | (y ∈ F ∨ ∃ (i' : Fin b) (v' : ℕ), gen v' < n ∧ AliveT h ω i' v' ∧
          tpos x ω i' v' = y) ∧ dist1 (tpos x ω z.1 z.2) y ≤ Hh h}
        ⊆ (fun v' => tpos x ω z.1 v') '' {v' | Close (8 * Sh h) z.2 v'} := by
      rintro y ⟨hy, hd⟩
      rcases hy with hF | ⟨i', v', hv', ha, rfl⟩
      · have := c2 y (Or.inl hF)
        omega
      · obtain ⟨hi, a, h1, h2, h3⟩ := c4 i' v' hv'.le ha (le_trans hd hHS)
        subst hi
        exact ⟨v', ⟨a, h1, h2, h3⟩, rfl⟩
    refine le_trans (Set.encard_le_encard hsub) (le_trans (Set.encard_image_le _ _) ?_)
    refine le_trans (hclose _ _) ?_
    have : (∑ j ∈ Finset.range (8 * Sh h + 1), 3 ^ j) ≤ Qh h := by unfold Qh; omega
    exact_mod_cast this

end LossEndAssembly

section TrialCoupleAssembly

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

/-! ## Choosing far endpoints greedily -/

theorem exists_separated {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hs : ∀ a b, R a b → R b a) (Q : ℕ) (hQ1 : 1 ≤ Q) :
    ∀ (b : ℕ) (Z : Finset α), (∀ z ∈ Z, R z z) → (∀ z ∈ Z, (Z.filter (R z)).card ≤ Q) →
      Q * b ≤ Z.card →
      ∃ T ⊆ Z, T.card = b ∧ ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ¬ R a c := by
  intro b
  induction b with
  | zero => exact fun Z _ _ _ => ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ b ih =>
    intro Z hr hQ hZ
    rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · have : 0 < Q * (b + 1) := Nat.mul_pos hQ1 (Nat.succ_pos _)
      simp only [Finset.card_empty] at hZ
      omega
    · set Z' := Z.filter fun c => ¬ R z c with hZ'
      have hsub : Z' ⊆ Z := Finset.filter_subset _ _
      have hcard : Z.card ≤ Z'.card + Q := by
        have h1 := Finset.card_filter_add_card_filter_not (s := Z) (R z)
        have h2 := hQ z hz
        rw [← hZ'] at h1
        omega
      have hZb : Q * b ≤ Z'.card := by
        rw [Nat.mul_succ] at hZ
        omega
      obtain ⟨T, hT, hTc, hTs⟩ := ih Z' (fun a ha => hr a (hsub ha))
        (fun a ha => le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
          (hQ a (hsub ha))) hZb
      have hzT : z ∉ T := fun h => (Finset.mem_filter.1 (hT h)).2 (hr z hz)
      refine ⟨insert z T, Finset.insert_subset hz (hT.trans hsub), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hzT, hTc]
      · intro a ha c hc hac hR
        rcases Finset.mem_insert.1 ha with ha' | haT <;>
          rcases Finset.mem_insert.1 hc with hc' | hcT
        · exact hac (ha'.trans hc'.symm)
        · exact (Finset.mem_filter.1 (hT hcT)).2 (ha' ▸ hR)
        · exact (Finset.mem_filter.1 (hT haT)).2 (hc' ▸ hs _ _ hR)
        · exact hTs a haT c hcT hac hR

/-! ## The assembly -/

theorem measurable_adaptRead {ι α : Type} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : (n : ℕ) → (Fin n → α) → ι) :
    Measurable (adaptRead f) := by
  refine measurable_pi_iff.2 fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hg : Measurable fun ξ : ι → α => fun i : Fin n => adaptRead f ξ i.val :=
      measurable_pi_iff.2 fun i => ih i.val i.isLt
    have h2 : Measurable fun p : (Fin n → α) × (ι → α) => p.2 (f n p.1) :=
      measurable_from_prod_countable_right fun v => measurable_pi_apply (f n v)
    have he : (fun ξ : ι → α => adaptRead f ξ n)
        = fun ξ => ξ (f n fun i => adaptRead f ξ i.val) := by
      funext ξ; rw [adaptRead]
    rw [he]
    have h3 := h2.comp (hg.prodMk (measurable_id (α := ι → α)))
    exact h3

/-- Any sequence of marks is read from a suitable family of slots. -/
theorem exists_adaptRead {ι α : Type} [Nonempty α] (f : (n : ℕ) → (Fin n → α) → ι) (v : ℕ → α)
    (hf : Function.Injective fun n => f n fun i => v i.val) : ∃ ξ : ι → α, adaptRead f ξ = v := by
  classical
  refine ⟨Function.extend (fun n => f n fun i => v i.val) v (fun _ => Classical.arbitrary α), ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [adaptRead]
    have : (fun i : Fin n => adaptRead f (Function.extend (fun n => f n fun i => v i.val) v
        (fun _ => Classical.arbitrary α)) i.val) = fun i => v i.val :=
      funext fun i => ih i.val i.isLt
    rw [this]
    exact hf.extend_apply v _ n

theorem trialCouple_of_pieces (htree : TreeReadStmt) (hkept : KeptStmt) (hmach : MachineStmt)
    (hread : AdaptiveReadStmt) (hclose : CloseCountStmt) : TrialCoupleStmt := by
  classical
  intro lam _ k h _ _ _ d n b r L _ _ hL w s U E hE hbE hEw
  obtain ⟨hE1, hE2, hE3, -⟩ := hE
  -- the roots
  obtain ⟨g⟩ : Nonempty (Fin b ↪ E) := Function.Embedding.nonempty_of_card_le (by simpa using hbE)
  set x : Fin b → Site d := fun i => (g i).1 with hx_def
  have hxE : ∀ i, x i ∈ E := fun i => (g i).2
  have hxi : Function.Injective x := fun i j hij => g.injective (Subtype.ext hij)
  have hHS : Hh h ≤ Sh h := by unfold Sh; omega
  have hxF : ∀ i, x i ∉ {y | s.bits y ≠ none} := fun i hi => hi (hE1 _ (hxE i)).2
  have hxw : ∀ i, nrm (proj2 (x i) - w) ≤ L := fun i => hEw _ (hxE i)
  have hxU : ∀ i, ∀ u ∈ U, Hh h < dist1 (x i) u := fun i u hu =>
    lt_of_le_of_lt hHS (hE3 _ (hxE i) u hu)
  obtain ⟨σ, f, N, hf, hrun⟩ := hmach hkept d b h n ((2 * d) ^ Bk k) U w L x s hL hxi
    (fun i => (hE1 _ (hxE i)).1) (fun i => (hE1 _ (hxE i)).2) hxw hxU
  have hK := fun ω : Fin b → Marks d =>
    hkept d b h n {y | s.bits y ≠ none} U w L x ω hL hxi hxF hxw hxU
  refine ⟨x, σ, N, hxE, hxi, fun ω => ?_, ?_⟩
  · -- the used sites, for every sequence of marks
    obtain ⟨ξ, rfl⟩ := exists_adaptRead f ω (hf ω)
    set K := (keptList h n {y | s.bits y ≠ none} U w L x (treeOf ξ)).take ((2 * d) ^ Bk k)
      with hKdef
    have hKmem : ∀ q ∈ K, ¬ Forbid h {y | s.bits y ≠ none} U w L (tpos x (treeOf ξ) q.1 q.2) :=
      fun q hq => ((hK (treeOf ξ)).2.1 q (List.mem_of_mem_take hq)).2.2
    refine ⟨(K.map fun q => tpos x (treeOf ξ) q.1 q.2).toFinset, ?_, ?_, ?_, ?_⟩
    · refine le_trans (List.toFinset_card_le _) ?_
      rw [List.length_map, hKdef]
      exact List.length_take_le _ _
    · intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact not_lt.1 fun hc => hKmem q hq (Or.inl hc)
    · intro y hy u hu
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact not_le.1 fun hc => hKmem q hq (Or.inr (Or.inr ⟨u, hu, hc⟩))
    · intro y hy
      rcases (hrun ξ).1 y hy with h1 | ⟨q, hq, rfl⟩
      · exact Or.inl h1
      · exact Or.inr (List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩))
  · -- the probabilities
    set μ : Measure (Slot b → XMark d) := Measure.infinitePi fun _ : Slot b => xMarkLaw d lam r
      with hμ
    have hmk : IsProbabilityMeasure (xMarkLaw d lam r) := by unfold xMarkLaw; infer_instance
    have hμp : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
    set Sc : Set (Fin b → Marks d) := {ω | ∀ w' ∈ targets w L,
      Qh h * b ≤ countE n (Clean k h n {y | s.bits y ≠ none} U w w' L x) ω} with hSc
    set Sr : Set (ℕ → XMark d) := {ω | ∀ w' ∈ targets w L,
      ∃ E' : Finset (Site d), Starts h (xrun s σ ω N) U E' ∧ b ≤ E'.card ∧
        ∀ y ∈ E', nrm (proj2 y - w') ≤ L} with hSr
    have hScm : MeasurableSet Sc := by
      refine measurableSet_of_congr (n := n) fun ω ω' H hω w' hw' => ?_
      refine le_trans (hω w' hw') (Finset.card_le_card fun z hz => ?_)
      rw [Finset.mem_filter] at hz ⊢
      have hz2 := (gen_of_mem_genSet (Finset.mem_product.1 hz.1).2).le
      refine ⟨hz.1, ?_⟩
      obtain ⟨c1, c2, c3, c4⟩ := hz.2
      refine ⟨endpoint_congr H c1, ?_, interiorOK_congr H c3, endOK_congr H hz2 c4⟩
      refine le_trans (le_of_eq ?_) c2
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
      unfold countE
      congr 1
      refine Finset.filter_congr fun q hq => ?_
      have hq2 : gen q.2 ≤ n := by
        have := gen_of_mem_genSet (Finset.mem_product.1 hq).2
        have := Finset.mem_range.1 hj
        omega
      exact (alive_congr h (b := 1) (ω := fun _ => ω i) (ω' := fun _ => ω' i)
        (fun _ m hm => H i m hm) q.1 q.2 hq2).symm
    have hmeasT : Measurable (treeOf (d := d) (b := b)) := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun v => ?_
      have h1 : ∀ sl : Slot b, Measurable fun ξ : Slot b → XMark d => ξ sl :=
        fun sl => measurable_pi_apply sl
      unfold treeOf
      refine Measurable.prodMk ?_ (((h1 _).snd.snd.fst).prodMk
        (((h1 _).snd.snd.snd).prodMk measurable_const))
      split_ifs
      · exact (h1 _).fst
      · exact (h1 _).fst
      · exact (h1 _).snd.fst
    have hb1 : (bLaw d b lam r).real Sc = μ.real (treeOf ⁻¹' Sc) := by
      rw [← htree d b lam r, map_measureReal_apply hmeasT hScm]
    have hxl : xLaw d lam r = μ.map (adaptRead f) := by
      rw [hμ, hread (Slot b) (XMark d) (xMarkLaw d lam r) f hf]
      rfl
    have hxp : IsProbabilityMeasure (xLaw d lam r) := by
      unfold xLaw
      have : IsProbabilityMeasure ((stepLaw d).prod ((stepLaw d).prod
          ((coin01 (sOf lam)).prod (coin01 r)))) := hmk
      infer_instance
    have haem : AEMeasurable (adaptRead f) μ := (measurable_adaptRead f).aemeasurable
    have hincl : treeOf ⁻¹' Sc ⊆ adaptRead f ⁻¹' Sr := by
      intro ξ hξ w' hw'
      set ω := treeOf ξ with hω
      set s' := xrun s σ (adaptRead f ξ) N with hs'
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · refine ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp [hb0], by simp⟩
      set Z : Finset (Fin b × ℕ) := (Finset.univ ×ˢ genSet n).filter fun z =>
        Clean k h n {y | s.bits y ≠ none} U w w' L x ω z with hZ
      have hZc : Qh h * b ≤ Z.card := hξ w' hw'
      have hQ1 : 1 ≤ Qh h := by unfold Qh; omega
      have hZne : Z.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (Nat.mul_pos hQ1 hb0) hZc)
      have hmemZ : ∀ z ∈ Z, z.2 ∈ genSet n ∧ Clean k h n {y | s.bits y ≠ none} U w w' L x ω z :=
        fun z hz => ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hz).1).2, (Finset.mem_filter.1 hz).2⟩
      -- the cap: nothing of `keptList` is cut off
      have hcap : (keptList h n {y | s.bits y ≠ none} U w L x ω).length ≤ (2 * d) ^ Bk k := by
        obtain ⟨z₀, hz₀⟩ := hZne
        have hC : CapOK k h n ω := (hmemZ z₀ hz₀).2.2.1
        refine le_trans ?_ hC
        set T : Fin b → Finset ℕ := fun i => (Finset.range (n + 1)).biUnion fun j =>
          (genSet j).filter fun v => AliveT h ω i v with hT
        have hsub : (keptList h n {y | s.bits y ≠ none} U w L x ω).toFinset
            ⊆ Finset.univ.biUnion fun i => (T i).image (Prod.mk i) := by
          intro p hp
          have h1 := (hK ω).2.1 p (List.mem_toFinset.1 hp)
          refine Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, Finset.mem_image.2 ⟨p.2, ?_, rfl⟩⟩
          refine Finset.mem_biUnion.2 ⟨gen p.2, Finset.mem_range.2 (by omega),
            Finset.mem_filter.2 ⟨?_, h1.2.1⟩⟩
          unfold genSet gen
          rw [Finset.mem_Ico]
          have h2 := Nat.log2_self_le (n := p.2 + 1) (by omega)
          have h3 := Nat.lt_log2_self (n := p.2 + 1)
          omega
        rw [← List.toFinset_card_of_nodup (hK ω).1]
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        refine Finset.sum_le_sum fun i _ => le_trans Finset.card_image_le ?_
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => ?_)
        unfold countE
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_product]
        simp only [Finset.univ_unique, Finset.sum_singleton]
        exact le_rfl
      have hrun' := hrun ξ
      rw [List.take_of_length_le (hω ▸ hcap)] at hrun'
      obtain ⟨hbits, hpend⟩ := hrun'
      -- clean endpoints are pending and unused
      have hgood : ∀ z ∈ Z, tpos x ω z.1 z.2 ∈ s'.pending ∧ s'.bits (tpos x ω z.1 z.2) = none := by
        intro z hz
        obtain ⟨hzg, ⟨hend, -, hint, hok⟩⟩ := hmemZ z hz
        have hzn := gen_of_mem_genSet hzg
        refine ⟨?_, ?_⟩
        · refine hpend z.1 z.2 ((hK ω).2.2.2 z.1 z.2 hzn hend.2.1 hint) hend.2.1 fun hm => ?_
          have := ((hK ω).2.1 _ hm).1
          dsimp only at this
          omega
        · by_contra hne
          rcases hbits _ hne with h1 | ⟨q, hq, he⟩
          · have := hok.2.1 (tpos x ω z.1 z.2) (Or.inl h1)
            simp at this
          · have h1 := (hK ω).2.1 q hq
            refine hok.2.2.1 q.1 q.2 h1.1.le h1.2.1 (fun hqz => ?_) he
            have : gen q.2 = n := by rw [show q = z from hqz]; exact hzn
            omega
      -- choose `b` of them which are far from each other
      set R : Fin b × ℕ → Fin b × ℕ → Prop := fun a c =>
        dist1 (tpos x ω a.1 a.2) (tpos x ω c.1 c.2) ≤ Sh h with hR
      have hsym : ∀ a c, R a c → R c a := fun a c hac => by
        simp only [hR] at hac ⊢
        unfold dist1 at hac ⊢
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hac
        rw [← Int.natAbs_neg, neg_sub]
      have hdeg : ∀ z ∈ Z, (Z.filter (R z)).card ≤ Qh h := by
        intro z hz
        have h1 : ((Z.filter (R z) : Finset (Fin b × ℕ)) : Set (Fin b × ℕ))
            ⊆ Prod.mk z.1 '' {v' | Close (8 * Sh h) z.2 v'} := by
          intro c hc
          rw [Finset.coe_filter] at hc
          obtain ⟨hcZ, hzc⟩ := hc
          obtain ⟨hzg, ⟨-, -, -, hok⟩⟩ := hmemZ z hz
          obtain ⟨hcg, ⟨hcend, -⟩⟩ := hmemZ c hcZ
          obtain ⟨hi, a, ha1, ha2, ha3⟩ :=
            hok.2.2.2.1 c.1 c.2 (gen_of_mem_genSet hcg).le hcend.2.1 hzc
          exact ⟨c.2, ⟨a, ha1, ha2, ha3⟩, by rw [← hi]⟩
        have h2 := le_trans (Set.encard_le_encard h1)
          (le_trans (Set.encard_image_le _ _) (hclose _ _))
        rw [Set.encard_coe_eq_coe_finsetCard] at h2
        have h3 : (∑ j ∈ Finset.range (8 * Sh h + 1), 3 ^ j) ≤ Qh h := by unfold Qh; omega
        exact le_trans (by exact_mod_cast h2) h3
      obtain ⟨T, hTZ, hTc, hTs⟩ := exists_separated R hsym (Qh h) hQ1 b Z
        (fun z _ => by simp [hR]) hdeg hZc
      have hinj : Set.InjOn (fun z : Fin b × ℕ => tpos x ω z.1 z.2) T := by
        intro a ha c hc hac
        by_contra hne
        refine hTs a ha c hc hne ?_
        show dist1 _ _ ≤ Sh h
        rw [show tpos x ω a.1 a.2 = tpos x ω c.1 c.2 from hac]
        simp
      refine ⟨T.image fun z => tpos x ω z.1 z.2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact hgood z (hTZ hz)
      · intro y hy y' hy' hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy'
        exact not_le.1 (hTs a ha c hc fun h => hne (by rw [h]))
      · intro y hy u hu
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact (hmemZ z (hTZ hz)).2.2.2.2.2.1 u (Or.inr hu)
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        have hok := (hmemZ z (hTZ hz)).2.2.2.2
        refine le_trans (Set.encard_le_encard ?_) hok.2.2.2.2
        rintro y' ⟨hy', hd⟩
        refine ⟨?_, hd⟩
        rcases hbits y' hy' with h1 | ⟨q, hq, he⟩
        · exact Or.inl h1
        · have h1 := (hK ω).2.1 q hq
          exact Or.inr ⟨q.1, q.2, h1.1, h1.2.1, he⟩
      · rw [Finset.card_image_of_injOn hinj, hTc]
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact (hmemZ z (hTZ hz)).2.1.2.2.1
    rw [hb1, hxl, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono ?_ (le_trans (measure_mono hincl) (Measure.le_map_apply haem _))
    rw [← hxl]
    exact measure_ne_top _ _

end TrialCoupleAssembly

end ArwHighDim.Seeded
