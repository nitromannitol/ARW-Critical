/-
The next unused instruction is independent of the past of a run which chooses its sites by the instructions already
used (l.116-119, 158-166 of the text), and every function of the state after `k` steps is measurable.

The run takes finitely many values after `k` steps, and the event that it has a given value does not change when
an instruction which it has not used is replaced.
-/
import ArwExcursions.Root
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions

namespace Run

/-- Replacing one coordinate of an i.i.d. family by a fresh independent copy keeps its law. -/
lemma map_update_infinitePi {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (p : Measure α)
    [IsProbabilityMeasure p] (j : ι) :
    ((Measure.infinitePi fun _ : ι => p).prod p).map (fun q => Function.update q.1 j q.2) =
      Measure.infinitePi fun _ : ι => p := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpi : MeasurableSet (Set.pi (s : Set ι) t) := .pi s.countable_toSet fun i _ => ht i
  rw [Measure.map_apply measurable_update' hpi]
  by_cases hj : j ∈ s
  · have e : (fun q : (ι → α) × α => Function.update q.1 j q.2) ⁻¹' Set.pi (s : Set ι) t
        = Set.pi ((s.erase j : Finset ι) : Set ι) t ×ˢ t j := by
      ext ⟨w, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i hi.2
          rwa [Function.update_of_ne hi.1] at this
        · have := h j hj
          rwa [Function.update_self] at this
      · rintro ⟨h1, h2⟩ i hi
        by_cases hij : i = j
        · subst hij
          rwa [Function.update_self]
        · rw [Function.update_of_ne hij]
          exact h1 i ⟨hij, hi⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
    exact Finset.prod_erase_mul s (fun i => p (t i)) hj
  · have e : (fun q : (ι → α) × α => Function.update q.1 j q.2) ⁻¹' Set.pi (s : Set ι) t
        = Set.pi (s : Set ι) t ×ˢ Set.univ := by
      ext ⟨w, a⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (fun h : i = j => hj (h ▸ hi))]
    rw [e, Measure.prod_prod, measure_univ, mul_one, Measure.infinitePi_pi _ fun i _ => ht i]

/-- If `E` does not depend on the coordinate `j`, then that coordinate is independent of `E`. -/
lemma setLIntegral_coord {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] (p : Measure α)
    [IsProbabilityMeasure p] (j : ι) {E : Set (ι → α)} (hE : MeasurableSet E)
    (hinv : ∀ w a, Function.update w j a ∈ E ↔ w ∈ E) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in E, f (w j) ∂Measure.infinitePi (fun _ : ι => p)
      = Measure.infinitePi (fun _ : ι => p) E * ∫⁻ a, f a ∂p := by
  have hF : Measurable (E.indicator fun w : ι → α => f (w j)) :=
    (hf.comp (measurable_pi_apply j)).indicator hE
  have e : ∀ q : (ι → α) × α, E.indicator (fun w => f (w j)) (Function.update q.1 j q.2)
      = E.indicator 1 q.1 * f q.2 := by
    intro q
    by_cases h : q.1 ∈ E
    · rw [Set.indicator_of_mem ((hinv _ _).2 h), Set.indicator_of_mem h, Function.update_self,
        Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (fun h' => h ((hinv _ _).1 h')), Set.indicator_of_notMem h, zero_mul]
  calc ∫⁻ w in E, f (w j) ∂Measure.infinitePi (fun _ : ι => p)
      = ∫⁻ w, E.indicator (fun w => f (w j)) w ∂Measure.infinitePi (fun _ : ι => p) :=
        (lintegral_indicator hE _).symm
    _ = ∫⁻ q, E.indicator (fun w => f (w j)) (Function.update q.1 j q.2)
          ∂(Measure.infinitePi (fun _ : ι => p)).prod p := by
        conv_lhs => rw [← map_update_infinitePi p j]
        exact lintegral_map hF measurable_update'
    _ = ∫⁻ q, E.indicator 1 q.1 * f q.2 ∂(Measure.infinitePi (fun _ : ι => p)).prod p :=
        lintegral_congr e
    _ = _ := by
        rw [lintegral_prod_mul (measurable_one.indicator hE).aemeasurable hf.aemeasurable,
          lintegral_indicator_one hE]

variable {d : ℕ} {α : Type} (pick : α → Option (Site d)) (next : α → Instr d → α) (a0 : α)

/-- The state after `k` steps, for the instructions indexed by the pairs of a site and a number. -/
def run (k : ℕ) (w : Site d × ℕ → Instr d) : α × (Site d → ℕ) :=
  runState d pick next a0 (fun y n => w (y, n)) k

/-- One step from the state `s`. -/
def step (s : α × (Site d → ℕ)) (w : Site d × ℕ → Instr d) : α × (Site d → ℕ) :=
  match pick s.1 with
  | none => s
  | some x => (next s.1 (w (x, s.2 x)), Function.update s.2 x (s.2 x + 1))

lemma run_succ (k : ℕ) (w : Site d × ℕ → Instr d) :
    run pick next a0 (k + 1) w = step pick next (run pick next a0 k w) w := rfl

lemma finite_range_run (k : ℕ) : (Set.range (run pick next a0 k)).Finite := by
  induction k with
  | zero =>
    exact (Set.finite_singleton (a0, fun _ => 0)).subset (by rintro _ ⟨w, rfl⟩; rfl)
  | succ k ih =>
    have h : ∀ s : α × (Site d → ℕ), (Set.range (step pick next s)).Finite := by
      intro s
      rcases hp : pick s.1 with _ | x
      · refine (Set.finite_singleton s).subset ?_
        rintro _ ⟨w, rfl⟩
        simp only [step, hp, Set.mem_singleton_iff]
      · refine (Set.finite_range fun i : Instr d =>
          (next s.1 i, Function.update s.2 x (s.2 x + 1))).subset ?_
        rintro _ ⟨w, rfl⟩
        exact ⟨w (x, s.2 x), by simp only [step, hp]⟩
    refine (ih.biUnion fun s _ => h s).subset ?_
    rintro _ ⟨w, rfl⟩
    rw [run_succ]
    exact Set.mem_biUnion (Set.mem_range_self w) (Set.mem_range_self w)

lemma measurableSet_step (s s' : α × (Site d → ℕ)) : MeasurableSet {w | step pick next s w = s'} := by
  rcases hp : pick s.1 with _ | x
  · have e : {w | step pick next s w = s'} = {_w | s = s'} := by
      ext w
      simp only [step, hp]
    rw [e]
    exact MeasurableSet.const _
  · have e : {w | step pick next s w = s'} = (fun w : Site d × ℕ → Instr d => w (x, s.2 x)) ⁻¹'
        {i | (next s.1 i, Function.update s.2 x (s.2 x + 1)) = s'} := by
      ext w
      simp only [step, hp, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [e]
    exact measurable_pi_apply _ trivial

lemma measurableSet_run (k : ℕ) (s : α × (Site d → ℕ)) : MeasurableSet {w | run pick next a0 k w = s} := by
  induction k generalizing s with
  | zero => exact MeasurableSet.const ((a0, fun _ => 0) = s)
  | succ k ih =>
    have e : {w | run pick next a0 (k + 1) w = s}
        = ⋃ s0 ∈ Set.range (run pick next a0 k), {w | run pick next a0 k w = s0} ∩ {w | step pick next s0 w = s} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, run_succ]
      constructor
      · exact fun h => ⟨_, Set.mem_range_self w, rfl, h⟩
      · rintro ⟨s0, -, h0, h⟩
        rwa [h0]
    rw [e]
    exact MeasurableSet.biUnion (finite_range_run pick next a0 k).countable
      fun s0 _ => (ih s0).inter (measurableSet_step pick next s0 s)

lemma measurable_comp_run {β : Type*} [MeasurableSpace β] (G : α × (Site d → ℕ) → β) (k : ℕ) :
    Measurable fun w => G (run pick next a0 k w) := by
  intro T _
  have e : (fun w => G (run pick next a0 k w)) ⁻¹' T
      = ⋃ s ∈ Set.range (run pick next a0 k) ∩ G ⁻¹' T, {w | run pick next a0 k w = s} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · exact fun h => ⟨_, ⟨Set.mem_range_self w, h⟩, rfl⟩
    · rintro ⟨s, ⟨-, h⟩, h'⟩
      rwa [h']
  rw [e]
  exact MeasurableSet.biUnion ((finite_range_run pick next a0 k).inter_of_left _).countable
    fun s _ => measurableSet_run pick next a0 k s

/-- The numbers of used instructions only increase. -/
lemma used_le_succ (k : ℕ) (w : Site d × ℕ → Instr d) (y : Site d) :
    (run pick next a0 k w).2 y ≤ (run pick next a0 (k + 1) w).2 y := by
  rw [run_succ]
  unfold step
  split
  · exact le_rfl
  · next x _ =>
    dsimp only
    rw [Function.update_apply]
    split_ifs with h
    · subst h
      exact Nat.le_succ _
    · exact le_rfl

/-- The run depends only on the instructions which it has used. -/
lemma run_congr (k : ℕ) (w w' : Site d × ℕ → Instr d)
    (h : ∀ y n, n < (run pick next a0 k w).2 y → w' (y, n) = w (y, n)) :
    run pick next a0 k w' = run pick next a0 k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 := ih fun y n hn => h y n (hn.trans_le (used_le_succ pick next a0 k w y))
    rw [run_succ, run_succ, h0]
    rcases hp : pick (run pick next a0 k w).1 with _ | x
    · simp only [step, hp]
    · have hx : w' (x, (run pick next a0 k w).2 x) = w (x, (run pick next a0 k w).2 x) := by
        refine h _ _ ?_
        rw [run_succ]
        simp only [step, hp, Function.update_self]
        exact Nat.lt_succ_self _
      simp only [step, hp, hx]

/-- The integral as a sum over the values of the run. -/
lemma lintegral_eq_sum (μ : Measure (Site d × ℕ → Instr d)) (k : ℕ) (F : (Site d × ℕ → Instr d) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ w, F w ∂μ = ∑ s ∈ (finite_range_run pick next a0 k).toFinset,
      ∫⁻ w in {w | run pick next a0 k w = s}, F w ∂μ := by
  classical
  have e : ∀ w, F w = ∑ s ∈ (finite_range_run pick next a0 k).toFinset,
      {w | run pick next a0 k w = s}.indicator F w := by
    intro w
    rw [Finset.sum_eq_single (run pick next a0 k w)]
    · exact (Set.indicator_of_mem (show w ∈ {w' | run pick next a0 k w' = run pick next a0 k w} from rfl) F).symm
    · intro s _ hs
      exact Set.indicator_of_notMem (show w ∉ {w' | run pick next a0 k w' = s} from fun h => hs (Eq.symm h)) F
    · intro h
      exact absurd ((finite_range_run pick next a0 k).mem_toFinset.2 (Set.mem_range_self w)) h
  rw [lintegral_congr e, lintegral_finsetSum _ fun s _ => hF.indicator (measurableSet_run pick next a0 k s)]
  exact Finset.sum_congr rfl fun s _ => lintegral_indicator (measurableSet_run pick next a0 k s) _

end Run

theorem run_holds : RunStatement := by
  intro d lam hd hlam α pick next a0 Φ k
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hcurry : Measurable fun ins : Site d → ℕ → Instr d => fun j : Site d × ℕ => ins j.1 j.2 :=
    measurable_pi_iff.2 fun j => (measurable_pi_apply j.2).comp (measurable_pi_apply j.1)
  have hflat : ∀ F : (Site d → ℕ → Instr d) → ℝ≥0∞, Measurable F →
      ∫⁻ ins, F ins ∂instrMeasure d lam
        = ∫⁻ w, F (fun y n => w (y, n)) ∂Measure.infinitePi (fun _ : Site d × ℕ => instrLaw d lam) := by
    intro F hF
    have h := Measure.infinitePi_map_curry (fun (_ : Site d) (_ : ℕ) => instrLaw d lam)
    unfold instrMeasure
    rw [← h]
    exact lintegral_map hF (MeasurableEquiv.curry (Site d) ℕ (Instr d)).measurable
  have hm : ∀ (G : α × (Site d → ℕ) → ℝ≥0∞) (k : ℕ),
      Measurable fun ins => G (runState d pick next a0 ins k) := fun G k =>
    (Run.measurable_comp_run pick next a0 G k).comp hcurry
  refine ⟨hm (fun s => Φ s.1) k, ?_⟩
  set μ := Measure.infinitePi (fun _ : Site d × ℕ => instrLaw d lam) with hμ
  rw [hflat _ (hm (fun s => Φ s.1) (k + 1)),
    hflat _ (hm (fun s => stepMean d lam pick next Φ s.1) k)]
  change ∫⁻ w, Φ (Run.run pick next a0 (k + 1) w).1 ∂μ
    = ∫⁻ w, stepMean d lam pick next Φ (Run.run pick next a0 k w).1 ∂μ
  rw [Run.lintegral_eq_sum pick next a0 μ k _ (Run.measurable_comp_run pick next a0 (fun s => Φ s.1) (k + 1)),
    Run.lintegral_eq_sum pick next a0 μ k _
      (Run.measurable_comp_run pick next a0 (fun s => stepMean d lam pick next Φ s.1) k)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hE := Run.measurableSet_run pick next a0 k s
  have hR : ∫⁻ w in {w | Run.run pick next a0 k w = s}, stepMean d lam pick next Φ (Run.run pick next a0 k w).1 ∂μ
      = μ {w | Run.run pick next a0 k w = s} * stepMean d lam pick next Φ s.1 := by
    rw [setLIntegral_congr_fun hE (g := fun _ => stepMean d lam pick next Φ s.1) fun w hw => by
      rw [show Run.run pick next a0 k w = s from hw], setLIntegral_const, mul_comm]
  rw [hR]
  rcases hp : pick s.1 with _ | x
  · have e : stepMean d lam pick next Φ s.1 = Φ s.1 := by simp only [stepMean, hp]
    rw [setLIntegral_congr_fun hE (g := fun _ => Φ s.1) fun w hw => by
      rw [Run.run_succ, show Run.run pick next a0 k w = s from hw]
      simp only [Run.step, hp], setLIntegral_const, e, mul_comm]
  · have e : stepMean d lam pick next Φ s.1 = ∫⁻ i, Φ (next s.1 i) ∂instrLaw d lam := by
      simp only [stepMean, hp]
    have hinv : ∀ (w : Site d × ℕ → Instr d) (i : Instr d),
        Function.update w (x, s.2 x) i ∈ {w | Run.run pick next a0 k w = s}
          ↔ w ∈ {w | Run.run pick next a0 k w = s} := by
      intro w i
      have hne : ∀ y n, n < s.2 y → Function.update w (x, s.2 x) i (y, n) = w (y, n) := by
        intro y n hn
        refine Function.update_of_ne (fun h => ?_) _ _
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact lt_irrefl _ hn
      constructor
      · intro h
        have h' : Run.run pick next a0 k (Function.update w (x, s.2 x) i) = s := h
        have := Run.run_congr pick next a0 k (Function.update w (x, s.2 x) i) w
          fun y n hn => (hne y n (by rwa [h'] at hn)).symm
        exact this.trans h'
      · intro h
        have h' : Run.run pick next a0 k w = s := h
        have := Run.run_congr pick next a0 k w (Function.update w (x, s.2 x) i)
          fun y n hn => hne y n (by rwa [h'] at hn)
        exact this.trans h'
    rw [setLIntegral_congr_fun hE (g := fun w => Φ (next s.1 (w (x, s.2 x)))) fun w hw => by
      rw [Run.run_succ, show Run.run pick next a0 k w = s from hw]
      simp only [Run.step, hp], e, hμ]
    exact Run.setLIntegral_coord (instrLaw d lam) (x, s.2 x) hE hinv
      (f := fun i => Φ (next s.1 i)) (measurable_from_top)

end ArwExcursions
