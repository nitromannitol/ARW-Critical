/-
The limit in the side of the torus. A count in `ℕ ∪ {∞}` has for its mean the sum of the
probabilities that it exceeds `m`. On the torus these probabilities are those of the walk on
`ℤ^d` once the side is large, and they have a summable bound which does not depend on the side.
This gives the means of the number of visited sites and of the number of jumps.
-/
import HighDimSeeded.Lower.Cuts.Limit
import HighDimSeeded.Lower.Proofs.Shared.WalkHeld

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

open WalkHeld

/-- A count is the number of `m` below it. -/
private lemma coe_eq_tsum (x : ℕ∞) :
    (x : ℝ≥0∞) = ∑' m : ℕ, if (m : ℕ∞) < x then 1 else 0 := by
  induction x using ENat.recTopCoe with
  | top => simp [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe k =>
    rw [tsum_eq_sum (s := Finset.range k) fun m hm => ite_eq_right
        (by rw [Nat.cast_lt]; exact fun h => hm (Finset.mem_range.2 h)),
      Finset.sum_congr rfl fun m hm => ite_eq_left (Nat.cast_lt.2 (Finset.mem_range.1 hm))]
    simp

/-- The mean of a count is the sum of its tail. -/
private lemma lintegral_coe {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℕ∞)
    (hf : ∀ m : ℕ, NullMeasurableSet {ω | (m : ℕ∞) < f ω} μ) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ = ∑' m : ℕ, μ {ω | (m : ℕ∞) < f ω} := by
  have h : ∀ ω, (f ω : ℝ≥0∞)
      = ∑' m : ℕ, {ω | (m : ℕ∞) < f ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [coe_eq_tsum]
    exact tsum_congr fun m => by simp [Set.indicator_apply]
  simp only [h]
  rw [lintegral_tsum fun m => aemeasurable_const.indicator₀ (hf m)]
  exact tsum_congr fun m => lintegral_indicator_one₀ (hf m)

/-- Counts which agree in their tail below `n` and have a summable bound on the tail: the means
converge. -/
private lemma tendsto_means {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : ℕ → Ω → ℕ∞) (g : Ω → ℕ∞) (c : ℕ → ℝ) (hc : Summable c) (hc0 : ∀ m, 0 ≤ c m)
    (hf : ∀ (n m : ℕ), NullMeasurableSet {ω | (m : ℕ∞) < f n ω} μ)
    (hfc : ∀ (n m : ℕ), μ {ω | (m : ℕ∞) < f n ω} ≤ ENNReal.ofReal (c m))
    (heq : ∀ (n m : ℕ), m ≤ n → {ω | (m : ℕ∞) < f n ω} = {ω | (m : ℕ∞) < g ω}) :
    ∫⁻ ω, (g ω : ℝ≥0∞) ∂μ ≠ ⊤ ∧
      Tendsto (fun n => (∫⁻ ω, (f n ω : ℝ≥0∞) ∂μ).toReal) atTop
        (𝓝 (∫⁻ ω, (g ω : ℝ≥0∞) ∂μ).toReal) := by
  have hg : ∀ m : ℕ, NullMeasurableSet {ω | (m : ℕ∞) < g ω} μ := fun m =>
    heq m m le_rfl ▸ hf m m
  have hgc : ∀ m : ℕ, μ {ω | (m : ℕ∞) < g ω} ≤ ENNReal.ofReal (c m) := fun m =>
    heq m m le_rfl ▸ hfc m m
  have hreal : ∀ h : Ω → ℕ∞, (∀ m : ℕ, NullMeasurableSet {ω | (m : ℕ∞) < h ω} μ) →
      (∫⁻ ω, (h ω : ℝ≥0∞) ∂μ).toReal = ∑' m : ℕ, μ.real {ω | (m : ℕ∞) < h ω} := by
    intro h hh
    rw [lintegral_coe μ h hh, ENNReal.tsum_toReal_eq fun m => measure_ne_top _ _]
    rfl
  constructor
  · rw [lintegral_coe μ g hg]
    exact ne_top_of_le_ne_top hc.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hgc)
  · rw [hreal g hg]
    simp only [fun n => hreal (f n) (hf n)]
    refine tendsto_tsum_of_dominated_convergence hc (fun m => ?_)
      (Eventually.of_forall fun n m => ?_)
    · exact tendsto_const_nhds.congr' <| (eventually_ge_atTop m).mono fun n hn => by
        simp only [heq n m hn]
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (hc0 m) (hfc n m)

theorem TorusSumStmt_holds : TorusSumStmt := by
  classical
  intro walk least meas stab same tail d lam r p hd hlam hr hp
  have hp1 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hpI : p ∈ Set.Ico (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  have hI : IsProbabilityMeasure (instrLaw d lam) := isProbabilityMeasure_instrLaw d lam hd hlam
  have hA : IsProbabilityMeasure (coin r) := by
    have : coin01 r = coin r := by rw [coin01, min_eq_left hr.2, max_eq_right hr.1]
    rw [← this]
    infer_instance
  have hprob : IsProbabilityMeasure (lawK d lam r p) := by unfold lawK lawKV; infer_instance
  have same := fun n => same d n lam r p hd hlam hr hp1
  set c : ℕ → ℝ := fun m => 3 * (3 / 4) ^ m with hcdef
  have hc : Summable c := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3
  have hc0 : ∀ m, 0 ≤ c m := fun m => by positivity
  have htail := fun (n m : ℕ) => tail least stab (Torus d n) d tstep lam r p hd hlam hr hp 0 m
  -- an event of the torus, seen on `ℤ^d`
  have hpull : ∀ (n : ℕ) (s : Set (KEnvV (Torus d n) d)),
      lawK d lam r p (torusEnv d n ⁻¹' s) ≤ lawT d n lam r p s := by
    intro n s
    rw [← (same n).1.map_eq]
    exact Measure.le_map_apply (same n).1.measurable.aemeasurable s
  have hTsum : ∀ n : ℕ, Tsum lam r p (Finsupp.single (0 : Torus d n) 1)
      = (∫⁻ κ, (RK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ) : ℝ≥0∞)
          ∂lawK d lam r p).toReal := by
    intro n
    have hprobT : IsProbabilityMeasure (lawT d n lam r p) := by unfold lawT lawKV; infer_instance
    set α : Torus d n →₀ ℕ := Finsupp.single 0 1 with hα
    have hQ : ∀ v : Torus d n, Qf lam r p α {v}
        = (lawT d n lam r p {κ | v ∈ VisitedK tstep α κ}).toReal := by
      intro v
      have e : visT α ∅ v = {κ : KEnvV (Torus d n) d | v ∈ VisitedK tstep α κ} := by
        ext κ
        simp [visT, visitedK_eq]
      have e' : ∀ κ : KEnvV (Torus d n) d, ind (visT α ∅ v) κ
          = {κ : KEnvV (Torus d n) d | v ∈ VisitedK tstep α κ}.indicator 1 κ := fun κ => by
        rw [e]; rfl
      simp only [Qf, Lf, Finset.prod_singleton, Finset.prod_empty, mul_one, e']
      exact integral_indicator_one (measurableSet_visitedK tstep α v)
    have hsum : ∀ κ : KEnvV (Torus d n) d, (RK tstep α κ : ℝ≥0∞)
        = ∑ v, {κ : KEnvV (Torus d n) d | v ∈ VisitedK tstep α κ}.indicator
            (fun _ => (1 : ℝ≥0∞)) κ := by
      intro κ
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      rw [← Finset.natCast_card_filter, RK, ← ENat.toENNReal_coe,
        ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_filter_univ]
      rfl
    have hR : Measurable fun κ : KEnvV (Torus d n) d => (RK tstep α κ : ℝ≥0∞) :=
      (measurable_of_countable (fun k : ℕ∞ => (k : ℝ≥0∞))).comp (measurable_RK tstep α)
    rw [(same n).1.lintegral_comp hR]
    simp only [Tsum, hQ, hsum]
    have hvis := fun v : Torus d n => measurableSet_visitedK (d := d) tstep α v
    rw [lintegral_finsetSum _ fun v _ => measurable_const.indicator (hvis v),
      ENNReal.toReal_sum fun v _ => by
        rw [lintegral_indicator_const (hvis v), one_mul]; exact measure_ne_top _ _]
    exact Finset.sum_congr rfl fun v _ => by
      rw [lintegral_indicator_const (hvis v), one_mul]
  obtain ⟨hm, -⟩ := walk d lam r p false hd hlam hr hp1
  have hR := tendsto_means (lawK d lam r p)
    (fun n κ => RK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ))
    (fun κ => RK nbr (Finsupp.single (0 : Site d) 1) κ) c hc hc0
    (fun n m => (((measurable_RK tstep (Finsupp.single (0 : Torus d n) 1)).comp
        (same n).1.measurable)
      (Set.to_countable (Set.Ioi (m : ℕ∞))).measurableSet).nullMeasurableSet)
    (fun n m => (hpull n {κ | (m : ℕ∞) < RK tstep (Finsupp.single (0 : Torus d n) 1) κ}).trans
      (htail n m).1)
    (fun n m h => Set.ext fun κ => ((same n).2 κ m h).1)
  -- the jumps
  have hH : ∀ n : ℕ, Measurable fun κ : KEnvV (Torus d n) d =>
      jumpsW κ (holdT (Finsupp.single (0 : Torus d n) 1) ∅ κ).2 := by
    intro n
    unfold holdT
    exact measurable_jumpsW_holdK tstep (Finsupp.single (0 : Torus d n) 1) Set.univ
      ↑(∅ : Finset (Torus d n))
  have hae : ∀ n : ℕ, ∀ᵐ κ ∂lawT d n lam r p,
      (JK tstep (Finsupp.single (0 : Torus d n) 1) κ : ℝ≥0∞)
        = jumpsW κ (holdT (Finsupp.single (0 : Torus d n) 1) ∅ κ).2 := by
    intro n
    unfold holdT
    rw [Finset.coe_empty]
    exact ae_jk_eq_jumps tstep (Finsupp.single (0 : Torus d n) 1) hd hlam hr hpI
  have haeK := fun n => (same n).1.quasiMeasurePreserving.ae (hae n)
  have hJm : ∀ (n m : ℕ), NullMeasurableSet
      {κ : KEnv d | (m : ℕ∞) < JK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ)}
      (lawK d lam r p) := by
    intro n m
    refine (measurableSet_lt (measurable_const (a := ((m : ℕ∞) : ℝ≥0∞)))
      ((hH n).comp (same n).1.measurable)).nullMeasurableSet.congr ?_
    refine (haeK n).mono fun κ h => ?_
    refine propext ?_
    change ((m : ℕ∞) : ℝ≥0∞) < jumpsW (torusEnv d n κ) _ ↔ (m : ℕ∞) < JK tstep _ _
    rw [← h, ENat.toENNReal_lt]
  have hJ := tendsto_means (lawK d lam r p)
    (fun n κ => JK tstep (Finsupp.single (0 : Torus d n) 1) (torusEnv d n κ))
    (fun κ => JK nbr (Finsupp.single (0 : Site d) 1) κ) c hc hc0 hJm
    (fun n m => (hpull n {κ | (m : ℕ∞) < JK tstep (Finsupp.single (0 : Torus d n) 1) κ}).trans
      (htail n m).2)
    (fun n m h => Set.ext fun κ => ((same n).2 κ m h).2)
  refine ⟨hR.1, hJ.1, hR.2.congr fun n => (hTsum n).symm, hJ.2.congr fun n => ?_⟩
  rw [← (same n).1.lintegral_comp (hH n)]
  exact congrArg ENNReal.toReal (lintegral_congr_ae (haeK n))

end ArwHighDim.Seeded.Lower.LowerCut
