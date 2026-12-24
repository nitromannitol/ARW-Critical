/-
One trial: `b` independent trees with truncated history. Chebyshev's inequality gives many
endpoints over each of the four target squares, Markov's inequality bounds the endpoints lost to
the visit cap, to discarded groups and to bad endpoint sites, and the pruned trees are then read
as an exploration.
-/
import HighDimSeeded.UpperTrialsRoot
import HighDimSeeded.Proofs.MeasTree

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-! ## The visit cap reads the generations up to `n` only -/

private theorem cap_congr {d b : ℕ} (k h n : ℕ) {ω ω' : Fin b → Marks d}
    (A : ∀ i v, gen v ≤ n → ω i v = ω' i v) : CapOK k h n ω ↔ CapOK k h n ω' := by
  classical
  have key : ∀ i : Fin b, ∀ j ∈ Finset.range (n + 1),
      countE (b := 1) j (fun ω' z => AliveT h ω' z.1 z.2) (fun _ => ω i) =
        countE (b := 1) j (fun ω' z => AliveT h ω' z.1 z.2) (fun _ => ω' i) := by
    intro i j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have B : ∀ (_ : Fin 1) v, gen v ≤ n → ω i v = ω' i v := fun _ v hv => A i v hv
    unfold countE
    congr 1
    refine Finset.filter_congr fun z hz => ?_
    have hz2 := gen_of_mem_genSet (Finset.mem_product.1 hz).2
    exact alive_congr h B _ _ (hz2.le.trans hjn)
  unfold CapOK
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (key i)]

/-- The count of a family of events which reads the generations up to `n` only is integrable. -/
private theorem integrable_count {d b n : ℕ} {P : (Fin b → Marks d) → Fin b × ℕ → Prop}
    (hP : ∀ ω ω' : Fin b → Marks d, (∀ i v, gen v ≤ n → ω i v = ω' i v) →
      ∀ z : Fin b × ℕ, z.2 ∈ genSet n → P ω z → P ω' z) (lam r : ℝ) :
    Integrable (fun ω => (countE n P ω : ℝ)) (bLaw d b lam r) :=
  integrable_countE n P fun z hz => measurableSet_of_congr (n := n) fun ω ω' A h => hP ω ω' A z hz h

/-! ## The endpoints of one tree and their two moments -/

open scoped Classical in
/-- The number of endpoints of one tree rooted at `x₀`. -/
private noncomputable def yone {d : ℕ} (h n : ℕ) (L : ℝ) (x₀ : Site d) (w w' : ℝ × ℝ)
    (ω : Marks d) : ℕ :=
  ((genSet n).filter fun k => Alive false h ω k ∧ nrm (proj2 (x₀ + pos ω k) - w') ≤ L ∧
    ∀ i ≤ n, nrm (proj2 (x₀ + pos ω (parent^[i] k)) - w) ≤ 27 * L).card

private theorem measurable_yone {d : ℕ} (h n : ℕ) (L : ℝ) (x₀ : Site d) (w w' : ℝ × ℝ) :
    Measurable fun ω : Marks d => (yone h n L x₀ w w' ω : ℝ) := by
  classical
  refine measurable_of_agree _ (2 ^ (n + 1)) fun ω ω' H => ?_
  unfold yone
  congr 2
  refine Finset.filter_congr fun k hk => ?_
  have hk' : k < 2 ^ (n + 1) := gen_lt_of_le (gen_of_mem_genSet hk).le
  have hag : ∀ j ≤ k, pos ω j = pos ω' j ∧ data false (h : ℕ∞) ω j = data false h ω' j :=
    fun j hj => agree_pos_data false h ω ω' j fun i hi => H i (by omega)
  have hp : ∀ i, pos ω (parent^[i] k) = pos ω' (parent^[i] k) :=
    fun i => (hag _ (iterate_parent_le i k)).1
  simp only [Alive, (hag k le_rfl).1, (hag k le_rfl).2, hp]

private theorem countE_endpoint {d b : ℕ} (h n : ℕ) (L : ℝ) (x : Fin b → Site d)
    (w w' : ℝ × ℝ) (ω : Fin b → Marks d) :
    countE n (Endpoint h n L x w w') ω = ∑ i, yone h n L (x i) w w' (ω i) := by
  classical
  unfold countE yone
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  refine if_congr ?_ rfl rfl
  simp only [Endpoint, AliveT, tpos, gen_of_mem_genSet hv, true_and]

private theorem yone_le_card {d : ℕ} (h n : ℕ) (L : ℝ) (x₀ : Site d) (w w' : ℝ × ℝ)
    (ω : Marks d) : yone h n L x₀ w w' ω ≤ (genSet n).card := by
  classical
  unfold yone
  exact Finset.card_filter_le _ _

private theorem memLp_yone {d : ℕ} (h n : ℕ) (L : ℝ) (x₀ : Site d) (w w' : ℝ × ℝ)
    (μ : Measure (Marks d)) [IsFiniteMeasure μ] :
    MemLp (fun ω => (yone h n L x₀ w w' ω : ℝ)) 2 μ := by
  refine MemLp.of_bound (measurable_yone h n L x₀ w w').aestronglyMeasurable
    ((genSet n).card : ℝ) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast yone_le_card h n L x₀ w w' ω

private theorem mean_lower {d h n : ℕ} {lam r L c : ℝ} {x₀ : Site d} {w w' : ℝ × ℝ}
    [IsFiniteMeasure (marksLaw d lam r 1)]
    (hP : ENNReal.ofReal c ≤ ProjectionGoal d h n lam r L x₀ w w') :
    c ≤ ∫ ω, (yone h n L x₀ w w' ω : ℝ) ∂marksLaw d lam r 1 := by
  classical
  have hint := (memLp_yone h n L x₀ w w' (marksLaw d lam r 1)).integrable one_le_two
  have h1 : ENNReal.ofReal (∫ ω, (yone h n L x₀ w w' ω : ℝ) ∂marksLaw d lam r 1) =
      ProjectionGoal d h n lam r L x₀ w w' := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
    unfold ProjectionGoal
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_natCast]
    rfl
  rw [← h1] at hP
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Nat.cast_nonneg _)).1 hP

open scoped Classical in
private theorem second_upper {d h n : ℕ} {lam r L B : ℝ} {x₀ : Site d} {w w' : ℝ × ℝ}
    (hS : (∫⁻ ω, (((genSet n).filter fun k => Alive false h ω k).card : ℝ≥0∞) ^ 2
      ∂marksLaw d lam r 1) ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    ∫ ω, (yone h n L x₀ w w' ω : ℝ) ^ 2 ∂marksLaw d lam r 1 ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    ((measurable_yone h n L x₀ w w').pow_const 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hB (le_trans (lintegral_mono fun ω => ?_) hS)
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine pow_le_pow_left' (Nat.cast_le.2 ?_) 2
  unfold yone
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun k _ hk => hk.1)

/-- Chebyshev's inequality for a sum of independent variables. -/
private theorem sum_lower {Ω : Type*} [MeasurableSpace Ω] {b : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Fin b → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) {a B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hmean : ∀ i, a ≤ ∫ x, f i x ∂μ)
    (hsec : ∀ i, ∫ x, f i x ^ 2 ∂μ ≤ B) :
    (Measure.pi fun _ : Fin b => μ).real {ω | ∑ i, f i (ω i) ≤ b * a / 2} ≤
      b * B / (b * a / 2) ^ 2 := by
  set ν := Measure.pi fun _ : Fin b => μ with hν
  set Y : (Fin b → Ω) → ℝ := ∑ i, fun ω => f i (ω i) with hY
  have hcomp : ∀ i, MemLp (fun ω : Fin b → Ω => f i (ω i)) 2 ν :=
    fun i => (hf i).comp_measurePreserving (measurePreserving_eval _ i)
  have hmem : MemLp Y 2 ν := memLp_finsetSum' _ fun i _ => hcomp i
  have hba : 0 < (b : ℝ) * a / 2 := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have hEY : (b : ℝ) * a ≤ ∫ ω, Y ω ∂ν := by
    have h1 : ∫ ω, Y ω ∂ν = ∑ i, ∫ x, f i x ∂μ := by
      simp only [hY, Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (hcomp i).integrable one_le_two]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_comp_eval (μ := fun _ : Fin b => μ) (i := i) (hf i).aestronglyMeasurable
    rw [h1]
    calc (b : ℝ) * a = ∑ _i : Fin b, a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hmean i
  have hVar : variance Y ν ≤ b * B := by
    rw [hY, hν, variance_sum_pi (μ := fun _ : Fin b => μ) hf]
    calc ∑ i, variance (f i) μ ≤ ∑ _i : Fin b, B :=
          Finset.sum_le_sum fun i _ =>
            le_trans (variance_le_expectation_sq (hf i).aestronglyMeasurable) (hsec i)
      _ = b * B := by simp
  have hsub : {ω | ∑ i, f i (ω i) ≤ b * a / 2} ⊆ {ω | (b : ℝ) * a / 2 ≤ |Y ω - ν[Y]|} := by
    intro ω hω
    have hω' : Y ω ≤ b * a / 2 := by
      simp only [hY, Finset.sum_apply]
      exact hω
    rw [Set.mem_ofPred_eq, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have h2 := le_trans (measure_mono (μ := ν) hsub) (meas_ge_le_variance_div_sq hmem hba)
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h3
  exact le_trans h3 (div_le_div_of_nonneg_right hVar (sq_nonneg _))

private theorem countE_split {d b : ℕ} (k h n : ℕ) (F U : Set (Site d)) (w w' : ℝ × ℝ) (L : ℝ)
    (x : Fin b → Site d) (ω : Fin b → Marks d) :
    countE n (Endpoint h n L x w w') ω ≤
      countE n (Clean k h n F U w w' L x) ω +
      (countE n (fun ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω) ω +
       countE n (fun ω z => Endpoint h n L x w w' ω z ∧ ¬ InteriorOK h n F U w L x ω z) ω +
       countE n (fun ω z => Endpoint h n L x w w' ω z ∧ InteriorOK h n F U w L x ω z ∧
         ¬ EndOK h n F U w L x ω z) ω) := by
  classical
  unfold countE
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases e1 : Endpoint h n L x w w' ω z
  · by_cases e2 : CapOK k h n ω
    · by_cases e3 : InteriorOK h n F U w L x ω z
      · by_cases e4 : EndOK h n F U w L x ω z
        · simp [Clean, e1, e2, e3, e4]
        · simp [Clean, e1, e2, e3, e4]
      · simp [Clean, e1, e2, e3]
    · simp only [e1, e2, not_false_eq_true, and_self, ite_true, ite_false, Clean, true_and,
        false_and]
      omega
  · simp [e1]

/-- Few endpoints: Chebyshev's inequality with the chosen number of trees. -/
private theorem few_le {d b h n : ℕ} {lam r L C' c₀ γ η : ℝ} (w w' : ℝ × ℝ)
    (x : Fin b → Site d) [IsProbabilityMeasure (marksLaw d lam r 1)]
    (hc₀ : 0 < c₀) (hη : 0 < η) (hC' : 0 < C') (hγ : 0 < γ) (hb : 0 < b) (hn : 1 ≤ (n : ℝ))
    (hbn : 64 * C' / (c₀ ^ 2 * η) * n ≤ b)
    (hmean : ∀ i, c₀ * γ ^ n ≤ ∫ ω, (yone h n L (x i) w w' ω : ℝ) ∂marksLaw d lam r 1)
    (hsec : ∀ i, ∫ ω, (yone h n L (x i) w w' ω : ℝ) ^ 2 ∂marksLaw d lam r 1 ≤
      C' * (n + 1) * (γ ^ n) ^ 2) :
    (bLaw d b lam r).real {ω | ∑ i, (yone h n L (x i) w w' (ω i) : ℝ) ≤
      b * (c₀ * γ ^ n) / 2} ≤ η / 8 := by
  have hcheb := sum_lower (marksLaw d lam r 1)
    (fun i ω => (yone h n L (x i) w w' ω : ℝ)) (fun i => memLp_yone _ _ _ _ _ _ _)
    (mul_pos hc₀ (pow_pos hγ n)) hb hmean hsec
  refine le_trans hcheb ?_
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hpn : 0 < γ ^ n := pow_pos hγ n
  rw [div_le_iff₀ (by positivity)]
  have h1 : C' * ((n : ℝ) + 1) ≤ η * b * c₀ ^ 2 / 32 := by
    have h2 := mul_le_mul_of_nonneg_right hbn (show 0 ≤ c₀ ^ 2 * η by positivity)
    have h3 : 64 * C' / (c₀ ^ 2 * η) * n * (c₀ ^ 2 * η) = 64 * C' * n := by
      field_simp
    have h4 : C' * ((n : ℝ) + 1) ≤ 2 * C' * n := by
      have := mul_le_mul_of_nonneg_left hn hC'.le
      linarith
    have h5 : (0 : ℝ) ≤ C' * n := by positivity
    linarith
  have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (b : ℝ) * (γ ^ n) ^ 2 by positivity)
  calc (b : ℝ) * (C' * (n + 1) * (γ ^ n) ^ 2)
      = C' * ((n : ℝ) + 1) * ((b : ℝ) * (γ ^ n) ^ 2) := by ring
    _ ≤ η * b * c₀ ^ 2 / 32 * ((b : ℝ) * (γ ^ n) ^ 2) := h5
    _ = η / 8 * ((b : ℝ) * (c₀ * γ ^ n) / 2) ^ 2 := by ring

/-- Markov's inequality for the sum of the three losses. -/
private theorem markov_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g l : Ω → ℕ) (hf : Integrable (fun ω => (f ω : ℝ)) μ)
    (hg : Integrable (fun ω => (g ω : ℝ)) μ) (hl : Integrable (fun ω => (l ω : ℝ)) μ)
    {A t ε : ℝ} (ht : 0 < t) (m1 : ∫ ω, (f ω : ℝ) ∂μ ≤ A) (m2 : ∫ ω, (g ω : ℝ) ∂μ ≤ A)
    (m3 : ∫ ω, (l ω : ℝ) ∂μ ≤ A) (hA : 3 * A = t * ε) :
    μ.real {ω | t ≤ (f ω : ℝ) + g ω + l ω} ≤ ε := by
  have hZi : Integrable (fun ω => (f ω : ℝ) + g ω + l ω) μ := (hf.add hg).add hl
  have hZ0 : 0 ≤ᵐ[μ] fun ω => (f ω : ℝ) + g ω + l ω := Eventually.of_forall fun ω => by
    dsimp only [Pi.zero_apply]
    positivity
  have hZint : ∫ ω, ((f ω : ℝ) + g ω + l ω) ∂μ ≤ 3 * A := by
    have h12 := integral_add hf hg
    have h123 := integral_add (hf.add hg) hl
    simp only [Pi.add_apply] at h123
    rw [h123, h12]
    linarith
  have h1 := le_trans (mul_meas_ge_le_integral_of_nonneg hZ0 hZi t) hZint
  rw [hA] at h1
  exact le_of_mul_le_mul_left h1 ht

/-- One target square: off an event of probability `η / 4` there are enough clean endpoints. -/
private theorem bad_le {d b k h n : ℕ} {lam r L C' c₀ γ η : ℝ} (F U : Set (Site d))
    (w w' : ℝ × ℝ) (x : Fin b → Site d) [IsProbabilityMeasure (marksLaw d lam r 1)]
    (hc₀ : 0 < c₀) (hη : 0 < η) (hC' : 0 < C') (hγ : 0 < γ) (hb : 0 < b) (hn : 1 ≤ (n : ℝ))
    (hbn : 64 * C' / (c₀ ^ 2 * η) * n ≤ b) (hQ : (Qh h : ℝ) ≤ c₀ * γ ^ n / 4)
    (hmean : ∀ i, c₀ * γ ^ n ≤ ∫ ω, (yone h n L (x i) w w' ω : ℝ) ∂marksLaw d lam r 1)
    (hsec : ∀ i, ∫ ω, (yone h n L (x i) w w' ω : ℝ) ^ 2 ∂marksLaw d lam r 1 ≤
      C' * (n + 1) * (γ ^ n) ^ 2)
    (m1 : ∫ ω, (countE n (fun ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω) ω : ℝ)
      ∂bLaw d b lam r ≤ c₀ * η / 96 * b * γ ^ n)
    (m2 : ∫ ω, (countE n (fun ω z => Endpoint h n L x w w' ω z ∧
      ¬ InteriorOK h n F U w L x ω z) ω : ℝ) ∂bLaw d b lam r ≤ c₀ * η / 96 * b * γ ^ n)
    (m3 : ∫ ω, (countE n (fun ω z => Endpoint h n L x w w' ω z ∧ InteriorOK h n F U w L x ω z ∧
      ¬ EndOK h n F U w L x ω z) ω : ℝ) ∂bLaw d b lam r ≤ c₀ * η / 96 * b * γ ^ n) :
    (bLaw d b lam r).real {ω | ¬ Qh h * b ≤ countE n (Clean k h n F U w w' L x) ω} ≤ η / 4 := by
  have hν : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have i1 := integrable_count (d := d) (b := b) (n := n)
    (P := fun ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω)
    (fun ω ω' A z _ hz => ⟨endpoint_congr A hz.1,
      fun hc => hz.2 ((cap_congr k h n A).2 hc)⟩) lam r
  have i2 := integrable_count (d := d) (b := b) (n := n)
    (P := fun ω z => Endpoint h n L x w w' ω z ∧ ¬ InteriorOK h n F U w L x ω z)
    (fun ω ω' A z _ hz => ⟨endpoint_congr A hz.1,
      fun hc => hz.2 (interiorOK_congr (fun i v hv => (A i v hv).symm) hc)⟩) lam r
  have i3 := integrable_count (d := d) (b := b) (n := n)
    (P := fun ω z => Endpoint h n L x w w' ω z ∧ InteriorOK h n F U w L x ω z ∧
      ¬ EndOK h n F U w L x ω z)
    (fun ω ω' A z _ hz => ⟨endpoint_congr A hz.1, interiorOK_congr A hz.2.1,
      fun hc => hz.2.2 (endOK_congr (fun i v hv => (A i v hv).symm)
        (endpoint_congr A hz.1).1.le hc)⟩) lam r
  have hfew := few_le w w' x hc₀ hη hC' hγ hb hn hbn hmean hsec
  have hpos : 0 < c₀ * b * γ ^ n / 4 := by
    have := pow_pos hγ n
    positivity
  have hlost := markov_three (bLaw d b lam r) _ _ _ i1 i2 i3 (ε := η / 8) hpos m1 m2 m3
    (by ring)
  refine le_trans (measureReal_mono (μ := bLaw d b lam r) (s₂ :=
    {ω | ∑ i, (yone h n L (x i) w w' (ω i) : ℝ) ≤ b * (c₀ * γ ^ n) / 2} ∪
    {ω | c₀ * b * γ ^ n / 4 ≤
      (countE n (fun ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω) ω : ℝ) +
      (countE n (fun ω z => Endpoint h n L x w w' ω z ∧
        ¬ InteriorOK h n F U w L x ω z) ω : ℝ) +
      (countE n (fun ω z => Endpoint h n L x w w' ω z ∧ InteriorOK h n F U w L x ω z ∧
        ¬ EndOK h n F U w L x ω z) ω : ℝ)}) ?_) ?_
  · intro ω hω
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨c1, c2⟩ := hcon
    rw [Set.mem_ofPred_eq, not_le] at c1 c2
    refine hω ?_
    have hs := countE_split k h n F U w w' L x ω
    rw [countE_endpoint] at hs
    have hs' := (Nat.cast_le (α := ℝ)).2 hs
    simp only [Nat.cast_add, Nat.cast_sum] at hs'
    have h1 : (Qh h : ℝ) * b ≤ c₀ * γ ^ n / 4 * b := mul_le_mul_of_nonneg_right hQ hbR.le
    have h2 : (Qh h : ℝ) * b ≤ (countE n (Clean k h n F U w w' L x) ω : ℝ) := by linarith
    exact_mod_cast h2
  · refine le_trans (measureReal_union_le _ _) ?_
    linarith

/-! ## The trial -/

theorem TrialStmt_holds : TrialStmt := by
  classical
  intro hLP hSM hRR hPer hCap hInt hEnd hCouple lam hlam k h hk h4 hh ε hε hεk η hη
  have hh4 : 4 ≤ h := by omega
  obtain ⟨c₀, L₀, ρ₁, d₁, hc₀, hL₀, hρ₁, H1⟩ := hLP lam hlam h hh4
  obtain ⟨C, ρ₂, d₂, hρ₂, H2⟩ := hSM lam hlam h hh4
  obtain ⟨ρ₃, d₃, hρ₃, γp, Vp, hex, -, -⟩ := hPer lam hlam h hh4
  obtain ⟨hrh, -, hder⟩ := hRR lam hlam h hh4
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 1 := ⟨_, rfl⟩
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = 64 * C' / (c₀ ^ 2 * η) := ⟨_, rfl⟩
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = c₀ * η / 96 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max (max 1 (L₀ ^ 2)) (8 * (Qh h : ℝ) / c₀) := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by rw [hC']; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR0 : 0 < R₀ := by rw [hR₀]; positivity
  have hη'0 : 0 < η' := by rw [hη']; positivity
  have hK1 : 1 ≤ K := by rw [hK]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKL : L₀ ^ 2 ≤ K := by rw [hK]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hKQ : 8 * (Qh h : ℝ) / c₀ ≤ K := by rw [hK]; exact le_max_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  refine ⟨K, R₀, hK0, hR0, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun d => min (ε d) (tauOf d) := ⟨_, rfl⟩
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [he]
    simpa using hε.min tauOf_tendsto
  have htau : ∀ d : ℕ, 1 ≤ d → 0 < tauOf d ∧ tauOf d ≤ 1 / 2 := by
    intro d hd
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    unfold tauOf
    exact ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith)⟩
  have heb : ∀ᶠ d in atTop, tauOf d ^ k ≤ e d ∧ e d ≤ tauOf d := by
    filter_upwards [hεk, eventually_ge_atTop 1] with d hd hd1
    obtain ⟨t0, t1⟩ := htau d hd1
    rw [he]
    exact ⟨le_min hd (pow_le_of_le_one t0.le (by linarith) (by omega)), min_le_right _ _⟩
  have hr : Tendsto (fun d => rh d lam h + e d) atTop (𝓝 (sOf lam)) := by
    simpa using hrh.add he0
  have hnear : ∀ δ : ℝ, 0 < δ → ∀ᶠ d in atTop, |rh d lam h + e d - sOf lam| ≤ δ := by
    intro δ hδ
    filter_upwards [hr.eventually (Metric.closedBall_mem_nhds _ hδ)] with d hd
    simpa [Real.dist_eq] using hd
  have hIcc : ∀ᶠ d in atTop, rh d lam h + e d ∈ Set.Icc (0 : ℝ) 1 := by
    have hs0 : 0 < sOf lam := by unfold sOf; positivity
    have hs1 : sOf lam < 1 := by
      unfold sOf
      rw [div_lt_one (by positivity)]
      linarith
    filter_upwards [hr.eventually (Icc_mem_nhds hs0 hs1)] with d hd
    exact hd
  have hdata : ∀ᶠ d in atTop, e d ≠ 0 ∧ PerronData lam h d (rh d lam h + e d)
      (γp d (rh d lam h + e d)) (Vp d (rh d lam h + e d)) := by
    filter_upwards [heb, hnear ρ₃ hρ₃, eventually_ge_atTop d₃, eventually_ge_atTop 1]
      with d h1 h2 h3 h4
    exact ⟨(lt_of_lt_of_le (pow_pos (htau d h4).1 k) h1.1).ne', hex d h3 _ h2⟩
  have hslope : ∀ᶠ d in atTop, 1 / 2 < (γp d (rh d lam h + e d) - 1) / e d :=
    (hder e _ _ he0 hdata).eventually (lt_mem_nhds (by norm_num))
  have l1 := hCap lam hlam k h hk h4 hh K R₀ η' hK1 hR0 hη'0 e he0 heb
  have l2 := hInt lam hlam k h hk h4 hh K R₀ η' hK1 hR0 hη'0 e he0 heb
  have l3 := hEnd lam hlam k h hk h4 hh K R₀ η' hK1 hR0 hη'0 e he0 heb
  filter_upwards [l1, l2, l3, heb, hnear ρ₁ hρ₁, hnear ρ₂ hρ₂, hIcc, hdata, hslope,
    eventually_ge_atTop d₁, eventually_ge_atTop d₂, eventually_ge_atTop (2 ^ (h + 1)),
    eventually_ge_atTop 1] with d q1 q2 q3 heb hn1 hn2 hIcc hdata hslope hd1 hd2 hdh hd
  intro n L b w s U E hS hbE hE hfin hcard
  have hed : min (ε d) (tauOf d) = e d := by rw [he]
  have hn : n = ⌊K / e d⌋₊ := by rw [← hed]
  have hL : L = Real.sqrt (n / d) := rfl
  have hb : b = ⌈R₀ * n⌉₊ := rfl
  rw [hed]
  clear_value n L b
  obtain ⟨htd0, htd1⟩ := htau d hd
  have hed0 : 0 < e d := lt_of_lt_of_le (pow_pos htd0 k) heb.1
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the size of `n` and of `L`
  have hKe : 2 * (d : ℝ) * K ≤ K / e d := by
    rw [le_div_iff₀ hed0]
    calc 2 * (d : ℝ) * K * e d ≤ 2 * (d : ℝ) * K * tauOf d :=
          mul_le_mul_of_nonneg_left heb.2 (by positivity)
      _ = K := by
          unfold tauOf
          field_simp
  have hnlow : K / e d - 1 ≤ n := by
    have := Nat.lt_floor_add_one (K / e d)
    rw [← hn] at this
    linarith
  have hdK : 1 ≤ (d : ℝ) * K := by nlinarith
  have hnR : (1 : ℝ) ≤ n := by nlinarith
  have hnd : K ≤ (n : ℝ) / d := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hL1 : 1 ≤ L := by
    rw [hL, Real.one_le_sqrt]
    linarith
  have hLL : L₀ ≤ L := by
    rw [hL]
    calc L₀ = Real.sqrt (L₀ ^ 2) := (Real.sqrt_sq hL₀.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_trans hKL hnd)
  have hbn : R₀ * n ≤ b := by
    rw [hb]
    exact Nat.le_ceil _
  have hbR : (0 : ℝ) < b := lt_of_lt_of_le (mul_pos hR0 (by linarith)) hbn
  have hb0 : 0 < b := by exact_mod_cast hbR
  -- the eigenvalue
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = γp d (rh d lam h + e d) := ⟨_, rfl⟩
  have hPD : PerronData lam h d (rh d lam h + e d) γ (Vp d (rh d lam h + e d)) := by
    rw [hγ]
    exact hdata.2
  have hγe : e d / 2 ≤ γ - 1 := by
    have := (lt_div_iff₀ hed0).1 hslope
    rw [hγ]
    linarith
  have hγ1 : 1 ≤ γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hpow : K / 2 ≤ γ ^ n := by
    have h1 := one_add_mul_le_pow (a := γ - 1) (by linarith) n
    rw [add_sub_cancel] at h1
    have h2 : K - e d ≤ n * e d := by
      have := mul_le_mul_of_nonneg_right hnlow hed0.le
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ hed0.ne'] at this
    have h3 : (n : ℝ) * (e d / 2) ≤ n * (γ - 1) :=
      mul_le_mul_of_nonneg_left hγe (Nat.cast_nonneg _)
    have h4 : e d ≤ 1 := by linarith [heb.2]
    linarith
  have hQ : (Qh h : ℝ) ≤ c₀ * γ ^ n / 4 := by
    have h1 := (div_le_iff₀ hc₀).1 hKQ
    have h2 := mul_le_mul_of_nonneg_left hpow hc₀.le
    linarith
  -- the coupling
  obtain ⟨x, σ, N, hxE, hinj, hV, hprob⟩ := hCouple lam hlam k h hk h4 hh d n b
    (rh d lam h + e d) L hdh hIcc hL1 w s U E hS hbE hE
  refine ⟨σ, N, hV, le_trans ?_ hprob⟩
  obtain ⟨F, hF⟩ : ∃ F : Set (Site d), F = {y | s.bits y ≠ none} := ⟨_, rfl⟩
  rw [← hF]
  have hmemF : ∀ y, y ∈ F ↔ s.bits y ≠ none := fun y => by rw [hF]; rfl
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = rh d lam h + e d := ⟨_, rfl⟩
  rw [← hrd] at hPD hn1 hn2 ⊢
  have hμ : IsProbabilityMeasure (marksLaw d lam r 1) := by unfold marksLaw; infer_instance
  have hν : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  -- the premises of the three losses
  have p1 : ∀ i j, i ≠ j → Sh h < dist1 (x i) (x j) :=
    fun i j hij => hS.2.1 _ (hxE i) _ (hxE j) (hinj.ne hij)
  have p2 : ∀ i, x i ∉ F := fun i hi => (hmemF _).1 hi (hS.1 _ (hxE i)).2
  have p3 : ∀ i, ∀ y ∈ U, Sh h < dist1 (x i) y := fun i y hy => hS.2.2.1 _ (hxE i) y hy
  have p4 : ∀ i, {y | y ∈ F ∧ dist1 (x i) y ≤ Hh h}.encard ≤ (Qh h : ℕ∞) := by
    intro i
    simp only [hmemF]
    exact hS.2.2.2 _ (hxE i)
  have p5 : ∀ i, nrm (proj2 (x i) - w) ≤ L := fun i => hE _ (hxE i)
  have p6 : {y | (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.Finite := by
    simp only [hmemF]
    exact hfin
  have p7 : {y | (y ∈ F ∨ y ∈ U) ∧ nrm (proj2 y - w) ≤ 28 * L + 2 * Sh h}.ncard
      ≤ (2 * d) ^ (Bk k + 2) := by
    simp only [hmemF]
    exact hcard
  have key : ∀ w' ∈ targets w L, (bLaw d b lam r).real
      {ω | ¬ Qh h * b ≤ countE n (Clean k h n F U w w' L x) ω} ≤ η / 4 := by
    intro w' hw'
    have hww : nrm (w' - w) ≤ 10 * L := by
      have h10 : 0 ≤ 10 * L := by linarith
      simp only [targets, Set.mem_insert_iff, Set.mem_singleton_iff] at hw'
      rcases hw' with rfl | rfl | rfl | rfl <;>
        simp [nrm, abs_of_nonneg (show (0 : ℝ) ≤ L by linarith), h10]
    have hmean : ∀ i, c₀ * γ ^ n ≤
        ∫ ω, (yone h n L (x i) w w' ω : ℝ) ∂marksLaw d lam r 1 := fun i =>
      mean_lower (H1 d hd1 r hn1 γ _ hPD n L hL hLL (x i) w w' (p5 i) hww)
    have hsec : ∀ i, ∫ ω, (yone h n L (x i) w w' ω : ℝ) ^ 2 ∂marksLaw d lam r 1 ≤
        C' * (n + 1) * (γ ^ n) ^ 2 := by
      intro i
      refine second_upper (le_trans (H2 d hd2 r hn2 γ _ hPD hγ1 n)
        (ENNReal.ofReal_le_ofReal ?_)) (by positivity)
      rw [← pow_mul, mul_comm n 2]
      have : C ≤ C' := by rw [hC']; exact le_max_left _ _
      gcongr
    subst b L n r
    have m1 := q1 γ _ hPD F U w x p1 p2 p3 p4 p5 p6 p7 w' hw'
    have m2 := q2 γ _ hPD F U w x p1 p2 p3 p4 p5 p6 p7 w' hw'
    have m3 := q3 γ _ hPD F U w x p1 p2 p3 p4 p5 p6 p7 w' hw'
    rw [hη'] at m1 m2 m3
    exact bad_le F U w w' x hc₀ hη hC'0 hγ0 hb0 hnR (hR₀ ▸ hbn) hQ hmean hsec m1 m2 m3
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℝ × ℝ), T =
      {w + (10 * L, 0), w - (10 * L, 0), w + (0, 10 * L), w - (0, 10 * L)} := ⟨_, rfl⟩
  have hmemT : ∀ w', w' ∈ T ↔ w' ∈ targets w L := by
    intro w'
    simp [hT, targets]
  have hbad : (bLaw d b lam r).real
      (⋃ w' ∈ T, {ω | ¬ Qh h * b ≤ countE n (Clean k h n F U w w' L x) ω}) ≤ η := by
    refine le_trans (measureReal_biUnion_finset_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun w' hw' => key w' ((hmemT w').1 hw')) ?_
    have hc : T.card ≤ 4 := by rw [hT]; exact Finset.card_le_four
    have hcR : (T.card : ℝ) ≤ 4 := by exact_mod_cast hc
    rw [Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcR (show 0 ≤ η / 4 by positivity)
    linarith
  have hcover : (Set.univ : Set (Fin b → Marks d)) ⊆
      {ω | ∀ w' ∈ targets w L, Qh h * b ≤ countE n (Clean k h n F U w w' L x) ω} ∪
        ⋃ w' ∈ T, {ω | ¬ Qh h * b ≤ countE n (Clean k h n F U w w' L x) ω} := by
    intro ω _
    by_cases hω : ∀ w' ∈ targets w L, Qh h * b ≤ countE n (Clean k h n F U w w' L x) ω
    · exact Or.inl hω
    · right
      simp only [not_forall] at hω
      obtain ⟨w', hw', hlt⟩ := hω
      exact Set.mem_biUnion (x := w') ((hmemT w').2 hw') hlt
  have h1 := le_trans (measureReal_mono (μ := bLaw d b lam r) hcover) (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith

end ArwHighDim.Seeded
