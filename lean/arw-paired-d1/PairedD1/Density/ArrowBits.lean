import PairedD1.Density.LimitStatements

/-
Under `pileLaw p` the directions of the arrows are independent fair bits, over all sites and levels
(used in the lines 325 and 330-338 of the text), and the two bounds which the tests there need: a
maximal bound for the partial sums at one site, and Markov's inequality for a sum over the sites.
-/

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-- `+1/2` for an arrow to the right and `-1/2` for one to the left. -/
noncomputable def halfSign (a : Fin 1 × Bool) : ℝ := if a.2 = true then 1 / 2 else -(1 / 2)

/-- The signed half step of the `j`-th arrow at the site `y`. -/
noncomputable def abit (y : ℤ) (j : ℕ) (ω : SStacks 1) : ℝ := halfSign (ω.2 (pt y) j)

lemma measurable_halfSign : Measurable halfSign := measurable_of_finite _

lemma measurable_abit (y : ℤ) (j : ℕ) : Measurable (abit y j) :=
  measurable_halfSign.comp
    ((measurable_pi_apply j).comp ((measurable_pi_apply (pt y)).comp measurable_snd))

lemma pt_inj : Function.Injective pt := fun _ _ h => congrFun h 0

lemma dirErr_eq_sum (ω : SStacks 1) (y : ℤ) (l : ℕ) :
    dirErr ω y l = ∑ j ∈ Finset.range l, abit y j ω := by
  have h : ∀ j, abit y j ω
      = (if (ω.2 (pt y) j).2 = true then (1 : ℝ) else 0) - 1 / 2 := by
    intro j
    unfold abit halfSign
    split_ifs <;> norm_num
  simp only [dirErr, h, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

instance : IsProbabilityMeasure (ArwPoint.arrowLaw 1) := by
  constructor
  simp only [ArwPoint.arrowLaw, Nat.cast_one, mul_one, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, measure_univ, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, one_mul, nsmul_eq_mul]
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

instance : IsProbabilityMeasure (arrowMeasure 1) := by
  unfold arrowMeasure
  infer_instance

instance (p : ℝ≥0) : IsProbabilityMeasure (pileLaw p) := by
  unfold pileLaw
  infer_instance

lemma integral_halfSign : ∫ a, halfSign a ∂(ArwPoint.arrowLaw 1) = 0 := by
  unfold ArwPoint.arrowLaw
  rw [integral_finsetSum_measure fun a _ =>
    (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fintype.sum_bool, halfSign, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma map_arrow_eval (p : ℝ≥0) (x : Site 1) (j : ℕ) :
    MeasurePreserving (fun ω : SStacks 1 => ω.2 x j) (pileLaw p) (ArwPoint.arrowLaw 1) := by
  have h1 : MeasurePreserving (Prod.snd : SStacks 1 → _) (pileLaw p) (arrowMeasure 1) :=
    measurePreserving_snd
  have h2 := measurePreserving_eval_infinitePi
    (fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => ArwPoint.arrowLaw 1) x
  have h3 := measurePreserving_eval_infinitePi (fun _ : ℕ => ArwPoint.arrowLaw 1) j
  exact h3.comp (h2.comp h1)

/-- Independence of the arrows at different sites. -/
lemma iIndepFun_sites (p : ℝ≥0) :
    iIndepFun (fun (y : ℤ) (ω : SStacks 1) => ω.2 (pt y)) (pileLaw p) := by
  have h : iIndepFun (fun (x : Site 1) (a : Site 1 → ℕ → Fin 1 × Bool) => a x) (arrowMeasure 1) :=
    iIndepFun_infinitePi (P := fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => ArwPoint.arrowLaw 1)
      (X := fun _ a => a) fun _ => measurable_id
  have h' := h.precomp pt_inj
  have hmp : MeasurePreserving (Prod.snd : SStacks 1 → _) (pileLaw p) (arrowMeasure 1) :=
    measurePreserving_snd
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hs => ?_)
  have h'' := iIndepFun_iff_measure_inter_preimage_eq_mul.1 h' S hs
  have hm : ∀ i ∈ S, MeasurableSet ((fun a : Site 1 → ℕ → Fin 1 × Bool => a (pt i)) ⁻¹' sets i) :=
    fun i hi => measurable_pi_apply (pt i) (hs i hi)
  have e1 := hmp.measure_preimage
    (Finset.measurableSet_biInter S hm).nullMeasurableSet
  simp only [Set.preimage_iInter] at e1
  refine e1.trans (h''.trans (Finset.prod_congr rfl fun i hi => ?_))
  exact (hmp.measure_preimage (hm i hi).nullMeasurableSet).symm

/-- All the signed half steps, over all sites and levels, are independent. -/
lemma iIndepFun_abit (p : ℝ≥0) :
    iIndepFun (fun (q : ℤ × ℕ) (ω : SStacks 1) => abit q.1 q.2 ω) (pileLaw p) := by
  refine iIndepFun_uncurry' (X := fun y j ω => abit y j ω) measurable_abit ?_ fun y => ?_
  · exact (iIndepFun_sites p).comp (fun _ s j => halfSign (s j)) fun _ =>
      measurable_pi_iff.2 fun j => measurable_halfSign.comp (measurable_pi_apply j)
  · have h : iIndepFun (fun (j : ℕ) (s : ℕ → Fin 1 × Bool) => halfSign (s j))
        (Measure.infinitePi fun _ : ℕ => ArwPoint.arrowLaw 1) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ArwPoint.arrowLaw 1) (X := fun _ => halfSign)
        fun _ => measurable_halfSign
    have hmp : MeasurePreserving (fun ω : SStacks 1 => ω.2 (pt y)) (pileLaw p)
        (Measure.infinitePi fun _ : ℕ => ArwPoint.arrowLaw 1) :=
      (measurePreserving_eval_infinitePi
        (fun _ : Site 1 => Measure.infinitePi fun _ : ℕ => ArwPoint.arrowLaw 1) (pt y)).comp
        measurePreserving_snd
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hs => ?_
    have h'' := iIndepFun_iff_measure_inter_preimage_eq_mul.1 h S hs
    have hm : ∀ j ∈ S, MeasurableSet ((fun s : ℕ → Fin 1 × Bool => halfSign (s j)) ⁻¹' sets j) :=
      fun j hj => (measurable_halfSign.comp (measurable_pi_apply j)) (hs j hj)
    have e1 := hmp.measure_preimage (Finset.measurableSet_biInter S hm).nullMeasurableSet
    simp only [Set.preimage_iInter] at e1
    refine e1.trans (h''.trans (Finset.prod_congr rfl fun j hj => ?_))
    exact (hmp.measure_preimage (hm j hj).nullMeasurableSet).symm

lemma subG_abit (p : ℝ≥0) (y : ℤ) (j : ℕ) :
    HasSubgaussianMGF (abit y j) (1 / 4) (pileLaw p) := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := pileLaw p) (X := abit y j)
    (a := -(1 / 2)) (b := 1 / 2) (measurable_abit y j).aemeasurable
    (Eventually.of_forall fun ω => by
      unfold abit halfSign
      split_ifs <;> constructor <;> norm_num) (by
      have hmp := map_arrow_eval p (pt y) j
      have := integral_map (μ := pileLaw p) hmp.measurable.aemeasurable
        (f := halfSign) measurable_halfSign.aestronglyMeasurable
      rw [hmp.map_eq, integral_halfSign] at this
      exact this.symm)
  have e : ((‖(1 / 2 : ℝ) - -(1 / 2)‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    have h1 : (1 / 2 : ℝ) - -(1 / 2) = 1 := by norm_num
    rw [h1, nnnorm_one]
    norm_num
  rwa [e] at h

/-- A finite combination of the half steps is sub-Gaussian with a quarter of the sum of the squared
coefficients. -/
lemma subG_sum (p : ℝ≥0) (s : Finset (ℤ × ℕ)) (w : ℤ × ℕ → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ q ∈ s, w q * abit q.1 q.2 ω)
      (∑ q ∈ s, ‖w q‖₊ ^ 2 * (1 / 4)) (pileLaw p) := by
  refine HasSubgaussianMGF.sum_of_iIndepFun (X := fun q ω => w q * abit q.1 q.2 ω) ?_
    fun q _ => by
      have h := (subG_abit p q.1 q.2).const_mul (w q)
      convert h using 2
      refine NNReal.eq ?_
      change ‖w q‖ ^ 2 * (1 / 4 : ℝ) = w q ^ 2 * (1 / 4)
      rw [Real.norm_eq_abs, sq_abs]
  exact (iIndepFun_abit p).comp (fun q x => w q * x) fun q => measurable_const_mul (w q)

/-! ### The maximal bound at one site -/

/-- The sum of `k` half steps at the site `y`, from the level `s` on. -/
noncomputable def walkSum (y : ℤ) (s k : ℕ) (ω : SStacks 1) : ℝ :=
  ∑ j ∈ Finset.range k, abit y (s + j) ω

lemma measurable_walkSum (y : ℤ) (s k : ℕ) : Measurable (walkSum y s k) :=
  Finset.measurable_sum _ fun _ _ => measurable_abit _ _

/-- The same maximum, as a function of the arrows of one site. -/
noncomputable def siteMax (s n : ℕ) (v : ℕ → Fin 1 × Bool) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k =>
    |∑ j ∈ Finset.range k, halfSign (v (s + j))|

lemma measurable_siteMax (s n : ℕ) : Measurable (siteMax s n) := by
  have h := Finset.measurable_sup' (Finset.nonempty_range_add_one (n := n))
    (f := fun k (v : ℕ → Fin 1 × Bool) => |∑ j ∈ Finset.range k, halfSign (v (s + j))|)
    fun k _ => (Finset.measurable_sum _ fun _ _ =>
      measurable_halfSign.comp (measurable_pi_apply _)).abs
  have e : siteMax s n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k (v : ℕ → Fin 1 × Bool) => |∑ j ∈ Finset.range k, halfSign (v (s + j))|) := by
    funext v
    rw [Finset.sup'_apply]
    rfl
  rw [e]
  exact h

/-- `max_{k ≤ n} |S_{s+k} - S_s|`. -/
noncomputable def walkMax (y : ℤ) (s n : ℕ) (ω : SStacks 1) : ℝ := siteMax s n (ω.2 (pt y))

lemma measurable_walkMax (y : ℤ) (s n : ℕ) : Measurable (walkMax y s n) :=
  (measurable_siteMax s n).comp ((measurable_pi_apply (pt y)).comp measurable_snd)

lemma abs_walkSum_le (y : ℤ) (s n k : ℕ) (hk : k ≤ n) (ω : SStacks 1) :
    |walkSum y s k ω| ≤ walkMax y s n ω :=
  Finset.le_sup' (fun k => |∑ j ∈ Finset.range k, halfSign (ω.2 (pt y) (s + j))|)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

lemma walkMax_nonneg (y : ℤ) (s n : ℕ) (ω : SStacks 1) : 0 ≤ walkMax y s n ω :=
  (abs_nonneg _).trans (abs_walkSum_le y s n 0 (Nat.zero_le n) ω)

lemma dirErr_add (ω : SStacks 1) (y : ℤ) (s k : ℕ) :
    dirErr ω y (s + k) = dirErr ω y s + walkSum y s k ω := by
  rw [dirErr_eq_sum, dirErr_eq_sum, Finset.sum_range_add]
  rfl

/-- First passage: the bound for one sign `e` of the walk. -/
lemma walk_first (p : ℝ≥0) (y : ℤ) (s n : ℕ) (e t lam : ℝ) (he : e ^ 2 = 1) (hl : 0 ≤ lam) :
    pileLaw p {ω | ∃ k ≤ n, t ≤ e * walkSum y s k ω}
      ≤ ENNReal.ofReal (Real.exp (-(lam * t) + n * lam ^ 2 / 8)) := by
  set P := pileLaw p with hP
  set S : ℕ → SStacks 1 → ℝ := fun k ω => e * walkSum y s k ω with hS
  have hSm : ∀ k, Measurable (S k) := fun k => (measurable_walkSum y s k).const_mul e
  set A : ℕ → Set (SStacks 1) := fun k => {ω | t ≤ S k ω ∧ ∀ i < k, S i ω < t} with hA
  have hAm : ∀ k, MeasurableSet (A k) := by
    intro k
    have e1 : A k = {ω | t ≤ S k ω} ∩ ⋂ i ∈ Finset.range k, {ω | S i ω < t} := by
      ext ω
      simp [hA]
    rw [e1]
    exact (measurableSet_le measurable_const (hSm k)).inter
      (Finset.measurableSet_biInter _ fun i _ => measurableSet_lt (hSm i) measurable_const)
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd hi.1 (not_le.2 (hj.2 i h))
    · exact absurd hj.1 (not_le.2 (hi.2 j h))
  have hcover : {ω | ∃ k ≤ n, t ≤ S k ω} = ⋃ k ∈ Finset.range (n + 1), A k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨k, hk, h⟩
      have hex : ∃ m, t ≤ S m ω := ⟨k, h⟩
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun i hi => not_le.1 (Nat.find_min hex hi)⟩
      have := Nat.find_min' hex h
      omega
    · rintro ⟨k, hk, h⟩
      exact ⟨k, by omega, h.1⟩
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (lam * x)) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const_mul lam))
  -- the steps after the level `k` have exponential moment at least one
  have hone : ∀ k, k ≤ n → 1 ≤ ∫⁻ ω, f (S n ω - S k ω) ∂P := by
    intro k hk
    have e1 : ∀ ω, S n ω - S k ω
        = ∑ q ∈ (Finset.Ico k n).image (fun j => (y, s + j)), e * abit q.1 q.2 ω := by
      intro ω
      rw [Finset.sum_image (fun a _ b _ h => by
        have := (Prod.mk.inj h).2; omega), Finset.sum_Ico_eq_sub _ hk]
      simp only [hS, walkSum, Finset.mul_sum]
    have hg := subG_sum p ((Finset.Ico k n).image (fun j => (y, s + j))) (fun _ => e)
    have hD : Integrable (fun ω => S n ω - S k ω) P :=
      hg.integrable.congr (Eventually.of_forall fun ω => (e1 ω).symm)
    have h0 : ∫ ω, (S n ω - S k ω) ∂P = 0 := by
      have h1 : ∀ q : ℤ × ℕ, ∫ ω, abit q.1 q.2 ω ∂P = 0 := by
        intro q
        have hmp := map_arrow_eval p (pt q.1) q.2
        have := integral_map (μ := pileLaw p) hmp.measurable.aemeasurable
          (f := halfSign) measurable_halfSign.aestronglyMeasurable
        rw [hmp.map_eq, integral_halfSign] at this
        exact this.symm
      rw [integral_congr_ae (Eventually.of_forall e1),
        integral_finsetSum _ fun q _ => ((subG_abit p q.1 q.2).integrable.const_mul e)]
      exact Finset.sum_eq_zero fun q _ => by rw [integral_const_mul, h1, mul_zero]
    have hI : Integrable (fun ω => Real.exp (lam * (S n ω - S k ω))) P := by
      refine (hg.integrable_exp_mul lam).congr (Eventually.of_forall fun ω => ?_)
      simp only [e1]
    have hge : 1 ≤ ∫ ω, Real.exp (lam * (S n ω - S k ω)) ∂P := by
      have h2 : ∫ ω, (lam * (S n ω - S k ω) + 1) ∂P
          ≤ ∫ ω, Real.exp (lam * (S n ω - S k ω)) ∂P :=
        integral_mono ((hD.const_mul lam).add (integrable_const 1)) hI
          fun ω => Real.add_one_le_exp _
      rw [integral_add (hD.const_mul lam) (integrable_const 1), integral_const_mul, h0,
        mul_zero, zero_add, integral_const, probReal_univ, one_smul] at h2
      exact h2
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.one_le_ofReal.2 hge
  have htot : ∫⁻ ω, f (S n ω) ∂P ≤ ENNReal.ofReal (Real.exp (n * lam ^ 2 / 8)) := by
    have hg := subG_sum p ((Finset.range n).image (fun j => (y, s + j))) (fun _ => e)
    have e1 : ∀ ω, S n ω
        = ∑ q ∈ (Finset.range n).image (fun j => (y, s + j)), e * abit q.1 q.2 ω := by
      intro ω
      rw [Finset.sum_image (fun a _ b _ h => by
        have := (Prod.mk.inj h).2; omega)]
      simp only [hS, walkSum, Finset.mul_sum]
    have hI : Integrable (fun ω => Real.exp (lam * S n ω)) P := by
      refine (hg.integrable_exp_mul lam).congr (Eventually.of_forall fun ω => ?_)
      simp only [e1]
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := hg.mgf_le lam
    have e2 : mgf (fun ω => ∑ q ∈ (Finset.range n).image (fun j => (y, s + j)),
        e * abit q.1 q.2 ω) P lam = ∫ ω, Real.exp (lam * S n ω) ∂P := by
      unfold mgf
      simp only [e1]
    rw [e2] at h2
    refine h2.trans_eq (congrArg Real.exp ?_)
    rw [NNReal.coe_sum, Finset.sum_image (fun a _ b _ h => by
      have := (Prod.mk.inj h).2; omega), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hq : ‖e‖₊ ^ 2 = 1 := NNReal.eq (by
      rw [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs, he, NNReal.coe_one])
    rw [hq, one_mul]
    push_cast
    ring
  -- independence of the past of the level `k` and the steps after it
  have hsplit : ∀ k, k ≤ n →
      ENNReal.ofReal (Real.exp (lam * t)) * P (A k) ≤ ∫⁻ ω in A k, f (S n ω) ∂P := by
    intro k hk
    set past : Finset (ℤ × ℕ) := (Finset.range k).image fun j => (y, s + j) with hpast
    set fut : Finset (ℤ × ℕ) := (Finset.Ico k n).image fun j => (y, s + j) with hfut
    have hd : Disjoint past fut := by
      refine Finset.disjoint_left.2 fun q h1 h2 => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨b, hb, h⟩ := Finset.mem_image.1 h2
      have := (Prod.mk.inj h).2
      rw [Finset.mem_range] at ha
      rw [Finset.mem_Ico] at hb
      omega
    have hi := (iIndepFun_abit p).indepFun_finset past fut hd
      fun q => measurable_abit q.1 q.2
    have hmem : ∀ i ≤ k, ∀ j ∈ Finset.range i, (y, s + j) ∈ past := by
      intro i hi j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
    set V : ℕ → (past → ℝ) → ℝ := fun i v =>
      e * ∑ j ∈ Finset.range i, if h : (y, s + j) ∈ past then v ⟨_, h⟩ else 0 with hV
    have hVm : ∀ i, Measurable (V i) := by
      intro i
      refine (Finset.measurable_sum _ fun j _ => ?_).const_mul e
      by_cases h : (y, s + j) ∈ past
      · simp only [dite_eq_left h]; exact measurable_pi_apply _
      · simp only [dite_eq_right h]; exact measurable_const
    have hVS : ∀ i ≤ k, ∀ ω, V i (fun q => abit q.1.1 q.1.2 ω) = S i ω := by
      intro i hi ω
      refine congrArg (e * ·) (Finset.sum_congr rfl fun j hj => ?_)
      rw [dite_eq_left (hmem i hi j hj)]
    set B : Set (past → ℝ) := {v | t ≤ V k v} ∩ ⋂ i ∈ Finset.range k, {v | V i v < t} with hB
    have hBm : MeasurableSet B := (measurableSet_le measurable_const (hVm k)).inter
      (Finset.measurableSet_biInter _ fun i _ => measurableSet_lt (hVm i) measurable_const)
    set φ : (past → ℝ) → ℝ≥0∞ := B.indicator 1 with hφ
    set ψ : (fut → ℝ) → ℝ≥0∞ := fun v => f (e * ∑ q, v q) with hψ
    have hφm : Measurable φ := measurable_one.indicator hBm
    have hψm : Measurable ψ :=
      hfm.comp ((Finset.measurable_sum _ fun q _ => measurable_pi_apply q).const_mul e)
    have hAB : ∀ ω, φ (fun q => abit q.1.1 q.1.2 ω) = (A k).indicator 1 ω := by
      intro ω
      have h : (fun q : past => abit q.1.1 q.1.2 ω) ∈ B ↔ ω ∈ A k := by
        simp only [hB, hA, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
        rw [hVS k le_rfl]
        exact and_congr_right' (forall₂_congr fun i hi => by rw [hVS i hi.le])
      by_cases hω : ω ∈ A k
      · rw [hφ, Set.indicator_of_mem (h.2 hω), Set.indicator_of_mem hω]
        rfl
      · rw [hφ, Set.indicator_of_notMem (mt h.1 hω), Set.indicator_of_notMem hω]
    have hψS : ∀ ω, ψ (fun q => abit q.1.1 q.1.2 ω) = f (S n ω - S k ω) := by
      intro ω
      simp only [hψ]
      congr 1
      rw [Finset.sum_coe_sort fut (fun q => abit q.1 q.2 ω), hfut,
        Finset.sum_image (fun a _ b _ h => by have := (Prod.mk.inj h).2; omega),
        Finset.sum_Ico_eq_sub _ hk]
      simp only [hS, walkSum, mul_sub]
    have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (μ := P) (f := fun ω => φ (fun q : past => abit q.1.1 q.1.2 ω))
      (g := fun ω => ψ (fun q : fut => abit q.1.1 q.1.2 ω))
      (hφm.comp (measurable_pi_iff.2 fun q => measurable_abit _ _))
      (hψm.comp (measurable_pi_iff.2 fun q => measurable_abit _ _)) (hi.comp hφm hψm)
    simp only [Pi.mul_apply, hAB, hψS] at hprod
    have hPA : ∫⁻ ω, (A k).indicator 1 ω ∂P = P (A k) := lintegral_indicator_one (hAm k)
    rw [hPA] at hprod
    calc ENNReal.ofReal (Real.exp (lam * t)) * P (A k)
        ≤ ENNReal.ofReal (Real.exp (lam * t)) * (P (A k) * ∫⁻ ω, f (S n ω - S k ω) ∂P) := by
          gcongr
          exact le_mul_of_one_le_right' (hone k hk)
      _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * t))
            * ((A k).indicator 1 ω * f (S n ω - S k ω)) ∂P := by
          rw [← hprod, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ ω, (A k).indicator (fun ω => f (S n ω)) ω ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ A k
          · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul, hf]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h := mul_le_mul_of_nonneg_left hω.1 hl
            linarith [mul_sub lam (S n ω) (S k ω)]
          · simp [hω]
      _ = ∫⁻ ω in A k, f (S n ω) ∂P := lintegral_indicator (hAm k) _
  have hmain : ENNReal.ofReal (Real.exp (lam * t)) * P {ω | ∃ k ≤ n, t ≤ S k ω}
      ≤ ENNReal.ofReal (Real.exp (n * lam ^ 2 / 8)) := by
    rw [hcover, measure_biUnion_finset hdisj fun k _ => hAm k, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k hk => hsplit k
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans ?_
    rw [← lintegral_biUnion_finset hdisj fun k _ => hAm k]
    exact (setLIntegral_le_lintegral _ _).trans htot
  have hx : ENNReal.ofReal (Real.exp (lam * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (ENNReal.mul_le_mul_iff_right hx ENNReal.ofReal_ne_top).1 (hmain.trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

lemma walk_tail (p : ℝ≥0) (y : ℤ) (s n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    pileLaw p {ω | t ≤ walkMax y s n ω}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * t ^ 2 / n))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {ω | t ≤ walkMax y s n ω} ⊆ {ω | ∃ k ≤ n, t ≤ 1 * walkSum y s k ω}
      ∪ {ω | ∃ k ≤ n, t ≤ (-1) * walkSum y s k ω} := by
    intro ω hω
    have hω' : t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |walkSum y s k ω|) := hω
    obtain ⟨k, hk, h⟩ := (Finset.le_sup'_iff _).1 hω'
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rcases le_abs.1 h with h | h
    · exact Or.inl ⟨k, hk', by rwa [one_mul]⟩
    · exact Or.inr ⟨k, hk', by rwa [neg_one_mul]⟩
  have hb : ∀ e : ℝ, e ^ 2 = 1 → pileLaw p {ω | ∃ k ≤ n, t ≤ e * walkSum y s k ω}
      ≤ ENNReal.ofReal (Real.exp (-(2 * t ^ 2 / n))) := by
    intro e he
    refine (walk_first p y s n e t (4 * t / n) he (by positivity)).trans_eq ?_
    congr 2
    field_simp
    ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hb 1 (by norm_num)) (hb (-1) (by norm_num))).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1
  ring

/-- The square of the maximum over `n` steps has an exponential moment at the scale `n`. -/
lemma walk_sq_moment : ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : ℝ≥0) (y : ℤ) (s n : ℕ), 1 ≤ n →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (walkMax y s n ω ^ 2 / (2 * n))) ∂(pileLaw p)
      ≤ ENNReal.ofReal C := by
  have hsum : Summable fun m : ℕ => 2 * Real.exp 1 * Real.exp (-(m : ℝ)) :=
    Real.summable_exp_neg_nat.mul_left _
  refine ⟨max 1 (∑' m : ℕ, 2 * Real.exp 1 * Real.exp (-(m : ℝ))), le_max_left _ _,
    fun p y s n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set M := walkMax y s n with hM
  have hMm : Measurable M := measurable_walkMax y s n
  set r : ℝ := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn0
  have hr2 : r ^ 2 = n := Real.sq_sqrt hn0.le
  set E : ℕ → Set (SStacks 1) := fun m => {ω | (m : ℝ) * r ≤ M ω} with hE
  have hEm : ∀ m, MeasurableSet (E m) := fun m => measurableSet_le measurable_const hMm
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (M ω ^ 2 / (2 * n)))
      ≤ ∑' m : ℕ, (E m).indicator
          (fun _ => ENNReal.ofReal (Real.exp (((m : ℝ) + 1) ^ 2 / 2))) ω := by
    intro ω
    have hM0 : 0 ≤ M ω := walkMax_nonneg y s n ω
    set m := ⌊M ω / r⌋₊ with hm
    have h1 : (m : ℝ) * r ≤ M ω := (le_div_iff₀ hr0).1 (Nat.floor_le (div_nonneg hM0 hr0.le))
    have h2 : M ω ≤ ((m : ℝ) + 1) * r := ((div_lt_iff₀ hr0).1 (Nat.lt_floor_add_one _)).le
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [Set.indicator_of_mem (show ω ∈ E m from h1)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [div_le_iff₀ (by positivity)]
    have h3 := pow_le_pow_left₀ hM0 h2 2
    rw [mul_pow, hr2] at h3
    linarith [show ((m : ℝ) + 1) ^ 2 / 2 * (2 * n) = ((m : ℝ) + 1) ^ 2 * n by ring]
  have hterm : ∀ m : ℕ, ∫⁻ ω, (E m).indicator
      (fun _ => ENNReal.ofReal (Real.exp (((m : ℝ) + 1) ^ 2 / 2))) ω ∂(pileLaw p)
        ≤ ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(m : ℝ))) := by
    intro m
    rw [lintegral_indicator_const (hEm m)]
    refine (mul_le_mul_right (walk_tail p y s n hn _ (by positivity)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 2 * ((m : ℝ) * r) ^ 2 / n = 2 * (m : ℝ) ^ 2 := by
      rw [mul_pow, hr2]
      field_simp
    rw [e1, mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h]
      norm_num
    have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * m - 1) (by linarith : (0 : ℝ) ≤ m - 1)]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun m => (measurable_const.indicator (hEm m)).aemeasurable]
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ### Sums over the sites -/

/-- Markov's inequality for a sum, over the sites `y` of `T`, of functions of the arrows at `y`
whose exponential moments are at most `C`. -/
lemma sites_markov (p : ℝ≥0) (T : Finset ℤ) (F : ℤ → (ℕ → Fin 1 × Bool) → ℝ)
    (hF : ∀ y, Measurable (F y)) (C : ℝ) (hC : 0 ≤ C)
    (hmom : ∀ y ∈ T, ∫⁻ ω, ENNReal.ofReal (Real.exp (F y (ω.2 (pt y)))) ∂(pileLaw p)
      ≤ ENNReal.ofReal C) (a : ℝ) :
    pileLaw p {ω | a ≤ ∑ y ∈ T, F y (ω.2 (pt y))}
      ≤ ENNReal.ofReal (C ^ T.card * Real.exp (-a)) := by
  set G : ℤ → SStacks 1 → ℝ≥0∞ := fun y ω => ENNReal.ofReal (Real.exp (F y (ω.2 (pt y))))
    with hG
  have hGm : ∀ y, Measurable (G y) := fun y => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp ((hF y).comp ((measurable_pi_apply (pt y)).comp measurable_snd)))
  have hind : iIndepFun G (pileLaw p) := (iIndepFun_sites p).comp
    (fun y s => ENNReal.ofReal (Real.exp (F y s)))
    fun y => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hF y))
  have hprod : ∫⁻ ω, ∏ y ∈ T, G y ω ∂(pileLaw p) ≤ ENNReal.ofReal (C ^ T.card) := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun T G hind hGm,
      ENNReal.ofReal_pow hC, ← Finset.prod_const]
    exact Finset.prod_le_prod hmom
  have hsub : {ω | a ≤ ∑ y ∈ T, F y (ω.2 (pt y))}
      ⊆ {ω | ENNReal.ofReal (Real.exp a) ≤ ∏ y ∈ T, G y ω} := by
    intro ω hω
    have e : ∏ y ∈ T, G y ω
        = ENNReal.ofReal (Real.exp (∑ y ∈ T, F y (ω.2 (pt y)))) := by
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun y _ => (Real.exp_pos _).le]
    change ENNReal.ofReal (Real.exp a) ≤ ∏ y ∈ T, G y ω
    rw [e]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hω)
  have hx : ENNReal.ofReal (Real.exp a) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    (Finset.measurable_prod T fun y _ => hGm y).aemeasurable hx ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right hprod _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]

lemma pow_exp_le {C : ℝ} (hC : 1 ≤ C) {m : ℕ} {L R a : ℝ} (hm : (m : ℝ) ≤ L * R)
    (ha : (L * Real.log C + 1) * R ≤ a) : C ^ m * Real.exp (-a) ≤ Real.exp (-R) := by
  have e : C ^ m = Real.exp (m * Real.log C) := by
    rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le one_pos hC)]
  rw [e, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_right hm (Real.log_nonneg hC)]

/-- The number of sites of `B_{AR}`. -/
lemma card_sites (A R : ℕ) (hR : 1 ≤ R) :
    ((Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R)).card : ℝ) ≤ (2 * A + 1) * R := by
  have e : (Finset.Icc (-((A : ℤ) * R)) ((A : ℤ) * R)).card = 2 * A * R + 1 := by
    rw [Int.card_Icc]
    have h : (A : ℤ) * R + 1 - -((A : ℤ) * R) = ((2 * A * R + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h, Int.toNat_natCast]
  rw [e]
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  push_cast
  linarith

/-- Both tails of a finite combination of the half steps. -/
lemma tail_sum (p : ℝ≥0) (s : Finset (ℤ × ℕ)) (w : ℤ × ℕ → ℝ) (V a : ℝ) (hV0 : 0 < V)
    (hV : ∑ q ∈ s, w q ^ 2 * (1 / 4) ≤ V) (ha : 0 ≤ a) :
    pileLaw p {ω | a ≤ |∑ q ∈ s, w q * abit q.1 q.2 ω|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(a ^ 2 / (2 * V)))) := by
  set X : SStacks 1 → ℝ := fun ω => ∑ q ∈ s, w q * abit q.1 q.2 ω with hX
  have hg := subG_sum p s w
  have hc : ((∑ q ∈ s, ‖w q‖₊ ^ 2 * (1 / 4) : ℝ≥0) : ℝ) ≤ V := by
    refine le_of_eq_of_le ?_ hV
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_pow,
      coe_nnnorm, Real.norm_eq_abs, sq_abs]
  have h1 : ∀ Y : SStacks 1 → ℝ,
      HasSubgaussianMGF Y (∑ q ∈ s, ‖w q‖₊ ^ 2 * (1 / 4)) (pileLaw p) →
      pileLaw p {ω | a ≤ Y ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * V)))) := by
    intro Y hY
    have h := measure_ge_le_exp_mul_mgf (μ := pileLaw p) (X := Y) (t := a / V) a
      (div_nonneg ha hV0.le) (hY.integrable_exp_mul _)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hY.mgf_le _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (a / V))
    have e : -(a / V) * a + V * (a / V) ^ 2 / 2 = -(a ^ 2 / (2 * V)) := by
      field_simp
      ring
    linarith
  have hsub : {ω | a ≤ |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | a ≤ (-X) ω} := by
    intro ω hω
    rcases le_abs.1 (show a ≤ |X ω| from hω) with h | h
    exacts [Or.inl h, Or.inr h]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (h1 X hg) (h1 (-X) hg.neg)).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  congr 1
  ring

end ArwPaired
