/-
The number of jumps emitted from `j` has mean `m_j`, and the sum of the signs used at `j` is
orthogonal to every function of the addition sites and the first state.

For a fixed first state and fixed additions the stabilizations read the instructions one at a
time. With the weight `b_j` on each instruction used at `j`, the sum of the signs along the
reading is `∑ b_j M_j`, and the sum of the squares is `∑ b_j² u_j`.
-/
import ArwInterface.SignReplace
import ArwInterface.LawStates

open MeasureTheory Filter LatticeProb ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwInterface

namespace Cent

open SignRep (coef sgn num num_pt mem_dom)

/-! ### The two sums -/

/-- `∑ b_j M_j`. -/
noncomputable def Msum (n : ℕ) (b : ℕ → ℝ) (ω : Sample n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n,
    b j * ((∑ k ∈ Finset.range (modelU n j ω), modelSig n j k ω : ℤ) : ℝ)

/-- `∑ b_j² u_j`. -/
noncomputable def Usum (n : ℕ) (b : ℕ → ℝ) (ω : Sample n) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, b j ^ 2 * (modelU n j ω : ℝ)

lemma Usum_nonneg (n : ℕ) (b : ℕ → ℝ) (ω : Sample n) : 0 ≤ Usum n b ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma measurable_Msum {lam : ℝ} (hB : Basic (modelProcess lam)) (n : ℕ) (b : ℕ → ℝ) :
    Measurable (Msum n b) := by
  refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
  exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (SignRep.measurable_sum_range (modelU n j) ((hB n).2.1 j).1 (modelSig n j) ((hB n).2.2.1 j))

lemma measurable_Usum {lam : ℝ} (hB : Basic (modelProcess lam)) (n : ℕ) (b : ℕ → ℝ) :
    Measurable (Usum n b) := by
  refine Finset.measurable_sum _ fun j _ => Measurable.const_mul ?_ _
  have hu : Measurable (modelU n j) := ((hB n).2.1 j).1
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hu

/-! ### The reading -/

/-- The weight of a position `c` read in the phase `p`. -/
def wt (n : ℕ) (b : ℕ → ℝ) (p : Fin 3 × Coord) : ℝ := if p.1 = 0 then coef n b p.2 else 0

/-- The two sums, for one outcome on which the reading is complete. -/
lemma pointwise (hU : UsedSigns) (n : ℕ) (b : ℕ → ℝ) (ξ : dom n → Bool) (X : Fin n → dom n)
    (idx : ℕ → (Coord → Instr 1) → Coord) (phase : ℕ → (Coord → Instr 1) → Fin 3)
    (ω : Coord → Instr 1) (hinj : Function.Injective fun t => idx t ω)
    (h0 : ∀ c : Coord, (∃ t, phase t ω = 0 ∧ idx t ω = c) ↔
      c.1 ∈ dom n ∧ c.2 < (final n (ξ, X, Function.curry ω)).2.1 c.1) :
    (∀ᶠ N in atTop, readSum idx sgn (fun t ω => wt n b (phase t ω, idx t ω)) N ω
        = Msum n b (ξ, X, Function.curry ω)) ∧
      readSq idx sgn (fun t ω => wt n b (phase t ω, idx t ω)) ω
        = ENNReal.ofReal (Usum n b (ξ, X, Function.curry ω)) := by
  classical
  set U : Site 1 → ℕ := (final n (ξ, X, Function.curry ω)).2.1 with hUdef
  set E : Finset Coord :=
    (Finset.Icc 1 n).biUnion fun j => (Finset.range (U (pt j))).image fun k => (pt j, k) with hE
  have hmemE : ∀ c : Coord, c ∈ E ↔ c.1 ∈ dom n ∧ c.2 < U c.1 := by
    intro c
    rw [hE, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, hc⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      exact ⟨(mem_dom n _).2 ⟨j, hj, rfl⟩, Finset.mem_range.1 hk⟩
    · rintro ⟨hd, hc⟩
      obtain ⟨j, hj, hjc⟩ := (mem_dom n _).1 hd
      exact ⟨j, hj, Finset.mem_image.2
        ⟨c.2, Finset.mem_range.2 (by rwa [hjc]), Prod.ext hjc rfl⟩⟩
  have hfin : {t | phase t ω = 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => idx t ω) ?_ hinj.injOn
    refine E.finite_toSet.subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hmemE _).2 ((h0 _).1 ⟨t, ht, rfl⟩)
  set T : Finset ℕ := hfin.toFinset with hT
  have hmemT : ∀ t, t ∈ T ↔ phase t ω = 0 := fun t => hfin.mem_toFinset
  have himg : T.image (fun t => idx t ω) = E := by
    ext c
    rw [Finset.mem_image, hmemE, ← h0]
    exact exists_congr fun t => and_congr_left fun _ => hmemT t
  have hmove : ∀ g : Coord → ℝ, ∑ t ∈ T, g (idx t ω) = ∑ c ∈ E, g c := fun g => by
    rw [← himg, Finset.sum_image hinj.injOn]
  have hw : ∀ t ∈ T, wt n b (phase t ω, idx t ω) = coef n b (idx t ω) :=
    fun t ht => ite_eq_left ((hmemT t).1 ht)
  have hout : ∀ t ∉ T, wt n b (phase t ω, idx t ω) = 0 :=
    fun t ht => ite_eq_right fun h => ht ((hmemT t).2 h)
  have hcoef : ∀ j ∈ Finset.Icc 1 n, ∀ k, coef n b (pt j, k) = b j := fun j hj k => by
    simp only [coef, ite_eq_left ((mem_dom n (pt j)).2 ⟨j, hj, rfl⟩), num_pt]
  have hsum : ∑ c ∈ E, coef n b c * sgn (ω c) = Msum n b (ξ, X, Function.curry ω) := by
    unfold Msum
    rw [hE, SignRep.sum_positions]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hU n j (ξ, X, Function.curry ω), Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoef j hj]
    rfl
  have hsq : ∑ c ∈ E, (coef n b c * sgn (ω c)) ^ 2 = Usum n b (ξ, X, Function.curry ω) := by
    unfold Usum
    rw [hE, SignRep.sum_positions]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hu : (modelU n j (ξ, X, Function.curry ω) : ℝ)
        = ∑ k ∈ Finset.range (U (pt j)), if ω (pt j, k) ≠ none then (1 : ℝ) else 0 := by
      change (SignRep.before ω (pt j, U (pt j)) : ℝ) = _
      rw [SignRep.before_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoef j hj, mul_pow, SignRep.sgn_sq]
  constructor
  · filter_upwards [eventually_ge_atTop (T.sup id + 1)] with N hN
    have hTN : T ⊆ Finset.range N := fun t ht => by
      have := Finset.le_sup (f := id) ht
      simp only [id] at this
      rw [Finset.mem_range]
      omega
    rw [readSum, ← hsum, ← hmove (fun c => coef n b c * sgn (ω c)),
      ← Finset.sum_subset hTN (fun t _ ht => by rw [hout t ht, zero_mul])]
    exact Finset.sum_congr rfl fun t ht => by rw [hw t ht]
  · rw [readSq, tsum_eq_sum (s := T)
      (fun t ht => by rw [hout t ht, zero_mul, zero_pow two_ne_zero, ENNReal.ofReal_zero]),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ← hsq,
      ← hmove (fun c => (coef n b c * sgn (ω c)) ^ 2)]
    exact congrArg _ (Finset.sum_congr rfl fun t ht => by rw [hw t ht])

/-- For a fixed first state and fixed additions: an exploration of the instructions, with
predictable weights, along which the two sums are `∑ b_j M_j` and `∑ b_j² u_j`. -/
lemma reading (hRO : ReadOrder) (hU : UsedSigns) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (b : ℕ → ℝ) (ξ : dom n → Bool) (X : Fin n → dom n) :
    ∃ (idx : ℕ → (Coord → Instr 1) → Coord) (w : ℕ → (Coord → Instr 1) → ℝ),
      IsExploration (X := fun _ => Instr 1) idx ∧
      ReadsOnlyRevealed (X := fun _ => Instr 1) idx ∧
      (∀ t, Measurable (w t)) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ j ∈ Finset.Icc 1 n, |b j| ≤ B) → ∀ t ω, |w t ω| ≤ B) ∧
      Predictable idx w ∧
      ∀ᵐ ω ∂coordLaw lam,
        (∀ᶠ N in atTop, readSum idx sgn w N ω = Msum n b (ξ, X, Function.curry ω)) ∧
          readSq idx sgn w ω = ENNReal.ofReal (Usum n b (ξ, X, Function.curry ω)) := by
  obtain ⟨idx, phase, hexp, hro, hphm, hph, -, -, hae⟩ := hRO n lam hlam ξ X (fun _ => 0)
  refine ⟨idx, fun t ω => wt n b (phase t ω, idx t ω), hexp, hro, fun t => ?_,
    fun B hB h t ω => ?_, fun t ω ω' h => ?_, ?_⟩
  · exact (measurable_of_countable (wt n b)).comp ((hphm t).prodMk (hexp.meas t))
  · change |if phase t ω = 0 then coef n b (idx t ω) else 0| ≤ B
    split_ifs
    · unfold coef
      split_ifs with hd
      · obtain ⟨j, hj, hjc⟩ := (mem_dom n _).1 hd
        rw [← hjc, num_pt]
        exact h j hj
      · rwa [abs_zero]
    · rwa [abs_zero]
  · have hi : idx t ω = idx t ω' := hro t ω ω' h
    have hp : phase t ω = phase t ω' := hph t ω ω' h
    change wt n b (phase t ω, idx t ω) = wt n b (phase t ω', idx t ω')
    rw [hi, hp]
  · filter_upwards [hae] with ω hω
    have hinj : Function.Injective fun t => idx t ω := by
      intro s t h
      rcases lt_trichotomy s t with hlt | heq | hlt
      · exact absurd h (hexp.fresh t ω s hlt)
      · exact heq
      · exact absurd h.symm (hexp.fresh s ω t hlt)
    exact pointwise hU n b ξ X idx phase ω hinj hω.1

/-- The instructions read by positions, the other way round. -/
lemma curry_preserving (hUL : UncurryLaw) {lam : ℝ} (hlam : 0 < lam) :
    MeasurePreserving (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)) (coordLaw lam)
      (insLaw lam) :=
  MeasurePreserving.symm (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).symm (hUL lam hlam)

/-! ### Fixed first state and additions -/

/-- Mean and second moment of `∑ b_j M_j` at a fixed first state and fixed additions. -/
lemma fixed (hF : FreshSigns) (hUL : UncurryLaw) (hSM : SignMean) (hRO : ReadOrder)
    (hU : UsedSigns) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (b : ℕ → ℝ) (ξ : dom n → Bool)
    (X : Fin n → dom n) (hMm : Measurable fun ins => Msum n b (ξ, X, ins))
    (hUm : Measurable fun ins => Usum n b (ξ, X, ins))
    (hfin : ∫⁻ ins, ENNReal.ofReal (Usum n b (ξ, X, ins)) ∂insLaw lam ≠ ⊤) :
    ∫ ins, Msum n b (ξ, X, ins) ∂insLaw lam = 0 ∧
    ∫⁻ ins, ENNReal.ofReal (Msum n b (ξ, X, ins) ^ 2) ∂insLaw lam
      = ∫⁻ ins, ENNReal.ofReal (Usum n b (ξ, X, ins)) ∂insLaw lam := by
  have := Ins.isProbabilityMeasure_instr hlam
  obtain ⟨idx, w, hexp, hro, hwm, hwb, hwp, hae⟩ := reading hRO hU hlam n b ξ X
  have hpres := curry_preserving hUL hlam
  have hB : ∀ t ω, |w t ω| ≤ ∑ j ∈ Finset.Icc 1 n, |b j| :=
    hwb _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun j hj =>
      Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _) hj
  have hsq : ∫⁻ ω, readSq idx sgn w ω ∂coordLaw lam
      = ∫⁻ ins, ENNReal.ofReal (Usum n b (ξ, X, ins)) ∂insLaw lam := by
    rw [← hpres.lintegral_comp hUm.ennreal_ofReal]
    exact lintegral_congr_ae (hae.mono fun ω h => h.2)
  have hmean : ∫ a, sgn a ∂instrLaw 1 lam = 0 := hSM lam hlam
  obtain ⟨S, -, hlim, -, hS0, hS⟩ := hF Coord (Instr 1) (instrLaw 1 lam) sgn SignRep.abs_sgn_le
    hmean idx hexp hro w hwm ⟨_, hB⟩ hwp (by rw [← coordLaw, hsq]; exact hfin)
  rw [← coordLaw] at hlim hS0 hS
  have heq : S =ᵐ[coordLaw lam] fun ω => Msum n b (ξ, X, Function.curry ω) := by
    filter_upwards [hae, hlim] with ω h hl
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr' (h.1.mono fun N hN => hN.symm))
  constructor
  · rw [← hpres.integral_comp (MeasurableEquiv.curry (Site 1) ℕ (Instr 1)).measurableEmbedding,
      ← hS0]
    exact (integral_congr_ae heq).symm
  · rw [← hpres.lintegral_comp (hMm.pow_const 2).ennreal_ofReal, ← hsq, ← hS]
    refine lintegral_congr_ae (heq.mono fun ω h => ?_)
    change ENNReal.ofReal (Msum n b (ξ, X, Function.curry ω) ^ 2) = ENNReal.ofReal (S ω ^ 2)
    rw [h]

/-! ### The sample law -/

/-- The law of the first state and the addition sites. -/
noncomputable def zLaw (lam : ℝ) (n : ℕ) : Measure ((dom n → Bool) × (Fin n → dom n)) :=
  (firstLaw lam n).prod (addLaw n)

lemma probs {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IsProbabilityMeasure (firstLaw lam n) ∧ IsProbabilityMeasure (addLaw n) ∧
      IsProbabilityMeasure (insLaw lam) ∧ IsProbabilityMeasure (zLaw lam n) := by
  have h1 : IsProbabilityMeasure (firstLaw lam n) := LawSt.isProbabilityMeasure_firstLaw n hlam
  have h2 : IsProbabilityMeasure (addLaw n) := LawSt.isProbabilityMeasure_addLaw n
  have := Ins.isProbabilityMeasure_instr hlam
  have h3 : IsProbabilityMeasure (insLaw lam) := by
    unfold insLaw
    infer_instance
  refine ⟨h1, h2, h3, ?_⟩
  unfold zLaw
  infer_instance

lemma sample_preserving {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    MeasurePreserving MeasurableEquiv.prodAssoc ((zLaw lam n).prod (insLaw lam))
      (sampleLaw lam n) := by
  obtain ⟨h1, h2, h3, -⟩ := probs hlam n
  exact measurePreserving_prodAssoc _ _ _

lemma lintegral_sample {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (g : Sample n → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ ω, g ω ∂sampleLaw lam n
      = ∫⁻ z, ∫⁻ ins, g (z.1, z.2, ins) ∂insLaw lam ∂zLaw lam n := by
  obtain ⟨-, -, h3, -⟩ := probs hlam n
  refine ((sample_preserving hlam n).lintegral_comp hg).symm.trans ?_
  exact lintegral_prod _ (hg.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable

lemma integral_sample {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (g : Sample n → ℝ)
    (hg : Integrable g (sampleLaw lam n)) :
    ∫ ω, g ω ∂sampleLaw lam n
      = ∫ z, ∫ ins, g (z.1, z.2, ins) ∂insLaw lam ∂zLaw lam n := by
  obtain ⟨-, -, h3, h4⟩ := probs hlam n
  have h := (sample_preserving hlam n).integrable_comp_of_integrable hg
  rw [← (sample_preserving hlam n).integral_comp
    MeasurableEquiv.prodAssoc.measurableEmbedding g, integral_prod]
  · rfl
  · exact h

/-- Mean zero for almost every first state and additions, and the second moment over the
sample. -/
lemma second (hF : FreshSigns) (hUL : UncurryLaw) (hSM : SignMean) (hRO : ReadOrder)
    (hU : UsedSigns) {lam : ℝ} (hlam : 0 < lam) (hB : Basic (modelProcess lam)) (n : ℕ)
    (b : ℕ → ℝ)
    (hint : ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun ω => (modelU n j ω : ℝ)) (sampleLaw lam n)) :
    (∀ᵐ z ∂zLaw lam n, ∫ ins, Msum n b (z.1, z.2, ins) ∂insLaw lam = 0) ∧
      ∫⁻ ω, ENNReal.ofReal (Msum n b ω ^ 2) ∂sampleLaw lam n
        = ∫⁻ ω, ENNReal.ofReal (Usum n b ω) ∂sampleLaw lam n := by
  have hMm := measurable_Msum hB n b
  have hUm := measurable_Usum hB n b
  have hUi : Integrable (Usum n b) (sampleLaw lam n) :=
    integrable_finsetSum _ fun j hj => (hint j hj).const_mul _
  have hUfin : ∫⁻ ω, ENNReal.ofReal (Usum n b ω) ∂sampleLaw lam n ≠ ⊤ :=
    hUi.lintegral_lt_top.ne
  rw [lintegral_sample hlam n _ hUm.ennreal_ofReal] at hUfin
  have hz : ∀ᵐ z ∂zLaw lam n,
      ∫⁻ ins, ENNReal.ofReal (Usum n b (z.1, z.2, ins)) ∂insLaw lam ≠ ⊤ := by
    filter_upwards [ae_lt_top (measurable_of_finite _) hUfin] with z hz using hz.ne
  have h := hz.mono fun z hz => fixed hF hUL hSM hRO hU hlam n b z.1 z.2
    (hMm.comp (measurable_prodMk_left.comp measurable_prodMk_left))
    (hUm.comp (measurable_prodMk_left.comp measurable_prodMk_left)) hz
  refine ⟨h.mono fun z h => h.1, ?_⟩
  rw [lintegral_sample hlam n _ (hMm.pow_const 2).ennreal_ofReal,
    lintegral_sample hlam n _ hUm.ennreal_ofReal]
  exact lintegral_congr_ae (h.mono fun z h => h.2)

/-! ### The means -/

/-- The mean of one entry of a stable state is given by the law of the state. -/
lemma integral_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n : ℕ} (ζ : ℕ → Ω → ℕ) (hm : ∀ i, Measurable (ζ i)) (h1 : ∀ᵐ ω ∂P, ∀ i, ζ i ω ≤ 1)
    (x : dom n) :
    ∫ ω, (ζ (num x) ω : ℝ) ∂P
      = ∑ y : dom n → Bool, if y x then
          P.real {ω | ∀ x : dom n, ζ (num x) ω = if y x then 1 else 0} else 0 := by
  classical
  set A : (dom n → Bool) → Set Ω :=
    fun y => {ω | ∀ x : dom n, ζ (num x) ω = if y x then 1 else 0} with hA
  have hAm : ∀ y, MeasurableSet (A y) := by
    intro y
    have : A y = ⋂ x : dom n, {ω | ζ (num x) ω = if y x then 1 else 0} := by
      ext ω
      simp [hA]
    rw [this]
    exact MeasurableSet.iInter fun x => measurableSet_eq_fun (hm _) measurable_const
  have hae : ∀ᵐ ω ∂P, (ζ (num x) ω : ℝ)
      = ∑ y : dom n → Bool, (A y).indicator (fun _ => if y x then (1 : ℝ) else 0) ω := by
    filter_upwards [h1] with ω hω
    set y₀ : dom n → Bool := fun x => decide (ζ (num x) ω = 1) with hy₀
    have hmem : ∀ y, ω ∈ A y ↔ y = y₀ := by
      intro y
      constructor
      · intro h
        funext z
        have hz := h z
        simp only [hy₀, hz]
        cases y z <;> simp
      · rintro rfl z
        have := hω (num z)
        simp only [hy₀, decide_eq_true_eq]
        split_ifs <;> omega
    rw [Finset.sum_eq_single y₀]
    · rw [Set.indicator_of_mem ((hmem y₀).2 rfl)]
      have := hω (num x)
      simp only [hy₀, decide_eq_true_eq]
      split_ifs with h
      · rw [h, Nat.cast_one]
      · rw [show ζ (num x) ω = 0 by omega, Nat.cast_zero]
    · intro y _ hy
      exact Set.indicator_of_notMem (fun h => hy ((hmem y).1 h)) _
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [integral_congr_ae hae, integral_finsetSum _
    fun y _ => (integrable_const _).indicator (hAm y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ (hAm y)]
  split_ifs <;> simp [hA]

/-- Each addition is at `k` with probability `1/n`. -/
lemma measure_modelX {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (r : Fin n) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 n) :
    sampleLaw lam n {ω | modelX n r ω = k} = (n : ℝ≥0∞)⁻¹ := by
  obtain ⟨h1, h2, h3, -⟩ := probs hlam n
  have hn : n ≠ 0 := (Fin.pos r).ne'
  have hprob : IsProbabilityMeasure ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) := by
    constructor
    rw [Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ,
      Set.Finite.toFinset_univ, Finset.card_univ, Fintype.card_coe, LawSt.card_dom, smul_eq_mul,
      ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]
  set x : dom n := ⟨pt k, (mem_dom n _).2 ⟨k, hk, rfl⟩⟩ with hx
  have hset : {ω : Sample n | modelX n r ω = k}
      = Set.univ ×ˢ ({f : Fin n → dom n | f r = x} ×ˢ Set.univ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, and_true]
    unfold modelX
    rw [dite_eq_left r.2]
    obtain ⟨j, -, hj⟩ := (mem_dom n _).1 (ω.2.1 r).2
    change num (ω.2.1 r : Site 1) = k ↔ ω.2.1 r = x
    constructor
    · intro h
      rw [← hj, num_pt] at h
      apply Subtype.ext
      rw [← hj, h]
    · intro h
      rw [h]
      exact num_pt k
  have heval : addLaw n {f : Fin n → dom n | f r = x} = (n : ℝ≥0∞)⁻¹ := by
    unfold addLaw
    refine ((measurePreserving_eval
      (fun _ : Fin n => (n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (dom n))) r).measure_preimage
        (measurableSet_singleton x).nullMeasurableSet).trans ?_
    rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  rw [hset, sampleLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    one_mul, mul_one, heval]

lemma abs_signOf_le (e : Instr 1) : |signOf e| ≤ 1 := by
  rcases e with _ | p
  · simp [signOf]
  · cases h : p.2 <;> simp [signOf, h]

lemma Msum_single (n j : ℕ) (hj : j ∈ Finset.Icc 1 n) (ω : Sample n) :
    Msum n (fun i => if i = j then 1 else 0) ω
      = ((∑ k ∈ Finset.range (modelU n j ω), modelSig n j k ω : ℤ) : ℝ) := by
  unfold Msum
  rw [Finset.sum_eq_single j]
  · change (if j = j then (1 : ℝ) else 0) * _ = _
    rw [ite_eq_left rfl, one_mul]
  · intro i _ hi
    change (if i = j then (1 : ℝ) else 0) * _ = _
    rw [ite_eq_right hi, zero_mul]
  · exact fun h => absurd hj h

end Cent

open Cent SignRep in
/-- The model has F4. -/
theorem CenteredPiece_holds : CenteredPiece := by
  intro hF hUL hSM hRO _ hU lam hlam hB hMU hBal hLS n
  have hprob : IsProbabilityMeasure (sampleLaw lam n) := (hB n).1
  obtain ⟨C, hC⟩ := hMU 1 le_rfl
  have hint : ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun ω => (modelU n j ω : ℝ)) (sampleLaw lam n) := fun j hj =>
    MemLp.integrable (ENNReal.one_le_ofReal.2 le_rfl) (hC n j hj).1
  set M : ℕ → Sample n → ℝ := fun j ω =>
    ((∑ k ∈ Finset.range (modelU n j ω), modelSig n j k ω : ℤ) : ℝ) with hM
  have hMm : ∀ j, Measurable (M j) := fun j =>
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_sum_range (modelU n j) ((hB n).2.1 j).1 (modelSig n j) ((hB n).2.2.1 j))
  have hMint : ∀ j ∈ Finset.Icc 1 n, Integrable (M j) (sampleLaw lam n) := by
    intro j hj
    refine (hint j hj).mono' (hMm j).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h : |∑ k ∈ Finset.range (modelU n j ω), modelSig n j k ω| ≤ (modelU n j ω : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => abs_signOf_le _).trans (le_of_eq ?_)
      simp
    rw [Real.norm_eq_abs]
    change |((∑ k ∈ Finset.range (modelU n j ω), modelSig n j k ω : ℤ) : ℝ)| ≤ (modelU n j ω : ℝ)
    exact_mod_cast h
  -- orthogonality to the functions of the first state and the additions
  have horth : ∀ g : (dom n → Bool) × (Fin n → dom n) → ℝ, ∀ j ∈ Finset.Icc 1 n,
      ∫ ω, g (ω.1, ω.2.1) * M j ω ∂sampleLaw lam n = 0 := by
    intro g j hj
    have hgm : Measurable fun ω : Sample n => g (ω.1, ω.2.1) :=
      (measurable_of_finite g).comp (measurable_fst.prodMk measurable_snd.fst)
    have hgM : Integrable (fun ω => g (ω.1, ω.2.1) * M j ω) (sampleLaw lam n) := by
      refine ((hMint j hj).norm.const_mul (∑ z, |g z|)).mono'
        (hgm.mul (hMm j)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [norm_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ _)
    rw [integral_sample hlam n _ hgM]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(second hF hUL hSM hRO hU hlam hB n (fun i => if i = j then 1 else 0)
      hint).1] with z hz
    change ∫ ins, g z * M j (z.1, z.2, ins) ∂insLaw lam = 0
    rw [integral_const_mul]
    have : ∫ ins, M j (z.1, z.2, ins) ∂insLaw lam = 0 := by
      rw [← hz]
      exact integral_congr_ae (ae_of_all _ fun ins => (Msum_single n j hj _).symm)
    rw [this, mul_zero]
  have hmeanM : ∀ j ∈ Finset.Icc 1 n, ∫ ω, M j ω ∂sampleLaw lam n = 0 := by
    intro j hj
    have := horth (fun _ => 1) j hj
    simpa using this
  -- the two stable states have the same means
  have hxim : ∀ i, Measurable (modelXi n i) := fun i => ((hB n).2.1 i).2.2.1
  have hetam : ∀ i, Measurable (modelEta n i) := fun i => ((hB n).2.1 i).2.2.2
  have hxi1 : ∀ᵐ ω ∂sampleLaw lam n, ∀ i, modelXi n i ω ≤ 1 :=
    (hB n).2.2.2.mono fun ω h i => (h.2.1 i).1
  have heta1 : ∀ᵐ ω ∂sampleLaw lam n, ∀ i, modelEta n i ω ≤ 1 :=
    (hB n).2.2.2.mono fun ω h i => (h.2.1 i).2
  have hbdd : ∀ ζ : Sample n → ℕ, Measurable ζ → (∀ᵐ ω ∂sampleLaw lam n, ζ ω ≤ 1) →
      Integrable (fun ω => (ζ ω : ℝ)) (sampleLaw lam n) := by
    intro ζ hζ h
    refine Integrable.of_bound
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hζ).aestronglyMeasurable 1
      (h.mono fun ω h => ?_)
    rw [Real.norm_natCast]
    exact_mod_cast h
  have hxii : ∀ i, Integrable (fun ω => (modelXi n i ω : ℝ)) (sampleLaw lam n) := fun i =>
    hbdd _ (hxim i) (hxi1.mono fun ω h => h i)
  have hetai : ∀ i, Integrable (fun ω => (modelEta n i ω : ℝ)) (sampleLaw lam n) := fun i =>
    hbdd _ (hetam i) (heta1.mono fun ω h => h i)
  have hstate : ∀ k ∈ Finset.Icc 1 n,
      ∫ ω, (modelXi n k ω : ℝ) ∂sampleLaw lam n
        = ∫ ω, (modelEta n k ω : ℝ) ∂sampleLaw lam n := by
    intro k hk
    set x : dom n := ⟨pt k, (mem_dom n _).2 ⟨k, hk, rfl⟩⟩ with hx
    have hnum : num x = k := num_pt k
    rw [← hnum, integral_entry (modelXi n) hxim hxi1 x,
      integral_entry (modelEta n) hetam heta1 x]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : sampleLaw lam n {ω | ∀ x : dom n, modelXi n (num x) ω = if y x then 1 else 0}
        = ENNReal.ofReal (wired 1 lam (dom n) y) := (hLS n y).1
    have h2 : sampleLaw lam n {ω | ∀ x : dom n, modelEta n (num x) ω = if y x then 1 else 0}
        = ENNReal.ofReal (wired 1 lam (dom n) y) := (hLS n y).2
    rw [measureReal_def, measureReal_def, h1, h2]
  -- the additions
  have hXm : ∀ r, Measurable (modelX n r) := fun r => ((hB n).2.1 r).2.1
  set H : ℕ → Sample n → ℝ := fun k ω =>
    ∑ r ∈ Finset.range n, {ω | modelX n r ω = k}.indicator (fun _ => (1 : ℝ)) ω with hH
  have hHset : ∀ r k, MeasurableSet {ω : Sample n | modelX n r ω = k} := fun r k =>
    measurableSet_eq_fun (hXm r) measurable_const
  have hHi : ∀ k, Integrable (H k) (sampleLaw lam n) := fun k =>
    integrable_finsetSum _ fun r _ => (integrable_const _).indicator (hHset r k)
  have hHmean : ∀ k ∈ Finset.Icc 1 n, ∫ ω, H k ω ∂sampleLaw lam n = 1 := by
    intro k hk
    have hn : (n : ℝ) ≠ 0 := by
      rw [Finset.mem_Icc] at hk
      exact Nat.cast_ne_zero.2 (by omega)
    have h : ∀ r ∈ Finset.range n,
        ∫ ω, {ω | modelX n r ω = k}.indicator (fun _ => (1 : ℝ)) ω ∂sampleLaw lam n
          = (n : ℝ)⁻¹ := by
      intro r hr
      rw [integral_indicator_const _ (hHset r k), measureReal_def,
        measure_modelX hlam n ⟨r, Finset.mem_range.1 hr⟩ k hk, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_eq_mul, mul_one]
    change ∫ ω, ∑ r ∈ Finset.range n, {ω | modelX n r ω = k}.indicator (fun _ => (1 : ℝ)) ω
      ∂sampleLaw lam n = 1
    rw [integral_finsetSum _ fun r _ => (integrable_const _).indicator (hHset r k),
      Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ hn]
  have hHcard : ∀ (k : ℕ) (ω : Sample n), ((modelProcess lam).H n k ω : ℝ) = H k ω := by
    intro k ω
    change (((Finset.range n).filter fun r => modelX n r ω = k).card : ℝ) = H k ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : modelX n r ω = k
    · have hm : ω ∈ {ω : Sample n | modelX n r ω = k} := h
      rw [ite_eq_left h, Set.indicator_of_mem hm, Nat.cast_one]
    · have hm : ω ∉ {ω : Sample n | modelX n r ω = k} := h
      rw [ite_eq_right h, Set.indicator_of_notMem hm, Nat.cast_zero]
  -- the mean of the number of jumps
  have hmean : ∀ j ∈ Finset.Icc 1 n, ∫ ω, (modelU n j ω : ℝ) ∂sampleLaw lam n = m n j := by
    intro j hj
    set A : Sample n → ℝ := fun ω =>
      ∑ k ∈ Finset.Icc 1 n, ArwInterface.G n j k * ((modelXi n k ω : ℝ) - modelEta n k ω) with hA
    set B : Sample n → ℝ := fun ω =>
      ∑ k ∈ Finset.Icc 1 n, ArwInterface.G n j k * (H k ω - 1) with hBdef
    set D : Sample n → ℝ := fun ω => ∑ k ∈ Finset.Icc 1 n, a n j k * M k ω with hD
    have hAi : Integrable A (sampleLaw lam n) :=
      integrable_finsetSum _ fun k _ => ((hxii k).sub (hetai k)).const_mul _
    have hBi : Integrable B (sampleLaw lam n) :=
      integrable_finsetSum _ fun k _ => ((hHi k).sub (integrable_const _)).const_mul _
    have hDi : Integrable D (sampleLaw lam n) :=
      integrable_finsetSum _ fun k hk => (hMint k hk).const_mul _
    have hA0 : ∫ ω, A ω ∂sampleLaw lam n = 0 := by
      have hi : ∀ k ∈ Finset.Icc 1 n, Integrable
          (fun ω => ArwInterface.G n j k * ((modelXi n k ω : ℝ) - modelEta n k ω))
          (sampleLaw lam n) := fun k _ => ((hxii k).sub (hetai k)).const_mul _
      change ∫ ω, ∑ k ∈ Finset.Icc 1 n,
        ArwInterface.G n j k * ((modelXi n k ω : ℝ) - modelEta n k ω) ∂sampleLaw lam n = 0
      rw [integral_finsetSum _ hi]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul, integral_sub (hxii k) (hetai k), hstate k hk, sub_self, mul_zero]
    have hB0 : ∫ ω, B ω ∂sampleLaw lam n = 0 := by
      have hi : ∀ k ∈ Finset.Icc 1 n, Integrable
          (fun ω => ArwInterface.G n j k * (H k ω - 1)) (sampleLaw lam n) :=
        fun k _ => ((hHi k).sub (integrable_const _)).const_mul _
      change ∫ ω, ∑ k ∈ Finset.Icc 1 n, ArwInterface.G n j k * (H k ω - 1)
        ∂sampleLaw lam n = 0
      rw [integral_finsetSum _ hi]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul, integral_sub (hHi k) (integrable_const _), hHmean k hk,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hD0 : ∫ ω, D ω ∂sampleLaw lam n = 0 := by
      rw [hD, integral_finsetSum _ fun k hk => (hMint k hk).const_mul _]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul, hmeanM k hk, mul_zero]
    have hjn : j ≤ n + 1 := by
      rw [Finset.mem_Icc] at hj
      omega
    have hbal : ∀ᵐ ω ∂sampleLaw lam n,
        (modelProcess lam).R n j ω
          = ∑ k ∈ Finset.Icc 1 n, ArwInterface.G n j k
              * (((modelProcess lam).xi n k ω : ℝ) - (modelProcess lam).eta n k ω) :=
      (hBal n).mono fun ω h => h.2.1 j hjn
    have hae : ∀ᵐ ω ∂sampleLaw lam n, (modelU n j ω : ℝ) = m n j + (A ω + B ω + D ω) := by
      filter_upwards [hbal] with ω h
      have hR : (modelProcess lam).R n j ω = (modelU n j ω : ℝ) - m n j - B ω - D ω := by
        have hB' : (∑ k ∈ Finset.Icc 1 n,
            ArwInterface.G n j k * (((modelProcess lam).H n k ω : ℝ) - 1)) = B ω :=
          Finset.sum_congr rfl fun k _ =>
            congrArg (fun z => ArwInterface.G n j k * (z - 1)) (hHcard k ω)
        rw [← hB']
        rfl
      have hA' : (∑ k ∈ Finset.Icc 1 n, ArwInterface.G n j k
          * (((modelProcess lam).xi n k ω : ℝ) - (modelProcess lam).eta n k ω)) = A ω := rfl
      have h' : (modelProcess lam).R n j ω = ∑ k ∈ Finset.Icc 1 n, ArwInterface.G n j k
          * (((modelProcess lam).xi n k ω : ℝ) - (modelProcess lam).eta n k ω) := h
      rw [hR, hA'] at h'
      linarith
    have hABD : Integrable (fun ω => A ω + B ω + D ω) (sampleLaw lam n) := (hAi.add hBi).add hDi
    rw [integral_congr_ae hae, integral_add (integrable_const _) hABD, integral_const,
      probReal_univ, one_smul]
    have e1 : ∫ ω, A ω + B ω + D ω ∂sampleLaw lam n = 0 := by
      have hAB : Integrable (fun ω => A ω + B ω) (sampleLaw lam n) := hAi.add hBi
      rw [integral_add hAB hDi, integral_add hAi hBi, hA0, hB0, hD0, add_zero, add_zero]
    rw [e1, add_zero]
  refine ⟨fun j hj => ⟨hint j hj, hmean j hj, hMint j hj⟩, fun f j hj => ?_⟩
  exact horth (fun z => f (fun r => modelX n r (z.1, z.2, fun _ _ => none))
    (fun k => modelXi n (k + 1) (z.1, z.2, fun _ _ => none))) j hj

end ArwInterface
