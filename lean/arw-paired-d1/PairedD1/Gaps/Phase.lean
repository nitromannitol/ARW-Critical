import PairedD1.Gaps.Statements

/-!
# L.1078: the phases

For centres `c 0 < c 1 < ... ` of separated windows the first window takes the wanted phase. Each next
phase is the previous one, changed by the parity of the used gaps between the two windows and by a
fair bit `ζ` which is coupled with the parity `ξ` of the unused gaps between the windows.
-/

namespace ArwPaired

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwHyper
open scoped Topology ENNReal NNReal unitInterval

/-- The parity of an integer. -/
private def par (z : ℤ) : Bool := decide (Odd z)

private lemma par_add (a b : ℤ) : par (a + b) = xor (par a) (par b) := by
  unfold par
  by_cases ha : Odd a <;> by_cases hb : Odd b <;>
    simp [Int.odd_add, ← Int.not_odd_iff_even, ha, hb]

/-! ### The fair coin -/

private instance coinHalf_prob : IsProbabilityMeasure (coin (1 / 2)).toMeasure := inferInstance

private lemma coin_half_single (b : Bool) : (coin (1 / 2)).toMeasure {b} = 2⁻¹ := by
  have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), coin, PMF.ofFintype_apply]
  cases b <;> simp [ENNReal.one_sub_inv_two]

private lemma coin_half_xor (c : Bool) :
    (coin (1 / 2)).toMeasure.map (fun h => xor h c) = (coin (1 / 2)).toMeasure := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have : (fun h => xor h c) ⁻¹' {b} = {xor b c} := by
    ext h; cases h <;> cases c <;> cases b <;> simp
  rw [this, coin_half_single, coin_half_single]

private lemma pi_coin_single (n : ℕ) (η : Fin n → Bool) :
    (Measure.pi fun _ : Fin n => (coin (1 / 2)).toMeasure) {η} = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [Measure.pi_singleton, Finset.prod_congr rfl fun i _ => coin_half_single (η i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### The coupling of a biased bit with a fair bit -/

/-- The probability that the parity of `m` gaps is odd. -/
private noncomputable def oddProb (m : ℕ) : ℝ := (1 - (-(1 / 3 : ℝ)) ^ m) / 2

private lemma oddProb_dev (m : ℕ) : |oddProb m - 1 / 2| = (1 / 3 : ℝ) ^ m / 2 := by
  have h : oddProb m - 1 / 2 = -((-(1 / 3 : ℝ)) ^ m / 2) := by unfold oddProb; ring
  rw [h, abs_neg, abs_div, abs_pow]
  norm_num

private lemma oddProb_bounds (m : ℕ) : 0 ≤ oddProb m ∧ oddProb m < 1 := by
  have h := oddProb_dev m
  have h1 : (1 / 3 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [oddProb]
  have h2 : (1 / 3 : ℝ) ^ m ≤ 1 / 3 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) hm
  have h3 := abs_le.1 h.le
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The fair bit made from the bit `ξ`, which is `true` with probability `p`, and a uniform `u`. -/
private noncomputable def fairBit (p : ℝ) (ξ : Bool) (u : I) : Bool :=
  if 1 / 2 ≤ p then ξ && decide ((u : ℝ) < 1 / (2 * p))
  else ξ || decide ((u : ℝ) < (1 / 2 - p) / (1 - p))

private lemma fairBit_ge {p : ℝ} (hp : 1 / 2 ≤ p) (ξ : Bool) (u : I) :
    fairBit p ξ u = (ξ && decide ((u : ℝ) < 1 / (2 * p))) := ite_eq_left hp

private lemma fairBit_lt {p : ℝ} (hp : ¬ 1 / 2 ≤ p) (ξ : Bool) (u : I) :
    fairBit p ξ u = (ξ || decide ((u : ℝ) < (1 / 2 - p) / (1 - p))) := ite_eq_right hp

private lemma measurable_fairBit (p : ℝ) : Measurable fun q : Bool × I => fairBit p q.1 q.2 := by
  refine measurable_from_prod_countable_right fun ξ => ?_
  have h : ∀ a : ℝ, Measurable fun u : I => decide ((u : ℝ) < a) := fun a => by
    refine measurable_to_bool ?_
    have : (fun u : I => decide ((u : ℝ) < a)) ⁻¹' {true} = {u : I | (u : ℝ) < a} := by
      ext u; simp
    rw [this]
    exact measurableSet_lt measurable_subtype_coe measurable_const
  unfold fairBit
  split_ifs
  · exact (measurable_of_finite fun d => ξ && d).comp (h _)
  · exact (measurable_of_finite fun d => ξ || d).comp (h _)

private lemma volume_unit_lt (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (volume : Measure I) {u : I | (u : ℝ) < a} = ENNReal.ofReal a := by
  have : {u : I | (u : ℝ) < a} = Set.Iio (⟨a, h0, h1⟩ : I) := rfl
  rw [this, unitInterval.volume_Iio]

section Coupling

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
  (ξ : Y → Bool) (hξ : Measurable ξ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
  (hμ : μ {y | ξ y = true} = ENNReal.ofReal p)

include hξ hp0 hμ in
private lemma measure_bit_false : μ {y | ξ y = false} = ENNReal.ofReal (1 - p) := by
  have : {y | ξ y = false} = {y | ξ y = true}ᶜ := by ext y; simp
  have hm : MeasurableSet {y | ξ y = true} := hξ (measurableSet_singleton true)
  rw [this, prob_compl_eq_one_sub hm, hμ, ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]

include hξ hp0 hp1 hμ in
private lemma fairBit_law :
    MeasurePreserving (fun q : Y × I => fairBit p (ξ q.1) q.2) (μ.prod volume)
      (coin (1 / 2)).toMeasure := by
  have hm : Measurable fun q : Y × I => fairBit p (ξ q.1) q.2 :=
    (measurable_fairBit p).comp ((hξ.comp measurable_fst).prodMk measurable_snd)
  have htrue : (μ.prod volume) {q : Y × I | fairBit p (ξ q.1) q.2 = true} = 2⁻¹ := by
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h2]
    by_cases hp : 1 / 2 ≤ p
    · have hset : {q : Y × I | fairBit p (ξ q.1) q.2 = true}
          = {y | ξ y = true} ×ˢ {u : I | (u : ℝ) < 1 / (2 * p)} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_prod, fairBit_ge hp, Bool.and_eq_true,
          decide_eq_true_eq]
      have h2p : (0 : ℝ) < 2 * p := by linarith
      rw [hset, Measure.prod_prod, hμ,
        volume_unit_lt _ (by positivity) ((div_le_one h2p).2 (by linarith)),
        ← ENNReal.ofReal_mul hp0]
      congr 1
      have : p ≠ 0 := by linarith
      field_simp
    · have hp' : p < 1 / 2 := lt_of_not_ge hp
      have hq0 : 0 ≤ (1 / 2 - p) / (1 - p) := div_nonneg (by linarith) (by linarith)
      have hq1 : (1 / 2 - p) / (1 - p) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hset : {q : Y × I | fairBit p (ξ q.1) q.2 = true}
          = {y | ξ y = true} ×ˢ Set.univ
            ∪ {y | ξ y = false} ×ˢ {u : I | (u : ℝ) < (1 / 2 - p) / (1 - p)} := by
        ext ⟨y, u⟩
        cases h : ξ y <;> simp [fairBit_lt hp, h, -one_div]
      have hdis : Disjoint ({y | ξ y = true} ×ˢ (Set.univ : Set I))
          ({y | ξ y = false} ×ˢ {u : I | (u : ℝ) < (1 / 2 - p) / (1 - p)}) := by
        refine Set.disjoint_left.2 fun q h1 h2 => ?_
        have h1' : ξ q.1 = true := h1.1
        have h2' : ξ q.1 = false := h2.1
        rw [h1'] at h2'; exact Bool.noConfusion h2'
      have hmB : MeasurableSet ({y | ξ y = false} ×ˢ
          {u : I | (u : ℝ) < (1 / 2 - p) / (1 - p)}) :=
        (hξ (measurableSet_singleton false)).prod
          (measurableSet_lt measurable_subtype_coe measurable_const)
      rw [hset, measure_union hdis hmB, Measure.prod_prod, Measure.prod_prod, hμ,
        measure_bit_false μ ξ hξ p hp0 hμ, measure_univ, mul_one, volume_unit_lt _ hq0 hq1,
        ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add hp0
          (mul_nonneg (by linarith) hq0)]
      congr 1
      have : 1 - p ≠ 0 := by linarith
      field_simp
      ring
  refine ⟨hm, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton _), coin_half_single]
  cases b
  · have : (fun q : Y × I => fairBit p (ξ q.1) q.2) ⁻¹' {false}
        = {q : Y × I | fairBit p (ξ q.1) q.2 = true}ᶜ := by ext q; simp
    have hmt : MeasurableSet {q : Y × I | fairBit p (ξ q.1) q.2 = true} :=
      hm (measurableSet_singleton true)
    rw [this, prob_compl_eq_one_sub hmt, htrue, ENNReal.one_sub_inv_two]
  · exact htrue

include hξ hp0 hp1 hμ in
private lemma fairBit_ne :
    (μ.prod volume) {q : Y × I | fairBit p (ξ q.1) q.2 ≠ ξ q.1} = ENNReal.ofReal |p - 1 / 2| := by
  by_cases hp : 1 / 2 ≤ p
  · have h2p : (0 : ℝ) < 2 * p := by linarith
    have hq1 : 1 / (2 * p) ≤ 1 := (div_le_one h2p).2 (by linarith)
    have hset : {q : Y × I | fairBit p (ξ q.1) q.2 ≠ ξ q.1}
        = {y | ξ y = true} ×ˢ {u : I | (u : ℝ) < 1 / (2 * p)}ᶜ := by
      ext ⟨y, u⟩
      cases h : ξ y <;> simp [fairBit_ge hp, h, -one_div]
    have hmA : MeasurableSet {u : I | (u : ℝ) < 1 / (2 * p)} :=
      measurableSet_lt measurable_subtype_coe measurable_const
    rw [hset, Measure.prod_prod, hμ, prob_compl_eq_one_sub hmA,
      volume_unit_lt _ (by positivity) hq1, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_mul hp0]
    congr 1
    rw [abs_of_nonneg (by linarith)]
    have : p ≠ 0 := by linarith
    field_simp
  · have hp' : p < 1 / 2 := lt_of_not_ge hp
    have hq0 : 0 ≤ (1 / 2 - p) / (1 - p) := div_nonneg (by linarith) (by linarith)
    have hq1 : (1 / 2 - p) / (1 - p) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hset : {q : Y × I | fairBit p (ξ q.1) q.2 ≠ ξ q.1}
        = {y | ξ y = false} ×ˢ {u : I | (u : ℝ) < (1 / 2 - p) / (1 - p)} := by
      ext ⟨y, u⟩
      cases h : ξ y <;> simp [fairBit_lt hp, h, -one_div]
    rw [hset, Measure.prod_prod, measure_bit_false μ ξ hξ p hp0 hμ, volume_unit_lt _ hq0 hq1,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    rw [abs_of_neg (by linarith)]
    have : 1 - p ≠ 0 := by linarith
    field_simp
    ring

end Coupling

/-! ### The parity of finitely many gaps -/

private lemma odd_gap_prob (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : ∫ d, (-1 : ℝ) ^ d ∂ν = -(1 / 3)) (M : Type*) [Fintype M] :
    (Measure.pi fun _ : M => ν) {y | par (∑ t, (y t : ℤ)) = true}
      = ENNReal.ofReal (oddProb (Fintype.card M)) := by
  set P := Measure.pi fun _ : M => ν with hP
  set A : Set (M → ℕ) := {y | par (∑ t, (y t : ℤ)) = true} with hA
  have hmA : MeasurableSet A := MeasurableSet.of_discrete
  have hpt : ∀ y : M → ℕ, (∏ t, (-1 : ℝ) ^ (y t)) = 1 - 2 * A.indicator (fun _ => (1 : ℝ)) y := by
    intro y
    rw [Finset.prod_pow_eq_pow_sum]
    by_cases h : Odd (∑ t, y t)
    · have hy : y ∈ A := by
        have : Odd (∑ t, (y t : ℤ)) := by
          rw [← Nat.cast_sum]; exact (Int.odd_coe_nat _).2 h
        simpa [hA, par] using this
      rw [Set.indicator_of_mem hy, h.neg_one_pow]
      norm_num
    · have hy : y ∉ A := by
        have : ¬ Odd (∑ t, (y t : ℤ)) := by
          rw [← Nat.cast_sum]; exact fun h' => h ((Int.odd_coe_nat _).1 h')
        simpa [hA, par] using this
      rw [Set.indicator_of_notMem hy, (Nat.not_odd_iff_even.1 h).neg_one_pow]
      norm_num
  have h1 : ∫ y, (∏ t, (-1 : ℝ) ^ (y t)) ∂P = (-(1 / 3 : ℝ)) ^ Fintype.card M := by
    rw [hP, integral_fintype_prod_eq_prod (f := fun (_ : M) (d : ℕ) => (-1 : ℝ) ^ d)]
    simp [hν]
  have h2 : ∫ y, (∏ t, (-1 : ℝ) ^ (y t)) ∂P = 1 - 2 * P.real A := by
    simp_rw [hpt]
    have hi : Integrable (A.indicator fun _ => (1 : ℝ)) P :=
      (integrable_const _).indicator hmA
    rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul,
      integral_indicator_const _ hmA]
    simp
  have h3 : P.real A = oddProb (Fintype.card M) := by
    unfold oddProb; linarith [h1.symm.trans h2]
  rw [← h3, ofReal_measureReal]

/-! ### Finitely many disjoint blocks of gaps are independent -/

private lemma blocks_law (ν : Measure ℕ) [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι]
    (S : ι → Finset ℤ) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    MeasurePreserving (fun (D : ℤ → ℕ) (i : ι) (t : S i) => D t)
      (Measure.infinitePi fun _ : ℤ => ν) (Measure.pi fun i => Measure.pi fun _ : S i => ν) := by
  have hm : Measurable fun (D : ℤ → ℕ) (i : ι) (t : S i) => D t :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => measurable_pi_apply _
  refine ⟨hm, ?_⟩
  have hf : Function.Injective fun p : (i : ι) × S i => (p.2 : ℤ) := by
    rintro ⟨i, t⟩ ⟨j, s⟩ h
    have h' : (t : ℤ) = s := h
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.1 (hS i j hne) t.2 (h' ▸ s.2)
    subst hij
    rw [Subtype.ext h']
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν) hf
  have h2 := Measure.infinitePi_map_piCurry (X := fun (i : ι) (_ : S i) => ℕ)
    (fun (i : ι) (_ : S i) => ν)
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  have h3 : (MeasurableEquiv.piCurry fun (i : ι) (_ : S i) => ℕ) ∘
      (fun (ω : ℤ → ℕ) (p : (i : ι) × S i) => ω p.2)
      = fun (D : ℤ → ℕ) (i : ι) (t : S i) => D t := rfl
  rw [h3] at h2
  rw [h2, Measure.infinitePi_eq_pi]
  simp_rw [Measure.infinitePi_eq_pi]

private lemma shuffle_preserving {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (κ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite κ] :
    MeasurePreserving (fun p : α × β × γ => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod κ)) (ν.prod (μ.prod κ)) := by
  have h1 := (measurePreserving_prodAssoc μ ν κ).symm MeasurableEquiv.prodAssoc
  have h2 := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id κ)
  have h3 := measurePreserving_prodAssoc ν μ κ
  exact h3.comp (h2.comp h1)

private lemma zip_preserving {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun q : (∀ i, α i) × (∀ i, β i) => fun i => (q.1 i, q.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  have hm : Measurable fun q : (∀ i, α i) × (∀ i, β i) => fun i => (q.1 i, q.2 i) :=
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hm' : Measurable fun w : (∀ i, α i × β i) => ((fun i => (w i).1), fun i => (w i).2) :=
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
  have h : MeasurePreserving (fun w : (∀ i, α i × β i) => ((fun i => (w i).1), fun i => (w i).2))
      (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
    refine ⟨hm', (Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi isPiSystem_pi
      isPiSystem_pi (Measure.FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn)
      (Measure.FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn) ?_).symm⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hsm : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ _)
    have htm : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ _)
    rw [Measure.map_apply hm' ((MeasurableSet.univ_pi hsm).prod (MeasurableSet.univ_pi htm))]
    have : (fun w : (∀ i, α i × β i) => ((fun i => (w i).1), fun i => (w i).2)) ⁻¹'
        (Set.univ.pi s ×ˢ Set.univ.pi t) = Set.univ.pi fun i => s i ×ˢ t i := by
      ext w; simp [Set.mem_pi, forall_and]
    rw [this]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Finset.prod_mul_distrib]
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm hm']
  exact Measure.map_id

/-! ### The chain of phases -/

/-- The phases: the first is `g`, and each next one is the previous one changed by `a k`. -/
private def chain {n : ℕ} (g : Bool) (a : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.induction g fun k prev => xor prev (a k)

@[simp] private lemma chain_zero {n : ℕ} (g : Bool) (a : Fin n → Bool) : chain g a 0 = g := rfl

@[simp] private lemma chain_succ {n : ℕ} (g : Bool) (a : Fin n → Bool) (k : Fin n) :
    chain g a k.succ = xor (chain g a k.castSucc) (a k) := by
  simp [chain]

private lemma chain_injective {n : ℕ} (e : Fin n → Bool) :
    Function.Injective fun q : Bool × (Fin n → Bool) => chain q.1 (fun k => xor (e k) (q.2 k)) := by
  rintro ⟨g, z⟩ ⟨g', z'⟩ h
  have h0 : g = g' := by simpa using congrFun h 0
  have hz : z = z' := by
    funext k
    have h1 := congrFun h k.succ
    have h2 := congrFun h k.castSucc
    simp only [chain_succ] at h1 h2
    rw [h2] at h1
    exact Bool.xor_right_inj.1 (Bool.xor_right_inj.1 h1)
  rw [h0, hz]

/-- The chain with fair inputs, read in any order of the windows, gives fair independent bits. -/
private lemma chain_law {n : ℕ} (e : Fin n → Bool) (τ : Equiv.Perm (Fin (n + 1))) :
    (((coin (1 / 2)).toMeasure.prod (Measure.pi fun _ : Fin n => (coin (1 / 2)).toMeasure)).map
        fun q => fun j => chain q.1 (fun k => xor (e k) (q.2 k)) (τ.symm j))
      = Measure.pi fun _ : Fin (n + 1) => (coin (1 / 2)).toMeasure := by
  set Φ : Bool × (Fin n → Bool) → (Fin (n + 1) → Bool) :=
    fun q j => chain q.1 (fun k => xor (e k) (q.2 k)) (τ.symm j) with hΦ
  have hinj : Function.Injective Φ := fun q q' h => by
    refine chain_injective e (funext fun i => ?_)
    have := congrFun h (τ i)
    simpa [hΦ] using this
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hinj, by simp [pow_succ']⟩
  refine Measure.ext_of_singleton fun η => ?_
  obtain ⟨⟨g, z⟩, rfl⟩ := hbij.2 η
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have : Φ ⁻¹' {Φ (g, z)} = {g} ×ˢ {z} := by
    rw [Set.singleton_prod_singleton]
    ext q; exact hinj.eq_iff
  rw [this, Measure.prod_prod, coin_half_single, pi_coin_single, pi_coin_single, pow_succ']

/-! ### The proof -/

set_option maxHeartbeats 1000000 in
theorem PhasePiece_holds : PhasePiece := by
  classical
  intro ν _ hν K r b
  refine ⟨Fin (K - 1) → I, inferInstance, Measure.pi fun _ => volume, inferInstance,
    fun δ hsep => ?_⟩
  have : Finite (usedGaps r δ) := by
    have : usedGaps r δ ⊆ ⋃ j : Fin K, Set.Icc (δ j - r j) (δ j + r j) := by
      rintro t ⟨j, hj⟩
      rw [abs_le] at hj
      exact Set.mem_iUnion.2 ⟨j, by omega, by omega⟩
    exact ((Set.finite_iUnion fun j => Set.finite_Icc _ _).subset this).to_subtype
  set P : Measure (ℤ → ℕ) := Measure.infinitePi fun _ : ℤ => ν with hP
  set used : (ℤ → ℕ) → (usedGaps r δ → ℕ) := fun D t => D t with hused
  have hmused : Measurable used := measurable_pi_iff.2 fun t => measurable_pi_apply _
  rcases K with _ | n
  · refine ⟨fun _ _ _ j => j.elim0, measurable_pi_iff.2 fun j => j.elim0, ?_, ?_⟩
    · have : IsProbabilityMeasure (P.map used) := (Measure.isProbabilityMeasure_map_iff hmused.aemeasurable).2 inferInstance
      have hf : (fun p : (ℤ → ℕ) × Bool × (Fin (0 - 1) → I) =>
            (used p.1, fun j : Fin 0 => (j.elim0 : Bool)))
          = ((fun x => (x, fun j : Fin 0 => (j.elim0 : Bool))) ∘ used) ∘ Prod.fst := rfl
      rw [hf, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.infinitePi_eq_pi,
        Measure.pi_of_empty _ (fun j : Fin 0 => j.elim0), Measure.prod_dirac,
        Measure.map_map (by fun_prop) hmused]
    · simp
  -- the centres in increasing order
  set τ : Equiv.Perm (Fin (n + 1)) := Tuple.sort δ with hτ
  set c : Fin (n + 1) → ℤ := fun i => δ (τ i) with hc
  set s : Fin (n + 1) → ℤ := fun i => (r (τ i) : ℤ) with hs
  have hmono : Monotone c := Tuple.monotone_sort δ
  have hsepc : ∀ i i', i < i' → s i + s i' + b < c i' - c i := by
    intro i i' h
    have h1 := hsep (τ i) (τ i') (fun e => h.ne (τ.injective e))
    have h2 : c i ≤ c i' := hmono h.le
    rw [abs_sub_comm, abs_of_nonneg (by simp only [hc] at h2; omega)] at h1
    exact h1
  have hs0 : ∀ i, 0 ≤ s i := fun i => Int.natCast_nonneg _
  have hmem : ∀ (i : Fin (n + 1)) (t : ℤ), c i - s i ≤ t → t ≤ c i + s i → t ∈ usedGaps r δ := by
    intro i t h1 h2
    exact ⟨τ i, abs_le.2 ⟨by simp only [hc, hs] at h1 h2; omega,
      by simp only [hc, hs] at h1 h2; omega⟩⟩
  -- the used gaps and the unused gaps between two windows
  set Uf : Finset ℤ := Finset.univ.biUnion fun j => Finset.Icc (δ j - r j) (δ j + r j) with hUf
  have hUf_mem : ∀ t, t ∈ Uf ↔ t ∈ usedGaps r δ := by
    intro t
    simp only [hUf, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine exists_congr fun j => ?_
    rw [abs_le]; omega
  set M : Fin n → Finset ℤ := fun k =>
    Finset.Ico (c k.castSucc + s k.castSucc + 1) (c k.succ - s k.succ) with hM
  have hMb : ∀ k, b ≤ Fintype.card (M k) := by
    intro k
    have h := hsepc _ _ (k.castSucc_lt_succ)
    rw [Fintype.card_coe]
    simp only [hM, Int.card_Ico]
    omega
  have hUM : ∀ k, Disjoint Uf (M k) := by
    intro k
    refine Finset.disjoint_left.2 fun t htU htM => ?_
    simp only [hUf, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc] at htU
    obtain ⟨j, hj⟩ := htU
    simp only [hM, Finset.mem_Ico] at htM
    obtain ⟨i, rfl⟩ := τ.surjective j
    change c i - s i ≤ t ∧ t ≤ c i + s i at hj
    rcases le_or_gt i k.castSucc with h | h
    · rcases h.lt_or_eq with h' | h'
      · have := hsepc _ _ h'
        have := hs0 i
        have := hs0 k.castSucc
        omega
      · subst h'; omega
    · have h' : k.succ ≤ i := Fin.castSucc_lt_iff_succ_le.1 h
      rcases h'.lt_or_eq with h'' | h''
      · have := hsepc _ _ h''
        have := hs0 i
        have := hs0 k.succ
        omega
      · subst h''; omega
  have hMM : ∀ k k', k < k' → Disjoint (M k) (M k') := by
    intro k k' h
    refine Finset.disjoint_left.2 fun t ht ht' => ?_
    simp only [hM, Finset.mem_Ico] at ht ht'
    have h1 : c k.succ ≤ c k'.castSucc := hmono (Fin.succ_le_castSucc_iff.2 h)
    have := hs0 k.succ
    have := hs0 k'.castSucc
    omega
  set S : Unit ⊕ Fin n → Finset ℤ := Sum.elim (fun _ => Uf) M with hS
  have hSdis : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    rintro (i | i) (j | j) h
    · exact absurd rfl h
    · exact hUM j
    · exact (hUM i).symm
    · have hij : i ≠ j := fun e => h (e ▸ rfl)
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact hMM _ _ h'
      · exact (hMM _ _ h').symm
  -- the two parities between two windows
  set ext : (usedGaps r δ → ℕ) → ℤ → ℕ :=
    fun x t => if h : t ∈ usedGaps r δ then x ⟨t, h⟩ else 0 with hext
  set E : (usedGaps r δ → ℕ) → Fin n → Bool := fun x k =>
    xor (par (∑ t ∈ Finset.Ico (c k.castSucc) (c k.castSucc + s k.castSucc + 1), (ext x t : ℤ)))
      (par (∑ t ∈ Finset.Ico (c k.succ - s k.succ) (c k.succ), (ext x t : ℤ))) with hE
  set ξ : (k : Fin n) → (M k → ℕ) → Bool := fun k y => par (∑ t, (y t : ℤ)) with hξ
  set p : Fin n → ℝ := fun k => oddProb (Fintype.card (M k)) with hp
  set z : (ℤ → ℕ) → (Fin n → I) → Fin n → Bool :=
    fun D u k => fairBit (p k) (ξ k fun t => D t) (u k) with hz
  set P0 : (ℤ → ℕ) → Bool := fun D => par (gapPos D (c 0)) with hP0
  set H : (ℤ → ℕ) → Bool → (Fin n → I) → Fin (n + 1) → Bool := fun D h u j =>
    chain (xor h (P0 D)) (fun k => xor (E (used D) k) (z D u k)) (τ.symm j) with hH
  -- measurability
  have hmpos : ∀ m, Measurable fun D : ℤ → ℕ => gapPos D m := by
    intro m
    unfold gapPos
    exact (Finset.measurable_sum _ fun t _ =>
      (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_pi_apply t)).sub
      (Finset.measurable_sum _ fun t _ =>
        (measurable_of_countable (Nat.cast : ℕ → ℤ)).comp (measurable_pi_apply t))
  have hmP0 : Measurable P0 := (measurable_of_countable par).comp (hmpos _)
  have hmξ : ∀ k, Measurable (ξ k) := fun k => measurable_of_countable _
  have hmz : ∀ k, Measurable fun q : (ℤ → ℕ) × (Fin n → I) => z q.1 q.2 k := by
    intro k
    refine (measurable_fairBit (p k)).comp (Measurable.prodMk ((hmξ k).comp ?_) ?_)
    · exact measurable_pi_iff.2 fun t => (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply k).comp measurable_snd
  have hmE : ∀ k, Measurable fun x => E x k := fun k => measurable_of_countable _
  have hmH : Measurable fun q : (ℤ → ℕ) × Bool × (Fin n → I) => H q.1 q.2.1 q.2.2 := by
    have hg : Measurable fun q : (ℤ → ℕ) × Bool × (Fin n → I) => xor q.2.1 (P0 q.1) :=
      (measurable_of_finite fun a : Bool × Bool => xor a.1 a.2).comp
        ((measurable_fst.comp measurable_snd).prodMk (hmP0.comp measurable_fst))
    have ha : Measurable fun q : (ℤ → ℕ) × Bool × (Fin n → I) =>
        fun k => xor (E (used q.1) k) (z q.1 q.2.2 k) := by
      refine measurable_pi_iff.2 fun k => ?_
      refine (measurable_of_finite fun a : Bool × Bool => xor a.1 a.2).comp (Measurable.prodMk ?_ ?_)
      · exact (hmE k).comp (hmused.comp measurable_fst)
      · exact (hmz k).comp
          (f := fun q : (ℤ → ℕ) × Bool × (Fin n → I) => (q.1, q.2.2))
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    refine measurable_pi_iff.2 fun j => ?_
    exact (measurable_of_finite fun a : Bool × (Fin n → Bool) => chain a.1 a.2 (τ.symm j)).comp
      (hg.prodMk ha)
  -- the laws of the blocks
  set υ : Measure (Fin n → I) := Measure.pi fun _ => volume with hυ
  set πZ : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n => (coin (1 / 2)).toMeasure with hπZ
  set L : Measure (usedGaps r δ → ℕ) := P.map used with hL
  have : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hmused.aemeasurable).2 inferInstance
  have hB := blocks_law ν S hSdis
  have hsum := measurePreserving_sumPiEquivProdPi (X := fun i => S i → ℕ)
    (fun i : Unit ⊕ Fin n => Measure.pi fun _ : S i => ν)
  have hMlaw : ∀ k, MeasurePreserving (fun (D : ℤ → ℕ) (t : M k) => D t) P
      (Measure.pi fun _ : M k => ν) := fun k =>
    (measurePreserving_eval (fun i : Unit ⊕ Fin n => Measure.pi fun _ : S i => ν) (.inr k)).comp hB
  have hξp : ∀ k, (Measure.pi fun _ : M k => ν) {y | ξ k y = true} = ENNReal.ofReal (p k) :=
    fun k => odd_gap_prob ν hν (M k)
  have hpb : ∀ k, 0 ≤ p k ∧ p k < 1 := fun k => oddProb_bounds _
  -- the law of the used gaps and the fair bits
  have hF : MeasurePreserving (fun q : (ℤ → ℕ) × (Fin n → I) => (used q.1, z q.1 q.2))
      (P.prod υ) (L.prod πZ) := by
    set g1 : ((i : Unit) → (S (.inl i) → ℕ)) → (usedGaps r δ → ℕ) :=
      fun x t => x () ⟨t, (hUf_mem _).2 t.2⟩ with hg1
    have hmg1 : Measurable g1 := measurable_pi_iff.2 fun t =>
      (measurable_pi_apply _).comp (measurable_pi_apply ())
    have h1 : MeasurePreserving g1
        (Measure.pi fun i : Unit => Measure.pi fun _ : S (.inl i) => ν) L := by
      refine ⟨hmg1, ?_⟩
      have h0 := (measurePreserving_fst.comp (hsum.comp hB))
      rw [← h0.map_eq, Measure.map_map hmg1 h0.measurable]
      rfl
    have h2a := zip_preserving (fun k => Measure.pi fun _ : M k => ν)
      (fun _ : Fin n => (volume : Measure I))
    have h2b : MeasurePreserving
        (fun (w : (k : Fin n) → (M k → ℕ) × I) k => fairBit (p k) (ξ k (w k).1) (w k).2)
        (Measure.pi fun k => (Measure.pi fun _ : M k => ν).prod volume) πZ :=
      measurePreserving_pi _ _ fun k => fairBit_law _ (ξ k) (hmξ k) (p k) (hpb k).1 (hpb k).2 (hξp k)
    have h2 := h2b.comp h2a
    exact (h1.prod h2).comp ((measurePreserving_prodAssoc _ _ υ).comp
      ((hsum.prod (MeasurePreserving.id υ)).comp (hB.prod (MeasurePreserving.id υ))))
  -- the whole law
  have hshear : MeasurePreserving
      (fun q : (ℤ → ℕ) × Bool × (Fin n → I) => (q.1, xor q.2.1 (P0 q.1), q.2.2))
      (P.prod ((coin (1 / 2)).toMeasure.prod υ)) (P.prod ((coin (1 / 2)).toMeasure.prod υ)) := by
    refine (MeasurePreserving.id P).skew_product
      (g := fun D (hu : Bool × (Fin n → I)) => (xor hu.1 (P0 D), hu.2)) ?_ (ae_of_all _ fun D => ?_)
    · refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
      exact (measurable_of_finite fun a : Bool × Bool => xor a.1 a.2).comp
        ((measurable_fst.comp measurable_snd).prodMk (hmP0.comp measurable_fst))
    · exact (((⟨measurable_of_finite _, coin_half_xor (P0 D)⟩ :
        MeasurePreserving (fun h => xor h (P0 D)) _ _)).prod (MeasurePreserving.id υ)).map_eq
  have hcomb : MeasurePreserving
      (fun q : (ℤ → ℕ) × Bool × (Fin n → I) => (used q.1, q.2.1, z q.1 q.2.2))
      (P.prod ((coin (1 / 2)).toMeasure.prod υ)) (L.prod ((coin (1 / 2)).toMeasure.prod πZ)) :=
    (shuffle_preserving _ L πZ).comp (((MeasurePreserving.id (coin (1 / 2)).toMeasure).prod hF).comp
      (shuffle_preserving P _ υ))
  have hchain : MeasurePreserving
      (fun q : (usedGaps r δ → ℕ) × Bool × (Fin n → Bool) =>
        (q.1, fun j => chain q.2.1 (fun k => xor (E q.1 k) (q.2.2 k)) (τ.symm j)))
      (L.prod ((coin (1 / 2)).toMeasure.prod πZ))
      (L.prod (Measure.pi fun _ : Fin (n + 1) => (coin (1 / 2)).toMeasure)) :=
    (MeasurePreserving.id L).skew_product
      (g := fun x (q : Bool × (Fin n → Bool)) =>
        fun j => chain q.1 (fun k => xor (E x k) (q.2 k)) (τ.symm j))
      (measurable_of_countable _) (ae_of_all _ fun x => chain_law (E x) τ)
  refine ⟨H, hmH, ?_, ?_⟩
  · have h := (hchain.comp (hcomb.comp hshear)).map_eq
    rw [Measure.infinitePi_eq_pi]
    exact h
  -- the error
  have hdiff : ∀ k : Fin n, ∀ D : ℤ → ℕ,
      par (gapPos D (c k.succ))
        = xor (par (gapPos D (c k.castSucc))) (xor (E (used D) k) (ξ k fun t => D t)) := by
    intro k D
    have hsk := hsepc _ _ (k.castSucc_lt_succ)
    have h0 := hs0 k.castSucc
    have h1 := hs0 k.succ
    have hpos : ∀ a a' : ℤ, a ≤ a' →
        gapPos D a' = gapPos D a + ∑ t ∈ Finset.Ico a a', (D t : ℤ) := by
      intro a a' haa
      have hsplit : ∀ x y w : ℤ, x ≤ y → y ≤ w → ∑ t ∈ Finset.Ico x w, (D t : ℤ)
          = (∑ t ∈ Finset.Ico x y, (D t : ℤ)) + ∑ t ∈ Finset.Ico y w, (D t : ℤ) := by
        intro x y w hxy hyw
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive x y w),
          Finset.Ico_union_Ico_eq_Ico hxy hyw]
      unfold gapPos
      rcases le_or_gt 0 a with ha | ha
      · rw [Finset.Ico_eq_empty (show ¬ a < 0 by omega),
          Finset.Ico_eq_empty (show ¬ a' < 0 by omega), hsplit 0 a a' ha haa]
        simp
      rcases le_or_gt 0 a' with ha' | ha'
      · rw [Finset.Ico_eq_empty (show ¬ 0 < a by omega),
          Finset.Ico_eq_empty (show ¬ a' < 0 by omega), hsplit a 0 a' ha.le ha']
        simp
      · rw [Finset.Ico_eq_empty (show ¬ 0 < a by omega),
          Finset.Ico_eq_empty (show ¬ 0 < a' by omega), hsplit a a' 0 haa ha'.le]
        simp
    have hsplit3 : ∑ t ∈ Finset.Ico (c k.castSucc) (c k.succ), (D t : ℤ)
        = (∑ t ∈ Finset.Ico (c k.castSucc) (c k.castSucc + s k.castSucc + 1), (D t : ℤ))
          + (∑ t ∈ M k, (D t : ℤ))
          + ∑ t ∈ Finset.Ico (c k.succ - s k.succ) (c k.succ), (D t : ℤ) := by
      simp only [hM]
      rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        Finset.Ico_union_Ico_eq_Ico (by omega) (by omega),
        ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
        Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    have hA : ∑ t ∈ Finset.Ico (c k.castSucc) (c k.castSucc + s k.castSucc + 1),
          (ext (used D) t : ℤ)
        = ∑ t ∈ Finset.Ico (c k.castSucc) (c k.castSucc + s k.castSucc + 1), (D t : ℤ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      have htu : t ∈ usedGaps r δ := hmem k.castSucc t (by omega) (by omega)
      simp [hext, hused, htu]
    have hC : ∑ t ∈ Finset.Ico (c k.succ - s k.succ) (c k.succ), (ext (used D) t : ℤ)
        = ∑ t ∈ Finset.Ico (c k.succ - s k.succ) (c k.succ), (D t : ℤ) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Ico] at ht
      have htu : t ∈ usedGaps r δ := hmem k.succ t (by omega) (by omega)
      simp [hext, hused, htu]
    have hξD : ξ k (fun t => D t) = par (∑ t ∈ M k, (D t : ℤ)) := by
      simp only [hξ]
      rw [Finset.sum_coe_sort (M k) fun t => (D t : ℤ)]
    rw [hpos (c k.castSucc) (c k.succ) (by omega), par_add, hsplit3, par_add, par_add, hξD]
    simp only [hE, hA, hC]
    congr 1
    exact Bool.xor_right_comm _ _ _ ▸ rfl
  have hsub : {q : (ℤ → ℕ) × Bool × (Fin n → I) |
        ∃ j, H q.1 q.2.1 q.2.2 j ≠ xor q.2.1 (decide (Odd (gapPos q.1 (δ j))))}
      ⊆ ⋃ k : Fin n, {q | z q.1 q.2.2 k ≠ ξ k fun t => q.1 t} := by
    rintro ⟨D, h, u⟩ ⟨j, hj⟩
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
    have hW : ∀ i, chain (xor h (P0 D)) (fun k => xor (E (used D) k) (z D u k)) i
        = xor h (par (gapPos D (c i))) := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ k ih =>
        rw [chain_succ, ih, hcon k, hdiff k D, Bool.xor_assoc]
    apply hj
    change chain (xor h (P0 D)) (fun k => xor (E (used D) k) (z D u k)) (τ.symm j)
      = xor h (par (gapPos D (δ j)))
    rw [hW]
    simp [hc]
  have herr : ∀ k : Fin n, (P.prod ((coin (1 / 2)).toMeasure.prod υ))
      {q | z q.1 q.2.2 k ≠ ξ k fun t => q.1 t} ≤ (3 : ℝ≥0∞)⁻¹ ^ b := by
    intro k
    have h1 : MeasurePreserving (fun q : (ℤ → ℕ) × Bool × (Fin n → I) =>
        ((fun t : M k => q.1 t), q.2.2 k)) (P.prod ((coin (1 / 2)).toMeasure.prod υ))
        ((Measure.pi fun _ : M k => ν).prod volume) :=
      ((hMlaw k).prod (measurePreserving_eval (fun _ : Fin n => (volume : Measure I)) k)).comp
        ((MeasurePreserving.id P).prod (measurePreserving_snd (μ := (coin (1 / 2)).toMeasure)
          (ν := υ)))
    have hms : MeasurableSet {w : (M k → ℕ) × I | fairBit (p k) (ξ k w.1) w.2 ≠ ξ k w.1} := by
      have ha : Measurable fun w : (M k → ℕ) × I => fairBit (p k) (ξ k w.1) w.2 :=
        (measurable_fairBit (p k)).comp (((hmξ k).comp measurable_fst).prodMk measurable_snd)
      exact (measurableSet_eq_fun ha ((hmξ k).comp measurable_fst)).compl
    have h2 := h1.measure_preimage hms.nullMeasurableSet
    rw [fairBit_ne _ (ξ k) (hmξ k) (p k) (hpb k).1 (hpb k).2 (hξp k)] at h2
    refine le_of_eq_of_le h2 ?_
    have h3 : (3 : ℝ≥0∞)⁻¹ ^ b = ENNReal.ofReal ((1 / 3) ^ b) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h3]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hp]
    rw [oddProb_dev]
    have h4 : (1 / 3 : ℝ) ^ Fintype.card (M k) ≤ (1 / 3) ^ b :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hMb k)
    have h5 : (0 : ℝ) ≤ (1 / 3) ^ Fintype.card (M k) := by positivity
    linarith
  calc _ ≤ (P.prod ((coin (1 / 2)).toMeasure.prod υ))
        (⋃ k : Fin n, {q | z q.1 q.2.2 k ≠ ξ k fun t => q.1 t}) := measure_mono hsub
    _ ≤ ∑ k : Fin n, (P.prod ((coin (1 / 2)).toMeasure.prod υ))
        {q | z q.1 q.2.2 k ≠ ξ k fun t => q.1 t} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin n, (3 : ℝ≥0∞)⁻¹ ^ b := Finset.sum_le_sum fun k _ => herr k
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ ^ b := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      exact n.le_succ

end ArwPaired
