/-
The loss by the visit cap (l.229-231 of polynomial.tex): the event that the trial has more than
`D^(B_k)` visits is polynomially rare by the first moment, and on a rare event the number of
endpoints is small by its second moment.
-/
import HighDimSeeded.UpperTrialsRoot

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

/-- The trial has more visits than the cap with probability at most `D^(k+1)`. -/
private theorem capFail_le {d b : ℕ} {lam r : ℝ} (k h n : ℕ) (C γ K R₀ : ℝ) (hC : 0 < C)
    (hγ : 1 ≤ γ) (hK : 1 ≤ K) (hR₀ : 0 < R₀) (hd : 0 < d) (hn1 : 1 ≤ n)
    (hbn : (b : ℝ) ≤ R₀ * n + 1) (hnτ : (n : ℝ) * tauOf d ^ k ≤ K)
    (hγn : (γ ^ n) ^ 2 ≤ Real.exp (4 * K))
    (hsmall : tauOf d ≤ 1 / (4 * (R₀ + 1) * C * Real.exp (4 * K) * K ^ 3))
    (hsec : ∀ (i : Fin b), ∀ j ≤ n,
      (∫ ω : Fin b → Marks d, (aliveN h j (ω i) : ℝ) ^ 2 ∂bLaw d b lam r)
        ≤ C * (j + 1) * (γ ^ j) ^ 2)
    (hτ1 : tauOf d ≤ 1) :
    (bLaw d b lam r).real {ω : Fin b → Marks d | ¬ CapOK k h n ω} ≤ tauOf d ^ (k + 1) := by
  classical
  have hμ : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  have hτ : 0 < tauOf d := tauOf_pos hd
  set T : (Fin b → Marks d) → ℝ :=
    fun ω => ∑ i : Fin b, ∑ j ∈ Finset.range (n + 1), (aliveN h j (ω i) : ℝ) with hT_def
  set M : ℝ := (((2 * d) ^ Bk k : ℕ) : ℝ) with hM_def
  have hM : 0 < M := by
    rw [hM_def]
    exact_mod_cast pow_pos (by omega : 0 < 2 * d) _
  have hMinv : M⁻¹ = tauOf d ^ Bk k := by
    rw [hM_def]
    unfold tauOf
    push_cast
    rw [div_pow, one_pow, one_div]
  -- the event is `M < T`
  have hcount : ∀ (ω : Fin b → Marks d) (i : Fin b) (j : ℕ),
      countE (b := 1) j (fun ω' z => AliveT h ω' z.1 z.2) (fun _ => ω i) = aliveN h j (ω i) := by
    intro ω i j
    unfold countE aliveN AliveT
    rw [Finset.card_filter, Finset.sum_product, Finset.card_filter]
    simp
  have hS : {ω : Fin b → Marks d | ¬ CapOK k h n ω} = {ω | M < T ω} := by
    ext ω
    have e : T ω = ((∑ i : Fin b, ∑ j ∈ Finset.range (n + 1),
        countE (b := 1) j (fun ω' z => AliveT h ω' z.1 z.2) (fun _ => ω i) : ℕ) : ℝ) := by
      simp only [hT_def, hcount]
      push_cast
      rfl
    simp only [Set.mem_ofPred_eq, CapOK, not_le, e, hM_def, Nat.cast_lt]
  have hTm : Measurable T :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_aliveN_coord h j i
  have hSm : MeasurableSet {ω | M < T ω} := measurableSet_lt measurable_const hTm
  have hint : ∀ (i : Fin b) (j : ℕ),
      Integrable (fun ω : Fin b → Marks d => (aliveN h j (ω i) : ℝ)) (bLaw d b lam r) := by
    intro i j
    refine Integrable.of_bound (measurable_aliveN_coord h j i).aestronglyMeasurable
      ((genSet j).card : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_natCast]
    exact_mod_cast aliveN_le h j (ω i)
  have hTi : Integrable T (bLaw d b lam r) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j
  -- the first moment, from the second
  have hfirst : ∀ (i : Fin b), ∀ j ∈ Finset.range (n + 1),
      (∫ ω : Fin b → Marks d, (aliveN h j (ω i) : ℝ) ∂bLaw d b lam r)
        ≤ C * (n + 1) * Real.exp (4 * K) := by
    intro i j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hsq : Integrable (fun ω : Fin b → Marks d => (aliveN h j (ω i) : ℝ) ^ 2)
        (bLaw d b lam r) := by
      refine Integrable.of_bound
        ((measurable_aliveN_coord h j i).pow_const 2).aestronglyMeasurable
        (((genSet j).card : ℝ) ^ 2) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast aliveN_le h j (ω i)) 2
    have hle : ∀ ω : Fin b → Marks d,
        (aliveN h j (ω i) : ℝ) ≤ (aliveN h j (ω i) : ℝ) ^ 2 := by
      intro ω
      exact_mod_cast Nat.le_self_pow two_ne_zero (aliveN h j (ω i))
    refine le_trans (integral_mono (hint i j) hsq hle) (le_trans (hsec i j hjn) ?_)
    have h1 : (γ ^ j) ^ 2 ≤ Real.exp (4 * K) :=
      le_trans (pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one hγ) _)
        (pow_le_pow_right₀ hγ hjn) 2) hγn
    have h2 : (j : ℝ) + 1 ≤ n + 1 := by
      have : (j : ℝ) ≤ n := by exact_mod_cast hjn
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hC.le) h1 (sq_nonneg _)
      (mul_nonneg hC.le (by positivity))
  have hET : (∫ ω, T ω ∂bLaw d b lam r)
      ≤ (b : ℝ) * ((n + 1) * (C * (n + 1) * Real.exp (4 * K))) := by
    rw [hT_def, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    have h1 : ∀ i : Fin b, (∫ ω : Fin b → Marks d, ∑ j ∈ Finset.range (n + 1),
        (aliveN h j (ω i) : ℝ) ∂bLaw d b lam r) ≤ (n + 1) * (C * (n + 1) * Real.exp (4 * K)) := by
      intro i
      rw [integral_finsetSum _ fun j _ => hint i j]
      refine le_trans (Finset.sum_le_sum (hfirst i)) (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    refine le_trans (Finset.sum_le_sum fun i _ => h1 i) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Markov
  have hmarkov : (bLaw d b lam r).real {ω | M < T ω} ≤ (∫ ω, T ω ∂bLaw d b lam r) * M⁻¹ := by
    have h1 : ∀ ω, {ω | M < T ω}.indicator (fun _ => (1 : ℝ)) ω ≤ T ω * M⁻¹ := by
      intro ω
      by_cases hω : ω ∈ {ω | M < T ω}
      · rw [Set.indicator_of_mem hω, ← div_eq_mul_inv, one_le_div hM]
        exact le_of_lt hω
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Nat.cast_nonneg _) (inv_nonneg.2 hM.le)
    have h2 := integral_mono ((integrable_const (1 : ℝ)).indicator hSm) (hTi.mul_const M⁻¹) h1
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one, integral_mul_const] at h2
    exact h2
  rw [hS]
  refine le_trans hmarkov ?_
  -- powers of `D`
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hbn' : (b : ℝ) ≤ (R₀ + 1) * n := by nlinarith
  have hn2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  set A : ℝ := 4 * (R₀ + 1) * C * Real.exp (4 * K) * K ^ 3 with hA_def
  have hA : 0 < A := by
    have : 0 < K := lt_of_lt_of_le one_pos hK
    positivity
  have hET' : (∫ ω, T ω ∂bLaw d b lam r) * tauOf d ^ (3 * k) ≤ A := by
    have h3 : (∫ ω, T ω ∂bLaw d b lam r)
        ≤ 4 * (R₀ + 1) * C * Real.exp (4 * K) * (n : ℝ) ^ 3 := by
      refine le_trans hET ?_
      have h4 : (n : ℝ) + 1 ≤ 2 * n := hn2
      have h5 : (b : ℝ) * ((n + 1) * (C * (n + 1) * Real.exp (4 * K)))
          = b * (n + 1) ^ 2 * (C * Real.exp (4 * K)) := by ring
      rw [h5]
      have h6 : (b : ℝ) * (n + 1) ^ 2 ≤ (R₀ + 1) * n * (2 * n) ^ 2 :=
        mul_le_mul hbn' (pow_le_pow_left₀ (by positivity) h4 2) (by positivity) (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_right h6 (by positivity)) (le_of_eq ?_)
      ring
    have h7 : (n : ℝ) ^ 3 * tauOf d ^ (3 * k) ≤ K ^ 3 := by
      have : (n : ℝ) ^ 3 * tauOf d ^ (3 * k) = ((n : ℝ) * tauOf d ^ k) ^ 3 := by
        rw [mul_pow, ← pow_mul, mul_comm k 3]
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hnτ 3
    refine le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) ?_
    have h8 := mul_le_mul_of_nonneg_left h7
      (show 0 ≤ 4 * (R₀ + 1) * C * Real.exp (4 * K) by positivity)
    rw [hA_def]
    refine le_trans (le_of_eq ?_) h8
    ring
  have hsplit : Bk k = 3 * k + (k + 1) + (16 * k + 59) := by unfold Bk; omega
  have hAτ : A * tauOf d ^ (16 * k + 59) ≤ 1 := by
    have h1 : tauOf d ^ (16 * k + 59) ≤ tauOf d := pow_le_of_le_one hτ.le hτ1 (by omega)
    have h2 : A * tauOf d ≤ 1 := by
      have := (le_div_iff₀ hA).1 hsmall
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h1 hA.le) h2
  rw [hMinv, hsplit, pow_add, pow_add]
  have e : (∫ ω, T ω ∂bLaw d b lam r)
        * (tauOf d ^ (3 * k) * tauOf d ^ (k + 1) * tauOf d ^ (16 * k + 59))
      = ((∫ ω, T ω ∂bLaw d b lam r) * tauOf d ^ (3 * k)) * tauOf d ^ (16 * k + 59)
          * tauOf d ^ (k + 1) := by ring
  rw [e]
  have h9 := le_trans (mul_le_mul_of_nonneg_right hET' (pow_nonneg hτ.le (16 * k + 59))) hAτ
  have h10 := mul_le_mul_of_nonneg_right h9 (pow_nonneg hτ.le (k + 1))
  rwa [one_mul] at h10

theorem LossCapStmt_holds : LossCapStmt := by
  intro hS hR hP
  show LossSetting fun k h _ n _ _ _ w w' L x ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω
  classical
  intro lam hlam k h hk h4 hh K R₀ η hK hR₀ hη e he hek
  have hh4 : 4 ≤ h := by omega
  obtain ⟨C, ρ, d₂, hC, hρ, H2⟩ := second_total hS lam hlam h hh4
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hτsmall : ∀ δ : ℝ, 0 < δ → ∀ᶠ d in atTop, tauOf d ≤ δ := fun δ hδ =>
    tauOf_tendsto.eventually (ge_mem_nhds hδ)
  filter_upwards [near_and_one_le hP hR lam hlam h hh4 k e he hek ρ hρ,
    eventually_ge_atTop d₂, eventually_ge_atTop 1, hek,
    hτsmall (η ^ 2 / (2 * C * K)) (by positivity),
    hτsmall (1 / (4 * (R₀ + 1) * C * Real.exp (4 * K) * K ^ 3)) (by positivity)]
    with d hdr hd2 hd1 hde hdτ hdτ'
  intro n L b r γ V hV F U w x _ _ _ _ _ _ _ w' _
  have hd0 : 0 < d := hd1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hτ : 0 < tauOf d := tauOf_pos hd0
  have hτ1 : tauOf d ≤ 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    unfold tauOf
    rw [div_le_one (by positivity)]
    linarith
  have he0 : 0 < e d := lt_of_lt_of_le (pow_pos hτ k) hde.1
  obtain ⟨hrρ, -, hγ'⟩ := hdr
  have hγ : 1 ≤ γ := (hγ' γ V hV).1
  have hdn : d ≤ n := by
    have h1 : (d : ℝ) ≤ K / e d := by
      rw [le_div_iff₀ he0]
      have h2 : (d : ℝ) * tauOf d = 1 / 2 := by
        unfold tauOf; field_simp
      have h3 : (d : ℝ) * e d ≤ d * tauOf d := mul_le_mul_of_nonneg_left hde.2 hdR.le
      linarith
    exact Nat.le_floor h1
  have hn1 : 1 ≤ n := le_trans hd1 hdn
  have hb : 0 < b := by
    refine Nat.ceil_pos.2 (mul_pos hR₀ ?_)
    exact_mod_cast hn1
  have hbn : (b : ℝ) ≤ R₀ * n + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hR₀.le (Nat.cast_nonneg _))).le
  have hne : (n : ℝ) * e d ≤ K := by
    have h1 : (n : ℝ) ≤ K / e d := Nat.floor_le (by positivity)
    rwa [le_div_iff₀ he0] at h1
  have hnτ : (n : ℝ) * tauOf d ^ k ≤ K :=
    le_trans (mul_le_mul_of_nonneg_left hde.1 (Nat.cast_nonneg _)) hne
  have hγn : (γ ^ n) ^ 2 ≤ Real.exp (4 * K) := by
    have h1 : γ ≤ Real.exp (2 * e d) := by
      refine le_trans (hγ' γ V hV).2 ?_
      have := Real.add_one_le_exp (2 * e d)
      linarith
    have h2 : γ ^ n ≤ Real.exp (2 * K) := by
      refine le_trans (pow_le_pow_left₀ (le_trans zero_le_one hγ) h1 n) ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    refine le_trans (pow_le_pow_left₀ (pow_nonneg (le_trans zero_le_one hγ) _) h2 2) ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    push_cast
    ring
  have hμ : IsProbabilityMeasure (bLaw d b lam r) := by unfold bLaw; infer_instance
  obtain ⟨hint2, h2nd⟩ := H2 d hd2 r hrρ γ V hV hγ n b
  -- the second moment of one tree at every generation up to `n`
  have hsec : ∀ (i : Fin b), ∀ j ≤ n,
      (∫ ω : Fin b → Marks d, (aliveN h j (ω i) : ℝ) ^ 2 ∂bLaw d b lam r)
        ≤ C * (j + 1) * (γ ^ j) ^ 2 := by
    intro i j _
    have h1 := (H2 d hd2 r hrρ γ V hV hγ j 1).2
    have hmp : MeasurePreserving (fun ω : Fin b → Marks d => ω i) (bLaw d b lam r)
        (marksLaw d lam r 1) := by
      unfold bLaw
      exact measurePreserving_eval (μ := fun _ : Fin b => marksLaw d lam r 1) i
    have hmp0 : MeasurePreserving (fun ω : Fin 1 → Marks d => ω 0) (bLaw d 1 lam r)
        (marksLaw d lam r 1) := by
      unfold bLaw
      exact measurePreserving_eval (μ := fun _ : Fin 1 => marksLaw d lam r 1) 0
    have hf : Measurable fun ω : Marks d => (aliveN h j ω : ℝ) ^ 2 :=
      (measurable_aliveN h j).pow_const 2
    have e1 : (∫ ω : Fin b → Marks d, (aliveN h j (ω i) : ℝ) ^ 2 ∂bLaw d b lam r)
        = ∫ ω, (aliveN h j ω : ℝ) ^ 2 ∂marksLaw d lam r 1 := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
    have e2 : (∫ ω : Fin 1 → Marks d, totalN h j ω ^ 2 ∂bLaw d 1 lam r)
        = ∫ ω, (aliveN h j ω : ℝ) ^ 2 ∂marksLaw d lam r 1 := by
      have : (fun ω : Fin 1 → Marks d => totalN h j ω ^ 2)
          = fun ω => (aliveN h j (ω 0) : ℝ) ^ 2 := by
        funext ω; simp [totalN]
      rw [this, ← hmp0.map_eq,
        integral_map hmp0.measurable.aemeasurable hf.aestronglyMeasurable]
    rw [e1, ← e2]
    simpa using h1
  have hcap := capFail_le (d := d) (b := b) (lam := lam) (r := r) k h n C γ K R₀ hC hγ hK hR₀
    hd0 hn1 hbn hnτ hγn hdτ' hsec hτ1
  set S : Set (Fin b → Marks d) := {ω | ¬ CapOK k h n ω} with hS_def
  have hSm : MeasurableSet S := by
    refine measurableSet_of_congr (n := n) fun ω ω' H hω hc => hω ?_
    unfold CapOK at hc ⊢
    refine le_trans (le_of_eq ?_) hc
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    unfold countE
    congr 1
    refine Finset.filter_congr fun z hz => ?_
    have hz' : gen z.2 ≤ n :=
      le_trans (gen_of_mem_genSet (Finset.mem_product.1 hz).2).le hjn
    exact alive_congr h (ω := fun _ : Fin 1 => ω i) (ω' := fun _ : Fin 1 => ω' i) (n := n)
      (fun _ m hm => H i m hm) z.1 z.2 hz'
  obtain ⟨hi, hle⟩ := rare_small h n k S hSm C η γ K hC hη hγ hK hb hd0 hint2 h2nd hcap hnτ hdτ
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => Nat.cast_nonneg _) hi
    (ae_of_all _ fun ω => ?_)) hle
  show (countE n (fun ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω) ω : ℝ)
    ≤ S.indicator (totalN h n) ω
  by_cases hω : ω ∈ S
  · rw [Set.indicator_of_mem hω]
    exact countE_le_totalN h n _ ω fun z hz => hz.1.2.1
  · rw [Set.indicator_of_notMem hω]
    have : countE n (fun ω z => Endpoint h n L x w w' ω z ∧ ¬ CapOK k h n ω) ω = 0 := by
      unfold countE
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_of_forall_notMem fun z hz => hω ?_
      simp only [Finset.mem_filter] at hz
      exact hz.2.2
    rw [this]
    simp

end ArwHighDim.Seeded
