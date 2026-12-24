import StoredChips.Claims.MarkovProperty

/-!
The Markov property of the two-sided chains at the index zero, at all sites together:
given the heights `x` at zero, the heights at indices from zero on are the chains of the rule from
`x`, independent of the heights at indices at most zero. Used in `FreshAfterStabilization.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open StoredChips (Rule)

namespace HeightStacks

/-! ### The Markov property at the index zero -/

section Site

variable (R : Rule)

lemma measurable_seq_at {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] (k : ℤ) :
    Measurable fun s : Seq Ht => s k :=
  (measurable_pi_apply k).comp (comap_measurable Seq.val)

/-- At one site: given the height `h` at zero, the future is the chain from `h`, independent of the
past. -/
lemma site_markov (h3b : P3a2) [IsProbabilityMeasure (siteLaw R)] (h : Fin (R.B + 1)) :
    Measure.map (fun s : Seq (Fin (R.B + 1)) =>
        (fun n : ℕ => s (-(n : ℤ)), fun n : ℕ => s (n : ℤ))) ((siteLaw R).restrict {s | s 0 = h})
      = (Measure.map (fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ)))
          ((siteLaw R).restrict {s | s 0 = h})).prod (chainLaw R h) := by
  have : IsProbabilityMeasure (chainLaw R h) := by
    unfold chainLaw
    infer_instance
  have hpast : Measurable fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ)) :=
    Measurable.of_eval fun n => measurable_seq_at _
  have hfut : Measurable fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (n : ℤ) :=
    Measurable.of_eval fun n => measurable_seq_at _
  symm
  refine Measure.prod_eq fun P F hP hF => ?_
  set P' : Set (ℕ → Fin (R.B + 1)) := P ∩ {p | p 0 = h} with hP'
  have hP'm : MeasurableSet P' := hP.inter ((measurableSet_singleton h).preimage (measurable_pi_apply 0))
  have hset : (fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ))) ⁻¹' P ∩ {s | s 0 = h}
      = {s | (fun n : ℕ => s (-(n : ℤ))) ∈ P'} := by
    ext s
    simp [hP']
  have hmk := h3b R 0 P' F hP'm hF
  simp only [zero_sub, zero_add] at hmk
  have hconst : ∫⁻ s in {s : Seq (Fin (R.B + 1)) | (fun n : ℕ => s (-(n : ℤ))) ∈ P'},
        chainLaw R (s 0) F ∂siteLaw R
      = chainLaw R h F * siteLaw R {s | (fun n : ℕ => s (-(n : ℤ))) ∈ P'} := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun (hpast hP'm) fun s hs => ?_
    have : s 0 = h := by simpa using hs.2
    simp only [this]
  rw [Measure.map_apply (hpast.prodMk hfut) (hP.prod hF),
    Measure.restrict_apply ((hpast.prodMk hfut) (hP.prod hF)), Measure.map_apply hpast hP,
    Measure.restrict_apply (hpast hP), hset, mul_comm, ← hconst, ← hmk]
  congr 1
  ext s
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, hP',
    Nat.cast_zero, neg_zero]
  tauto

/-- At all sites together: the past with `x` at zero and the chains from `x` are independent. -/
lemma sites_markov (h3b : P3a2) [IsProbabilityMeasure (siteLaw R)] (V : Type) [Fintype V]
    (x : V → Fin (R.B + 1)) (P H : Set (V → ℕ → Fin (R.B + 1))) (hP : MeasurableSet P)
    (hH : MeasurableSet H) :
    nuK R V {b | (fun i (n : ℕ) => b i (-(n : ℤ))) ∈ P ∧ (∀ i, b i 0 = x i)
        ∧ (fun i (n : ℕ) => b i (n : ℤ)) ∈ H}
      = nuK R V {b | (fun i (n : ℕ) => b i (-(n : ℤ))) ∈ P ∧ (∀ i, b i 0 = x i)}
        * heightStack R x H := by
  have hch : ∀ i, IsProbabilityMeasure (chainLaw R (x i)) := fun i => by
    unfold chainLaw
    infer_instance
  set E : Set (V → Seq (Fin (R.B + 1))) := Set.univ.pi fun i => {s | s 0 = x i} with hE
  set μ : V → Measure (Seq (Fin (R.B + 1))) :=
    fun i => (siteLaw R).restrict {s | s 0 = x i} with hμ
  have hres : (nuK R V).restrict E = Measure.pi μ := by
    unfold nuK prodLaw
    rw [Measure.infinitePi_eq_pi, hE]
    exact Measure.restrict_pi_pi (fun _ => siteLaw R) _
  have hp1 : Measurable fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ)) :=
    Measurable.of_eval fun n => measurable_seq_at _
  have hf1 : Measurable fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (n : ℤ) :=
    Measurable.of_eval fun n => measurable_seq_at _
  set past : (V → Seq (Fin (R.B + 1))) → V → ℕ → Fin (R.B + 1) :=
    fun b i n => b i (-(n : ℤ)) with hpastdef
  set fut : (V → Seq (Fin (R.B + 1))) → V → ℕ → Fin (R.B + 1) := fun b i n => b i (n : ℤ) with hfutdef
  have hpast : Measurable past := Measurable.of_eval fun i => hp1.comp (measurable_pi_apply i)
  have hfut : Measurable fut := Measurable.of_eval fun i => hf1.comp (measurable_pi_apply i)
  have hpm : Measure.map past (Measure.pi μ)
      = Measure.pi fun i => Measure.map (fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ))) (μ i) :=
    Measure.pi_map_pi fun i => hp1.aemeasurable
  have hjoint : Measure.map (fun b => (past b, fut b)) (Measure.pi μ)
      = (Measure.map past (Measure.pi μ)).prod (heightStack R x) := by
    have h1 : Measure.map (fun b i => (fun n : ℕ => b i (-(n : ℤ)), fun n : ℕ => b i (n : ℤ)))
          (Measure.pi μ)
        = Measure.pi fun i => (Measure.map (fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ)))
            (μ i)).prod (chainLaw R (x i)) := by
      rw [Measure.pi_map_pi (f := fun _ (s : Seq (Fin (R.B + 1))) =>
        (fun n : ℕ => s (-(n : ℤ)), fun n : ℕ => s (n : ℤ)))
        fun i => (hp1.prodMk hf1).aemeasurable]
      exact congrArg Measure.pi (funext fun i => site_markov R h3b (x i))
    have h2 := (measurePreserving_arrowProdEquivProdArrow (ℕ → Fin (R.B + 1))
      (ℕ → Fin (R.B + 1)) V
      (fun i => Measure.map (fun (s : Seq (Fin (R.B + 1))) (n : ℕ) => s (-(n : ℤ))) (μ i))
      (fun i => chainLaw R (x i))).map_eq
    rw [← h1, Measure.map_map (MeasurableEquiv.measurable _)] at h2
    swap
    · exact Measurable.of_eval fun i => (hp1.prodMk hf1).comp (measurable_pi_apply i)
    rw [hpm]
    unfold heightStack
    rw [Measure.infinitePi_eq_pi]
    exact h2
  have key : ∀ H' : Set (V → ℕ → Fin (R.B + 1)), MeasurableSet H' →
      nuK R V {b | past b ∈ P ∧ (∀ i, b i 0 = x i) ∧ fut b ∈ H'}
        = Measure.map past (Measure.pi μ) P * heightStack R x H' := by
    intro H' hH'
    have : IsProbabilityMeasure (heightStack R x) := by
      unfold heightStack
      infer_instance
    have hset : {b : V → Seq (Fin (R.B + 1)) | past b ∈ P ∧ (∀ i, b i 0 = x i) ∧ fut b ∈ H'}
        = (fun b => (past b, fut b)) ⁻¹' (P ×ˢ H') ∩ E := by
      ext b
      simp only [hE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_univ_pi]
      tauto
    rw [hset, ← Measure.restrict_apply ((hpast.prodMk hfut) (hP.prod hH')), hres,
      ← Measure.map_apply (hpast.prodMk hfut) (hP.prod hH'), hjoint, Measure.prod_prod]
  have huniv := key Set.univ .univ
  have : IsProbabilityMeasure (heightStack R x) := by
    unfold heightStack
    infer_instance
  simp only [Set.mem_univ, and_true, measure_univ, mul_one] at huniv
  rw [huniv]
  exact key H hH

end Site

end HeightStacks
