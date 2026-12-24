/-
The independence statement F6: the additions and the direction stacks of the model
are independent, the additions uniform and the signs fair. Almost surely every list of
instructions has infinitely many jumps, so the direction stacks are the coins of `dirCoin`, whose
law is that of independent fair coins.
-/
import ArwInterface.SignReplace
import ArwInterface.InsCoins

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwInterface

open Process

namespace SignInd

/-- The number of a site of `{1, ..., n}`. -/
def pos {n : ℕ} (x : dom n) : ℤ := (((x : Site 1) 0).toNat : ℕ)

lemma pos_injective (n : ℕ) : Function.Injective (pos (n := n)) := by
  intro x y h
  have hmem : ∀ z : dom n, 0 ≤ (z : Site 1) 0 := by
    intro z
    obtain ⟨j, -, hj⟩ := (SignRep.mem_dom n z).1 z.2
    rw [← hj]
    simp [pt]
  apply Subtype.ext
  funext i
  rw [Subsingleton.elim i 0]
  have hx := hmem x
  have hy := hmem y
  simp only [pos] at h
  omega

lemma exists_pos {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) : ∃ x : dom n, pos x = j := by
  exact ⟨⟨pt j, (SignRep.mem_dom n _).2 ⟨j, hj, rfl⟩⟩, by simp [pos, pt]⟩

/-- The sign of a coin. -/
def sign (c : Bool) : ℤ := if c then 1 else -1

/-- The position of the coin used by the variable `q`. -/
def place {n : ℕ} (q : Σ j : Fin n, Fin (mNat n (j + 1))) : ℕ × ℕ := (q.1 + 1, q.2)

lemma place_injective (n : ℕ) : Function.Injective (place (n := n)) := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  simp only [place, Prod.mk.injEq, add_left_inj] at h
  obtain rfl : a = a' := Fin.ext h.1
  obtain rfl : k = k' := Fin.ext h.2
  rfl

/-- The uniform measure on `{1, ..., n}`. -/
noncomputable abbrev unif (n : ℕ) : Measure (dom n) := (n : ℝ≥0∞)⁻¹ • Measure.count

lemma isProbabilityMeasure_unif (n : ℕ) (hn : n ≠ 0) : IsProbabilityMeasure (unif n) := by
  refine ⟨?_⟩
  have h : Fintype.card (dom n) = n := by
    rw [Fintype.card_coe, dom, ArwHyper.seg, Finset.card_map, Int.card_Ico]
    omega
  rw [Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, h, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)

/-- The laws of the variables of F6. -/
noncomputable def law (n : ℕ) : Indep n → Measure ℤ
  | .inl _ => (unif n).map pos
  | .inr _ => Ins.fairCoin.map sign

/-- The variables of F6 as functions of the additions and the coins. -/
def vars (n : ℕ) (z : (Fin n → dom n) × (ℕ × ℕ → Bool)) : Indep n → ℤ :=
  Sum.elim (fun r => pos (z.1 r)) fun q => sign (z.2 (place q))

lemma measurable_vars (n : ℕ) : Measurable (vars n) := by
  refine Measurable.of_eval fun i => ?_
  rcases i with r | q
  · exact (measurable_of_countable pos).comp ((measurable_pi_apply r).comp measurable_fst)
  · exact (measurable_of_countable sign).comp
      ((measurable_pi_apply (place q)).comp measurable_snd)

lemma map_vars (n : ℕ) (hn : n ≠ 0) :
    ((addLaw n).prod coinLaw).map (vars n) = Measure.pi (law n) := by
  have := isProbabilityMeasure_unif n hn
  have : IsProbabilityMeasure coinLaw := by
    unfold coinLaw
    infer_instance
  have : IsProbabilityMeasure (addLaw n) := by
    unfold addLaw
    infer_instance
  have : ∀ i, IsProbabilityMeasure (law n i) := by
    rintro (r | q)
    · exact ⟨by
        change Measure.map pos (unif n) Set.univ = 1
        rw [Measure.map_apply (measurable_of_countable pos) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    · exact ⟨by
        change Measure.map sign (Ins.fairCoin) Set.univ = 1
        rw [Measure.map_apply (measurable_of_countable sign) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  have : Nonempty (Σ j : Fin n, Fin (mNat n (j + 1))) :=
    ⟨⟨⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, by
      unfold mNat
      simp
      omega⟩⟩⟩
  have hA : (addLaw n).map (fun X r => pos (X r))
      = Measure.pi fun r : Fin n => law n (.inl r) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n => unif n) (f := fun _ => pos)
      (fun _ => (measurable_of_countable pos).aemeasurable)
    exact h
  have hBm : Measurable fun (c : ℕ × ℕ → Bool)
      (q : Σ j : Fin n, Fin (mNat n (j + 1))) => c (place q) :=
    Measurable.of_eval fun q => measurable_pi_apply (place q)
  have hB : coinLaw.map (fun c q => sign (c (place (n := n) q)))
      = Measure.pi fun q : Σ j : Fin n, Fin (mNat n (j + 1)) => law n (.inr q) := by
    have h1 : coinLaw.map (fun c q => c (place (n := n) q))
        = Measure.pi fun _ : Σ j : Fin n, Fin (mNat n (j + 1)) => Ins.fairCoin := by
      rw [← Measure.infinitePi_eq_pi]
      exact Ins.infinitePi_map_reindex Ins.fairCoin place (place_injective n)
    have h2 := Measure.pi_map_pi
      (μ := fun _ : Σ j : Fin n, Fin (mNat n (j + 1)) => Ins.fairCoin) (f := fun _ => sign)
      (fun _ => (measurable_of_countable sign).aemeasurable)
    have h3 : Measurable fun (x : (Σ j : Fin n, Fin (mNat n (j + 1))) → Bool) q => sign (x q) :=
      Measurable.of_eval fun q => (measurable_of_countable sign).comp (measurable_pi_apply q)
    calc coinLaw.map (fun c q => sign (c (place (n := n) q)))
        = (coinLaw.map (fun c q => c (place (n := n) q))).map (fun x q => sign (x q)) :=
          (Measure.map_map h3 hBm).symm
      _ = _ := by
          rw [h1]
          exact h2
  have hAm : Measurable fun (X : Fin n → dom n) r => pos (X r) :=
    measurable_of_countable _
  have hBm' : Measurable fun (c : ℕ × ℕ → Bool) q => sign (c (place (n := n) q)) :=
    Measurable.of_eval fun q => (measurable_of_countable sign).comp
      (measurable_pi_apply (place q))
  have e : vars n = (MeasurableEquiv.sumPiEquivProdPi fun _ : Indep n => ℤ).symm
      ∘ Prod.map (fun X r => pos (X r)) (fun c q => sign (c (place q))) := by
    funext z i
    rcases i with r | q <;> rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (hAm.prodMap hBm'),
    ← Measure.map_prod_map _ _ hAm hBm', hA, hB]
  exact (measurePreserving_sumPiEquivProdPi_symm (law n)).map_eq

end SignInd

open SignInd in
/-- The model has F6. -/
theorem signsIndep_holds : SignsIndep := by
  intro lam hlam hB n
  change iIndepFun (indepVar (modelProcess lam) n) (sampleLaw lam n) ∧
    (∀ r < n, ∀ j ∈ Finset.Icc 1 n, sampleLaw lam n {ω | modelX n r ω = j} = (n : ℝ≥0∞)⁻¹) ∧
    ∀ j ∈ Finset.Icc 1 n, ∀ k < mNat n j,
      sampleLaw lam n {ω | modelSig n j k ω = 1} = 2⁻¹ ∧
        sampleLaw lam n {ω | modelSig n j k ω = -1} = 2⁻¹
  have : IsProbabilityMeasure (sampleLaw lam n) := (hB n).1
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨?_, fun r hr => absurd hr (Nat.not_lt_zero r), fun j hj => ?_⟩
    · have : IsEmpty (Indep 0) := by
        unfold Indep
        infer_instance
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets _ => ?_
      rw [Finset.eq_empty_of_isEmpty S]
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Finset.prod_empty]
      exact (hB 0).1.measure_univ
    · simp at hj
  have := Ins.isProbabilityMeasure_instr hlam
  have := isProbabilityMeasure_unif n hn
  have : IsProbabilityMeasure (addLaw n) := by
    unfold addLaw
    infer_instance
  have : IsProbabilityMeasure (insLaw lam) := by
    unfold insLaw
    infer_instance
  have : IsProbabilityMeasure (firstLaw lam n) := by
    refine ⟨?_⟩
    have h : sampleLaw lam n Set.univ = 1 := measure_univ
    rwa [sampleLaw, ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ,
      Measure.prod_prod, measure_univ (μ := addLaw n), measure_univ (μ := insLaw lam),
      one_mul, mul_one] at h
  have : ∀ i, IsProbabilityMeasure (law n i) := by
    rintro (r | q)
    · exact ⟨by
        change Measure.map pos (unif n) Set.univ = 1
        rw [Measure.map_apply (measurable_of_countable pos) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
    · exact ⟨by
        change Measure.map sign (Ins.fairCoin) Set.univ = 1
        rw [Measure.map_apply (measurable_of_countable sign) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  set G : Sample n → (Fin n → dom n) × (ℕ × ℕ → Bool) :=
    fun ω => (ω.2.1, Ins.dirCoin ω.2.2) with hG
  have hGm : Measurable G :=
    measurable_snd.fst.prodMk (Ins.measurable_dirCoin.comp measurable_snd.snd)
  have hGlaw : (sampleLaw lam n).map G = (addLaw n).prod coinLaw := by
    have e : G = Prod.map id Ins.dirCoin ∘ Prod.snd := rfl
    have hm : Measurable (Prod.map (id : (Fin n → dom n) → _) Ins.dirCoin) :=
      measurable_id.prodMap Ins.measurable_dirCoin
    rw [e, ← Measure.map_map hm measurable_snd, sampleLaw, Measure.map_snd_prod,
      measure_univ, one_smul, ← Measure.map_prod_map _ _ measurable_id Ins.measurable_dirCoin,
      Measure.map_id, Ins.insLaw_map_dirCoin hlam]
  set V : Sample n → Indep n → ℤ := fun ω => vars n (G ω) with hV
  have hVm : Measurable V := (measurable_vars n).comp hGm
  have hVlaw : (sampleLaw lam n).map V = Measure.pi (law n) := by
    rw [show V = vars n ∘ G from rfl, ← Measure.map_map (measurable_vars n) hGm, hGlaw,
      map_vars n hn]
  have hmarg : ∀ i, (sampleLaw lam n).map (fun ω => V ω i) = law n i := by
    intro i
    rw [show (fun ω => V ω i) = Function.eval i ∘ V from rfl,
      ← Measure.map_map (measurable_pi_apply i) hVm, hVlaw]
    exact (measurePreserving_eval (law n) i).map_eq
  have hind : iIndepFun (fun i ω => V ω i) (sampleLaw lam n) := by
    have hm : ∀ i, AEMeasurable (fun ω => V ω i) (sampleLaw lam n) :=
      fun i => ((measurable_pi_apply i).comp hVm).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hm]
    simp only [hmarg]
    exact hVlaw
  have hinf : ∀ᵐ ω ∂sampleLaw lam n, ∀ x : Site 1, {t | ω.2.2 x t ≠ none}.Infinite :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (infiniteJumps_holds lam hlam))
  have hsig : ∀ᵐ ω ∂sampleLaw lam n, ∀ j k,
      modelSig n j k ω = sign (Ins.dirCoin ω.2.2 (j, k)) := by
    filter_upwards [hinf] with ω h j k
    change sigOf ω.2.2 j k = _
    rw [Ins.sigOf_eq_coinSig _ h]
    rfl
  have hae : ∀ i, indepVar (modelProcess lam) n i =ᵐ[sampleLaw lam n] fun ω => V ω i := by
    rintro (r | q)
    · refine ae_of_all _ fun ω => ?_
      change (modelX n r ω : ℤ) = pos (ω.2.1 r)
      rw [modelX, dite_eq_left r.2]
      rfl
    · filter_upwards [hsig] with ω h
      exact h _ _
  have hprob : ∀ (i : Indep n) (v : ℤ),
      sampleLaw lam n {ω | V ω i = v} = law n i {v} := by
    intro i v
    rw [← hmarg i, Measure.map_apply (show Measurable fun ω => V ω i from
      (measurable_pi_apply i).comp hVm) (measurableSet_singleton v)]
    rfl
  refine ⟨hind.congr fun i => (hae i).symm, fun r hr j hj => ?_, fun j hj k hk => ?_⟩
  · obtain ⟨x, hx⟩ := exists_pos hj
    have hset : {ω : Sample n | modelX n r ω = j} = {ω | V ω (.inl ⟨r, hr⟩) = (j : ℤ)} := by
      ext ω
      change modelX n r ω = j ↔ pos (ω.2.1 ⟨r, hr⟩) = (j : ℤ)
      rw [modelX, dite_eq_left hr]
      exact (Nat.cast_inj (R := ℤ)).symm
    have hpre : pos ⁻¹' {(j : ℤ)} = ({x} : Set (dom n)) := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, ← hx,
        (pos_injective n).eq_iff]
    rw [hset, hprob]
    change (unif n).map pos {(j : ℤ)} = _
    rw [Measure.map_apply (measurable_of_countable pos) (measurableSet_singleton _), hpre,
      Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  · have hj' := Finset.mem_Icc.1 hj
    have hidx : j - 1 < n := by omega
    have e : j - 1 + 1 = j := by omega
    have hk' : k < mNat n (j - 1 + 1) := by rwa [e]
    let q : Σ a : Fin n, Fin (mNat n (a + 1)) := ⟨⟨j - 1, hidx⟩, ⟨k, hk'⟩⟩
    have hq : place q = (j, k) := by simp [place, q, e]
    have hset : ∀ v : ℤ, sampleLaw lam n {ω | modelSig n j k ω = v}
        = Ins.fairCoin (sign ⁻¹' {v}) := by
      intro v
      have h : sampleLaw lam n {ω | modelSig n j k ω = v}
          = sampleLaw lam n {ω | V ω (.inr q) = v} := by
        refine measure_congr ?_
        filter_upwards [hsig] with ω h
        refine propext ?_
        change modelSig n j k ω = v ↔ sign (Ins.dirCoin ω.2.2 (place q)) = v
        rw [h, hq]
      rw [h, hprob]
      exact Measure.map_apply (measurable_of_countable sign) (measurableSet_singleton _)
    have h1 : sign ⁻¹' {(1 : ℤ)} = {true} := by
      ext c
      cases c <;> simp [sign]
    have h2 : sign ⁻¹' {(-1 : ℤ)} = {false} := by
      ext c
      cases c <;> simp [sign]
    rw [hset, hset, h1, h2]
    exact ⟨Ins.fairCoin_singleton true, Ins.fairCoin_singleton false⟩

end ArwInterface
