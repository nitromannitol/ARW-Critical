import StoredChipsThreshold.JumpCountFacts
import StoredChips.MarkovProperty

/-!
What has not been read is fresh: the Markov property of one chain, a product over sites with a
cut at finitely many of them, the cut of the directions, and that a finite stabilization
reads only what `readPart` records. The statements are in `BaseClaims.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold

/-! ### The Markov property of one chain -/

theorem chainMarkovProperty_holds : ChainMarkovProperty := by
  intro R h n v
  have hprob : ∀ g, IsProbabilityMeasure (chainLaw R g) := fun g => by
    unfold chainLaw; infer_instance
  have hshift : Measurable fun (b : ℕ → Fin (R.B + 1)) (k : ℕ) => b (n + k) :=
    Measurable.of_eval fun k => measurable_pi_apply (n + k)
  have hm : ∀ (m : ℕ) (w : ℕ → Fin (R.B + 1)), MeasurableSet (initialCylinder m w) := by
    intro m w
    simp only [initialCylinder, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_singleton (w j)).preimage (measurable_pi_apply j)
  change ((chainLaw R h).restrict (initialCylinder n v)).map (fun b k => b (n + k))
    = chainLaw R h (initialCylinder n v) • chainLaw R (v n)
  refine ext_of_initialCylinder (fun m w => ?_) ?_
  swap
  · rw [Measure.map_apply hshift .univ, Set.preimage_univ, Measure.restrict_apply_univ,
      Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [Measure.map_apply hshift (hm m w), Measure.restrict_apply (hshift (hm m w)),
    Measure.smul_apply, smul_eq_mul, chainLaw_initialCylinder h n v,
    chainLaw_initialCylinder (v n) m w]
  by_cases h0 : w 0 = v n
  swap
  · rw [ite_eq_right h0, zero_mul, mul_zero]
    refine measure_mono_null (fun b hb => h0 ?_) measure_empty
    have h1 : b n = w 0 := hb.1 0 (Nat.zero_le _)
    exact h1.symm.trans (hb.2 n le_rfl)
  let u : ℕ → Fin (R.B + 1) := fun j => if j ≤ n then v j else w (j - n)
  have hu1 : ∀ j ≤ n, u j = v j := fun j hj => ite_eq_left hj
  have hu2 : ∀ j, u (n + j) = w j := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (hu1 n le_rfl).trans h0.symm
    · have hlt : ¬ n + j ≤ n := by omega
      change (if n + j ≤ n then v (n + j) else w (n + j - n)) = w j
      rw [ite_eq_right hlt, Nat.add_sub_cancel_left]
  have e : (fun (b : ℕ → Fin (R.B + 1)) (k : ℕ) => b (n + k)) ⁻¹' initialCylinder m w
      ∩ initialCylinder n v = initialCylinder (n + m) u := by
    ext b
    refine ⟨fun ⟨h1, h2⟩ j hj => ?_, fun hb => ⟨fun k hk => ?_, fun j hj => ?_⟩⟩
    · rcases le_or_gt j n with hjn | hjn
      · rw [hu1 j hjn]
        exact h2 j hjn
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn.le
        rw [hu2]
        exact h1 k (by omega)
    · rw [← hu2]
      exact hb (n + k) (by omega)
    · rw [← hu1 j hj]
      exact hb j (by omega)
  rw [e, chainLaw_initialCylinder h (n + m) u, Finset.prod_range_add, ite_eq_left h0,
    hu1 0 (Nat.zero_le _), one_mul, mul_assoc]
  refine congrArg _ (congrArg₂ _ (Finset.prod_congr rfl fun j hj => ?_)
    (Finset.prod_congr rfl fun j _ => ?_))
  · rw [Finset.mem_range] at hj
    rw [hu1 j hj.le, hu1 (j + 1) hj]
  · rw [hu2, Nat.add_assoc, hu2]

/-! ### A product over sites with a cut at finitely many of them -/

theorem productCut_holds : ProductCut := by
  intro ι E F _ _ P _ Q _ S f hS hf hQ V hV
  set μ := Measure.infinitePi P with hμ
  set c := μ (Set.pi (V : Set ι) S) with hc
  have hmap : Measurable fun (ω : ∀ i, E i) (i : ι) => f i (ω i) :=
    Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hcprod : c = ∏ i ∈ V, P i (S i) := Measure.infinitePi_pi _ fun i _ => hS i
  rcases eq_or_ne c 0 with h0 | h0
  · rw [h0, zero_smul, Measure.restrict_eq_zero.2 (hc ▸ h0), Measure.map_zero]
  have htop : c ≠ ⊤ := measure_ne_top _ _
  have key : c⁻¹ • (μ.restrict (Set.pi (V : Set ι) S)).map (fun ω i => f i (ω i))
      = Measure.infinitePi Q := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hbox : MeasurableSet (Set.pi (s : Set ι) t) :=
      MeasurableSet.pi s.countable_toSet fun i _ => ht i
    let t' : ∀ i, Set (F i) := fun i => if i ∈ s then t i else Set.univ
    have ht' : ∀ i, MeasurableSet (t' i) := fun i => by
      dsimp only [t']
      split_ifs
      exacts [ht i, .univ]
    have hset : (fun (ω : ∀ i, E i) i => f i (ω i)) ⁻¹' Set.pi (s : Set ι) t
        ∩ Set.pi (V : Set ι) S
          = Set.pi ((s ∪ V : Finset ι) : Set ι) fun i => S i ∩ f i ⁻¹' t' i := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.coe_union,
        Set.mem_union, Finset.mem_coe, t']
      constructor
      · rintro ⟨h1, h2⟩ i _
        constructor
        · by_cases hi : i ∈ V
          · exact h2 i hi
          · rw [hV i hi]; trivial
        · split_ifs with hi
          exacts [h1 i hi, trivial]
      · intro h
        refine ⟨fun i hi => ?_, fun i hi => (h i (Or.inr hi)).1⟩
        have := (h i (Or.inl hi)).2
        rwa [ite_eq_left hi] at this
    have hone : ∀ i, P i (S i ∩ f i ⁻¹' t' i) = P i (S i) * Q i (t' i) := fun i => by
      have h := congrArg (fun m : Measure (F i) => m (t' i)) (hQ i)
      simp only [Measure.map_apply (hf i) (ht' i), Measure.restrict_apply (hf i (ht' i)),
        Measure.smul_apply, smul_eq_mul] at h
      rwa [Set.inter_comm] at h
    have hP : ∏ i ∈ s ∪ V, P i (S i) = c := by
      rw [hcprod]
      refine (Finset.prod_subset Finset.subset_union_right fun i _ hi => ?_).symm
      rw [hV i hi, measure_univ]
    have hQ' : ∏ i ∈ s ∪ V, Q i (t' i) = ∏ i ∈ s, Q i (t i) := by
      rw [← Finset.prod_subset (Finset.subset_union_left (s₁ := s) (s₂ := V)) fun i _ hi => ?_]
      · exact Finset.prod_congr rfl fun i hi => by simp only [t', ite_eq_left hi]
      · simp only [t', ite_eq_right hi, measure_univ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmap hbox,
      Measure.restrict_apply (hmap hbox), hset,
      Measure.infinitePi_pi _ fun i _ => (hS i).inter (hf i (ht' i)),
      Finset.prod_congr rfl fun i _ => hone i, Finset.prod_mul_distrib, hP, hQ', ← mul_assoc,
      ENNReal.inv_mul_cancel h0 htop, one_mul]
  rw [← key, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]

/-! ### The cut of the directions -/

/-- A sequence of independent variables with one law, read from the place `n` on, is again one. -/
theorem infinitePi_map_add {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) : (Measure.infinitePi fun _ : ℕ => ν).map (fun s k => s (n + k))
      = Measure.infinitePi fun _ : ℕ => ν := by
  have hsh : Measurable fun (s : ℕ → X) (k : ℕ) => s (n + k) :=
    Measurable.of_eval fun k => measurable_pi_apply (n + k)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hinj : Set.InjOn (fun k => n + k) (s : Set ℕ) := fun _ _ _ _ h => Nat.add_left_cancel h
  have e : (fun (w : ℕ → X) k => w (n + k)) ⁻¹' Set.pi (s : Set ℕ) t
      = Set.pi ((s.image fun k => n + k : Finset ℕ) : Set ℕ) fun j => t (j - n) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_image, Set.forall_mem_image,
      Nat.add_sub_cancel_left]
  rw [Measure.map_apply hsh (MeasurableSet.pi s.countable_toSet fun i _ => ht i), e,
    Measure.infinitePi_pi _ fun i _ => ht (i - n), Finset.prod_image hinj]
  simp only [Nat.add_sub_cancel_left]

theorem directionsCut_holds : DirectionsCut := by
  intro d _ u
  set ν := (PMF.uniformOfFintype (Fin d × Bool)).toMeasure with hν
  have hprob : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hindep : iIndepFun (fun (q : Site d × ℕ) (e : DirSt d) => e q.1 q.2) (dirLaw d) := by
    have h : iIndepFun (fun (q : (_ : Site d) × ℕ) (e : DirSt d) => e q.1 q.2) (dirLaw d) :=
      iIndepFun_uncurry_infinitePi (X := fun _ _ x => x) (fun _ _ => ν) (fun _ _ => measurable_id)
    exact h.precomp (g := fun q : Site d × ℕ => (⟨q.1, q.2⟩ : (_ : Site d) × ℕ))
      (fun a b hab => by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj hab
        exact Prod.ext h1 (eq_of_heq h2))
  let m : Site d × ℕ → MeasurableSpace (DirSt d) := fun q =>
    MeasurableSpace.comap (fun e : DirSt d => e q.1 q.2) inferInstance
  have hco : ∀ (x : Site d) (k : ℕ), Measurable fun e : DirSt d => e x k := fun x k =>
    (measurable_pi_apply k).comp (measurable_pi_apply x)
  have hle : ∀ q, m q ≤ (inferInstance : MeasurableSpace (DirSt d)) := fun q =>
    (hco q.1 q.2).comap_le
  set U : Set (Site d × ℕ) := {q | q.2 < u q.1} with hU
  have h2 := indep_iSup_of_disjoint (μ := dirLaw d) hle ((iIndepFun_iff_iIndep _ _ _).1 hindep)
    (S := U) (T := Uᶜ) disjoint_compl_right
  have hco' : ∀ (T : Set (Site d × ℕ)) (q : Site d × ℕ), q ∈ T →
      Measurable[⨆ q ∈ T, m q] fun e : DirSt d => e q.1 q.2 := fun T q hq =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) q hq)
  have hused : Measurable[⨆ q ∈ U, m q] fun e : DirSt d => usedDirs e u := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ U, m q) _ _ fun x => ?_
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ U, m q) _ _ fun k => ?_
    unfold usedDirs
    split_ifs with hk
    exacts [hco' U (x, k) hk, measurable_const]
  have hafter : Measurable[⨆ q ∈ Uᶜ, m q] fun e : DirSt d => after e u := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Uᶜ, m q) _ _ fun x => ?_
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Uᶜ, m q) _ _ fun k => ?_
    exact hco' Uᶜ (x, u x + k) (fun h : u x + k < u x => by omega)
  have hUle : ∀ T : Set (Site d × ℕ), ⨆ q ∈ T, m q ≤ (inferInstance : MeasurableSpace (DirSt d)) :=
    fun T => iSup₂_le fun q _ => hle q
  have hfun : IndepFun (fun e : DirSt d => usedDirs e u) (fun e => after e u) (dirLaw d) := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h2 hused.comap_le)
      hafter.comap_le
  have hum : Measurable fun e : DirSt d => usedDirs e u := hused.mono (hUle U) le_rfl
  have ham : Measurable fun e : DirSt d => after e u := hafter.mono (hUle Uᶜ) le_rfl
  have hlaw : (dirLaw d).map (fun e => after e u) = dirLaw d := by
    have h := Measure.infinitePi_map_pi
      (μ := fun _ : Site d => Measure.infinitePi fun _ : ℕ => ν)
      (f := fun (x : Site d) (s : ℕ → Fin d × Bool) (k : ℕ) => s (u x + k))
      (fun x => Measurable.of_eval fun k => measurable_pi_apply (u x + k))
    refine h.trans ?_
    exact congrArg _ (funext fun x => infinitePi_map_add ν (u x))
  rw [(indepFun_iff_map_prod_eq_prod_map_map hum.aemeasurable ham.aemeasurable).1 hfun, hlaw]

/-! ### A finite stabilization reads only what `readPart` records -/

theorem readsOnlyUsed_holds : ReadsOnlyUsed := by
  intro d _ B V t e e' b b' hfin he hb
  have hU : ∀ x, jumps V t e b x = (madeJumps V t (e, b) x : ℕ∞) := fun x =>
    (ENat.natCast_toNat (hfin x)).symm
  have hsent : ∀ y x n, n ≤ madeJumps V t (e, b) y → sentTo e' y x n = sentTo e y x n := by
    intro y x n hn
    refine congrArg Finset.card (Finset.filter_congr fun k hk => ?_)
    rw [he y k (lt_of_lt_of_le (Finset.mem_range.1 hk) hn)]
  have hdel : ∀ x, deliver V e' (madeJumps V t (e, b)) x
      = deliver V e (madeJumps V t (e, b)) x := fun x =>
    Finset.sum_congr rfl fun y _ => hsent y x _ le_rfl
  have hreq : ∀ w ≤ jumps V t e b, required V t e' b' w = required V t e b w := by
    intro w hw
    funext x
    unfold required
    split_ifs with hx
    swap
    · rfl
    have hs : ∀ y, upto (sentTo e' y x) (w y) = upto (sentTo e y x) (w y) := by
      intro y
      have hwy : w y ≤ (madeJumps V t (e, b) y : ℕ∞) := (hU y) ▸ hw y
      refine le_antisymm (upto_le fun n hn => ?_) (upto_le fun n hn => ?_)
      · rw [hsent y x n (by exact_mod_cast hn.trans hwy)]
        exact le_upto hn
      · rw [← hsent y x n (by exact_mod_cast hn.trans hwy)]
        exact le_upto hn
    have hm : (t x : ℕ∞) + ∑ y ∈ V, upto (sentTo e y x) (w y) ≤ (arrived V t (e, b) x : ℕ∞) := by
      unfold arrived
      rw [ite_eq_left hx, Nat.cast_add, deliver, Nat.cast_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
      rw [← upto_natCast (sentTo_mono e y x)]
      exact upto_mono _ ((hU y) ▸ hw y)
    have hneed : ∀ n, n ≤ arrived V t (e, b) x → needed (b' x) n = needed (b x) n := by
      intro n hn
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hb x k (by omega), hb x (k + 1) (by omega)]
    rw [Finset.sum_congr rfl fun y _ => hs y]
    refine le_antisymm (upto_le fun n hn => ?_) (upto_le fun n hn => ?_)
    · rw [hneed n (by exact_mod_cast hn.trans hm)]
      exact le_upto hn
    · rw [← hneed n (by exact_mod_cast hn.trans hm)]
      exact le_upto hn
  have hle : jumps V t e' b' ≤ jumps V t e b :=
    jumps_le V t e' b' ((hreq _ le_rfl).trans (required_jumps V t e b)).le
  have heq : jumps V t e' b' = jumps V t e b :=
    le_antisymm hle (jumps_le V t e b ((hreq _ hle).symm.trans (required_jumps V t e' b')).le)
  refine ⟨heq, ?_⟩
  have hM : madeJumps V t (e', b') = madeJumps V t (e, b) := by
    funext x
    exact congrArg ENat.toNat (congrFun heq x)
  have hA : arrived V t (e', b') = arrived V t (e, b) := by
    funext x
    unfold arrived
    rw [hM]
    exact ite_congr rfl (fun _ => congrArg _ (hdel x)) fun _ => rfl
  unfold readPart
  rw [hM, hA]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext x k
    change (if k < madeJumps V t (e, b) x then e' x k else ((0 : Fin d), true))
      = if k < madeJumps V t (e, b) x then e x k else ((0 : Fin d), true)
    exact ite_congr rfl (fun h => he x k h) fun _ => rfl
  · funext x n
    exact hb x _ (min_le_right _ _)

end HeightStacks.Threshold
