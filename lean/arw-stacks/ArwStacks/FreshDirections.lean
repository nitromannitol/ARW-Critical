/-
Under either conditioning the letters at positive indices stay independent of the rest and keep
their law: both events only see the letters at indices at most zero and the bits.
-/
import ArwStacks.PopCompare

open MeasureTheory ProbabilityTheory
open scoped Classical

namespace ArwStacks

universe u v

namespace Fresh

/-- Conditioning on an event of `g` does not change the law of a variable independent of `g`, and
keeps the two independent. -/
lemma cond_indep {Ω α β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → α} {g : Ω → β}
    (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g μ)
    {E : Set β} (hE : MeasurableSet E) (h0 : μ (g ⁻¹' E) ≠ 0) :
    IndepFun f g (μ[|g ⁻¹' E]) ∧ Measure.map f (μ[|g ⁻¹' E]) = Measure.map f μ := by
  have hB : MeasurableSet (g ⁻¹' E) := hg hE
  have htop : μ (g ⁻¹' E) ≠ ⊤ := measure_ne_top _ _
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.1 hfg)
  have h1 : ∀ s, MeasurableSet s → (μ[|g ⁻¹' E]) (f ⁻¹' s) = μ (f ⁻¹' s) := by
    intro s hs
    rw [cond_apply hB, Set.inter_comm, hind s E hs hE, mul_comm (μ (f ⁻¹' s)), ← mul_assoc,
      ENNReal.inv_mul_cancel h0 htop, one_mul]
  refine ⟨?_, ?_⟩
  · refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => ?_
    rw [h1 s hs, cond_apply hB, cond_apply hB,
      show g ⁻¹' E ∩ (f ⁻¹' s ∩ g ⁻¹' t) = f ⁻¹' s ∩ g ⁻¹' (E ∩ t) by
        rw [Set.preimage_inter, Set.inter_left_comm],
      hind s (E ∩ t) hs (hE.inter ht), Set.preimage_inter]
    ring
  · ext s hs
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs, h1 s hs]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

instance (i : V) (k : ℤ) : IsProbabilityMeasure ((fun (j : V) (_ : ℤ) => (net.p j).toMeasure) i k) :=
  PMF.toMeasure.isProbabilityMeasure _

instance : IsProbabilityMeasure net.dirLaw := by
  unfold Net.dirLaw
  infer_instance

omit [Fintype V] [DecidableEq V] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- The letters at positive and at the other indices are independent. -/
lemma indep_dirs :
    IndepFun (fun (d : Dirs A) i (k : ℕ) => d i (k + 1)) (fun d i (k : ℕ) => d i (-(k : ℤ)))
      net.dirLaw := by
  have h : iIndepFun (fun (q : (_ : V) × ℤ) (d : Dirs A) => d q.1 q.2) net.dirLaw :=
    iIndepFun_uncurry_infinitePi (X := fun _ _ x => x) (fun i _ => (net.p i).toMeasure)
      (fun _ _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at h
  let m : (_ : V) × ℤ → MeasurableSpace (Dirs A) := fun q =>
    MeasurableSpace.comap (fun d : Dirs A => d q.1 q.2) inferInstance
  have hle : ∀ q, m q ≤ (inferInstance : MeasurableSpace (Dirs A)) := fun q =>
    measurable_iff_comap_le.1
      ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
  have hST : Disjoint {q : (_ : V) × ℤ | 0 < q.2} {q : (_ : V) × ℤ | q.2 ≤ 0} :=
    Set.disjoint_left.2 fun q (hq : 0 < q.2) (hq' : q.2 ≤ 0) => not_lt.2 hq' hq
  have hind := indep_iSup_of_disjoint (m := m) hle h hST
  have hmeas : ∀ (S : Set ((_ : V) × ℤ)) (idx : ℕ → ℤ), (∀ i k, (⟨i, idx k⟩ : (_ : V) × ℤ) ∈ S) →
      MeasurableSpace.comap (fun (d : Dirs A) i k => d i (idx k)) inferInstance
        ≤ ⨆ q ∈ S, m q := by
    intro S idx hS
    refine measurable_iff_comap_le.1 ?_
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun i => ?_
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun k => ?_
    refine measurable_iff_comap_le.2 ?_
    exact le_iSup₂ (f := fun q (_ : q ∈ S) => m q) ⟨i, idx k⟩ (hS i k)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · exact hmeas _ (fun k => -(k : ℤ)) fun _ k => show -(k : ℤ) ≤ 0 by omega
  · exact hmeas _ (fun k => (k : ℤ) + 1) fun _ k => show (0 : ℤ) < k + 1 by omega

/-- The letters at positive indices are independent of the other letters and the bits. -/
lemma indep_law (ν : Measure (Bits V)) [IsProbabilityMeasure ν] :
    IndepFun (fun (ω : Env A) i (k : ℕ) => ω.1 i (k + 1))
      (fun ω => ((fun i (k : ℕ) => ω.1 i (-(k : ℤ))), ω.2)) (net.law ν) := by
  set f : Dirs A → ∀ i, ℕ → A i := fun d i k => d i (k + 1) with hfdef
  set g : Dirs A → ∀ i, ℕ → A i := fun d i k => d i (-(k : ℤ)) with hgdef
  have hf : Measurable f := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hg : Measurable g := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hfg : IndepFun f g net.dirLaw := indep_dirs net
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.1 hfg
  change IndepFun (fun ω : Env A => f ω.1) (fun ω => (g ω.1, ω.2)) (net.dirLaw.prod ν)
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => ?_
  have hp : Measurable fun ω : Env A => (g ω.1, ω.2) := (hg.comp measurable_fst).prodMk measurable_snd
  have hsec : ∀ b : Bits V, MeasurableSet {d : Dirs A | (g d, b) ∈ t} := fun b =>
    (hg.prodMk measurable_const) ht
  have h1 : (fun ω : Env A => f ω.1) ⁻¹' s = (f ⁻¹' s) ×ˢ Set.univ := by
    ext ω
    simp
  have h2 : (net.dirLaw.prod ν) ((fun ω : Env A => (g ω.1, ω.2)) ⁻¹' t)
      = ∫⁻ b, net.dirLaw {d | (g d, b) ∈ t} ∂ν :=
    Measure.prod_apply_symm (hp ht)
  have h3 : (net.dirLaw.prod ν)
        ((fun ω : Env A => f ω.1) ⁻¹' s ∩ (fun ω : Env A => (g ω.1, ω.2)) ⁻¹' t)
      = ∫⁻ b, net.dirLaw (f ⁻¹' s) * net.dirLaw {d | (g d, b) ∈ t} ∂ν := by
    have hfs : MeasurableSet ((fun ω : Env A => f ω.1) ⁻¹' s) := (hf.comp measurable_fst) hs
    refine (Measure.prod_apply_symm (hfs.inter (hp ht))).trans ?_
    refine lintegral_congr fun b => ?_
    exact hind s {x | (x, b) ∈ t} hs ((measurable_id.prodMk measurable_const) ht)
  rw [h3, h2, h1, Measure.prod_prod, measure_univ, mul_one,
    lintegral_const_mul' _ _ (measure_ne_top _ _)]

end Fresh

open Fresh

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits V))

theorem FreshDirections_holds (hsel : SelectionProb net ν) (hmeas : AllMeasurable net) :
    FreshDirections net ν := by
  intro hstat htr future past E hE
  have : IsProbabilityMeasure ν := hstat.prob
  have : IsProbabilityMeasure (net.law ν) := by
    unfold Net.law
    infer_instance
  obtain ⟨hdet, hF, hG⟩ := hsel hstat htr
  -- the environment rebuilt from the past
  let back : (∀ i, ℕ → A i) × Bits V → Env A := fun x => (fun i l => x.1 i (-l).toNat, x.2)
  have hback : Measurable back := by
    refine Measurable.prodMk ?_ measurable_snd
    refine Measurable.of_eval fun i => Measurable.of_eval fun l => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hsame : ∀ ω : Env A, ∀ i, ∀ l ≤ 0, (back (past ω)).1 i l = ω.1 i l := by
    intro ω i l hl
    exact congrArg (ω.1 i) (show -(((-l).toNat : ℕ) : ℤ) = l by omega)
  have hbits : ∀ ω : Env A, (back (past ω)).2 = ω.2 := fun ω => rfl
  have hEm : MeasurableSet E ∧ net.law ν E ≠ 0 ∧ past ⁻¹' (back ⁻¹' E) = E := by
    have hne : ENNReal.ofReal (1 - net.P).det ≠ 0 := (ENNReal.ofReal_pos.2 hdet).ne'
    rcases List.mem_cons.1 hE with rfl | hE'
    · refine ⟨hmeas.1, hF ▸ hne, ?_⟩
      ext ω
      have h : (fun i => (back (past ω)).1 i 0) = fun i => ω.1 i 0 :=
        funext fun i => hsame ω i 0 le_rfl
      show net.Acyclic (fun i => (back (past ω)).1 i 0) ↔ net.Acyclic (fun i => ω.1 i 0)
      rw [h]
    · rw [List.mem_singleton] at hE'
      subst hE'
      refine ⟨hmeas.2.1, hG ▸ hne, ?_⟩
      ext ω
      have hdep : ∀ (w : V → ℕ) (i : V),
          (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) i ≤ 0 := by
        intro w i
        rcases Nat.eq_zero_or_pos (w i) with h | h
        · simp [dep, bit, h]
        · simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
          split <;> split <;> omega
      have h : ∀ (w : V → ℕ) (j : V),
          net.arr (back (past ω)).1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j
            = net.arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j := by
        intro w j
        exact Finset.sum_congr rfl fun i _ =>
          Compare.count_congr (hsame ω i) _ (hdep w i)
      show (back (past ω)) ∈ net.Gev ↔ ω ∈ net.Gev
      simp only [Net.Gev, Set.mem_ofPred_eq, hbits, h]
  obtain ⟨hEmeas, hE0, hpre⟩ := hEm
  have hfuture : Measurable future := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have hpast : Measurable past := by
    refine Measurable.prodMk ?_ measurable_snd
    refine Measurable.of_eval fun i => Measurable.of_eval fun k => ?_
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  have h := cond_indep (net.law ν) hfuture hpast (indep_law net ν) (hback hEmeas)
    (by rw [hpre]; exact hE0)
  rwa [hpre] at h

end ArwStacks
