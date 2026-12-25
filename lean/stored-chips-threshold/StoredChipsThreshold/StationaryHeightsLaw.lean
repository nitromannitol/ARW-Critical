import ArwStacks.BNet
import ArwStacks.GridRestrict
import StoredChips.FreshDirections
import StoredChips.TwoSidedChain
import StoredChips.MarkovProperty
import StoredChips.SitesMarkovProperty
import StoredChips.SelectionProb
import StoredChipsThreshold.Claims

/-!
`StationaryStacksHeights`, the first claim. Given that the directions at the index zero have no
cycle, the positive directions are fresh, the heights at the index `B` are independent with the
invariant law, and the later ones are chains of the rule.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred poissonInput)

namespace HeightStacks.Threshold.Sampler

variable {R : Rule} {d : ℕ}

/-! ### The law -/

theorem measurableSet_heights (R : Rule) (V : Type) [Fintype V] (k : ℤ) (f : ℕ → ℤ)
    (x : V → Fin (R.B + 1)) {H : Set (V → ℕ → Fin (R.B + 1))} (hH : MeasurableSet H) :
    MeasurableSet {b : Bits (Fin (R.B + 1)) V |
      (∀ i, b i k = x i) ∧ (fun i (n : ℕ) => b i (f n)) ∈ H} := by
  have hat : ∀ (i : V) (k : ℤ), Measurable fun b : Bits (Fin (R.B + 1)) V => b i k :=
    fun i k => (measurable_seq_at k).comp (measurable_pi_apply i)
  have h1 : MeasurableSet {b : Bits (Fin (R.B + 1)) V | ∀ i, b i k = x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurableSet_singleton (x i)).preimage (hat i k)
  refine h1.inter (?_ : MeasurableSet
    ((fun (b : Bits (Fin (R.B + 1)) V) i (n : ℕ) => b i (f n)) ⁻¹' H))
  exact (Measurable.of_eval fun i => Measurable.of_eval fun n => hat i _) hH

/-- The heights from the index `B` on: the first ones are independent with the law `mu`, the others
are the chains of the rule from them. -/
theorem heights_law {mu : PMF (Fin (R.B + 1))} (hmu : IsSiteLaw R mu (siteLaw R)) (V : Type)
    [Fintype V] [DecidableEq V] (x : V → Fin (R.B + 1)) {H : Set (V → ℕ → Fin (R.B + 1))}
    (hH : MeasurableSet H) :
    nuK R V {b | (∀ i, b i ((R.B : ℤ) + (0 : ℕ)) = x i) ∧
        (fun i (n : ℕ) => b i ((R.B : ℤ) + n)) ∈ H}
      = (∏ i, mu (x i)) * heightStack R x H := by
  have := hmu.prob
  have hst : Stationary (nuK R V) := P3a1_holds.2 (Fin (R.B + 1)) (siteLaw R) (P3a1_holds.1 R).2 V
  have hpre : {b : Bits (Fin (R.B + 1)) V | (∀ i, b i ((R.B : ℤ) + (0 : ℕ)) = x i) ∧
        (fun i (n : ℕ) => b i ((R.B : ℤ) + n)) ∈ H}
      = shiftBits (fun _ => (R.B : ℤ)) ⁻¹'
        {b | (∀ i, b i 0 = x i) ∧ (fun i (n : ℕ) => b i (n : ℤ)) ∈ H} := rfl
  have hm := sites_markov R P3a2_holds V x Set.univ H .univ hH
  simp only [Set.mem_univ, true_and] at hm
  rw [hpre, (hst.shift _).measure_preimage
    (measurableSet_heights R V 0 (fun n => n) x hH).nullMeasurableSet, hm]
  congr 1
  have hpi : {b : Bits (Fin (R.B + 1)) V | ∀ i, b i 0 = x i}
      = Set.univ.pi fun i => {s : Seq (Fin (R.B + 1)) | s 0 = x i} := by
    ext b
    simp
  unfold nuK prodLaw
  rw [hpi, Measure.infinitePi_eq_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  simpa using hmu.window 0 0 fun _ => x i

/-- Under the law conditioned on the directions at the index zero, the positive directions are
fresh and the heights keep their law. -/
theorem lawF_inter [NeZero d] (R : Rule) (V : Finset (Site d)) {D : Set (V → ℕ → Fin d × Bool)}
    {S : Set (Bits (Fin (R.B + 1)) V)} (hD : MeasurableSet D) (hS : MeasurableSet S) :
    (gridNet d V).lawF (nuK R V) {ω | posDirs ω ∈ D ∧ ω.2 ∈ S}
      = dirStack (gridNet d V) D * nuK R V S := by
  have hst : Stationary (nuK R V) := P3a1_holds.2 (Fin (R.B + 1)) (siteLaw R) (P3a1_holds.1 R).2 V
  have := hst.prob
  have htr := ArwStacks.GridTransient_holds d V
  have hmeas := AllMeasurable_holds (Ht := Fin (R.B + 1)) (gridNet d V)
  obtain ⟨hdet, hF, -⟩ := SelectionProb_holds (net := gridNet d V) (ν := nuK R V) hst htr
  have hF0 : (gridNet d V).law (nuK R V) (gridNet d V).Fev ≠ 0 := by
    rw [hF]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have hdir : IsProbabilityMeasure (ArwStacks.Net.dirLaw (gridNet d V)) := by
    unfold ArwStacks.Net.dirLaw
    infer_instance
  let future : Env (Fin (R.B + 1)) (fun _ : V => Fin d × Bool) → V → ℕ → Fin d × Bool :=
    fun ω i k => ω.1 i (k + 1)
  have hfuture : Measurable future := Measurable.of_eval fun i => Measurable.of_eval fun k =>
    (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
  obtain ⟨hind, hfl⟩ := FreshDirections_holds (gridNet d V) (nuK R V) SelectionProb_holds hmeas
    hst htr (gridNet d V).Fev (by simp)
  have hind' : (gridNet d V).lawF (nuK R V) {ω | posDirs ω ∈ D ∧ ω.2 ∈ S}
      = (gridNet d V).lawF (nuK R V) (future ⁻¹' D)
        * (gridNet d V).lawF (nuK R V) (Prod.snd ⁻¹' S) :=
    indepFun_iff_measure_inter_preimage_eq_mul.1 hind D (Prod.snd ⁻¹' S) hD (measurable_snd hS)
  have hdirs : (gridNet d V).lawF (nuK R V) (future ⁻¹' D) = dirStack (gridNet d V) D := by
    have h1 : Measure.map future ((gridNet d V).lawF (nuK R V))
        = Measure.map future ((gridNet d V).law (nuK R V)) := hfl
    have hg : Measurable fun (e : V → ℤ → Fin d × Bool) i (k : ℕ) => e i (k + 1) :=
      Measurable.of_eval fun i => Measurable.of_eval fun k =>
        (measurable_pi_apply _).comp (measurable_pi_apply i)
    have h3 : future = (fun (e : V → ℤ → Fin d × Bool) i (k : ℕ) => e i (k + 1)) ∘ Prod.fst := rfl
    rw [← Measure.map_apply hfuture hD, h1, h3, ← Measure.map_map hg measurable_fst]
    unfold Net.law
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    unfold ArwStacks.Net.dirLaw dirStack
    rw [Measure.infinitePi_map_pi (f := fun _ (e : ℤ → Fin d × Bool) (k : ℕ) => e (k + 1))
      (fun _ => Measure.infinitePi fun _ : ℤ => ((gridNet d V).p _).toMeasure)
      fun i => Measurable.of_eval fun k => measurable_pi_apply _]
    congr 2
    funext i
    exact ArwStacks.infinitePi_comp_inj ((gridNet d V).p i).toMeasure (fun k : ℕ => (k : ℤ) + 1)
      fun a b h => by simpa using h
  have hheights : (gridNet d V).lawF (nuK R V) (Prod.snd ⁻¹' S) = nuK R V S := by
    set F : Set (V → ℤ → Fin d × Bool) := {e | (gridNet d V).Acyclic fun i => e i 0} with hFdef
    have h1 : ((gridNet d V).Fev : Set (Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool))
        = F ×ˢ Set.univ := by
      ext ω
      simp [Net.Fev, hFdef]
    have h2 : ((gridNet d V).Fev : Set (Env (Fin (R.B + 1)) fun _ : V => Fin d × Bool))
        ∩ Prod.snd ⁻¹' S = F ×ˢ S := by
      ext ω
      simp [Net.Fev, hFdef]
    have h0 : ArwStacks.Net.dirLaw (gridNet d V) F ≠ 0 := by
      intro h
      refine hF0 ?_
      unfold Net.law
      rw [h1, Measure.prod_prod, h, zero_mul]
    unfold Net.lawF
    rw [cond_apply hmeas.1, h2, h1]
    unfold Net.law
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]
  rw [hind', hdirs, hheights]

end HeightStacks.Threshold.Sampler
