/-
With independent bits, the letters and bits of positive index are independent of the rest under the
conditioning on `Gev`, and keep their law.
-/
import ArwStacks.FreshDirections
import ArwStacks.BitLawsStationary
import ArwStacks.SelectionProb
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

private lemma indep_prod {Ω₁ Ω₂ α β γ δ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω₁ → α} {g : Ω₁ → β} {f' : Ω₂ → γ} {g' : Ω₂ → δ}
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (h : IndepFun f g μ) (h' : IndepFun f' g' ν) :
    IndepFun (Prod.map f f') (Prod.map g g') (μ.prod ν) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hf.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hg.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hf'.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hg'.aemeasurable).2 inferInstance
  set a := μ.map f
  set b := μ.map g
  set c := ν.map f'
  set d := ν.map g'
  -- exchange the two middle factors
  have h1 := measurePreserving_prodAssoc a b (c.prod d)
  have h2 := (MeasurePreserving.id a).prod ((measurePreserving_prodAssoc b c d).symm _)
  have h3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have h4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have h5 := (measurePreserving_prodAssoc a c (b.prod d)).symm _
  have hex := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have hfg := ((indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 h)
  have hfg' := ((indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable hg'.aemeasurable).1 h')
  have hjoint := (MeasurePreserving.mk (hf.prodMk hg) hfg).prod
    (MeasurePreserving.mk (hf'.prodMk hg') hfg')
  have hall := (hex.comp hjoint).map_eq
  refine (indepFun_iff_map_prod_eq_prod_map_map (hf.prodMap hf').aemeasurable
    (hg.prodMap hg').aemeasurable).2 ?_
  rw [← Measure.map_prod_map _ _ hf hf', ← Measure.map_prod_map _ _ hg hg']
  exact hall

private lemma indep_bits (s : V → ℝ) :
    IndepFun (fun (b : Bits V) i (k : ℕ) => b i (k + 1)) (fun b i (k : ℕ) => b i (-(k : ℤ)))
      (iidBits s) :=
  Fresh.indep_dirs (V := V) (A := fun _ => Bool) ⟨fun i => coin (s i), fun _ _ => none⟩

theorem FreshFutureIID_holds (net : Net V A) : FreshFutureIID net := by
  intro htr s future past
  have hstat : Stationary (iidBits s) := (BitLawsStationary_holds V).1 s
  have : IsProbabilityMeasure (iidBits s) := hstat.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure (net.law (iidBits s)) := by unfold Net.law; infer_instance
  obtain ⟨hdet, -, hG⟩ := SelectionProb_holds (net := net) (ν := iidBits s) hstat htr
  have h0 : net.law (iidBits s) net.Gev ≠ 0 := by
    rw [hG]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have hind : IndepFun future past (net.law (iidBits s)) :=
    indep_prod (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (Fresh.indep_dirs net)
      (indep_bits s)
  have hfuture : Measurable future := by
    unfold future
    fun_prop
  have hpast : Measurable past := by
    unfold past
    fun_prop
  -- the environment rebuilt from the past
  let back : (∀ i, ℕ → A i) × (V → ℕ → Bool) → Env A :=
    fun x => (fun i l => x.1 i (-l).toNat, fun i l => x.2 i (-l).toNat)
  have hback : Measurable back := by
    refine Measurable.prodMk ?_ ?_
    · refine Measurable.of_eval fun i => Measurable.of_eval fun l => ?_
      exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst)
    · refine Measurable.of_eval fun i => Measurable.of_eval fun l => ?_
      exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hsame : ∀ ω : Env A, ∀ i, ∀ l ≤ 0, (back (past ω)).1 i l = ω.1 i l := by
    intro ω i l hl
    exact congrArg (ω.1 i) (show -(((-l).toNat : ℕ) : ℤ) = l by omega)
  have hbit : ∀ ω : Env A, ∀ i, ∀ l ≤ 0, (back (past ω)).2 i l = ω.2 i l := by
    intro ω i l hl
    exact congrArg (ω.2 i) (show -(((-l).toNat : ℕ) : ℤ) = l by omega)
  have hpre : past ⁻¹' (back ⁻¹' net.Gev) = net.Gev := by
    ext ω
    have hdep : ∀ (w : V → ℕ),
        dep (back (past ω)).2 (fun i => -(w i : ℤ)) - dep (back (past ω)).2 0
          = dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0 := by
      intro w
      funext i
      simp only [dep, bit, Pi.sub_apply, Pi.zero_apply,
        hbit ω i (-(w i : ℤ)) (by omega), hbit ω i 0 le_rfl]
    have hneg : ∀ (w : V → ℕ) (i : V),
        (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) i ≤ 0 := by
      intro w i
      rcases Nat.eq_zero_or_pos (w i) with h | h
      · simp [dep, bit, h]
      · simp only [dep, bit, Pi.sub_apply, Pi.zero_apply]
        split <;> split <;> omega
    have h : ∀ (w : V → ℕ) (j : V),
        net.arr (back (past ω)).1
            (dep (back (past ω)).2 (fun i => -(w i : ℤ)) - dep (back (past ω)).2 0) j
          = net.arr ω.1 (dep ω.2 (fun i => -(w i : ℤ)) - dep ω.2 0) j := by
      intro w j
      rw [hdep w]
      exact Finset.sum_congr rfl fun i _ => Compare.count_congr (hsame ω i) _ (hneg w i)
    show back (past ω) ∈ net.Gev ↔ ω ∈ net.Gev
    simp only [Net.Gev, Set.mem_ofPred_eq, h]
  have h := Fresh.cond_indep (net.law (iidBits s)) hfuture hpast hind
    (hback (AllMeasurable_holds net).2.1) (by rw [hpre]; exact h0)
  rwa [hpre] at h

end ArwStacks
