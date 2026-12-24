import StoredChips.Network
import ArwStacks.StatRelabel
import StoredChips.AllMeasurable
import StoredChips.Claims.RestrictionAndIndependence

/-
Taken from `lean/arw-stacks/ArwStacks/StatRelabel.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
Carrying a network and its law of bits along a bijection of the sites, with bijections of the
letters, carries the terminal law.
-/

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Relabel

variable {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {A : V → Type v} {A' : V' → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, Fintype (A' i)] [∀ i, MeasurableSpace (A' i)] [∀ i, MeasurableSingletonClass (A' i)]
  (net : Net V A) (net' : Net V' A') (e : V ≃ V') (f : ∀ i, A i ≃ A' (e i))

def bitsMap : Bits Ht V ≃ᵐ Bits Ht V' := MeasurableEquiv.piCongrLeft (fun _ => Seq Ht) e

def envMap : Env Ht A ≃ᵐ Env Ht A' := MeasurableEquiv.prodCongr (ArwStacks.Relabel.dirsMap e f) (bitsMap e)

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
lemma bitsMap_eq : ⇑(bitsMap e) = (relabel e : Bits Ht V → Bits Ht V') := by
  funext b j
  obtain ⟨i, rfl⟩ := e.surjective j
  have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => Seq Ht) b i
  rw [relabel, e.symm_apply_apply]
  exact h

lemma envMap_fst (ω : Env Ht A) (i : V) (k : ℤ) : (envMap e f ω).1 (e i) k = f i (ω.1 i k) :=
  ArwStacks.Relabel.dirsMap_apply e f ω.1 i k

lemma envMap_snd (ω : Env Ht A) : (envMap e f ω).2 = relabel e ω.2 :=
  congrFun (bitsMap_eq e) ω.2

lemma arr_envMap (h : Relabels net net' e f) (ω : Env Ht A) (y : V → ℤ) (j : V) :
    net'.arr (envMap e f ω).1 (relabel e y) (e j) = net.arr ω.1 y j := by
  unfold Net.arr
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : relabel e y (e i) = y i := by rw [relabel, e.symm_apply_apply]
  rw [hy]
  refine count_congr _ _ _ _ (fun k => ?_) _
  simp only [Set.mem_ofPred_eq, envMap_fst, h.2]
  cases net.head i (ω.1 i k) <;> simp

lemma super_envMap (h : Relabels net net' e f) (ω : Env Ht A) (z : V → ℤ) :
    net'.Super (envMap e f ω) 1 (relabel e z) ↔ net.Super ω 1 z := by
  have hdep : dep (envMap e f ω).2 (relabel e z) = relabel e (dep ω.2 z) := by
    rw [envMap_snd]
    rfl
  unfold Net.Super
  rw [e.surjective.forall, hdep]
  refine forall_congr' fun j => ?_
  rw [arr_envMap net net' e f h]
  simp only [relabel, e.symm_apply_apply, Pi.one_apply]

lemma eta_envMap (h : Relabels net net' e f) (ω : Env Ht A) :
    net'.eta (envMap e f ω) 1 = relabel e (net.eta ω 1) := by
  have hz : net'.zsol (envMap e f ω) 1 = relabel e (net.zsol ω 1) :=
    ArwStacks.Relabel.least_relabel e _ _ fun z => super_envMap net net' e f h ω z
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  unfold Net.eta
  rw [hz, envMap_snd]
  simp only [relabel, e.symm_apply_apply]

end Relabel

open HeightStacks.Relabel in
theorem StatRelabel_holds : StatRelabel Ht := by
  intro V V' _ _ _ _ A A' _ _ _ _ _ _ net net' e f h _ ν hν
  have := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have hlaw : net'.law (Measure.map (relabel e) ν)
      = Measure.map (envMap e f) (net.law ν) := by
    unfold Net.law
    rw [← ArwStacks.Relabel.map_dirsLaw net net' e f h, ← bitsMap_eq e,
      Measure.map_prod_map _ _ (ArwStacks.Relabel.dirsMap e f).measurable (bitsMap e).measurable]
    rfl
  have hF : envMap e f ⁻¹' net'.Fev = (net.Fev (Ht := Ht)) := by
    ext ω
    exact ArwStacks.Relabel.acyclic_envMap net net' e f h _ _ fun i => envMap_fst e f ω i 0
  have hlawF : net'.lawF (Measure.map (relabel e) ν)
      = Measure.map (envMap e f) (net.lawF ν) := by
    unfold Net.lawF
    rw [hlaw]
    simp only [ProbabilityTheory.cond]
    rw [MeasurableEquiv.restrict_map, MeasurableEquiv.map_apply, hF, Measure.map_smul]
    exact (envMap e f).measurable.aemeasurable
  have heta : ∀ ω : Env Ht A, net'.eta (envMap e f ω) 1 = relabel e (net.eta ω 1) :=
    fun ω => eta_envMap net net' e f h ω
  have hmeta : ∀ {W : Type} [Fintype W] [DecidableEq W] {B : W → Type}
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)]
      (n : Net W B), Measurable fun ω : Env Ht B => n.eta ω 1 := by
    intro W _ _ B _ _ _ n
    have hz : Measurable fun ω : Env Ht B => n.zsol ω 1 := (AllMeasurable_holds n).2.2.1 1
    refine Measurable.of_eval fun i => ?_
    have h2 : Measurable fun p : Env Ht B × ℤ => p.1.2 i p.2 :=
      measurable_from_prod_countable_left fun k => (measurable_pi_apply k).comp
        ((comap_measurable Seq.val).comp ((measurable_pi_apply i).comp measurable_snd))
    exact h2.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hz))
  unfold Net.stat
  rw [hlawF, Measure.map_map (hmeta net') (envMap e f).measurable,
    Measure.map_map (measurable_relabel e) (hmeta net)]
  exact congrArg (fun g => Measure.map g (net.lawF ν)) (funext heta)

end HeightStacks
