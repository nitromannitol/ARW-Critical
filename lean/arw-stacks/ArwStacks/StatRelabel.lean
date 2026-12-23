/-
Carrying a network and its law of bits along a bijection of the sites, with bijections of the
letters, carries the terminal law.
-/
import ArwStacks.AllMeasurable
import ArwStacks.Statements

open MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical

namespace ArwStacks

universe u v

lemma count_congr {α β : Type*} (s : ℤ → α) (t : ℤ → β) (S : Set α) (T : Set β)
    (h : ∀ k, t k ∈ T ↔ s k ∈ S) (n : ℤ) : count t T n = count s S n := by
  unfold count
  simp only [h]

lemma measurable_relabel {V V' β : Type*} [MeasurableSpace β] (e : V ≃ V') :
    Measurable (relabel e : (V → β) → V' → β) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

namespace Relabel

variable {V V' : Type u} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  {A : V → Type v} {A' : V' → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, Fintype (A' i)] [∀ i, MeasurableSpace (A' i)] [∀ i, MeasurableSingletonClass (A' i)]
  (net : Net V A) (net' : Net V' A') (e : V ≃ V') (f : ∀ i, A i ≃ A' (e i))

/-- A bijection of letters, as a measurable equivalence. -/
def letter (i : V) : A i ≃ᵐ A' (e i) :=
  ⟨f i, measurable_of_finite _, measurable_of_finite _⟩

def dirsMap : Dirs A ≃ᵐ Dirs A' :=
  (MeasurableEquiv.piCongrRight fun i =>
    MeasurableEquiv.piCongrRight fun _ : ℤ => letter e f i).trans
      (MeasurableEquiv.piCongrLeft (fun j => ℤ → A' j) e)

def bitsMap : Bits V ≃ᵐ Bits V' := MeasurableEquiv.piCongrLeft (fun _ => ℤ → Bool) e

def envMap : Env A ≃ᵐ Env A' := MeasurableEquiv.prodCongr (dirsMap e f) (bitsMap e)

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
lemma dirsMap_apply (d : Dirs A) (i : V) (k : ℤ) : dirsMap e f d (e i) k = f i (d i k) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun j => ℤ → A' j)
    (fun i k => f i (d i k)) i
  exact congrFun h k

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
lemma bitsMap_eq : ⇑(bitsMap e) = (relabel e : Bits V → Bits V') := by
  funext b j
  obtain ⟨i, rfl⟩ := e.surjective j
  have h := MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℤ → Bool) b i
  rw [relabel, e.symm_apply_apply]
  exact h

lemma envMap_fst (ω : Env A) (i : V) (k : ℤ) : (envMap e f ω).1 (e i) k = f i (ω.1 i k) :=
  dirsMap_apply e f ω.1 i k

lemma envMap_snd (ω : Env A) : (envMap e f ω).2 = relabel e ω.2 :=
  congrFun (bitsMap_eq e) ω.2

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
lemma map_dirsLaw (h : Relabels net net' e f) :
    Measure.map (dirsMap e f) net.dirLaw = net'.dirLaw := by
  have hcomp : ⇑(dirsMap e f) = ⇑(MeasurableEquiv.piCongrLeft (fun j => ℤ → A' j) e) ∘
      fun (d : Dirs A) i k => f i (d i k) := rfl
  have hf : ∀ i, Measurable (f i) := fun i => measurable_of_finite _
  have h1 : ∀ i, Measure.map (fun (s : ℤ → A i) k => f i (s k))
      (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure)
        = Measure.infinitePi fun _ : ℤ => (net'.p (e i)).toMeasure := by
    intro i
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℤ => (net.p i).toMeasure)
      (f := fun _ => ⇑(f i)) fun _ => hf i]
    rw [h.1 i, ← PMF.toMeasure_map (f i) (net.p i) (hf i)]
  have hm : Measurable fun (d : Dirs A) i k => f i (d i k) :=
    Measurable.of_eval fun i => Measurable.of_eval fun k =>
      (hf i).comp ((measurable_pi_apply k).comp (measurable_pi_apply i) :
        Measurable fun d : Dirs A => d i k)
  unfold Net.dirLaw
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hm]
  rw [Measure.infinitePi_map_pi
    (μ := fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure)
    (f := fun i (s : ℤ → A i) k => f i (s k)) fun i =>
      Measurable.of_eval fun k => (hf i).comp (measurable_pi_apply k)]
  simp only [h1]
  exact Measure.infinitePi_map_piCongrLeft
    (μ := fun j => Measure.infinitePi fun _ : ℤ => (net'.p j).toMeasure) e

lemma arr_envMap (h : Relabels net net' e f) (ω : Env A) (y : V → ℤ) (j : V) :
    net'.arr (envMap e f ω).1 (relabel e y) (e j) = net.arr ω.1 y j := by
  unfold Net.arr
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy : relabel e y (e i) = y i := by rw [relabel, e.symm_apply_apply]
  rw [hy]
  refine count_congr _ _ _ _ (fun k => ?_) _
  simp only [Set.mem_ofPred_eq, envMap_fst, h.2]
  cases net.head i (ω.1 i k) <;> simp

lemma super_envMap (h : Relabels net net' e f) (ω : Env A) (z : V → ℤ) :
    net'.Super (envMap e f ω) 1 (relabel e z) ↔ net.Super ω 1 z := by
  have hdep : dep (envMap e f ω).2 (relabel e z) = relabel e (dep ω.2 z) := by
    rw [envMap_snd]
    rfl
  unfold Net.Super
  rw [e.surjective.forall, hdep]
  refine forall_congr' fun j => ?_
  rw [arr_envMap net net' e f h]
  simp only [relabel, e.symm_apply_apply, Pi.one_apply]

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
lemma least_relabel (S : Set (V → ℤ)) (T : Set (V' → ℤ)) (h : ∀ z, relabel e z ∈ T ↔ z ∈ S) :
    least T = relabel e (least S) := by
  have hsurj : ∀ w : V' → ℤ, relabel e (fun i => w (e i)) = w := by
    intro w
    funext j
    simp [relabel]
  unfold least
  by_cases hS : ∃ z, IsLeast S z
  · have hT : IsLeast T (relabel e hS.choose) := by
      refine ⟨(h _).2 hS.choose_spec.1, fun w hw => ?_⟩
      have h1 : hS.choose ≤ fun i => w (e i) :=
        hS.choose_spec.2 ((h _).1 (by rwa [hsurj w]))
      rw [← hsurj w]
      exact fun j => h1 (e.symm j)
    rw [dite_eq_left hS, dite_eq_left ⟨_, hT⟩]
    exact (Exists.choose_spec (⟨_, hT⟩ : ∃ w, IsLeast T w)).unique hT
  · have hT : ¬ ∃ w, IsLeast T w := by
      rintro ⟨w, hw⟩
      refine hS ⟨fun i => w (e i), (h _).1 (by rw [hsurj w]; exact hw.1), fun z hz i => ?_⟩
      have := hw.2 ((h z).2 hz) (e i)
      rwa [relabel, e.symm_apply_apply] at this
    rw [dite_eq_right hS, dite_eq_right hT]
    rfl

lemma eta_envMap (h : Relabels net net' e f) (ω : Env A) :
    net'.eta (envMap e f ω) 1 = relabel e (net.eta ω 1) := by
  have hz : net'.zsol (envMap e f ω) 1 = relabel e (net.zsol ω 1) :=
    least_relabel e _ _ fun z => super_envMap net net' e f h ω z
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  unfold Net.eta
  rw [hz, envMap_snd]
  simp only [relabel, e.symm_apply_apply]

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [(i : V) → Fintype (A i)]
  [∀ (i : V), MeasurableSingletonClass (A i)] [(i : V') → Fintype (A' i)]
  [∀ (i : V'), MeasurableSingletonClass (A' i)] in
lemma acyclic_envMap (h : Relabels net net' e f) (a : ∀ i, A i) (a' : ∀ j, A' j)
    (ha : ∀ i, a' (e i) = f i (a i)) : net'.Acyclic a' ↔ net.Acyclic a := by
  have hhead : ∀ i j, net'.head (e i) (a' (e i)) = some (e j) ↔ net.head i (a i) = some j := by
    intro i j
    rw [ha, h.2]
    cases net.head i (a i) <;> simp
  constructor
  · intro h0 C hC
    obtain ⟨i', hi', hh⟩ := h0 (C.map e.toEmbedding) (hC.map)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hi'
    exact ⟨i, hi, fun j hj heq =>
      hh (e j) (Finset.mem_map_of_mem _ hj) ((hhead i j).2 heq)⟩
  · intro h0 C' hC'
    obtain ⟨i, hi, hh⟩ := h0 (C'.map e.symm.toEmbedding) (hC'.map)
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    simp only [Equiv.coe_toEmbedding] at hh
    refine ⟨i', hi', fun j' hj' heq => ?_⟩
    have h1 := hh (e.symm j') (Finset.mem_map_of_mem e.symm.toEmbedding hj')
    rw [Ne, ← hhead, e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1 heq

end Relabel

open Relabel in
theorem StatRelabel_holds : StatRelabel.{u, v} := by
  intro V V' _ _ _ _ A A' _ _ _ _ _ _ net net' e f h _ ν hν
  have := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have hlaw : net'.law (Measure.map (relabel e) ν)
      = Measure.map (envMap e f) (net.law ν) := by
    unfold Net.law
    rw [← map_dirsLaw net net' e f h, ← bitsMap_eq e,
      Measure.map_prod_map _ _ (dirsMap e f).measurable (bitsMap e).measurable]
    rfl
  have hF : envMap e f ⁻¹' net'.Fev = net.Fev := by
    ext ω
    exact acyclic_envMap net net' e f h _ _ fun i => envMap_fst e f ω i 0
  have hlawF : net'.lawF (Measure.map (relabel e) ν)
      = Measure.map (envMap e f) (net.lawF ν) := by
    unfold Net.lawF
    rw [hlaw]
    simp only [ProbabilityTheory.cond]
    rw [MeasurableEquiv.restrict_map, MeasurableEquiv.map_apply, hF, Measure.map_smul]
    exact (envMap e f).measurable.aemeasurable
  have heta : ∀ ω, net'.eta (envMap e f ω) 1 = relabel e (net.eta ω 1) :=
    fun ω => eta_envMap net net' e f h ω
  have hmeta : ∀ {W : Type u} [Fintype W] [DecidableEq W] {B : W → Type v}
      [∀ i, Fintype (B i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSingletonClass (B i)]
      (n : Net W B), Measurable fun ω => n.eta ω 1 := by
    intro W _ _ B _ _ _ n
    have hz : Measurable fun ω => n.zsol ω 1 := (AllMeasurable_holds n).2.2.1 1
    refine Measurable.of_eval fun i => ?_
    have h2 : Measurable fun p : Env B × ℤ => p.1.2 i p.2 :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
    exact h2.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hz))
  unfold Net.stat
  rw [hlawF, Measure.map_map (hmeta net') (envMap e f).measurable,
    Measure.map_map (measurable_relabel e) (hmeta net)]
  exact congrArg (fun g => Measure.map g (net.lawF ν)) (funext heta)

end ArwStacks
