import StoredChips.Network
import ArwStacks.PopLaw
import ArwStacks.B5
import ArwStacks.PopStops
import StoredChips.PopMeasurable
import ArwStacks.PopSplit
import StoredChips.PopComparison

/-
Taken from `lean/arw-stacks/ArwStacks/PopLaw.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The environment after popping has the conditioned law and is independent of the numbers of popped
letters.

A run to the cursor `k` reads the letters at the indices `-k_i + 1, ..., 0`. The environment popped
by `k` reads the other letters, so it is independent of the run and has the product law.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace Law

open ArwStacks.Law

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- The environment left after popping `k`. -/
def popBy (k : V → ℕ) (ω : Env Ht A) : Env Ht A := (left k ω.1, shiftBits (fun i => -(k i : ℤ)) ω.2)

/-- On any event read from the popped letters, the environment left has the product law. -/
lemma law_popBy (ν : Measure (Bits Ht V)) (hν : Stationary ν) (k : V → ℕ)
    (S : Set (∀ i, Fin (k i) → A i)) (E : Set (Env Ht A)) (hE : MeasurableSet E) :
    net.law ν (popBy k ⁻¹' E ∩ (letters k ⁻¹' S) ×ˢ Set.univ)
      = net.dirLaw (letters k ⁻¹' S) * net.law ν E := by
  have := hν.prob
  have hsh := hν.shift fun i => -(k i : ℤ)
  have hm : Measurable (popBy (Ht := Ht) (A := A) k) :=
    ((measurable_left k).comp measurable_fst).prodMk (hsh.measurable.comp measurable_snd)
  have h : (net.law ν).restrict ((letters k ⁻¹' S) ×ˢ Set.univ)
      = (net.dirLaw.restrict (letters k ⁻¹' S)).prod ν := by
    unfold Net.law
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h' : ((net.dirLaw.restrict (letters k ⁻¹' S)).prod ν).map (popBy k)
      = net.dirLaw (letters k ⁻¹' S) • net.law ν := by
    have h1 := Measure.map_prod_map (net.dirLaw.restrict (letters k ⁻¹' S)) ν
      (measurable_left (A := A) k) hsh.measurable
    rw [map_left, hsh.map_eq, Measure.prod_smul_left] at h1
    exact h1.symm
  rw [← Measure.restrict_apply (hm hE), h, ← Measure.map_apply hm hE, h', Measure.smul_apply,
    smul_eq_mul]

/-- The law of the counts together with the popped environment. -/
lemma law_kappa (ν : Measure (Bits Ht V)) (hν : Stationary ν) (htr : net.Transient) (k : V → ℕ) :
    ∃ q : ℝ≥0∞, ∀ E : Set (Env Ht A), MeasurableSet E →
      net.law ν ((fun ω => net.kappa ω.1) ⁻¹' {k} ∩ (net.popped (Ht := Ht)) ⁻¹' E)
        = q * net.law ν ((net.Fev (Ht := Ht)) ∩ E) := by
  have := hν.prob
  set S := letters k '' {e : Dirs A | Relation.ReflTransGen (net.PopStep e) 0 k} with hS
  refine ⟨net.dirLaw (letters k ⁻¹' S), fun E hE => ?_⟩
  have hrun : ∀ e : Dirs A, letters k e ∈ S ↔ Relation.ReflTransGen (net.PopStep e) 0 k := by
    intro e
    refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
    rintro ⟨e', he', hee⟩
    refine run_congr net (fun i n hn => ?_) he'
    exact congrFun (congrFun hee i) ⟨n, hn⟩
  rw [← law_popBy net ν hν k S _ ((PopMeas.measurableSet_Fev (Ht := Ht) net).inter hE)]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  have hae : ∀ᵐ ω ∂net.law ν, ∃ l, net.PopsTo ω.1 l := by
    unfold Net.law
    exact Measure.quasiMeasurePreserving_fst.ae (PopStops_holds net htr)
  filter_upwards [hae] with ω hω
  have hk : net.kappa ω.1 = k ↔ net.PopsTo ω.1 k := by
    have h1 : net.PopsTo ω.1 (net.kappa ω.1) := by
      unfold ArwStacks.Net.kappa
      rw [dite_eq_left hω]
      exact hω.choose_spec
    exact ⟨fun h => h ▸ h1, fun h => PopUnique_holds net _ _ _ h1 h⟩
  have h0 : (fun i => (popBy k ω).1 i 0) = fun i => ω.1 i (-(k i : ℤ)) := by
    funext i
    simp [popBy, left, phi]
  have hF : popBy k ω ∈ (net.Fev (Ht := Ht)) ↔ net.Acyclic fun i => ω.1 i (-(k i : ℤ)) := by
    change net.Acyclic (fun i => (popBy k ω).1 i 0) ↔ _
    rw [h0]
  have hp : net.kappa ω.1 = k → (net.popped (Ht := Ht)) ω = popBy k ω := by
    intro h
    unfold Net.popped popBy
    rw [h]
    refine Prod.ext (funext fun i => funext fun l => ?_) rfl
    dsimp only [left, phi]
    split <;> rfl
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
    Set.mem_univ, and_true, hrun, hF]
  constructor
  · rintro ⟨h, hE'⟩
    have h1 := hk.1 h
    rw [hp h] at hE'
    exact ⟨⟨h1.2, hE'⟩, h1.1⟩
  · rintro ⟨⟨h2, hE'⟩, h1⟩
    have h := hk.2 ⟨h1, h2⟩
    rw [hp h]
    exact ⟨h, hE'⟩

end Law

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits Ht V))

/-- `PopLaw`. -/
theorem PopLaw_holds : PopLaw net ν := by
  intro hν htr
  have := hν.prob
  have : IsProbabilityMeasure (net.law ν) := by
    unfold Net.law
    infer_instance
  have hf : Measurable fun ω : Env Ht A => net.kappa ω.1 :=
    (PopMeas.measurable_kappa net).comp measurable_fst
  have hp := PopMeas.measurable_popped (Ht := Ht) net
  have hF := PopMeas.measurableSet_Fev (Ht := Ht) net
  choose q hq using Law.law_kappa net ν hν htr
  have hk : ∀ k, net.law ν ((fun ω => net.kappa ω.1) ⁻¹' {k}) = q k * net.law ν (net.Fev (Ht := Ht)) := by
    intro k
    have h := hq k Set.univ .univ
    rwa [Set.preimage_univ, Set.inter_univ, Set.inter_univ] at h
  have h0 : net.law ν (net.Fev (Ht := Ht)) ≠ 0 := by
    intro h0
    have h := tsum_measure_preimage_singleton (μ := net.law ν) (Set.countable_univ (α := V → ℕ))
      (f := fun ω => net.kappa ω.1) fun k _ => hf (measurableSet_singleton k)
    simp [hk, h0] at h
  have : IsProbabilityMeasure (net.lawF ν) := cond_isProbabilityMeasure h0
  have : IsProbabilityMeasure ((net.law ν).map fun ω => net.kappa ω.1) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun s E hs hE => ?_).symm
  have hcount : s.Countable := s.to_countable
  have hone : ∀ k, (net.law ν).restrict ((net.popped (Ht := Ht)) ⁻¹' E) ((fun ω => net.kappa ω.1) ⁻¹' {k})
      = net.law ν ((fun ω => net.kappa ω.1) ⁻¹' {k}) * net.lawF ν E := by
    intro k
    rw [Measure.restrict_apply (hf (measurableSet_singleton k)), hq k E hE, hk, Net.lawF,
      cond_apply hF, mul_assoc, ← mul_assoc (net.law ν (net.Fev (Ht := Ht))),
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  have h1 := tsum_measure_preimage_singleton (μ := (net.law ν).restrict ((net.popped (Ht := Ht)) ⁻¹' E)) hcount
    (f := fun ω => net.kappa ω.1) fun k _ => hf (measurableSet_singleton k)
  have h2 := tsum_measure_preimage_singleton (μ := net.law ν) hcount
    (f := fun ω => net.kappa ω.1) fun k _ => hf (measurableSet_singleton k)
  simp only [hone] at h1
  rw [ENNReal.tsum_mul_right, h2, Measure.restrict_apply (hf hs)] at h1
  rw [Measure.map_apply (hf.prodMk hp) (hs.prod hE), Measure.map_apply hf hs]
  exact h1.symm

end HeightStacks
