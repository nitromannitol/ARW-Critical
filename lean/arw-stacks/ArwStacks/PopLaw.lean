/-
The environment after popping has the conditioned law and is independent of the numbers of popped
letters.

A run to the cursor `k` reads the letters at the indices `-k_i + 1, ..., 0`. The environment popped
by `k` reads the other letters, so it is independent of the run and has the product law.
-/
import ArwStacks.B5
import ArwStacks.PopStops
import ArwStacks.PopMeasurable
import ArwStacks.PopSplit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ArwStacks

universe u v

namespace Law

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- The letters popped by `k`. -/
def letters (k : V → ℕ) (e : Dirs A) : ∀ i, Fin (k i) → A i :=
  fun i n => e i (-((n : ℕ) : ℤ))

/-- The directions left after popping `k`. -/
def left (k : V → ℕ) (e : Dirs A) : Dirs A := fun i l => e i (phi (k i) l)

/-- The environment left after popping `k`. -/
def popBy (k : V → ℕ) (ω : Env A) : Env A := (left k ω.1, shiftBits (fun i => -(k i : ℤ)) ω.2)

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_letters (k : V → ℕ) : Measurable (letters (A := A) k) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
lemma measurable_left (k : V → ℕ) : Measurable (left (A := A) k) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)

instance (i : V) : IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure) := by
  infer_instance

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma dirLaw_eq :
    net.dirLaw = Measure.pi fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure := by
  unfold Net.dirLaw
  rw [Measure.infinitePi_eq_pi]

instance : IsProbabilityMeasure net.dirLaw := by
  rw [dirLaw_eq]
  infer_instance

/-- One value of the popped letters. -/
lemma atom (k : V → ℕ) (c : ∀ i, Fin (k i) → A i) :
    (net.dirLaw.restrict (letters k ⁻¹' {c})).map (left k)
      = net.dirLaw (letters k ⁻¹' {c}) • net.dirLaw := by
  set M := fun i => Measure.infinitePi fun _ : ℤ => (net.p i).toMeasure with hM
  set C := fun i => (fun (x : ℤ → A i) (n : Fin (k i)) => x (-((n : ℕ) : ℤ))) ⁻¹' {c i} with hC
  have hc : letters k ⁻¹' {c} = Set.univ.pi C := by
    ext e
    simp only [hC, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, funext_iff]
    rfl
  have hbox : ∀ s : ∀ i, Set (ℤ → A i), (∀ i, MeasurableSet (s i)) →
      net.dirLaw (left k ⁻¹' Set.univ.pi s ∩ letters k ⁻¹' {c})
        = net.dirLaw (letters k ⁻¹' {c}) * net.dirLaw (Set.univ.pi s) := by
    intro s hs
    have h1 : left k ⁻¹' Set.univ.pi s ∩ letters k ⁻¹' {c}
        = Set.univ.pi fun i => C i ∩ (fun x l => x (phi (k i) l)) ⁻¹' s i := by
      rw [hc, Set.inter_comm, Set.pi_inter_distrib]
      rfl
    have h2 : ∀ i, M i (C i ∩ (fun x l => x (phi (k i) l)) ⁻¹' s i) = M i (C i) * M i (s i) := by
      intro i
      have h3 := site (net.p i).toMeasure (k i) {c i} (measurableSet_singleton _) Set.univ .univ
      rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h3
      simp only [hM, hC]
      rw [h3]
      exact site _ (k i) {c i} (measurableSet_singleton _) (s i) (hs i)
    rw [h1, hc, dirLaw_eq, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h2 i
  have hL := measurable_left (A := A) k
  have : IsFiniteMeasure (net.dirLaw (letters k ⁻¹' {c}) • net.dirLaw) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
    rw [Measure.map_apply hL (.univ_pi hs'), Measure.restrict_apply (hL (.univ_pi hs')),
      Measure.smul_apply, smul_eq_mul]
    exact hbox s hs'
  · rw [Measure.map_apply hL .univ, Set.preimage_univ, Measure.restrict_apply_univ,
      Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- On any event read from the popped letters, the directions left have the product law. -/
lemma map_left (k : V → ℕ) (S : Set (∀ i, Fin (k i) → A i)) :
    (net.dirLaw.restrict (letters k ⁻¹' S)).map (left k)
      = net.dirLaw (letters k ⁻¹' S) • net.dirLaw := by
  classical
  ext E hE
  have hL := measurable_left (A := A) k
  have hfib : ∀ c : ∀ i, Fin (k i) → A i, MeasurableSet (letters k ⁻¹' {c}) := fun c =>
    measurable_letters k (measurableSet_singleton c)
  have hS : (S.toFinite.toFinset : Set (∀ i, Fin (k i) → A i)) = S := S.toFinite.coe_toFinset
  rw [Measure.map_apply hL hE, Measure.restrict_apply (hL hE), Measure.smul_apply, smul_eq_mul]
  have h1 := sum_measure_preimage_singleton (μ := net.dirLaw.restrict (left k ⁻¹' E))
    S.toFinite.toFinset (f := letters k) fun c _ => hfib c
  have h2 := sum_measure_preimage_singleton (μ := net.dirLaw)
    S.toFinite.toFinset (f := letters k) fun c _ => hfib c
  rw [hS] at h1 h2
  rw [Measure.restrict_apply (measurable_letters k S.toFinite.measurableSet), Set.inter_comm] at h1
  rw [← h1, ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h3 := congrArg (fun m => m E) (atom net k c)
  simp only [Measure.map_apply hL hE, Measure.restrict_apply (hL hE), Measure.smul_apply,
    smul_eq_mul] at h3
  rw [Measure.restrict_apply (hfib c), Set.inter_comm]
  exact h3

/-- The same with the bits. -/
lemma law_popBy (ν : Measure (Bits V)) (hν : Stationary ν) (k : V → ℕ)
    (S : Set (∀ i, Fin (k i) → A i)) (E : Set (Env A)) (hE : MeasurableSet E) :
    net.law ν (popBy k ⁻¹' E ∩ (letters k ⁻¹' S) ×ˢ Set.univ)
      = net.dirLaw (letters k ⁻¹' S) * net.law ν E := by
  have := hν.prob
  have hsh := hν.shift fun i => -(k i : ℤ)
  have hm : Measurable (popBy (A := A) k) :=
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

omit [Fintype V] [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
/-- A run to `k` reads only the popped letters. -/
lemma run_congr {e e' : Dirs A} {k : V → ℕ}
    (he : ∀ i (n : ℕ), n < k i → e i (-(n : ℤ)) = e' i (-(n : ℤ)))
    (h : Relation.ReflTransGen (net.PopStep e) 0 k) :
    Relation.ReflTransGen (net.PopStep e') 0 k := by
  have run : ∀ l, Relation.ReflTransGen (net.PopStep e) 0 l →
      (∀ i (n : ℕ), n < l i → e i (-(n : ℤ)) = e' i (-(n : ℤ))) →
      Relation.ReflTransGen (net.PopStep e') 0 l := by
    intro l hl
    induction hl with
    | refl => exact fun _ => .refl
    | @tail b c _ hbc ih =>
      intro hag
      obtain ⟨C, hC, ⟨σ, hσ⟩, rfl⟩ := hbc
      have hle : ∀ i, b i ≤ if i ∈ C then b i + 1 else b i := by
        intro i
        split <;> omega
      refine (ih fun i n hn => hag i n (lt_of_lt_of_le hn (hle i))).tail
        ⟨C, hC, ⟨σ, fun i => ?_⟩, rfl⟩
      have h1 : e i.1 (-(b i.1 : ℤ)) = e' i.1 (-(b i.1 : ℤ)) :=
        hag i.1 (b i.1) (by dsimp only; rw [ite_eq_left i.2]; omega)
      rw [← h1]
      exact hσ i
  exact run k h he

/-- The law of the counts together with the popped environment. -/
lemma law_kappa (ν : Measure (Bits V)) (hν : Stationary ν) (htr : net.Transient) (k : V → ℕ) :
    ∃ q : ℝ≥0∞, ∀ E : Set (Env A), MeasurableSet E →
      net.law ν ((fun ω => net.kappa ω.1) ⁻¹' {k} ∩ net.popped ⁻¹' E)
        = q * net.law ν (net.Fev ∩ E) := by
  have := hν.prob
  set S := letters k '' {e : Dirs A | Relation.ReflTransGen (net.PopStep e) 0 k} with hS
  refine ⟨net.dirLaw (letters k ⁻¹' S), fun E hE => ?_⟩
  have hrun : ∀ e : Dirs A, letters k e ∈ S ↔ Relation.ReflTransGen (net.PopStep e) 0 k := by
    intro e
    refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
    rintro ⟨e', he', hee⟩
    refine run_congr net (fun i n hn => ?_) he'
    exact congrFun (congrFun hee i) ⟨n, hn⟩
  rw [← law_popBy net ν hν k S _ ((PopMeas.measurableSet_Fev net).inter hE)]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  have hae : ∀ᵐ ω ∂net.law ν, ∃ l, net.PopsTo ω.1 l := by
    unfold Net.law
    exact Measure.quasiMeasurePreserving_fst.ae (PopStops_holds net htr)
  filter_upwards [hae] with ω hω
  have hk : net.kappa ω.1 = k ↔ net.PopsTo ω.1 k := by
    have h1 : net.PopsTo ω.1 (net.kappa ω.1) := by
      unfold Net.kappa
      rw [dite_eq_left hω]
      exact hω.choose_spec
    exact ⟨fun h => h ▸ h1, fun h => PopUnique_holds net _ _ _ h1 h⟩
  have h0 : (fun i => (popBy k ω).1 i 0) = fun i => ω.1 i (-(k i : ℤ)) := by
    funext i
    simp [popBy, left, phi]
  have hF : popBy k ω ∈ net.Fev ↔ net.Acyclic fun i => ω.1 i (-(k i : ℤ)) := by
    change net.Acyclic (fun i => (popBy k ω).1 i 0) ↔ _
    rw [h0]
  have hp : net.kappa ω.1 = k → net.popped ω = popBy k ω := by
    intro h
    unfold Net.popped popBy
    rw [h]
    refine Prod.ext (funext fun i => funext fun l => ?_) (funext fun i => funext fun l => ?_)
    · dsimp only [left, phi]
      split <;> rfl
    · dsimp only [shiftBits]
      rw [neg_add_eq_sub]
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
  (net : Net V A) (ν : Measure (Bits V))

/-- `PopLaw`. -/
theorem PopLaw_holds : PopLaw net ν := by
  intro hν htr
  have := hν.prob
  have : IsProbabilityMeasure (net.law ν) := by
    unfold Net.law
    infer_instance
  have hf : Measurable fun ω : Env A => net.kappa ω.1 :=
    (PopMeas.measurable_kappa net).comp measurable_fst
  have hp := PopMeas.measurable_popped net
  have hF := PopMeas.measurableSet_Fev net
  choose q hq using Law.law_kappa net ν hν htr
  have hk : ∀ k, net.law ν ((fun ω => net.kappa ω.1) ⁻¹' {k}) = q k * net.law ν net.Fev := by
    intro k
    have h := hq k Set.univ .univ
    rwa [Set.preimage_univ, Set.inter_univ, Set.inter_univ] at h
  have h0 : net.law ν net.Fev ≠ 0 := by
    intro h0
    have h := tsum_measure_preimage_singleton (μ := net.law ν) (Set.countable_univ (α := V → ℕ))
      (f := fun ω => net.kappa ω.1) fun k _ => hf (measurableSet_singleton k)
    simp [hk, h0] at h
  have : IsProbabilityMeasure (net.lawF ν) := cond_isProbabilityMeasure h0
  have : IsProbabilityMeasure ((net.law ν).map fun ω => net.kappa ω.1) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun s E hs hE => ?_).symm
  have hcount : s.Countable := s.to_countable
  have hone : ∀ k, (net.law ν).restrict (net.popped ⁻¹' E) ((fun ω => net.kappa ω.1) ⁻¹' {k})
      = net.law ν ((fun ω => net.kappa ω.1) ⁻¹' {k}) * net.lawF ν E := by
    intro k
    rw [Measure.restrict_apply (hf (measurableSet_singleton k)), hq k E hE, hk, Net.lawF,
      cond_apply hF, mul_assoc, ← mul_assoc (net.law ν net.Fev),
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  have h1 := tsum_measure_preimage_singleton (μ := (net.law ν).restrict (net.popped ⁻¹' E)) hcount
    (f := fun ω => net.kappa ω.1) fun k _ => hf (measurableSet_singleton k)
  have h2 := tsum_measure_preimage_singleton (μ := net.law ν) hcount
    (f := fun ω => net.kappa ω.1) fun k _ => hf (measurableSet_singleton k)
  simp only [hone] at h1
  rw [ENNReal.tsum_mul_right, h2, Measure.restrict_apply (hf hs)] at h1
  rw [Measure.map_apply (hf.prodMk hp) (hs.prod hE), Measure.map_apply hf hs]
  exact h1.symm

end ArwStacks
