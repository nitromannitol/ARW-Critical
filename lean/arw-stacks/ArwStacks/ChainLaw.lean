/-
The laws used by the run of `ChainRun`: the letters and bits of positive index are independent with
the product law, this law survives drawing one first entry anew or dropping it, and it is the law of
those letters and bits under the conditioning on no cycle at index zero.
-/
import ArwStacks.ChainRun
import ArwStacks.FreshDirections

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

namespace Chain

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- The law of the unread letters and bits. -/
noncomputable def fwdLaw (s : V → ℝ) : Measure (Fwd A) :=
  (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure).prod
    (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure)

instance (s : V → ℝ) : IsProbabilityMeasure (fwdLaw net s) := by
  unfold fwdLaw
  infer_instance

/-! ### Maps which keep a product law -/

/-- Put `a` in front of a sequence. -/
def cons {α : Type*} (a : α) (x : ℕ → α) : ℕ → α := fun k => Nat.casesOn k a x

lemma cons_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : α × (ℕ → α) => cons q.1 q.2)
      (μ.prod (Measure.infinitePi fun _ : ℕ => μ)) (Measure.infinitePi fun _ : ℕ => μ) := by
  have hm : Measurable fun q : α × (ℕ → α) => cons q.1 q.2 := by
    refine Measurable.of_eval fun k => ?_
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  set s' := s.preimage Nat.succ Nat.succ_injective.injOn with hs'
  have h1 : (fun q : α × (ℕ → α) => cons q.1 q.2) ⁻¹' Set.pi s t
      = (if 0 ∈ s then t 0 else Set.univ) ×ˢ Set.pi s' (fun k => t (k + 1)) := by
    ext ⟨a, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, hs',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) hk⟩
      split_ifs with h0
      exacts [h 0 h0, Set.mem_univ a]
    · rintro ⟨h0, h2⟩ k hk
      cases k with
      | zero => rwa [ite_eq_left hk] at h0
      | succ k => exact h2 k hk
  have h2 : s.filter (¬ · = 0) = s'.image Nat.succ := by
    ext k
    cases k <;> simp [hs']
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ => ht (k + 1)),
    ← Finset.prod_filter_mul_prod_filter_not s (· = 0), h2,
    Finset.prod_image Nat.succ_injective.injOn, Finset.filter_eq']
  split_ifs <;> simp

lemma tail_preserving {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun (x : ℕ → α) k => x (k + 1))
      (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) Nat.succ_injective⟩

/-- A map which keeps the law of one coordinate, fed by an independent variable, keeps the product
law. -/
lemma site_preserving {X : V → Type*} [∀ i, MeasurableSpace (X i)] {α : Type*} [MeasurableSpace α]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (κ : Measure α)
    [IsProbabilityMeasure κ] (i : V) (f : α × X i → X i)
    (hf : MeasurePreserving f (κ.prod (μ i)) (μ i)) :
    MeasurePreserving (fun q : α × (∀ j, X j) => Function.update q.2 i (f (q.1, q.2 i)))
      (κ.prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  have hm : Measurable fun q : α × (∀ j, X j) => Function.update q.2 i (f (q.1, q.2 i)) := by
    refine Measurable.of_eval fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      exact hf.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    · simp only [Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, ?_⟩
  rw [Measure.infinitePi_eq_pi]
  refine (Measure.pi_eq fun B hB => ?_).symm
  have hbox := MeasurableSet.univ_pi hB
  rw [Measure.map_apply hm hbox, Measure.prod_apply (hm hbox)]
  have hsec : ∀ a, Prod.mk a ⁻¹' ((fun q : α × (∀ j, X j) =>
        Function.update q.2 i (f (q.1, q.2 i))) ⁻¹' Set.pi Set.univ B)
      = Set.pi Set.univ (Function.update B i ((fun y => f (a, y)) ⁻¹' B i)) := by
    intro a
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  have hprod : ∀ a, Measure.pi μ
        (Set.pi Set.univ (Function.update B i ((fun y => f (a, y)) ⁻¹' B i)))
      = μ i ((fun y => f (a, y)) ⁻¹' B i) * ∏ j ∈ Finset.univ.erase i, μ j (B j) := by
    intro a
    rw [Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hsec, hprod]
  have hfib : ∫⁻ a, μ i ((fun y => f (a, y)) ⁻¹' B i) ∂κ = μ i (B i) := by
    rw [← hf.measure_preimage (hB i).nullMeasurableSet, Measure.prod_apply (hf.measurable (hB i))]
    rfl
  rw [lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun j _ => measure_ne_top _ _), hfib,
    Finset.mul_prod_erase _ (fun j => μ j (B j)) (Finset.mem_univ i)]

omit [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma consDirs_preserving (s : V → ℝ) (i : V) :
    MeasurePreserving (fun q : A i × Fwd A => (consAt i q.1 q.2.1, q.2.2))
      ((net.p i).toMeasure.prod (fwdLaw net s)) (fwdLaw net s) := by
  have h := site_preserving (fun j => Measure.infinitePi fun _ : ℕ => (net.p j).toMeasure)
    (net.p i).toMeasure i _ (cons_preserving (net.p i).toMeasure)
  exact (h.prod (MeasurePreserving.id _)).comp ((measurePreserving_prodAssoc _ _ _).symm _)

omit [DecidableEq V] [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
/-- A map which keeps the law of the bits, fed by an independent variable, keeps `fwdLaw`. -/
lemma bits_preserving {α : Type*} [MeasurableSpace α] (κ : Measure α) [IsProbabilityMeasure κ]
    (s : V → ℝ) (g : α × (V → ℕ → Bool) → (V → ℕ → Bool))
    (hg : MeasurePreserving g
      (κ.prod (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure))
      (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure)) :
    MeasurePreserving (fun q : α × Fwd A => (q.2.1, g (q.1, q.2.2)))
      (κ.prod (fwdLaw net s)) (fwdLaw net s) := by
  set D := Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure
  set B := Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure
  have h1 := (measurePreserving_prodAssoc κ D B).symm _
  have h2 := (Measure.measurePreserving_swap (μ := κ) (ν := D)).prod (MeasurePreserving.id B)
  have h3 := measurePreserving_prodAssoc D κ B
  have h4 := (MeasurePreserving.id D).prod hg
  exact h4.comp (h3.comp (h2.comp h1))

/-- Drawing the first bit of a site anew keeps the law. -/
lemma setBit_preserving (s : V → ℝ) (i : V) :
    MeasurePreserving (fun q : Bool × Fwd A => (q.2.1, consAt (β := fun _ => Bool) i q.1
        (shiftAt (β := fun _ => Bool) i q.2.2)))
      ((coin (s i)).toMeasure.prod (fwdLaw net s)) (fwdLaw net s) := by
  have hf := (cons_preserving (coin (s i)).toMeasure).comp
    ((MeasurePreserving.id (coin (s i)).toMeasure).prod (tail_preserving (coin (s i)).toMeasure))
  have h := site_preserving (fun j => Measure.infinitePi fun _ : ℕ => (coin (s j)).toMeasure)
    (coin (s i)).toMeasure i _ hf
  have h' := bits_preserving net _ s _ h
  have e : (fun q : Bool × Fwd A => (q.2.1, consAt (β := fun _ => Bool) i q.1
        (shiftAt (β := fun _ => Bool) i q.2.2)))
      = fun q => (q.2.1, Function.update q.2.2 i (cons q.1 fun k => q.2.2 i (k + 1))) := by
    funext q
    simp only [consAt, shiftAt, Function.update_self, Function.update_idem]
    rfl
  rw [e]
  exact h'

/-- Dropping the first bit at the site named by `o`, if it names one. -/
def bitShift (o : Option V) (ω : Fwd A) : Fwd A :=
  (ω.1, o.elim ω.2 fun j => shiftAt (β := fun _ => Bool) j ω.2)

omit [(i : V) → Fintype (A i)] [∀ (i : V), MeasurableSingletonClass (A i)] in
lemma bitShift_preserving (s : V → ℝ) (o : Option V) :
    MeasurePreserving (bitShift (A := A) o) (fwdLaw net s) (fwdLaw net s) := by
  cases o with
  | none => exact MeasurePreserving.id _
  | some i =>
    unfold fwdLaw
    refine MeasurePreserving.prod (f := id) (g := fun x => shiftAt (β := fun _ => Bool) i x)
      (MeasurePreserving.id
        (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure)) ?_
    have e : (fun x : V → ℕ → Bool => shiftAt (β := fun _ => Bool) i x)
        = fun x j => (if j = i then (fun (y : ℕ → Bool) k => y (k + 1)) else id) (x j) := by
      funext x j
      rcases eq_or_ne j i with rfl | hj
      · simp [shiftAt]
      · simp [shiftAt, hj]
    rw [e, Measure.infinitePi_eq_pi]
    refine measurePreserving_pi _ _ fun j => ?_
    split_ifs
    exacts [tail_preserving _, MeasurePreserving.id _]

/-! ### The run is measurable -/

section Run

local instance : MeasurableSpace (Conf V) := ⊤
local instance : DiscreteMeasurableSpace (Conf V) := ⟨fun _ => trivial⟩

lemma measurable_adv (i : V) (a : A i) : Measurable (adv net i a) := by
  have hl : Measurable fun x : ∀ i, ℕ → A i => shiftAt i x := by
    refine Measurable.of_eval fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [shiftAt, Function.update_self]
      exact Measurable.of_eval fun k => (measurable_pi_apply _).comp (measurable_pi_apply j)
    · simp only [shiftAt, Function.update_of_ne hj]
      exact measurable_pi_apply j
  exact (hl.comp measurable_fst).prodMk
    (measurable_snd.comp (bitShift_preserving net 0 (net.head i a)).measurable)

lemma measurable_next : Measurable (next net) := by
  refine measurable_from_prod_countable_right fun η => ?_
  by_cases h : ∃ i, 0 < actives (η i)
  swap
  · simp only [show ∀ ω : Fwd A, next net (η, ω) = (η, ω) from fun ω => dite_eq_right h]
    exact measurable_const.prodMk measurable_id
  simp only [show ∀ ω : Fwd A, next net (η, ω) = act net h.choose (η, ω) from fun ω => dite_eq_left h, act]
  generalize h.choose = i
  have hb : Measurable fun ω : Fwd A => ω.2 i 0 := by fun_prop
  refine Measurable.ite ((MeasurableSet.const _).inter (hb (measurableSet_singleton true)))
    (measurable_const.prodMk measurable_id) ?_
  have hj : Measurable fun p : A i × Fwd A => (moveTo η i (net.head i p.1), adv net i p.1 p.2) :=
    measurable_from_prod_countable_right fun a =>
      (measurable_const (a := moveTo η i (net.head i a))).prodMk (measurable_adv net i a)
  have hlet : Measurable fun ω : Fwd A => ω.1 i 0 := by fun_prop
  exact hj.comp (hlet.prodMk measurable_id)

lemma measurable_run (n : ℕ) (η : Conf V) (F : Conf V → ℝ≥0∞) :
    Measurable fun ω : Fwd A => F ((next net)^[n] (η, ω)).1 :=
  (measurable_of_countable F).comp (measurable_fst.comp
    (((measurable_next net).iterate n).comp (measurable_const.prodMk measurable_id)))

end Run

/-! ### The law of the letters and bits of positive index -/

omit [Fintype V] [DecidableEq V] in
lemma map_positive {X : V → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi fun i => Measure.infinitePi fun _ : ℤ => μ i).map
        (fun x i (k : ℕ) => x i (k + 1))
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => μ i := by
  have h : Function.Injective fun k : ℕ => (k : ℤ) + 1 := fun a b h => by simpa using h
  rw [Measure.infinitePi_map_pi (f := fun i (x : ℤ → X i) (k : ℕ) => x (k + 1)) _
    (fun i => Measurable.of_eval fun _ => measurable_pi_apply _)]
  congr 1
  funext i
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => μ i) h

/-- The letters and bits of positive index have the law `fwdLaw` and are independent of the
letters at index zero, which decide `Fev`. -/
lemma fwd_law (s : V → ℝ) (S : Set (Fwd A)) (hS : MeasurableSet S) :
    net.law (iidBits s) (net.Fev ∩ fwd ⁻¹' S)
      = net.law (iidBits s) net.Fev * fwdLaw net s S := by
  have : IsProbabilityMeasure net.dirLaw := by
    unfold Net.dirLaw
    infer_instance
  have : IsProbabilityMeasure (iidBits s) := by
    unfold iidBits
    infer_instance
  set fd : Dirs A → ∀ i, ℕ → A i := fun d i k => d i (k + 1) with hfd
  set fb : Bits V → V → ℕ → Bool := fun b i k => b i (k + 1) with hfb
  have hmd : Measurable fd := by fun_prop
  have hmb : Measurable fb := by fun_prop
  have hfwd : (fwd : Env A → Fwd A) = Prod.map fd fb := rfl
  set E : Set (Dirs A) := {d | net.Acyclic fun i => d i 0} with hE
  have hac := (Set.toFinite {a : ∀ i, A i | net.Acyclic a}).measurableSet
  have hmE : MeasurableSet E :=
    (show Measurable fun (d : Dirs A) i => d i 0 by fun_prop) hac
  have hFev : net.Fev = E ×ˢ (Set.univ : Set (Bits V)) := by
    ext ω
    simp [Net.Fev, hE]
  have hlaw : net.law (iidBits s) net.Fev = net.dirLaw E := by
    rw [hFev, Net.law, Measure.prod_prod, measure_univ, mul_one]
  have hres : (net.law (iidBits s)).restrict net.Fev = (net.dirLaw.restrict E).prod (iidBits s) := by
    rw [hFev, Net.law, ← Measure.prod_restrict, Measure.restrict_univ]
  have hdirs : (net.dirLaw.restrict E).map fd = net.dirLaw E • net.dirLaw.map fd := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply hmd hT, Measure.restrict_apply (hmd hT), Measure.smul_apply,
      Measure.map_apply hmd hT, smul_eq_mul, mul_comm]
    have h := (indepFun_iff_measure_inter_preimage_eq_mul.1 (Fresh.indep_dirs net)) T
      {x : ∀ i, ℕ → A i | net.Acyclic fun i => x i 0} hT
      ((show Measurable fun (x : ∀ i, ℕ → A i) i => x i 0 by fun_prop) hac)
    have e : (fun (d : Dirs A) i (k : ℕ) => d i (-(k : ℤ))) ⁻¹'
        {x : ∀ i, ℕ → A i | net.Acyclic fun i => x i 0} = E := by
      ext d
      simp [hE]
    rw [e] at h
    exact h
  have hD : net.dirLaw.map fd
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (net.p i).toMeasure :=
    map_positive fun i => (net.p i).toMeasure
  have hB : (iidBits s).map fb
      = Measure.infinitePi fun i => Measure.infinitePi fun _ : ℕ => (coin (s i)).toMeasure :=
    map_positive (X := fun _ => Bool) fun i => (coin (s i)).toMeasure
  have hmf : Measurable (fwd : Env A → Fwd A) := by
    rw [hfwd]
    exact hmd.prodMap hmb
  rw [hlaw, Set.inter_comm, ← Measure.restrict_apply (hmf hS), ← Measure.map_apply hmf hS, hres,
    hfwd, ← Measure.map_prod_map _ _ hmd hmb, hdirs, Measure.prod_smul_left, hD, hB,
    Measure.smul_apply, smul_eq_mul]
  rfl

end Chain

end ArwStacks
