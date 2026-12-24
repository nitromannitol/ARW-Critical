/-
The trial of a box is measurable, and disjoint sets of boxes are independent (l.162-167).
-/
import LongRange.Seed.BoxOrderSame
import LongRange.BoxTools
import LongRange.Model.GapLawPiece
import LongRange.Forest.MarkovSplice

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange.StageB.BoxOrder

open Short.BoxTools

variable {d : ℕ} {k : ℕ} {α c : ℝ}

instance : Countable (Visit d) :=
  Function.Injective.countable (f := fun v : Visit d => (v.addr, v.pos, v.bit)) (by
      rintro ⟨a, b, e⟩ ⟨a', b', e'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)

lemma meas_instr (x : Site d) : Measurable fun ζ : Source d => ζ.1.2 x :=
  (measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)

lemma meas_unif (x : Site d) (n : ℕ) : Measurable fun ζ : Source d => ζ.2.1 x n :=
  (measurable_pi_apply n).comp ((measurable_pi_apply x).comp (measurable_fst.comp measurable_snd))

lemma fib_instr (x : Site d) (j : ℕ) : Fib fun ζ : Source d => ζ.1.2 x j := by
  have : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
  exact Fib.of_measurable ((measurable_pi_apply j).comp (meas_instr x))

lemma fib_jump (x : Site d) (j : ℕ) : Fib fun ζ : Source d => Gap.jumpAt (ζ.1.2 x) j := by
  have : MeasurableSingletonClass (Step d) := ⟨fun _ => trivial⟩
  exact Fib.of_measurable ((Gap.measurable_jumpAt j).comp (meas_instr x))

lemma fib_dir (x : Site d) (j : ℕ) : Fib fun ζ : Source d => gapDir (ζ.1.2 x) j :=
  Fib.bind (fib_jump x j) (g := fun n ζ => (ζ.1.2 x n).getD 0)
    fun n => (fib_instr x n).comp fun o => o.getD 0

lemma fib_bit (x : Site d) (j : ℕ) : Fib fun ζ : Source d => gapBit (ζ.1.2 x) j := by
  unfold gapBit
  by_cases hj : j = 0
  · simp only [ite_eq_left hj]
    exact (fib_instr x 0).comp Option.isNone
  · simp only [ite_eq_right hj]
    exact Fib.bind (fib_jump x (j - 1)) (g := fun n ζ => (ζ.1.2 x (n + 1)).isNone)
      fun n => (fib_instr x (n + 1)).comp Option.isNone

lemma fib_kind (x : Site d) (n : ℕ) (o y : Site d) :
    Fib fun ζ : Source d => stepKind d k α c o y (ζ.2.1 x n) := by
  refine Fib.of_measurable ?_
  unfold stepKind
  dsimp only
  refine Measurable.prodMk (Measurable.ite (MeasurableSet.const _) measurable_const
    (Measurable.ite ?_ measurable_const measurable_const)) measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_le ((meas_unif x n).mul_const _) measurable_const))

lemma fib_boxStep (i e : Site d) (s : Exploration d × List (Site d × Site d)) :
    Fib fun ζ : Source d => trialStep d k α c i e ζ s := by
  obtain ⟨⟨done, q⟩, l⟩ := s
  cases q with
  | nil => exact Fib.const ((done, []), l)
  | cons p rest =>
    obtain ⟨w, x⟩ := p
    set n := (done.filter fun v => decide (v.pos = x)).length with hn
    have ha : Fib fun ζ : Source d =>
        if x = (boxSide d k α : ℤ) • i + e then false else ζ.1.1 x := by
      split_ifs
      · exact Fib.const false
      · exact Fib.of_measurable ((measurable_pi_apply x).comp (measurable_fst.comp measurable_fst))
    have hold : ∀ a : Bool, Fib fun ζ : Source d =>
        if n = 0 then a else gapBit (ζ.1.2 x) (n - 1 + a.toNat) := by
      intro a
      split_ifs
      · exact Fib.const a
      · exact fib_bit x _
    have hfirst : ∀ a : Bool, Fib fun ζ : Source d => gapCount (gapBit (ζ.1.2 x)) a n := by
      intro a
      unfold gapCount
      split_ifs
      · exact Fib.const 0
      · exact (fib_bit x (n + a.toNat - 1)).comp fun b => n + a.toNat - b.toNat
    let out : ℕ → ℕ → Source d → List (List (Fin 2) × Site d × (Fin 3 × Site d × Site d)) :=
      fun m f ζ => (List.range m).map fun t =>
        (w ++ [Fin.ofNat 2 t], gapDir (ζ.1.2 x) (f + t),
          stepKind d k α c (x - (boxSide d k α : ℤ) • i) (gapDir (ζ.1.2 x) (f + t))
            (ζ.2.1 x (f + t)))
    have hout : ∀ m f, Fib (out m f) := by
      intro m f
      refine Fib.listMap (fun t (ζ : Source d) => (w ++ [Fin.ofNat 2 t], gapDir (ζ.1.2 x) (f + t),
          stepKind d k α c (x - (boxSide d k α : ℤ) • i) (gapDir (ζ.1.2 x) (f + t))
            (ζ.2.1 x (f + t)))) _ fun t _ => ?_
      exact Fib.bind (fib_dir x (f + t)) (g := fun y ζ => (w ++ [Fin.ofNat 2 t], y,
          stepKind d k α c (x - (boxSide d k α : ℤ) • i) y (ζ.2.1 x (f + t))))
        fun y => (fib_kind x (f + t) _ y).comp fun r => (w ++ [Fin.ofNat 2 t], y, r)
    let result : Bool → List (List (Fin 2) × Site d × (Fin 3 × Site d × Site d)) →
        Exploration d × List (Site d × Site d) := fun new o =>
      ((⟨w, x, new⟩ :: done,
          rest ++ (o.filter fun p => decide (p.2.2.1 = 0)).map fun p => (p.1, x + p.2.1)),
        l ++ (o.filter fun p => decide (p.2.2.1 = 1)).map fun p => p.2.2.2)
    refine Fib.bind ha (g := fun a ζ =>
      result (gapBit (ζ.1.2 x) (n + a.toNat))
        (out (1 + (if n = 0 then a else gapBit (ζ.1.2 x) (n - 1 + a.toNat)).toNat
            - (gapBit (ζ.1.2 x) (n + a.toNat)).toNat)
          (gapCount (gapBit (ζ.1.2 x)) a n) ζ)) fun a => ?_
    refine Fib.bind (((hold a).pair (fib_bit x (n + a.toNat))).pair (hfirst a))
      (g := fun t ζ => result t.1.2 (out (1 + t.1.1.toNat - t.1.2.toNat) t.2 ζ)) fun t => ?_
    exact (hout _ _).comp (result t.1.2)

lemma fib_boxTrial (i e : Site d) : Fib fun ζ : Source d => trial d k α c i e ζ := by
  unfold trial
  have h : ∀ (n : ℕ) (s₀ : Exploration d × List (Site d × Site d)),
      Fib fun ζ : Source d => (trialStep d k α c i e ζ)^[n] s₀ := by
    intro n s₀
    induction n with
    | zero => exact Fib.const s₀
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact Fib.bind ih (g := fun s ζ => trialStep d k α c i e ζ s) fun s => fib_boxStep i e s
  exact h _ _

lemma meas_open (i e : Site d) : MeasurableSet {ζ : Source d | trialOpen d k α c i e ζ} := by
  have h := (fib_boxTrial (k := k) (α := α) (c := c) i e).comp
    (fun s => decide (seedL d k α ≤ s.1.1.length ∧ seedEmit d k α ≤ s.2.length)) true
  simpa [trialOpen] using h

lemma mp_mix {ι A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (P : ι → Prop) [DecidablePred P] :
    MeasurePreserving (fun q : (ι → A) × (ι → A) => fun x => if P x then q.2 x else q.1 x)
      ((Measure.infinitePi fun _ => μ).prod (Measure.infinitePi fun _ => μ))
      (Measure.infinitePi fun _ => μ) := by
  refine Forest.map_pairwise (fun _ => μ) (fun x p => if P x then p.2 else p.1)
    (fun x => ?_) fun x => ?_
  · split_ifs
    exacts [measurable_snd, measurable_fst]
  · by_cases h : P x
    · simp only [ite_eq_left h]
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    · simp only [ite_eq_right h]
      rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma prob_source (lam r : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (stepLaw d α)] : IsProbabilityMeasure (sourceLaw d lam α r) := by
  have hs : Measurable (some : Site d → Option (Site d)) := .of_discrete
  have : IsProbabilityMeasure (instrLawP d lam α) :=
    TorusDominate.sleepLaw_prob (stepLaw d α) hs hlam
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold sourceLaw law
  infer_instance

/-- The data of the boxes in `T` from the second source, everything else from the first. -/
noncomputable def boxMix (d k : ℕ) (α : ℝ) (T : Set (Site d)) (q : Source d × Source d) :
    Source d :=
  open Classical in
  ((fun x => if boxIndex (boxSide d k α) x ∈ T then q.2.1.1 x else q.1.1.1 x,
    fun x => if boxIndex (boxSide d k α) x ∈ T then q.2.1.2 x else q.1.1.2 x),
   (fun x => if boxIndex (boxSide d k α) x ∈ T then q.2.2.1 x else q.1.2.1 x,
    fun j => if j ∈ T then q.2.2.2 j else q.1.2.2 j))

lemma mp_boxMix (lam r : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (stepLaw d α)] (T : Set (Site d)) :
    MeasurePreserving (boxMix d k α T)
      ((sourceLaw d lam α r).prod (sourceLaw d lam α r)) (sourceLaw d lam α r) := by
  classical
  have hs : Measurable (some : Site d → Option (Site d)) := .of_discrete
  have : IsProbabilityMeasure (instrLawP d lam α) :=
    TorusDominate.sleepLaw_prob (stepLaw d α) hs hlam
  have : IsProbabilityMeasure (coin r) := Short.MarkLaws.coin_prob hr.1 hr.2
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold sourceLaw law
  set A : Measure (Site d → Bool) := Measure.infinitePi fun _ => coin r with hA
  set B : Measure (Site d → ℕ → Step d) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ => instrLawP d lam α with hB
  set C : Measure (Site d → ℕ → ℝ) := Measure.infinitePi fun _ =>
    Measure.infinitePi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1) with hC
  set D : Measure (Site d → ℕ → Site d) :=
    Measure.infinitePi fun _ => Measure.infinitePi fun _ => stepLaw d α with hD
  have mA := mp_mix (coin r) fun x : Site d => boxIndex (boxSide d k α) x ∈ T
  have mB := mp_mix (Measure.infinitePi fun _ : ℕ => instrLawP d lam α)
    fun x : Site d => boxIndex (boxSide d k α) x ∈ T
  have mC := mp_mix (Measure.infinitePi fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1))
    fun x : Site d => boxIndex (boxSide d k α) x ∈ T
  have mD := mp_mix (Measure.infinitePi fun _ : ℕ => stepLaw d α) fun j : Site d => j ∈ T
  have h1 := Forest.mp_rearrange (A.prod B) (C.prod D) (A.prod B) (C.prod D)
  have h2 := (Forest.mp_rearrange A B A B).prod (Forest.mp_rearrange C D C D)
  have h3 := (mA.prod mB).prod (mC.prod mD)
  exact h3.comp (h2.comp h1)

lemma indep (lam r : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure (stepLaw d α)] (T : Set (Site d)) (F G : Source d → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G)
    (hF' : ∀ ζ ζ', (∀ j, j ∉ T → SameBox d k α j ζ ζ') → F ζ = F ζ')
    (hG' : ∀ ζ ζ', (∀ j ∈ T, SameBox d k α j ζ ζ') → G ζ = G ζ') :
    ∫⁻ ζ, F ζ * G ζ ∂sourceLaw d lam α r
      = (∫⁻ ζ, F ζ ∂sourceLaw d lam α r) * ∫⁻ ζ, G ζ ∂sourceLaw d lam α r := by
  classical
  have hm := mp_boxMix (k := k) (α := α) lam r hlam hr T
  have := prob_source (α := α) lam r hlam hr (d := d)
  have h : ∫⁻ ζ, F ζ * G ζ ∂sourceLaw d lam α r
      = ∫⁻ q, F q.1 * G q.2 ∂(sourceLaw d lam α r).prod (sourceLaw d lam α r) := by
    rw [← hm.lintegral_comp (f := fun ζ => F ζ * G ζ) (hF.mul hG)]
    refine lintegral_congr fun q => ?_
    rw [hF' (boxMix d k α T q) q.1, hG' (boxMix d k α T q) q.2]
    · intro j hj
      refine ⟨fun x hx => ?_, ?_⟩
      · have : boxIndex (boxSide d k α) x ∈ T := hx ▸ hj
        simp [boxMix, this]
      · simp [boxMix, hj]
    · intro j hj
      refine ⟨fun x hx => ?_, ?_⟩
      · have : boxIndex (boxSide d k α) x ∉ T := hx ▸ hj
        simp [boxMix, this]
      · simp [boxMix, hj]
  rw [h, lintegral_prod_mul hF.aemeasurable hG.aemeasurable]

end ArwLongrange.StageB.BoxOrder
