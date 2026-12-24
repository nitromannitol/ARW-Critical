import StoredChips.Claims.TerminalLawStationary
import StoredChips.Claims.ShiftsAndInverseEquation
import StoredChips.Claims.SourceShift
import StoredChips.Claims.FreshAfterStabilization
import StoredChips.Claims.StackReading
import StoredChips.Claims.TwoSidedChain
import ArwStacks.BNet
import StoredChips.Shared

/-!
The law of the terminal heights is invariant under an addition at every
single site, and so it is a stationary law of the driven chain.

The sources `1` and `1 + δ_i` give one law. The second is the first followed by the forward
stabilization of the terminal heights with one waiting particle at `i`, read from the unread letters
and heights, and given the terminal heights these are fresh letters and forward chains.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open StoredChips (Rule State Heights run receive ends IsStationary)

namespace HeightStacks

section Measurability

variable {Ht : Type} [Alphabet Ht] [MeasurableSpace Ht] {V : Type} {A : V → Type}
  [∀ i, MeasurableSpace (A i)]

/-- The state at a site, read at a measurable index. -/
private lemma measurable_state_at {g : Env Ht A → ℤ} (hg : Measurable g) (i : V) :
    Measurable fun ω : Env Ht A => ω.2 i (g ω) := by
  have h : Measurable fun p : ℤ × Env Ht A => p.2.2 i p.1 :=
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply n).comp ((comap_measurable Seq.val).comp
        ((measurable_pi_apply i).comp measurable_snd))
  exact h.comp (hg.prodMk measurable_id)

/-- The letter at a site, read at a measurable index. -/
private lemma measurable_letter_at {g : Env Ht A → ℤ} (hg : Measurable g) (i : V) (c : ℤ) :
    Measurable fun ω : Env Ht A => ω.1 i (g ω + c) := by
  have h : Measurable fun p : ℤ × Env Ht A => p.2.1 i (p.1 + c) :=
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply (n + c)).comp ((measurable_pi_apply i).comp measurable_fst)
  exact h.comp (hg.prodMk measurable_id)

end Measurability

section Forward

variable {R : Rule} {d : ℕ} {W : Finset (Site d)}

/-- The sequences after the first `n` entries at the site `i`. -/
private def tailAt {α V : Type*} [DecidableEq V] (i : V) (n : ℕ) (f : V → ℕ → α) : V → ℕ → α :=
  Function.update f i fun k => f i (k + n)

private lemma measurable_tailAt {α V : Type*} [DecidableEq V] [MeasurableSpace α] (i : V) (n : ℕ) :
    Measurable (tailAt (α := α) i n) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [tailAt, Function.update_self]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [tailAt, Function.update_of_ne hj]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)

private lemma reading_succ (t : ℕ) (s : State R W) (e : W → ℕ → Fin d × Bool)
    (b : W → ℕ → Fin (R.B + 1)) (h : ∃ i, 1 ≤ s.2 i) :
    fwd (t + 1) s e b = fwd t
      (receive s h.choose (b h.choose 1)
        fun n : Fin ((s.1 h.choose : ℕ) + 1 - b h.choose 1) => e h.choose n)
      (tailAt h.choose ((s.1 h.choose : ℕ) + 1 - b h.choose 1) e) (tailAt h.choose 1 b) := by
  simp only [fwd]
  exact (dite_eq_left h).trans rfl

/-- A measurable choice among countably many measurable maps is measurable. -/
private lemma measurable_select {α κ β : Type*} [MeasurableSpace α] [MeasurableSpace κ]
    [MeasurableSpace β] [Countable κ] [MeasurableSingletonClass κ] {G : κ → α → β} {h : α → κ}
    (hG : ∀ a, Measurable (G a)) (hh : Measurable h) : Measurable fun p => G (h p) p :=
  (measurable_from_prod_countable_right (f := fun q : κ × α => G q.1 q.2) hG).comp
    (hh.prodMk measurable_id)

private lemma measurable_reading (t : ℕ) (s : State R W) :
    Measurable fun p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) =>
      fwd t s p.1 p.2 := by
  induction t generalizing s with
  | zero => exact measurable_const
  | succ t ih =>
    by_cases h : ∃ i, 1 ≤ s.2 i
    swap
    · rw [funext fun p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) =>
        fwd_stuck (t + 1) s p.1 p.2 h]
      exact measurable_const
    rw [funext fun p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) =>
      reading_succ t s p.1 p.2 h]
    generalize h.choose = i
    refine measurable_select
      (G := fun (k : Fin (R.B + 1)) (p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1))) =>
        fwd t (receive s i k fun n : Fin ((s.1 i : ℕ) + 1 - k) => p.1 i n)
          (tailAt i ((s.1 i : ℕ) + 1 - k) p.1) (tailAt i 1 p.2))
      (h := fun p => p.2 i 1) (fun k => ?_)
      ((measurable_pi_apply 1).comp ((measurable_pi_apply i).comp measurable_snd))
    refine measurable_select
      (G := fun (a : Fin ((s.1 i : ℕ) + 1 - k) → Fin d × Bool)
          (p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1))) =>
        fwd t (receive s i k a) (tailAt i ((s.1 i : ℕ) + 1 - k) p.1) (tailAt i 1 p.2))
      (h := fun p n => p.1 i n) (fun a => ?_)
      (Measurable.of_eval fun n =>
        (measurable_pi_apply (n : ℕ)).comp ((measurable_pi_apply i).comp measurable_fst))
    exact (ih (receive s i k a)).comp ((measurable_tailAt i _).prodMap (measurable_tailAt i 1))

end Forward

/-- Once no particle waits, further steps of the forward reading change nothing. -/
private lemma fwd_stable {R : Rule} {d : ℕ} {W : Finset (Site d)} {y : State R W} (hy : y.2 = 0) :
    ∀ (k0 k : ℕ), k0 ≤ k → ∀ (s : State R W) (e : W → ℕ → Fin d × Bool)
      (b : W → ℕ → Fin (R.B + 1)), fwd k0 s e b = y → fwd k s e b = y := by
  intro k0
  induction k0 with
  | zero =>
    intro k _ s e b h
    have hs : s = y := h
    exact (fwd_stuck k s e b (by simp [hs, hy])).trans hs
  | succ k0 ih =>
    intro k hk s e b h
    by_cases hw : ∃ i, 1 ≤ s.2 i
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [reading_succ _ _ _ _ hw] at h ⊢
      exact ih m (by omega) _ _ _ h
    · rw [fwd_stuck _ _ _ _ hw] at h ⊢
      exact h

/-- Proof of `P5b`, from `T4a`, `P4a`, `P4b`, `P5a`, and `P3a1` for the stationarity of the heights. -/
theorem P5b_holds (h4m : T4a) (h4a : P4a) (h4b : P4b) (h5 : P5a) (h31 : P3a1) : P5b := by
  intro R d _ W hW
  have hstat : Stationary (nuK R W) := h31.2 (Fin (R.B + 1)) (siteLaw R) (h31.1 R).2 W
  have htr : (gridNet d W).Transient := ArwStacks.GridTransient_holds d W
  obtain ⟨hsel, -, -, hfree⟩ :=
    h4a (Fin (R.B + 1)) W (fun _ => Fin d × Bool) (gridNet d W) (nuK R W)
  have hz := (h4m (Fin (R.B + 1)) W (fun _ => Fin d × Bool) (gridNet d W)).1.2.2.1
  have : IsProbabilityMeasure (nuK R W) := hstat.prob
  have : IsProbabilityMeasure (ArwStacks.Net.dirLaw (gridNet d W)) := by
    unfold ArwStacks.Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((gridNet d W).law (nuK R W)) := by
    unfold Net.law; infer_instance
  obtain ⟨hdet, hF, -⟩ := hsel hstat htr
  have : IsProbabilityMeasure ((gridNet d W).lawF (nuK R W)) :=
    cond_isProbabilityMeasure (by rw [hF]; exact (ENNReal.ofReal_pos.2 hdet).ne')
  have heta : ∀ t, Measurable fun ω => (gridNet d W).eta ω t := fun t =>
    Measurable.of_eval fun i => measurable_state_at ((measurable_pi_apply i).comp (hz t)) i
  have hD : Measurable fun ω => (gridNet d W).restDirs (Ht := Fin (R.B + 1)) ω 1 := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun n => ?_
    have hy : Measurable fun ω => (gridNet d W).ysol (Ht := Fin (R.B + 1)) ω 1 i :=
      ((measurable_pi_apply i).comp (hz 1)).sub
        ((measurable_of_countable fun h : Fin (R.B + 1) => (hgt h : ℤ)).comp
          ((measurable_pi_apply i).comp (heta 1)))
    exact measurable_letter_at hy i ((n : ℤ) + 1)
  have hH : Measurable fun ω => (gridNet d W).restHeights (Ht := Fin (R.B + 1)) ω 1 :=
    Measurable.of_eval fun i => Measurable.of_eval fun n =>
      measurable_state_at (((measurable_pi_apply i).comp (hz 1)).add_const (n : ℤ)) i
  have : IsProbabilityMeasure ((gridNet d W).stat (nuK R W)) :=
    (Measure.isProbabilityMeasure_map_iff (heta 1).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (dirStack (gridNet d W)) := by unfold dirStack; infer_instance
  have : ∀ x : W → Fin (R.B + 1), IsProbabilityMeasure (heightStack R x) := fun x => by
    have : ∀ i : W, IsProbabilityMeasure (chainLaw R (x i)) := fun i => by
      unfold chainLaw; infer_instance
    unfold heightStack; infer_instance
  have key : ∀ (i : W) (y : Heights R W),
      ∑ x, statVec R W x * ends (x, Pi.single i 1) y = statVec R W y := by
    intro i y
    set g := fun ω => ((gridNet d W).restDirs (Ht := Fin (R.B + 1)) ω 1,
      (gridNet d W).restHeights ω 1) with hg
    have hgm : Measurable g := hD.prodMk hH
    set T : Heights R W → Set ((W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1))) :=
      fun x => ⋃ k, {p | fwd k ((x, Pi.single i 1) : State R W) p.1 p.2 = (y, 0)} with hT
    have hTm : ∀ x, MeasurableSet (T x) := fun x =>
      MeasurableSet.iUnion fun k => measurable_reading k _ (measurableSet_singleton _)
    -- given the terminal heights `x`, the unread letters and heights are fresh
    have hjoint : ∀ x, (gridNet d W).lawF (nuK R W) ({ω | (gridNet d W).eta ω 1 = x} ∩ g ⁻¹' T x)
        = (gridNet d W).stat (nuK R W) {x}
          * ((dirStack (gridNet d W)).prod (heightStack R x)) (T x) := by
      intro x
      have := (dirStack (gridNet d W)).smul_finite
        (measure_ne_top ((gridNet d W).stat (nuK R W)) {x})
      have h : (((gridNet d W).stat (nuK R W) {x}) • dirStack (gridNet d W)).prod (heightStack R x)
          = (((gridNet d W).lawF (nuK R W)).restrict {ω | (gridNet d W).eta ω 1 = x}).map g := by
        refine Measure.prod_eq fun D H hD' hH' => ?_
        rw [Measure.map_apply hgm (hD'.prod hH'), Measure.restrict_apply (hgm (hD'.prod hH')),
          Measure.smul_apply, smul_eq_mul, mul_assoc,
          ← h4b R W (fun _ => Fin d × Bool) (gridNet d W) htr 1 x D H hD' hH']
        congr 1
        ext ω
        simp only [hg, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
        tauto
      rw [Measure.prod_smul_left] at h
      have h' := congrArg (fun m => m (T x)) h
      simp only [Measure.smul_apply, smul_eq_mul] at h'
      rw [h', Measure.map_apply hgm (hTm x), Measure.restrict_apply (hgm (hTm x)), Set.inter_comm]
    have hae : {ω | (gridNet d W).eta ω (1 + Pi.single i 1) = y}
        =ᵐ[(gridNet d W).lawF (nuK R W)]
          ⋃ x, ({ω | (gridNet d W).eta ω 1 = x} ∩ g ⁻¹' T x) := by
      filter_upwards [h5.2 R d W] with ω hω
      obtain ⟨k0, hk0⟩ := hω 1 i
      refine propext ?_
      change (gridNet d W).eta ω (1 + Pi.single i 1) = y ↔
        ω ∈ ⋃ x, ({ω | (gridNet d W).eta ω 1 = x} ∩ g ⁻¹' T x)
      have hm : (ω ∈ ⋃ x, ({ω | (gridNet d W).eta ω 1 = x} ∩ g ⁻¹' T x))
          ↔ g ω ∈ T ((gridNet d W).eta ω 1) := by
        simp [Set.mem_iUnion]
      rw [hm]
      simp only [hT, hg, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨k0, h ▸ hk0⟩
      · rintro ⟨k, hk⟩
        have h1 := fwd_stable rfl k0 _ (le_max_left k0 k) _ _ _ hk0
        have h2 := fwd_stable rfl k _ (le_max_right k0 k) _ _ _ hk
        exact congrArg Prod.fst (h1.symm.trans h2)
    have hsrc : (gridNet d W).stat (nuK R W) {y}
        = (gridNet d W).lawF (nuK R W) {ω | (gridNet d W).eta ω (1 + Pi.single i 1) = y} := by
      rw [← hfree hstat htr (1 + Pi.single i 1),
        Measure.map_apply (heta _) (measurableSet_singleton _)]
      rfl
    have hmain : (gridNet d W).stat (nuK R W) {y}
        = ∑ x, (gridNet d W).stat (nuK R W) {x}
            * ((dirStack (gridNet d W)).prod (heightStack R x)) (T x) := by
      rw [hsrc, measure_congr hae, measure_iUnion, tsum_fintype]
      · exact Finset.sum_congr rfl fun x _ => hjoint x
      · intro x x' hxx
        exact Set.disjoint_left.2 fun ω h h' => hxx (h.1.symm.trans h'.1)
      · exact fun x => (heta 1 (measurableSet_singleton x)).inter (hgm (hTm x))
    have hends : ∀ x, (((dirStack (gridNet d W)).prod (heightStack R x)) (T x)).toReal
        = ends (x, Pi.single i 1) y := by
      intro x
      have hmono : Monotone fun k => {p : (W → ℕ → Fin d × Bool) × (W → ℕ → Fin (R.B + 1)) |
          fwd k ((x, Pi.single i 1) : State R W) p.1 p.2 = (y, 0)} :=
        fun k l hkl p hp => fwd_stable rfl k l hkl _ _ _ hp
      simp only [hT]
      rw [hmono.measure_iUnion, ENNReal.toReal_iSup]
      · exact iSup_congr fun k => congrArg _ (h5.1 R d W k (x, Pi.single i 1) (y, 0))
      · intro k
        rw [h5.1 R d W k (x, Pi.single i 1) (y, 0)]
        exact PMF.apply_ne_top _ _
    unfold statVec
    rw [hmain, ENNReal.toReal_sum fun x _ =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun x _ => by rw [ENNReal.toReal_mul, hends x]
  have hsum : ∑ x, statVec R W x = 1 := by
    unfold statVec
    rw [← ENNReal.toReal_sum fun x _ => measure_ne_top _ _, sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  refine ⟨key, fun x => ENNReal.toReal_nonneg, hsum, funext fun y => ?_⟩
  unfold StoredChips.driven
  rw [Finset.sum_congr rfl fun i _ => key i y, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 (Finset.card_pos.2 hW).ne'

#print axioms P5b_holds

end HeightStacks
