import ArwPoint.CapIndep
import ArwStacks.Restriction
import StoredChipsShape.Defs
import StoredChipsThreshold.ChainPastFixed
import StoredChipsThreshold.StageHeightsIndependent

/-!
Splitting one coordinate off the laws of the heights and of the directions. The heights are
integrated over the sequence at one site (`heightLaw_split`); on an event that reads the heights at
`o` up to the time `A` and fixes the one at `A`, the next height at `o` has the law `K`
(`heightLaw_next`); and the first unused direction at a site is uniform and independent of
everything that reads the used ones only (`lintegral_unused`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule)
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d : ℕ}

/-! ### The heights at one site -/

theorem heightLaw_split (R : Rule) (x0 : Site d → Fin (R.B + 1)) (o : Site d) {S : Set (HtSt R d)}
    (hS : MeasurableSet S) : heightLaw R d x0 S
      = ∫⁻ b, chainLaw R (x0 o) {s | Function.update b o s ∈ S} ∂heightLaw R d x0 := by
  have hm : Measurable fun p : HtSt R d × (ℕ → Fin (R.B + 1)) => Function.update p.1 o p.2 :=
    measurable_update'
  have h : ((heightLaw R d x0).prod (chainLaw R (x0 o))).map
      (fun p => Function.update p.1 o p.2) = heightLaw R d x0 :=
    ArwPoint.map_update_infinitePi (fun x => chainLaw R (x0 x)) o
  have h1 := DFunLike.congr_fun h S
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)] at h1
  exact h1.symm

/-- If an event reads the heights at `o` only up to the time `A`, and has the height `k` there, then
the next height at `o` has the law `K(k, ·)` on it. -/
theorem heightLaw_next (R : Rule) (x0 : Site d → Fin (R.B + 1)) (o : Site d) (A : ℕ)
    (k j : Fin (R.B + 1)) {S : Set (HtSt R d)} (hS : MeasurableSet S)
    (hread : ∀ b b' : HtSt R d, (∀ x, x ≠ o → b' x = b x) → (∀ n ≤ A, b' o n = b o n) →
      b ∈ S → b' ∈ S)
    (hk : ∀ b ∈ S, b o A = k) :
    heightLaw R d x0 {b | b ∈ S ∧ b o (A + 1) = j} = heightLaw R d x0 S * R.K k j := by
  have hT : MeasurableSet {b : HtSt R d | b ∈ S ∧ b o (A + 1) = j} := by
    have h1 := (measurable_pi_apply (X := fun _ : Site d => ℕ → Fin (R.B + 1)) o)
      (measurableSet_at (A + 1) j)
    have h2 := hS.inter h1
    exact h2
  rw [heightLaw_split R x0 o hT, heightLaw_split R x0 o hS,
    ← lintegral_mul_const' _ _ (PMF.apply_ne_top (R.K k) j)]
  refine lintegral_congr fun b => ?_
  have hG : ReadsUpTo A {s | Function.update b o s ∈ S} := by
    intro s s' h hs
    refine hread (Function.update b o s) (Function.update b o s') (fun x hx => ?_)
      (fun n hn => ?_) hs
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
    · rw [Function.update_self, Function.update_self]
      exact (h n hn).symm
  have hk' : ∀ s ∈ {s | Function.update b o s ∈ S}, s A = k := by
    intro s hs
    have h1 := hk _ hs
    rwa [Function.update_self] at h1
  rw [← chainLaw_past_step R (x0 o) k j A hG hk']
  refine congrArg _ (Set.ext fun s => ?_)
  change (Function.update b o s ∈ S ∧ Function.update b o s o (A + 1) = j)
    ↔ Function.update b o s ∈ S ∧ s (A + 1) = j
  rw [Function.update_self]

/-! ### The first unused direction -/

theorem dirLaw_entry [NeZero d] (a : Site d) (D : Set (Fin d × Bool)) :
    dirLaw d {e | e a 0 ∈ D} = (PMF.uniformOfFintype (Fin d × Bool)).toMeasure D := by
  have h := (measurePreserving_eval_infinitePi
      (fun _ : ℕ => (PMF.uniformOfFintype (Fin d × Bool)).toMeasure) 0).comp
    (measurePreserving_eval_infinitePi (fun _ : Site d => Measure.infinitePi fun _ : ℕ =>
      (PMF.uniformOfFintype (Fin d × Bool)).toMeasure) a)
  exact h.measure_preimage (MeasurableSet.of_discrete (s := D)).nullMeasurableSet

/-- A function that reads at every site `x` only the first `u x` directions is independent of the
next direction at `a`. -/
theorem lintegral_unused [NeZero d] (u : Site d → ℕ) (a : Site d) (D : Set (Fin d × Bool))
    {g : DirSt d → ℝ≥0∞} (hg : Measurable g) (hr : ∀ e, g (usedDirs e u) = g e) :
    ∫⁻ e, Set.indicator {e : DirSt d | e a (u a) ∈ D} g e ∂dirLaw d
      = (PMF.uniformOfFintype (Fin d × Bool)).toMeasure D * ∫⁻ e, g e ∂dirLaw d := by
  have hp : IsProbabilityMeasure (dirLaw d) := by unfold dirLaw; infer_instance
  have hE : MeasurableSet {e : DirSt d | e a 0 ∈ D} := by
    have h1 : Measurable fun e : DirSt d => e a 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply a)
    have h2 := h1 (MeasurableSet.of_discrete (s := D))
    exact h2
  have hI : Measurable (Set.indicator {e : DirSt d | e a 0 ∈ D} (1 : DirSt d → ℝ≥0∞)) :=
    measurable_one.indicator hE
  have hpair : Measurable fun e : DirSt d => (usedDirs e u, after e u) :=
    (measurable_usedDirs u).prodMk (measurable_after u)
  have hG : Measurable fun p : DirSt d × DirSt d =>
      g p.1 * Set.indicator {e : DirSt d | e a 0 ∈ D} (1 : DirSt d → ℝ≥0∞) p.2 :=
    (hg.comp measurable_fst).mul (hI.comp measurable_snd)
  have h1 : ∀ e : DirSt d, Set.indicator {e : DirSt d | e a (u a) ∈ D} g e
      = g (usedDirs e u)
        * Set.indicator {e : DirSt d | e a 0 ∈ D} (1 : DirSt d → ℝ≥0∞) (after e u) := by
    intro e
    rw [hr e]
    by_cases h : e a (u a) ∈ D
    · have h' : after e u ∈ {e : DirSt d | e a 0 ∈ D} := h
      have h'' : e ∈ {e : DirSt d | e a (u a) ∈ D} := h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h'', Pi.one_apply, mul_one]
    · have h' : after e u ∉ {e : DirSt d | e a 0 ∈ D} := h
      have h'' : e ∉ {e : DirSt d | e a (u a) ∈ D} := h
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h'', mul_zero]
  have h2 := lintegral_map (μ := dirLaw d) hG hpair
  rw [directionsCut_holds d u, lintegral_prod_mul hg.aemeasurable hI.aemeasurable,
    lintegral_map hg (measurable_usedDirs u), lintegral_indicator_one hE, dirLaw_entry] at h2
  refine (lintegral_congr h1).trans (h2.symm.trans ?_)
  rw [lintegral_congr hr, mul_comm]

/-- A direction leads from `a` to its neighbour `o`. -/
theorem dir_prob [NeZero d] {a o : Site d} (h : ∃ p, nbr a p = o) :
    ((d * 2 : ℕ) : ℝ≥0∞)⁻¹
      ≤ (PMF.uniformOfFintype (Fin d × Bool)).toMeasure {p | nbr a p = o} := by
  obtain ⟨p, hp⟩ := h
  have h1 : (PMF.uniformOfFintype (Fin d × Bool)).toMeasure {p} = ((d * 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), PMF.uniformOfFintype_apply,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [← h1]
  exact measure_mono (Set.singleton_subset_iff.2 hp)

end HeightStacks.Shape
