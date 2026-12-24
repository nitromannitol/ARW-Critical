-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The slopes of a function on a finite set (l. 528–544): the set of slopes at one point is closed
and bounded, two such sets overlap in a set of measure zero, an added affine function moves them,
and they grow when the set of points shrinks.

-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem volume_slopes_inner (p : Rd d) (x : Site d) (i : Fin d) :
    inner ℝ p (toRd (x + unit i)) = inner ℝ p (toRd x) + p i ∧
      inner ℝ p (toRd (x - unit i)) = inner ℝ p (toRd x) - p i := by
  have h1 : toRd (x + unit i) = toRd x + EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [toRd, LatticeProb.unit, h]
  have h2 : toRd (x - unit i) = toRd x - EuclideanSpace.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [toRd, LatticeProb.unit, h]
  rw [h1, h2, inner_add_right, inner_sub_right, EuclideanSpace.inner_single_right]
  simp

private theorem volume_slopes_closed (u : Pt d → ℝ) (z : Pt d) (A : Finset (Pt d)) :
    IsClosed (slopeAt u z A) := by
  have hc : ∀ x : Site d, Continuous fun q : Rd d × ℝ => inner ℝ q.1 (toRd x) := fun x =>
    continuous_fst.inner continuous_const
  have e : slopeAt u z A
      = (⋂ z' ∈ clos A, ⋂ _ : z'.1 < z.1, {q | u z' ≤ inner ℝ q.1 (toRd z'.2) + q.2}) ∩
        ({q | inner ℝ q.1 (toRd z.2) + q.2 ≤ u z} ∩
          ⋂ z' ∈ clos A, ⋂ _ : z'.1 = z.1,
            {q | u z' - inner ℝ q.1 (toRd z'.2) ≤ u z - inner ℝ q.1 (toRd z.2)}) := by
    ext q
    simp [slopeAt]
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_biInter fun z' _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((hc z'.2).add continuous_snd)
  · exact isClosed_le ((hc z.2).add continuous_snd) continuous_const
  · exact isClosed_biInter fun z' _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.sub (hc z'.2)) (continuous_const.sub (hc z.2))

/-- A set over a box whose fibres are intervals of length `L` has finite volume. -/
private theorem volume_slopes_box (lo hi : Fin d → ℝ) (b : Rd d → ℝ) (hb : Continuous b)
    (L : ℝ) :
    volume {q : Rd d × ℝ | q.1 ∈ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc lo hi ∧
        q.2 ∈ Set.Icc (b q.1 - L) (b q.1)} ≠ ⊤ := by
  set B : Set (Rd d) := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.Icc lo hi with hB
  have hBm : MeasurableSet B :=
    (isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)).measurableSet
  have hS : MeasurableSet {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)} := by
    refine (measurable_fst hBm).inter ?_
    have h1 : IsClosed {q : Rd d × ℝ | b q.1 - L ≤ q.2} :=
      isClosed_le ((hb.comp continuous_fst).sub continuous_const) continuous_snd
    have h2 : IsClosed {q : Rd d × ℝ | q.2 ≤ b q.1} :=
      isClosed_le continuous_snd (hb.comp continuous_fst)
    exact (h1.inter h2).measurableSet
  have hsec : ∀ p : Rd d,
      volume (Prod.mk p ⁻¹' {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)})
        = B.indicator (fun _ => ENNReal.ofReal L) p := by
    intro p
    by_cases hp : p ∈ B
    · have e : Prod.mk p ⁻¹' {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)}
          = Set.Icc (b p - L) (b p) := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      rw [e, Set.indicator_of_mem hp, Real.volume_Icc, sub_sub_cancel]
    · have e : Prod.mk p ⁻¹' {q : Rd d × ℝ | q.1 ∈ B ∧ q.2 ∈ Set.Icc (b q.1 - L) (b q.1)}
          = ∅ := by
        ext t
        exact ⟨fun h => hp h.1, fun h => h.elim⟩
      rw [e, Set.indicator_of_notMem hp, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hS, lintegral_congr hsec,
    lintegral_indicator_const hBm, hB,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top)

/-- The parents of `z` bound the slopes at `z`. -/
private theorem volume_slopes_point (u : Pt d → ℝ) (A : Finset (Pt d)) (z : Pt d)
    (hz : z ∈ A) : volume (slopeAt u z A) ≠ ⊤ := by
  set c : Pt d := (z.1 - 1, z.2) with hc
  set pp : Fin d → Pt d := fun i => (z.1 - 1, z.2 + unit i) with hpp
  set pm : Fin d → Pt d := fun i => (z.1 - 1, z.2 - unit i) with hpm
  have hmem : ∀ w ∈ parents z, w ∈ clos A := fun w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, hw⟩)
  have hcm : c ∈ clos A := hmem _ (Finset.mem_insert_self _ _)
  have hppm : ∀ i, pp i ∈ clos A := fun i => hmem _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩))
  have hpmm : ∀ i, pm i ∈ clos A := fun i => hmem _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  have hb : Continuous fun p : Rd d => u z - inner ℝ p (toRd z.2) :=
    continuous_const.sub (continuous_id.inner continuous_const)
  have hsub : slopeAt u z A ⊆
      {q : Rd d × ℝ | q.1 ∈ (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
          Set.Icc (fun i => u (pp i) - u z) (fun i => u z - u (pm i)) ∧
        q.2 ∈ Set.Icc (u z - inner ℝ q.1 (toRd z.2) - (u z - u c))
          (u z - inner ℝ q.1 (toRd z.2))} := by
    rintro ⟨p, lam⟩ ⟨hbefore, hat, -⟩
    have hlt : z.1 - 1 < z.1 := by omega
    have hat' : inner ℝ p (toRd z.2) + lam ≤ u z := hat
    have h1 : ∀ i, u (pp i) ≤ inner ℝ p (toRd z.2) + p i + lam := by
      intro i
      have h := hbefore (pp i) (hppm i) hlt
      have e : inner ℝ p (toRd (pp i).2) = inner ℝ p (toRd z.2) + p i :=
        (volume_slopes_inner p z.2 i).1
      dsimp only at h
      linarith
    have h2 : ∀ i, u (pm i) ≤ inner ℝ p (toRd z.2) - p i + lam := by
      intro i
      have h := hbefore (pm i) (hpmm i) hlt
      have e : inner ℝ p (toRd (pm i).2) = inner ℝ p (toRd z.2) - p i :=
        (volume_slopes_inner p z.2 i).2
      dsimp only at h
      linarith
    have h3 : u c ≤ inner ℝ p (toRd z.2) + lam := hbefore c hcm hlt
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
    · dsimp only
      linarith [h1 i]
    · dsimp only
      linarith [h2 i]
    · dsimp only
      linarith
    · dsimp only
      linarith
  exact ne_top_of_le_ne_top
    (volume_slopes_box _ _ (fun p : Rd d => u z - inner ℝ p (toRd z.2)) hb _)
    (measure_mono hsub)

theorem volume_slopes_ne_top (u : Pt d → ℝ) (A : Finset (Pt d)) :
    (∀ z ∈ A, IsClosed (slopeAt u z A)) ∧ volume (slopes u A) ≠ ⊤ := by
  refine ⟨fun z _ => volume_slopes_closed u z A, ?_⟩
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le A _)
  exact ENNReal.sum_ne_top.2 fun z hz => volume_slopes_point u A z hz

/-- A level set of a nonzero linear form is a null set. -/
private theorem volume_slopes_hyperplane (L : Rd d × ℝ →ₗ[ℝ] ℝ) (c : ℝ) (q1 : Rd d × ℝ)
    (hq1 : L q1 ≠ 0) : volume {q : Rd d × ℝ | L q = c} = 0 := by
  have : (volume : Measure (Rd d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  by_cases h : ∃ q0, L q0 = c
  · obtain ⟨q0, h0⟩ := h
    have e : {q : Rd d × ℝ | L q = c}
        = (fun q => q + -q0) ⁻¹' (LinearMap.ker L : Set (Rd d × ℝ)) := by
      ext q
      simp [LinearMap.mem_ker, map_add, map_neg, add_neg_eq_zero, h0]
    rw [e, measure_preimage_add_right]
    refine Measure.addHaar_submodule volume _ fun htop => hq1 ?_
    have : q1 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    exact this
  · have e : {q : Rd d × ℝ | L q = c} = ∅ :=
      Set.eq_empty_of_forall_notMem fun q hq => h ⟨q, hq⟩
    rw [e, measure_empty]

private theorem volume_slopes_overlap_lt (u : Pt d → ℝ) (A : Finset (Pt d)) (z1 z2 : Pt d)
    (h1 : z1 ∈ A) (hlt : z1.1 < z2.1) :
    volume (slopeAt u z1 A ∩ slopeAt u z2 A) = 0 := by
  set L : Rd d × ℝ →ₗ[ℝ] ℝ := (innerₛₗ ℝ (toRd z1.2)).coprod LinearMap.id with hL
  have hLq : ∀ q : Rd d × ℝ, L q = inner ℝ q.1 (toRd z1.2) + q.2 := fun q => by
    rw [hL, LinearMap.coprod_apply, real_inner_comm]
    rfl
  refine measure_mono_null (fun q hq => ?_)
    (volume_slopes_hyperplane L (u z1) (0, 1) (by rw [hLq]; simp))
  have ha : inner ℝ q.1 (toRd z1.2) + q.2 ≤ u z1 := hq.1.2.1
  have hb : u z1 ≤ inner ℝ q.1 (toRd z1.2) + q.2 :=
    hq.2.1 z1 (Finset.mem_union_left _ h1) hlt
  change L q = u z1
  rw [hLq]
  exact le_antisymm ha hb

private theorem volume_slopes_overlap (u : Pt d → ℝ) (A : Finset (Pt d)) (z1 z2 : Pt d)
    (h1 : z1 ∈ A) (h2 : z2 ∈ A) (hne : z1 ≠ z2) :
    volume (slopeAt u z1 A ∩ slopeAt u z2 A) = 0 := by
  rcases lt_trichotomy z1.1 z2.1 with hlt | heq | hgt
  · exact volume_slopes_overlap_lt u A z1 z2 h1 hlt
  · have hx : z1.2 ≠ z2.2 := fun h => hne (Prod.ext heq h)
    set v : Rd d := toRd z1.2 - toRd z2.2 with hv
    have hv0 : v ≠ 0 := by
      intro h
      apply hx
      funext i
      have := congrArg (fun w : Rd d => w i) (sub_eq_zero.1 h)
      simpa [toRd] using this
    set L : Rd d × ℝ →ₗ[ℝ] ℝ := (innerₛₗ ℝ v).comp (LinearMap.fst ℝ (Rd d) ℝ) with hL
    have hLq : ∀ q : Rd d × ℝ, L q = inner ℝ q.1 (toRd z1.2) - inner ℝ q.1 (toRd z2.2) :=
      fun q => by
        rw [← inner_sub_right, ← hv, real_inner_comm]
        rfl
    have hnz : L (v, 0) ≠ 0 := by
      have e : L (v, 0) = inner ℝ v v := rfl
      rw [e]
      exact fun h => hv0 (inner_self_eq_zero.1 h)
    refine measure_mono_null (fun q hq => ?_)
      (volume_slopes_hyperplane L (u z1 - u z2) (v, 0) hnz)
    have ha : u z2 - inner ℝ q.1 (toRd z2.2) ≤ u z1 - inner ℝ q.1 (toRd z1.2) :=
      hq.1.2.2 z2 (Finset.mem_union_left _ h2) heq.symm
    have hb : u z1 - inner ℝ q.1 (toRd z1.2) ≤ u z2 - inner ℝ q.1 (toRd z2.2) :=
      hq.2.2.2 z1 (Finset.mem_union_left _ h1) heq
    change L q = u z1 - u z2
    rw [hLq]
    linarith
  · rw [Set.inter_comm]
    exact volume_slopes_overlap_lt u A z2 z1 h2 hgt

theorem volume_slopes_eq_sum (u : Pt d → ℝ) (A : Finset (Pt d)) :
    volume (slopes u A) = ∑ z ∈ A, volume (slopeAt u z A) := by
  unfold slopes
  refine measure_biUnion_finset₀ (fun z1 h1 z2 h2 hne => ?_)
    fun z _ => (volume_slopes_closed u z A).measurableSet.nullMeasurableSet
  exact volume_slopes_overlap u A z1 z2 (Finset.mem_coe.1 h1) (Finset.mem_coe.1 h2) hne

theorem slopeAt_add_affine (u : Pt d → ℝ) (q : Rd d) (c : ℝ) (z : Pt d) (A : Finset (Pt d)) :
    slopeAt (fun w => u w + (inner ℝ q (toRd w.2) + c)) z A = (· + (q, c)) '' slopeAt u z A := by
  ext r
  rw [Set.image_add_right]
  simp only [slopeAt, Set.mem_preimage, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg, inner_add_left, inner_neg_left]
  refine and_congr (forall₃_congr fun z' _ _ => ?_)
    (and_congr ?_ (forall₃_congr fun z' _ _ => ?_)) <;>
    constructor <;> intro h <;> linarith

theorem slopes_restrict (u : Pt d → ℝ) (A B : Finset (Pt d)) :
    (B ⊆ A → ∀ z ∈ B, slopeAt u z A ⊆ slopeAt u z B) ∧
      volume (slopes u (A ∪ B)) ≤ volume (slopes u A) + volume (slopes u B) := by
  have mono : ∀ (A B : Finset (Pt d)), B ⊆ A → ∀ z, slopeAt u z A ⊆ slopeAt u z B := by
    intro A B h z q hq
    have hc : clos B ⊆ clos A :=
      Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _ h)
    exact ⟨fun z' hz' => hq.1 z' (hc hz'), hq.2.1, fun z' hz' => hq.2.2 z' (hc hz')⟩
  refine ⟨fun h z _ => mono A B h z, ?_⟩
  have hsub : slopes u (A ∪ B) ⊆ slopes u A ∪ slopes u B := by
    intro q hq
    obtain ⟨z, hz, hq⟩ := Set.mem_iUnion₂.1 hq
    rcases Finset.mem_union.1 hz with h | h
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨z, h, mono _ _ Finset.subset_union_left z hq⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨z, h, mono _ _ Finset.subset_union_right z hq⟩)
  exact (measure_mono hsub).trans (measure_union_le _ _)

end DirectedSandpile
