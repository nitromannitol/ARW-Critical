/-
The law of the coarse field (l.162-167). Fourth part: one step of the search, and the boxes
which are never processed.
-/
import LongRange.Seed.BoxOrderState

open MeasureTheory ArwMonotonicity ArwDensity Filter
open scoped ENNReal Topology

namespace ArwLongrange.StageB.BoxOrder

variable {d : ℕ} {k : ℕ} {α c : ℝ}

/-- What the search observes at box `j`. -/
noncomputable def seenBox (d k : ℕ) (α c : ℝ) (j : Site d) (ζ : Source d) : Bool × (ℕ → Site d) :=
  obsBox d k α c j (boxEntrance d k α c ζ j) ζ

lemma meas_seen (j : Site d) : Measurable (seenBox d k α c j) := by
  have h : Measurable fun p : Source d × Site d => obsBox d k α c j p.2 p.1 :=
    measurable_from_prod_countable_left fun e => meas_obsBox j e
  exact h.comp (measurable_id.prodMk (meas_entrance j))

lemma same_symm {j : Site d} {ζ ζ' : Source d} (h : SameBox d k α j ζ ζ') : SameBox d k α j ζ' ζ :=
  ⟨fun x hx => ⟨(h.1 x hx).1.symm, (h.1 x hx).2.1.symm, (h.1 x hx).2.2.symm⟩, h.2.symm⟩

/-- A function which is `H` on `B`, where on `B` neither is changed by the boxes of `T`. -/
lemma indicator_off (T : Set (Site d)) (B : Set (Source d)) (H : Source d → ℝ≥0∞)
    (h : ∀ ζ ζ', (∀ j, j ∉ T → SameBox d k α j ζ ζ') → ζ ∈ B → ζ' ∈ B ∧ H ζ' = H ζ) :
    ∀ ζ ζ', (∀ j, j ∉ T → SameBox d k α j ζ ζ') → B.indicator H ζ = B.indicator H ζ' := by
  intro ζ ζ' hs
  by_cases hζ : ζ ∈ B
  · obtain ⟨h1, h2⟩ := h ζ ζ' hs hζ
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem h1, h2]
  · have hζ' : ζ' ∉ B := fun h' => hζ (h ζ' ζ (fun j hj => same_symm (hs j hj)) h').1
    rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ']

/-- What is seen at a box whose entrance the queue at time `n` fixes, away from the boxes of `T`. -/
lemma seen_off (n : ℕ) (j : Site d) (ζ ζ' : Source d) (h : SameBox d k α j ζ ζ')
    (hq : boxQueue d k α c ζ' n = boxQueue d k α c ζ n) (hj : j ∈ popped d k α c ζ n) :
    seenBox d k α c j ζ' = seenBox d k α c j ζ := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((good ζ n).done j hj)
  have h1 := BoxLegal.boxEntrance_eq d k α c ζ hv
  have h2 := BoxLegal.boxEntrance_eq d k α c ζ' (by rw [hq]; exact hv)
  unfold seenBox
  rw [h1, h2]
  exact (obsBox_same j v ((good ζ n).cent j v hv) ζ ζ' h).symm

section
variable (lam r : ℝ) (hlam : 0 < lam) (hr : r ∈ Set.Icc (0 : ℝ) 1)
  [IsProbabilityMeasure (stepLaw d α)]
  (f : Site d → Bool × (ℕ → Site d) → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (m : Site d → ℝ≥0∞)
  (hm : ∀ j, ∀ e ∈ central d (boxSide d k α),
    ∫⁻ ζ, f j (obsBox d k α c j e ζ) ∂sourceLaw d lam α r = m j)

include hlam hr hf hm

/-- One step of the search: the trial of the head is integrated out. -/
lemma step_int (F : Finset (Site d)) (n : ℕ) :
    ∫⁻ ζ, (∏ j ∈ F, if j ∈ popped d k α c ζ (n + 1) then f j (seenBox d k α c j ζ) else m j)
        ∂sourceLaw d lam α r
      = ∫⁻ ζ, (∏ j ∈ F, if j ∈ popped d k α c ζ n then f j (seenBox d k α c j ζ) else m j)
        ∂sourceLaw d lam α r := by
  classical
  set μ := sourceLaw d lam α r with hμ
  set key : Finset (Site d) × BoxQueue d → Finset (Site d) × Option (Site d) × Site d :=
    fun s => (s.1, s.2.2.head?, (s.2.1 (s.2.2.head?.getD 0)).getD 0) with hkey
  set K : Source d → Finset (Site d) × Option (Site d) × Site d :=
    fun ζ => key (state d k α c n ζ) with hK
  have hKm : ∀ κ, MeasurableSet (K ⁻¹' {κ}) := fun κ => fib_of_state n key κ
  have split : ∀ g : Source d → ℝ≥0∞, ∫⁻ ζ, g ζ ∂μ = ∑' κ, ∫⁻ ζ in K ⁻¹' {κ}, g ζ ∂μ := by
    intro g
    rw [← lintegral_iUnion hKm (fun a b h => Disjoint.preimage K (by simpa using h)),
      show (⋃ κ, K ⁻¹' {κ}) = Set.univ from Set.eq_univ_of_forall fun ζ =>
        Set.mem_iUnion.2 ⟨K ζ, rfl⟩, Measure.restrict_univ]
  rw [split, split (fun ζ => ∏ j ∈ F, if j ∈ popped d k α c ζ n then
    f j (seenBox d k α c j ζ) else m j)]
  refine tsum_congr fun κ => ?_
  obtain ⟨S, o, v⟩ := κ
  have hB : ∀ ζ ∈ K ⁻¹' {(S, o, v)}, popped d k α c ζ n = S ∧ (boxQueue d k α c ζ n).2.head? = o ∧
      ((boxQueue d k α c ζ n).1 ((boxQueue d k α c ζ n).2.head?.getD 0)).getD 0 = v := by
    intro ζ hζ
    simpa [hK, hkey, state, Prod.ext_iff] using hζ
  by_cases hh : ∃ h ∈ F, o = some h
  swap
  · refine setLIntegral_congr_fun (hKm _) fun ζ hζ => Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨h1, h2, -⟩ := hB ζ hζ
    have hjo : j ∉ o.toFinset := by
      rw [Option.mem_toFinset]
      exact fun h => hh ⟨j, hj, h⟩
    simp only [popped, h2, h1, Finset.mem_union, hjo, or_false]
  obtain ⟨h, hhF, rfl⟩ := hh
  rcases (K ⁻¹' {(S, some h, v)}).eq_empty_or_nonempty with he | ⟨ζ₀, hζ₀⟩
  · rw [he]
    simp
  have facts : ∀ ζ ∈ K ⁻¹' {(S, some h, v)}, h ∉ popped d k α c ζ n ∧
      (boxQueue d k α c ζ n).1 h = some v ∧ v ∈ central d (boxSide d k α) := by
    intro ζ hζ
    obtain ⟨-, h2, h3⟩ := hB ζ hζ
    have hq := (good (k := k) (α := α) (c := c) ζ n).queued h (List.mem_of_head? h2)
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hq.1
    rw [h2, Option.getD_some, hu, Option.getD_some] at h3
    exact ⟨hq.2, h3 ▸ hu, h3 ▸ (good ζ n).cent h u hu⟩
  have hhS : h ∉ S := (hB ζ₀ hζ₀).1 ▸ (facts ζ₀ hζ₀).1
  have hv := (facts ζ₀ hζ₀).2.2
  set R : Source d → ℝ≥0∞ := fun ζ => ∏ j ∈ F.erase h,
    if j ∈ popped d k α c ζ n then f j (seenBox d k α c j ζ) else m j with hR
  have hRm : Measurable R := Finset.measurable_prod _ fun j _ =>
    Measurable.ite (meas_popped j n) ((hf j).comp (meas_seen j)) measurable_const
  have e0 : ∫⁻ ζ in K ⁻¹' {(S, some h, v)},
      (∏ j ∈ F, if j ∈ popped d k α c ζ n then f j (seenBox d k α c j ζ) else m j) ∂μ
      = ∫⁻ ζ, (K ⁻¹' {(S, some h, v)}).indicator R ζ * m h ∂μ := by
    rw [← lintegral_indicator (hKm _)]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ K ⁻¹' {(S, some h, v)}
    · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, ← Finset.prod_erase_mul F _ hhF,
        ite_eq_right (facts ζ hζ).1]
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, zero_mul]
  have e1 : ∫⁻ ζ in K ⁻¹' {(S, some h, v)},
      (∏ j ∈ F, if j ∈ popped d k α c ζ (n + 1) then f j (seenBox d k α c j ζ) else m j) ∂μ
      = ∫⁻ ζ, (K ⁻¹' {(S, some h, v)}).indicator R ζ * f h (obsBox d k α c h v ζ) ∂μ := by
    rw [← lintegral_indicator (hKm _)]
    refine lintegral_congr fun ζ => ?_
    by_cases hζ : ζ ∈ K ⁻¹' {(S, some h, v)}
    swap
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, zero_mul]
    obtain ⟨-, h2, -⟩ := hB ζ hζ
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, ← Finset.prod_erase_mul F _ hhF]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp only [popped, h2, Option.toFinset_some, Finset.mem_union, Finset.mem_singleton,
        (Finset.mem_erase.1 hj).1, or_false]
    · have hp : h ∈ popped d k α c ζ (n + 1) := by simp [popped, h2]
      rw [ite_eq_left hp, seenBox, BoxLegal.boxEntrance_eq d k α c ζ (facts ζ hζ).2.1]
  have off : ∀ ζ ζ', (∀ j, j ∉ ({h} : Set (Site d)) → SameBox d k α j ζ ζ') →
      (K ⁻¹' {(S, some h, v)}).indicator R ζ = (K ⁻¹' {(S, some h, v)}).indicator R ζ' := by
    refine indicator_off _ _ _ fun ζ ζ' hs hζ => ?_
    have hsame : ∀ j ∈ popped d k α c ζ n, SameBox d k α j ζ ζ' :=
      fun j hj => hs j fun e => (facts ζ hζ).1 (Set.mem_singleton_iff.1 e ▸ hj)
    obtain ⟨hp, hq⟩ := queue_same ζ ζ' n hsame
    have hst : state d k α c n ζ' = state d k α c n ζ := by simp only [state, hp, hq]
    refine ⟨by simpa only [Set.mem_preimage, hK, hst] using hζ, ?_⟩
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hp]
    split_ifs with hj
    · rw [seen_off n j ζ ζ' (hsame j hj) hq hj]
    · rfl
  rw [e1, e0, indep lam r hlam hr {h} _ (fun ζ => f h (obsBox d k α c h v ζ))
    (hRm.indicator (hKm _)) ((hf h).comp (meas_obsBox h v)) off
    (fun ζ ζ' hs => by rw [obsBox_same h v hv ζ ζ' (hs h rfl)]),
    hm h v hv, lintegral_mul_const _ (hRm.indicator (hKm _))]

/-- Boxes which are not processed are integrated out together. -/
lemma prod_int (T : Finset (Site d)) :
    ∫⁻ ζ, (∏ j ∈ T, f j (obsBox d k α c j 0 ζ)) ∂sourceLaw d lam α r = ∏ j ∈ T, m j := by
  classical
  have := prob_source (α := α) lam r hlam hr (d := d)
  induction T using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    have hG : Measurable fun ζ : Source d => ∏ j ∈ T, f j (obsBox d k α c j 0 ζ) :=
      Finset.measurable_prod _ fun j _ => (hf j).comp (meas_obsBox j 0)
    simp only [Finset.prod_insert ha]
    have h := indep (k := k) (α := α) lam r hlam hr {a}
      (fun ζ => ∏ j ∈ T, f j (obsBox d k α c j 0 ζ))
      (fun ζ => f a (obsBox d k α c a 0 ζ)) hG ((hf a).comp (meas_obsBox a 0))
      (fun ζ ζ' hs => Finset.prod_congr rfl fun j hj => by
        rw [obsBox_same j 0 (zero_cent _) ζ ζ' (hs j fun e => ha (Set.mem_singleton_iff.1 e ▸ hj))])
      (fun ζ ζ' hs => by rw [obsBox_same a 0 (zero_cent _) ζ ζ' (hs a rfl)])
    rw [ih, hm a 0 (zero_cent _)] at h
    rw [mul_comm (m a), ← h]
    exact lintegral_congr fun _ => mul_comm _ _

end

end ArwLongrange.StageB.BoxOrder
