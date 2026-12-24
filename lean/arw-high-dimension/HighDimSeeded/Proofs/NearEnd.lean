/-
`NearEndStmt`: few endpoints of one tree meet another vertex of their consulted subtree. Below
an ancestor `u` at depth `h` there are boundedly many pairs; for each the step into the endpoint
is independent of `u` and of the other steps, so the two positions agree with probability at most
`1 / (2d)`. The number of `u` is bounded by the descendant bound at the root.
-/
import HighDimSeeded.UpperTrialsRoot
import HighDimSeeded.Proofs.Far
import HighDimSeeded.Proofs.InitLaw

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace NearEndProof

open FarProof

variable {d : ℕ}

/-- No site has probability more than `1 / (2d)` for one step. -/
lemma step_le (hd : 0 < d) (y : Site d) : stepLaw d {y} ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  by_cases hy : y ∈ Set.range (nbr (0 : Site d))
  · obtain ⟨e, rfl⟩ := hy
    exact (Init.stepLaw_nbr hd e).le
  · have h : stepLaw d {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 (show y ∈ (Set.range (nbr (0 : Site d)))ᶜ
        from hy)) (Init.stepLaw_compl hd)
    rw [h]
    exact zero_le

/-- If the other steps determine the step `i₀`, the probability is at most `1 / (2d)`. -/
lemma pi_det_le (hd : 0 < d) {ℓ : ℕ} (i₀ : Fin ℓ) (T : Set (Fin ℓ → Site d))
    (hT : ∀ s s' : Fin ℓ → Site d, (∀ i, i ≠ i₀ → s i = s' i) → s ∈ T → s' ∈ T → s i₀ = s' i₀) :
    (Measure.pi fun _ : Fin ℓ => stepLaw d) T ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set c : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hc
  have hTm : MeasurableSet T := (Set.to_countable _).measurableSet
  set f : (Fin ℓ → Site d) → ℝ≥0∞ := T.indicator 1 with hf
  have hfm : Measurable f := measurable_one.indicator hTm
  have hsec : ∀ x : Fin ℓ → Site d,
      (∫⁻ y, f (Function.update x i₀ y) ∂stepLaw d) ≤ c := by
    intro x
    set A : Set (Site d) := {y | Function.update x i₀ y ∈ T} with hA
    have hAm : MeasurableSet A := (Set.to_countable _).measurableSet
    have h1 : (fun y => f (Function.update x i₀ y)) = A.indicator 1 := by
      funext y
      rfl
    have hsub : A.Subsingleton := by
      intro y hy z hz
      have := hT _ _ (fun i hi => by
        rw [Function.update_of_ne hi, Function.update_of_ne hi]) hy hz
      simpa using this
    rw [h1, lintegral_indicator_one hAm]
    rcases hsub.eq_empty_or_singleton with h | ⟨y, h⟩
    · rw [h, measure_empty]
      exact zero_le
    · rw [h]
      exact step_le hd y
  have x₀ : Fin ℓ → Site d := fun _ => 0
  have h1 : (Measure.pi fun _ : Fin ℓ => stepLaw d) T
      = ∫⁻ y, f y ∂Measure.pi fun _ : Fin ℓ => stepLaw d := (lintegral_indicator_one hTm).symm
  rw [h1, lintegral_eq_lmarginal_univ x₀,
    lmarginal_erase' _ hfm (Finset.mem_univ i₀)]
  refine le_trans (lmarginal_mono (g := fun _ => c) hsec x₀) ?_
  unfold lmarginal
  rw [lintegral_const, measure_univ, mul_one]

/-- The vertices on the path of length `m` up from `v`, without its upper end. -/
def path (v m : ℕ) : Finset ℕ := (Finset.range m).image fun t => parent^[t] v

/-- Below a common ancestor `u`, two different vertices are at the same position with
probability at most `1 / (2d)`, whatever happened up to the generation of `u`. -/
lemma meet_le (hF : FreshStepStmt) (hd : 0 < d) (lam r : ℝ) (h m g u z v : ℕ) (hu : gen u = g)
    (hz : gen z = g + h) (hv : gen v = g + m) (hzu : parent^[h] z = u) (hvu : parent^[m] v = u)
    (hm : m ≤ h) (hh : 1 ≤ h) (hne : v ≠ z) :
    marksLaw d lam r 1 {ω | Alive false h ω u ∧ pos ω v = pos ω z}
      ≤ marksLaw d lam r 1 {ω | Alive false h ω u} * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  set F : Finset ℕ := path z h ∪ path v m with hFdef
  set ℓ := F.card with hℓ
  set e : F ≃ Fin ℓ := F.equivFin with he
  set f : Fin ℓ → ℕ := fun i => (e.symm i).val with hf
  have hfinj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hfg : ∀ i, g < gen (f i) := by
    intro i
    have hi : f i ∈ F := (e.symm i).property
    rcases Finset.mem_union.1 hi with h1 | h1
    · obtain ⟨t, ht, e1⟩ := Finset.mem_image.1 h1
      rw [Finset.mem_range] at ht
      rw [← e1, gen_iterate]
      omega
    · obtain ⟨t, ht, e1⟩ := Finset.mem_image.1 h1
      rw [Finset.mem_range] at ht
      rw [← e1, gen_iterate]
      omega
  set S : (Fin ℓ → Site d) → ℕ → Site d :=
    fun s k => if hk : k ∈ F then s (e ⟨k, hk⟩) else 0 with hS
  have hvF : ∀ t ∈ Finset.range m, parent^[t] v ∈ F := fun t ht =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, ht, rfl⟩)
  have hzF : ∀ t ∈ Finset.range h, parent^[t] z ∈ F := fun t ht =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, ht, rfl⟩)
  have hz0 : z ∈ F := hzF 0 (Finset.mem_range.2 (by omega))
  set T : Set (Fin ℓ → Site d) :=
    {s | (∑ t ∈ Finset.range m, S s (parent^[t] v))
      = ∑ t ∈ Finset.range h, S s (parent^[t] z)} with hTdef
  have hposv : ∀ ω : Marks d, pos ω v = pos ω u + ∑ t ∈ Finset.range m, (ω (parent^[t] v)).1 := by
    intro ω
    rw [← hvu]
    exact pos_sum ω v m (by omega)
  have hposz : ∀ ω : Marks d, pos ω z = pos ω u + ∑ t ∈ Finset.range h, (ω (parent^[t] z)).1 := by
    intro ω
    rw [← hzu]
    exact pos_sum ω z h (by omega)
  have hSω : ∀ (ω : Marks d) (k : ℕ), k ∈ F → S (fun i => (ω (f i)).1) k = (ω k).1 := by
    intro ω k hk
    simp only [hS, hf, dite_eq_left hk, Equiv.symm_apply_apply]
  have hset : {ω : Marks d | Alive false h ω u ∧ pos ω v = pos ω z}
      = {ω | Alive false h ω u} ∩ {ω | (fun i => (ω (f i)).1) ∈ T} := by
    ext ω
    have h1 : (∑ t ∈ Finset.range m, S (fun i => (ω (f i)).1) (parent^[t] v))
        = ∑ t ∈ Finset.range m, (ω (parent^[t] v)).1 :=
      Finset.sum_congr rfl fun t ht => hSω ω _ (hvF t ht)
    have h2 : (∑ t ∈ Finset.range h, S (fun i => (ω (f i)).1) (parent^[t] z))
        = ∑ t ∈ Finset.range h, (ω (parent^[t] z)).1 :=
      Finset.sum_congr rfl fun t ht => hSω ω _ (hzF t ht)
    show (_ ∧ _) ↔ (_ ∧ (_ = _))
    rw [h1, h2, hposv, hposz]
    exact and_congr_right fun _ => add_right_inj _
  have hAc : ∀ ω ω' : Marks d, (∀ k, gen k ≤ g → ω k = ω' k) →
      (ω ∈ {ω : Marks d | Alive false h ω u} ↔ ω' ∈ {ω : Marks d | Alive false h ω u}) := by
    intro ω ω' H
    have : data false (h : ℕ∞) ω u = data false (h : ℕ∞) ω' u :=
      data_congr _ _ u fun j hj => H j (hu ▸ gen_mono hj)
    simp only [Set.mem_ofPred_eq, Alive, this]
  have hAm : MeasurableSet {ω : Marks d | Alive false h ω u} :=
    measurableSet_of_congr1 (n := g) fun ω ω' H hω => (hAc ω ω' H).1 hω
  rw [hset, hF d hd lam r 1 g ℓ f hfinj hfg _ hAm hAc T]
  refine mul_le_mul_right (pi_det_le hd (e ⟨z, hz0⟩) T fun s s' hss hs hs' => ?_) _
  have hSS : ∀ k, k ≠ z → S s k = S s' k := by
    intro k hk
    simp only [hS]
    split_ifs with hkF
    · refine hss _ fun H => hk ?_
      exact congrArg Subtype.val (e.injective H)
    · rfl
  have hv' : ∀ t ∈ Finset.range m, parent^[t] v ≠ z := by
    intro t ht H
    rw [Finset.mem_range] at ht
    have hg := congrArg gen H
    rw [gen_iterate] at hg
    have ht0 : t = 0 := by omega
    rw [ht0] at H
    exact hne H
  have hz' : ∀ t, t + 1 < h → parent^[t + 1] z ≠ z := by
    intro t ht H
    have hg := congrArg gen H
    rw [gen_iterate] at hg
    omega
  obtain ⟨n, hn⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have h1 : (∑ t ∈ Finset.range m, S s (parent^[t] v))
      = ∑ t ∈ Finset.range m, S s' (parent^[t] v) :=
    Finset.sum_congr rfl fun t ht => hSS _ (hv' t ht)
  have h2 : (∑ t ∈ Finset.range n, S s (parent^[t + 1] z))
      = ∑ t ∈ Finset.range n, S s' (parent^[t + 1] z) := by
    refine Finset.sum_congr rfl fun t ht => hSS _ (hz' t ?_)
    rw [Finset.mem_range] at ht
    omega
  have e1 : (∑ t ∈ Finset.range m, S s (parent^[t] v))
      = ∑ t ∈ Finset.range h, S s (parent^[t] z) := hs
  have e2 : (∑ t ∈ Finset.range m, S s' (parent^[t] v))
      = ∑ t ∈ Finset.range h, S s' (parent^[t] z) := hs'
  have hsum : ∀ q : Fin ℓ → Site d, (∑ t ∈ Finset.range h, S q (parent^[t] z))
      = (∑ t ∈ Finset.range n, S q (parent^[t + 1] z)) + S q z := by
    intro q
    rw [hn, Finset.sum_range_succ']
    rfl
  rw [h1, e2, hsum, hsum, h2] at e1
  have e3 := add_left_cancel e1
  have hzS : ∀ q : Fin ℓ → Site d, S q z = q (e ⟨z, hz0⟩) := by
    intro q
    simp only [hS, dite_eq_left hz0]
  rw [hzS, hzS] at e3
  exact e3.symm

end NearEndProof

open NearEndProof FarProof in
theorem NearEndStmt_holds : NearEndStmt := by
  classical
  intro hF hD lam hlam h hh
  refine ⟨2 ^ (3 * h + 2), by positivity, ?_⟩
  intro d hd r hr γ V hP hγ F U w x _ _ n hL
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdn : d ≤ n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) / d := Real.one_le_sqrt.1 hL
    rw [one_le_div (by exact_mod_cast hd0)] at h1
    exact_mod_cast h1
  have hhn : h < n := by
    have h1 : h < 2 ^ (h + 1) := lt_trans (Nat.lt_two_pow_self) (by
      rw [pow_succ]; have := Nat.two_pow_pos h; omega)
    omega
  set g := n - h with hg
  set μ := marksLaw d lam r 1 with hμ
  set c : ℝ≥0∞ := ((2 * d : ℕ) : ℝ≥0∞)⁻¹ with hc
  set E : ℕ → ℕ → ℕ → ℕ → Set (Marks d) := fun u a m b =>
    {ω | descIx u m b ≠ descIx u h a ∧ Alive false h ω u ∧
      pos ω (descIx u m b) = pos ω (descIx u h a)} with hE
  have hEm : ∀ u ∈ genSet g, ∀ a < 2 ^ h, ∀ m ≤ h, ∀ b < 2 ^ m, MeasurableSet (E u a m b) := by
    intro u hu a ha m hm b hb
    have hu' : gen u = g := (mem_genSet g u).1 hu
    refine measurableSet_of_congr1 (n := n) fun ω ω' H hω => ?_
    have hgen : ∀ k k' : ℕ, gen k ≤ n → k' ≤ k → ω k' = ω' k' := fun k k' hk hkk =>
      H k' (le_trans (gen_mono hkk) hk)
    have h1 : data false (h : ℕ∞) ω u = data false (h : ℕ∞) ω' u :=
      data_congr _ _ u fun j hj => hgen u j (by omega) hj
    have h2 : pos ω (descIx u m b) = pos ω' (descIx u m b) :=
      pos_congr _ fun j hj => hgen _ j (by rw [gen_desc u m b hb]; omega) hj
    have h3 : pos ω (descIx u h a) = pos ω' (descIx u h a) :=
      pos_congr _ fun j hj => hgen _ j (by rw [gen_desc u h a ha]; omega) hj
    have hω' : descIx u m b ≠ descIx u h a ∧ Alive false h ω u ∧
      pos ω (descIx u m b) = pos ω (descIx u h a) := hω
    show descIx u m b ≠ descIx u h a ∧ Alive false h ω' u ∧
      pos ω' (descIx u m b) = pos ω' (descIx u h a)
    unfold Alive at hω' ⊢
    rw [← h1, ← h2, ← h3]
    exact hω'
  -- every bad endpoint is counted by one of these events
  have hpt : ∀ ω : Marks d,
      (nearN n h (nearEndP h d n F U w (Real.sqrt (n / d)) x) ω : ℝ≥0∞)
        ≤ ∑ u ∈ genSet g, ∑ a ∈ Finset.range (2 ^ h), ∑ m ∈ Finset.range (h + 1),
            ∑ b ∈ Finset.range (2 ^ m), (E u a m b).indicator 1 ω := by
    intro ω
    set Q : ℕ × ℕ → Prop := fun q =>
      ∃ m ∈ Finset.range (h + 1), ∃ b ∈ Finset.range (2 ^ m), ω ∈ E q.1 q.2 m b with hQ
    set K := (genSet g ×ˢ Finset.range (2 ^ h)).filter Q with hK
    have hsub : ((genSet n).filter fun z => Alive false h ω z ∧
          nearEndP h d n F U w (Real.sqrt (n / d)) x ω z)
        ⊆ K.image fun q => descIx q.1 h q.2 := by
      intro z hz
      obtain ⟨hzn, hza, v, hvz, hvn, hvb, _, hpos⟩ := Finset.mem_filter.1 hz
      have hz' : gen z = n := (mem_genSet n z).1 hzn
      have htop : top (h : ℕ∞) z = parent^[h] z := by
        rw [top_eq_iterate, min_eq_left (by omega)]
      set u := parent^[h] z with hu
      rw [htop] at hvb
      have hu' : gen u = g := by rw [hu, gen_iterate]; omega
      obtain ⟨hgv, hpv⟩ := hvb
      set m := gen v - gen u with hm
      have hmh : m ≤ h := by omega
      obtain ⟨a, ha, haz⟩ := exists_desc z h (by omega)
      obtain ⟨b, hb, hbv⟩ := exists_desc v m (by omega)
      rw [← hu] at haz
      rw [hpv] at hbv
      have hua : Alive false h ω u := by
        have key : ∀ t, Alive false h ω (parent^[t] z) := by
          intro t
          induction t with
          | zero => exact hza
          | succ t ih =>
            rw [Function.iterate_succ_apply']
            by_cases h0 : parent^[t] z = 0
            · rw [h0]
              exact BranchLaplace.alive_zero false h ω
            · exact VStep.alive_parent _ _ _ _ h0 ih
        exact key h
      refine Finset.mem_image.2 ⟨(u, a), Finset.mem_filter.2 ⟨?_, ?_⟩, haz.symm⟩
      · exact Finset.mem_product.2 ⟨(mem_genSet g u).2 hu', Finset.mem_range.2 ha⟩
      · refine ⟨m, Finset.mem_range.2 (by omega), b, Finset.mem_range.2 hb, ?_⟩
        show descIx u m b ≠ descIx u h a ∧ Alive false h ω u ∧
          pos ω (descIx u m b) = pos ω (descIx u h a)
        rw [← hbv, ← haz]
        exact ⟨hvz, hua, hpos⟩
    have hcard : nearN n h (nearEndP h d n F U w (Real.sqrt (n / d)) x) ω ≤ K.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    refine le_trans (Nat.cast_le.2 hcard) ?_
    rw [hK, Finset.card_filter, Nat.cast_sum, Finset.sum_product]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun a _ => ?_
    split_ifs with hq
    · obtain ⟨m, hm, b, hb, hmem⟩ := hq
      rw [Nat.cast_one]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hm)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hb)
      rw [Set.indicator_of_mem hmem]
      exact le_rfl
    · rw [Nat.cast_zero]
      exact zero_le
  -- the probability of each event
  have hEle : ∀ u ∈ genSet g, ∀ a < 2 ^ h, ∀ m ≤ h, ∀ b < 2 ^ m,
      μ (E u a m b) ≤ μ {ω | Alive false h ω u} * c := by
    intro u hu a ha m hm b hb
    have hu' : gen u = g := (mem_genSet g u).1 hu
    by_cases hne : descIx u m b = descIx u h a
    · have : E u a m b = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        exact hω.1 hne
      rw [this, measure_empty]
      exact zero_le
    · refine le_trans (measure_mono fun ω hω => (And.intro hω.2.1 hω.2.2)) ?_
      exact meet_le hF hd0 lam r h m g u _ _ hu' (by rw [gen_desc u h a ha, hu'])
        (by rw [gen_desc u m b hb, hu']) (iter_desc u h a ha) (iter_desc u m b hb) hm (by omega)
        hne
  -- the number of ancestors
  have hcount : ∑ u ∈ genSet g, μ {ω | Alive false h ω u}
      ≤ ENNReal.ofReal (2 ^ (h + 2) * γ ^ g) := by
    have hAm : ∀ u ∈ genSet g, MeasurableSet {ω : Marks d | Alive false h ω u} := by
      intro u hu
      have hu' : gen u = g := (mem_genSet g u).1 hu
      refine measurableSet_of_congr1 (n := g) fun ω ω' H hω => ?_
      have h1 : data false (h : ℕ∞) ω u = data false (h : ℕ∞) ω' u :=
        data_congr _ _ u fun j hj => H j (hu' ▸ gen_mono hj)
      show (data false (h : ℕ∞) ω' u).1 = true
      rw [← h1]
      exact hω
    have h0 : gen 0 = 0 := by decide
    have hD' := hD lam hlam h (by omega) d hd r hr γ V hP hγ 0 g (by omega) Set.univ
      MeasurableSet.univ (fun _ _ _ => Iff.rfl)
    rw [Measure.restrict_univ, Set.univ_inter, h0, Nat.sub_zero] at hD'
    have hsum : ∀ ω : Marks d,
        (((genSet g).filter fun k => Below 0 k ∧ Alive false h ω k).card : ℝ≥0∞)
          = ∑ u ∈ genSet g, {ω : Marks d | Alive false h ω u}.indicator 1 ω := by
      intro ω
      have hB : ∀ k : ℕ, Below 0 k := fun k => ⟨by omega, by rw [h0, Nat.sub_zero]; exact iter_gen k⟩
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : Alive false h ω k
      · rw [ite_eq_left (show Below 0 k ∧ Alive false h ω k from ⟨hB k, hk⟩),
          Set.indicator_of_mem (show ω ∈ {ω : Marks d | Alive false h ω k} from hk)]
        simp
      · rw [ite_eq_right (show ¬ (Below 0 k ∧ Alive false h ω k) from fun H => hk H.2),
          Set.indicator_of_notMem (show ω ∉ {ω : Marks d | Alive false h ω k} from hk)]
        simp
    simp only [hsum] at hD'
    rw [lintegral_finsetSum _ fun u hu => measurable_one.indicator (hAm u hu)] at hD'
    rw [Finset.sum_congr rfl fun u hu => lintegral_indicator_one (hAm u hu)] at hD'
    refine hD'.trans ?_
    exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le
  -- adding up
  have hint : (∫⁻ ω, (nearN n h (nearEndP h d n F U w (Real.sqrt (n / d)) x) ω : ℝ≥0∞) ∂μ)
      ≤ ∑ u ∈ genSet g, ∑ a ∈ Finset.range (2 ^ h), ∑ m ∈ Finset.range (h + 1),
          ∑ b ∈ Finset.range (2 ^ m), μ (E u a m b) := by
    refine (lintegral_mono hpt).trans_eq ?_
    have hm4 : ∀ u ∈ genSet g, ∀ a ∈ Finset.range (2 ^ h), ∀ m ∈ Finset.range (h + 1),
        ∀ b ∈ Finset.range (2 ^ m), Measurable ((E u a m b).indicator (1 : Marks d → ℝ≥0∞)) := by
      intro u hu a ha m hm b hb
      rw [Finset.mem_range] at ha hm hb
      exact measurable_one.indicator (hEm u hu a ha m (by omega) b hb)
    have hm3 := fun u hu a ha m hm => Finset.measurable_sum _ (hm4 u hu a ha m hm)
    have hm2 := fun u hu a ha => Finset.measurable_sum _ (hm3 u hu a ha)
    have hm1 := fun u hu => Finset.measurable_sum _ (hm2 u hu)
    rw [lintegral_finsetSum' _ fun u hu => by
      simpa only [Finset.sum_fn] using (hm1 u hu).aemeasurable]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [lintegral_finsetSum' _ fun a ha => by
      simpa only [Finset.sum_fn] using (hm2 u hu a ha).aemeasurable]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [lintegral_finsetSum' _ fun m hm => by
      simpa only [Finset.sum_fn] using (hm3 u hu a ha m hm).aemeasurable]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [lintegral_finsetSum' _ fun b hb => (hm4 u hu a ha m hm b hb).aemeasurable]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at ha hm hb
    exact lintegral_indicator_one (hEm u hu a ha m (by omega) b hb)
  have htot : ∑ u ∈ genSet g, ∑ a ∈ Finset.range (2 ^ h), ∑ m ∈ Finset.range (h + 1),
        ∑ b ∈ Finset.range (2 ^ m), μ (E u a m b)
      ≤ (∑ u ∈ genSet g, μ {ω | Alive false h ω u}) * (((2 ^ h * 2 ^ (h + 1) : ℕ) : ℝ≥0∞) * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    set q := μ {ω | Alive false h ω u} * c with hq
    have h1 : ∀ a ∈ Finset.range (2 ^ h), (∑ m ∈ Finset.range (h + 1),
        ∑ b ∈ Finset.range (2 ^ m), μ (E u a m b)) ≤ ((2 ^ (h + 1) : ℕ) : ℝ≥0∞) * q := by
      intro a ha
      rw [Finset.mem_range] at ha
      have h2 : ∀ m ∈ Finset.range (h + 1),
          (∑ b ∈ Finset.range (2 ^ m), μ (E u a m b)) ≤ ((2 ^ m : ℕ) : ℝ≥0∞) * q := by
        intro m hm
        rw [Finset.mem_range] at hm
        refine (Finset.sum_le_sum fun b hb =>
          hEle u hu a ha m (by omega) b (Finset.mem_range.1 hb)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (Finset.sum_le_sum h2).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact mul_le_mul_left (Nat.cast_le.2 (Nat.geomSum_lt le_rfl fun k hk =>
        Finset.mem_range.1 hk).le) _
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq, Nat.cast_mul]
    ring
  refine (hint.trans htot).trans ((mul_le_mul_left hcount _).trans ?_)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hc' : c = ENNReal.ofReal ((2 * d : ℝ)⁻¹) := by
    rw [hc, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [show (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  have hN : (((2 ^ h * 2 ^ (h + 1) : ℕ)) : ℝ≥0∞)
      = ENNReal.ofReal ((2 : ℝ) ^ h * 2 ^ (h + 1)) := by
    rw [show (2 : ℝ) ^ h * 2 ^ (h + 1) = ((2 ^ h * 2 ^ (h + 1) : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  have hγ0 : 0 ≤ γ := le_trans zero_le_one hγ
  rw [hc', hN, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : γ ^ g ≤ γ ^ n := pow_le_pow_right₀ hγ (by omega)
  have e : (2 : ℝ) ^ (h + 2) * γ ^ g * ((2 : ℝ) ^ h * 2 ^ (h + 1) * (2 * d : ℝ)⁻¹)
      = 2 ^ (3 * h + 2) * γ ^ g / d := by
    rw [show 3 * h + 2 = h + h + h + 2 by ring]
    simp only [pow_add]
    field_simp
  rw [e]
  gcongr

end ArwHighDim.Seeded
