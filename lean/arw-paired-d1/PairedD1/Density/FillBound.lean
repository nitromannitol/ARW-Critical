/-
`FillBound` (l.308): the first half of the particles fills every site of an interval, outside an
event of probability `C m exp(-c k / m)`.

If a site `x` stays empty then no particle left it, so the walk count of the half from `x` is at
most the walk count of one particle per site in the directions which the filling has not used.
The half has mean at least `k/8`, one particle per site has mean at most `m² ≤ k/32`, and both walk
counts are close to their means (Lemma l:walk). The unused directions have the law of fresh ones:
the event that the filling departures are `u` reads only the directions below `u`.
-/
import PairedD1.Density.FillPhase
import PairedD1.Density.FillSplit
import PairedD1.Density.Green1
import PairedD1.Density.Walk1
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

/-! ### The directions below and above `u` -/

private lemma FillBound_local (ν : Site 1 → ℕ) (a a' : Site 1 → ℕ → Fin 1 × Bool)
    (l : List (Site 1)) (e : ∀ y k, k < l.count y → a y k = a' y k) :
    mRun (ν, a) l = mRun (ν, a') l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    have ih := ih fun y k hk => e y k (by rw [List.count_append]; omega)
    have eb : a b (l.count b) = a' b (l.count b) :=
      e b _ (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [FillSplit_snoc, FillSplit_snoc, ← ih]
    simp only [mStep, FillSplit_dep, eb]

/-- The directions for which some filling list with counts `u` leaves at most one particle at every
site of `V`. -/
private def FillBound_event (V : Finset (Site 1)) (ν u : Site 1 → ℕ) :
    Set (Site 1 → ℕ → Fin 1 × Bool) :=
  {a | ∃ l, FillSplit_Leg FillSplit_two V (ν, a) l ∧ (∀ y, l.count y = u y) ∧
    ∀ y ∈ V, ¬ 2 ≤ (mRun (ν, a) l).1 y}

private lemma FillBound_event_local (V : Finset (Site 1)) (ν u : Site 1 → ℕ)
    (a a' : Site 1 → ℕ → Fin 1 × Bool) (e : ∀ y k, k < u y → a y k = a' y k)
    (ha : a ∈ FillBound_event V ν u) : a' ∈ FillBound_event V ν u := by
  obtain ⟨l, hl, hc, hst⟩ := ha
  have el : ∀ y k, k < l.count y → a y k = a' y k := fun y k hk => e y k (by rwa [hc y] at hk)
  refine ⟨l, fun k hk => ?_, hc, fun y hy => ?_⟩
  · have ek : mRun (ν, a) (l.take k) = mRun (ν, a') (l.take k) :=
      FillBound_local ν a a' _ fun y j hj =>
        el y j (lt_of_lt_of_le hj ((List.take_sublist k l).count_le y))
    rw [← ek]
    exact hl k hk
  · rw [← FillBound_local ν a a' l el]
    exact hst y hy

private lemma FillBound_event_odo (V : Finset (Site 1)) (ν u : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (ha : a ∈ FillBound_event V ν u) (y : Site 1) :
    fOdo V (ν, a) y = (u y : ℕ∞) := by
  obtain ⟨l, hl, hc, hst⟩ := ha
  have two1 : ∀ (y : Site 1) (i d : ℕ), FillSplit_two y i d → 1 ≤ i := fun _ i _ h => by
    change 2 ≤ i at h
    omega
  have twom : ∀ (y : Site 1) (i i' d : ℕ), i ≤ i' → FillSplit_two y i d → FillSplit_two y i' d :=
    fun _ _ _ _ h h2 => le_trans (show 2 ≤ _ from h2) h
  rw [FillSplit_fOdo, ← hc y]
  refine le_antisymm (iSup₂_le fun l' hl' => ?_)
    (le_iSup₂ (f := fun (l : List (Site 1)) (_ : FillSplit_Leg FillSplit_two V (ν, a) l) =>
      (l.count y : ℕ∞)) l hl)
  exact_mod_cast FillSplit_least two1 two1 twom hl' hl hst y

private lemma FillBound_measurable (_V : Finset (Site 1)) (S : Set (Site 1 × ℕ)) (hS : S.Finite)
    (A : Set (Site 1 → ℕ → Fin 1 × Bool))
    (hA : ∀ a a', (∀ p ∈ S, a p.1 p.2 = a' p.1 p.2) → a ∈ A → a' ∈ A) :
    MeasurableSet[⨆ q ∈ S, MeasurableSpace.comap
      (fun a : Site 1 → ℕ → Fin 1 × Bool => a q.1 q.2) inferInstance] A := by
  have : Fintype S := hS.fintype
  set m := ⨆ q ∈ S, MeasurableSpace.comap
    (fun a : Site 1 → ℕ → Fin 1 × Bool => a q.1 q.2) inferInstance with hm
  set r : (Site 1 → ℕ → Fin 1 × Bool) → (S → Fin 1 × Bool) := fun a p => a p.1.1 p.1.2 with hr
  have hrm : Measurable[m] r := by
    refine @Measurable.of_eval _ _ _ m _ _ fun p => ?_
    exact Measurable.of_comap_le (le_iSup₂ (f := fun (q : Site 1 × ℕ) (_ : q ∈ S) =>
      MeasurableSpace.comap (fun a : Site 1 → ℕ → Fin 1 × Bool => a q.1 q.2) inferInstance)
      p.1 p.2)
  have e : A = r ⁻¹' (r '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) fun a ha => ?_
    obtain ⟨a', h', he⟩ := ha
    exact hA a' a (fun p hp => congrFun he ⟨p, hp⟩) h'
  rw [e]
  exact hrm (Set.toFinite (r '' A)).measurableSet

/-- The event of the filling departures `u` is independent of the directions from `u` on. -/
private lemma FillBound_indep (V : Finset (Site 1)) (ν u : Site 1 → ℕ) (hu : ∀ y ∉ V, u y = 0)
    (B : Set (Site 1 → ℕ → Fin 1 × Bool)) (hB : MeasurableSet B) :
    arrowMeasure 1 (FillBound_event V ν u ∩ shiftArr u ⁻¹' B)
      = arrowMeasure 1 (FillBound_event V ν u) * arrowMeasure 1 B := by
  set m : Site 1 × ℕ → MeasurableSpace (Site 1 → ℕ → Fin 1 × Bool) := fun p =>
    MeasurableSpace.comap (fun a => a p.1 p.2) inferInstance with hm
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p =>
    Measurable.comap_le (show Measurable fun a : Site 1 → ℕ → Fin 1 × Bool => a p.1 p.2 from
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hind : iIndep m (arrowMeasure 1) :=
    (iIndepFun_iff_iIndep _ _ _).1 FillPhaseAux.iIndepFun_entries
  set S : Set (Site 1 × ℕ) := {p | p.2 < u p.1} with hS
  have hfin : S.Finite := by
    refine Set.Finite.subset ((V ×ˢ Finset.range (∑ y ∈ V, u y + 1)).finite_toSet) ?_
    rintro ⟨y, k⟩ h
    change k < u y at h
    have hy : y ∈ V := by
      by_contra hy
      rw [hu y hy] at h
      omega
    have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hy
    exact Finset.mem_product.2 ⟨hy, Finset.mem_range.2 (by omega)⟩
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have mA : MeasurableSet[⨆ q ∈ S, m q] (FillBound_event V ν u) :=
    FillBound_measurable V S hfin _ fun a a' e =>
      FillBound_event_local V ν u a a' fun y k hk => e (y, k) hk
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] (shiftArr u) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    have h : (y, u y + k) ∈ Sᶜ := by
      change ¬ u y + k < u y
      omega
    exact Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ Sᶜ) => m q) (y, u y + k) h)
  rw [(Indep_iff _ _ _).1 key _ _ mA (hsm hB),
    (FillPhaseAux.shiftArr_preserving u).measure_preimage hB.nullMeasurableSet]

/-- The unused directions of the filling fall in `B` with at most the probability of `B`, up to the
stacks on which the filling departures are infinite. -/
private lemma FillBound_fresh (V : Finset (Site 1)) (ν : Site 1 → ℕ)
    (B : Set (Site 1 → ℕ → Fin 1 × Bool)) :
    arrowMeasure 1 (⋃ f : V → ℕ,
        FillBound_event V ν (fun y => if hy : y ∈ V then f ⟨y, hy⟩ else 0)
          ∩ shiftArr (fun y => if hy : y ∈ V then f ⟨y, hy⟩ else 0) ⁻¹' B)
      ≤ arrowMeasure 1 B := by
  set uf : (V → ℕ) → Site 1 → ℕ := fun f y => if hy : y ∈ V then f ⟨y, hy⟩ else 0 with huf
  set C := toMeasurable (arrowMeasure 1) B with hC
  have hCm : MeasurableSet C := measurableSet_toMeasurable _ _
  have hu : ∀ f, ∀ y ∉ V, uf f y = 0 := fun f y hy => dite_eq_right hy
  have hEm : ∀ f, MeasurableSet (FillBound_event V ν (uf f)) := by
    intro f
    set S : Set (Site 1 × ℕ) := {p | p.2 < uf f p.1} with hS
    have hfin : S.Finite := by
      refine Set.Finite.subset ((V ×ˢ Finset.range (∑ y ∈ V, uf f y + 1)).finite_toSet) ?_
      rintro ⟨y, k⟩ h
      change k < uf f y at h
      have hy : y ∈ V := by
        by_contra hy
        rw [hu f y hy] at h
        omega
      have := Finset.single_le_sum (f := uf f) (fun _ _ => Nat.zero_le _) hy
      exact Finset.mem_product.2 ⟨hy, Finset.mem_range.2 (by omega)⟩
    have h := FillBound_measurable V S hfin (FillBound_event V ν (uf f)) fun a a' e =>
      FillBound_event_local V ν (uf f) a a' fun y k hk => e (y, k) hk
    refine (iSup₂_le fun q _ => ?_ : (⨆ q ∈ S, MeasurableSpace.comap
      (fun a : Site 1 → ℕ → Fin 1 × Bool => a q.1 q.2) inferInstance) ≤ MeasurableSpace.pi) _ h
    exact Measurable.comap_le (show Measurable fun a : Site 1 → ℕ → Fin 1 × Bool => a q.1 q.2 from
      (measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
  have hdisj : Pairwise (Function.onFun Disjoint fun f => FillBound_event V ν (uf f)) := by
    intro f g hfg
    refine Set.disjoint_left.2 fun a h1 h2 => hfg (funext fun v => ?_)
    have e := (FillBound_event_odo V ν _ a h1 v).symm.trans (FillBound_event_odo V ν _ a h2 v)
    have e' : uf f v = uf g v := by exact_mod_cast e
    simpa [huf, v.2] using e'
  calc arrowMeasure 1 (⋃ f, FillBound_event V ν (uf f) ∩ shiftArr (uf f) ⁻¹' B)
      ≤ ∑' f, arrowMeasure 1 (FillBound_event V ν (uf f) ∩ shiftArr (uf f) ⁻¹' B) :=
        measure_iUnion_le _
    _ ≤ ∑' f, arrowMeasure 1 (FillBound_event V ν (uf f)) * arrowMeasure 1 C := by
        refine ENNReal.tsum_le_tsum fun f => ?_
        rw [← FillBound_indep V ν (uf f) (hu f) C hCm]
        exact measure_mono (Set.inter_subset_inter_right _
          (Set.preimage_mono (subset_toMeasurable _ _)))
    _ = arrowMeasure 1 (⋃ f, FillBound_event V ν (uf f)) * arrowMeasure 1 C := by
        rw [ENNReal.tsum_mul_right, measure_iUnion hdisj hEm]
    _ ≤ 1 * arrowMeasure 1 C := mul_le_mul_left prob_le_one _
    _ = arrowMeasure 1 B := by rw [one_mul, hC, measure_toMeasurable]

/-! ### Walk lists -/

/-- A site may send a particle if it holds one. -/
private def FillBound_one : Site 1 → ℕ → ℕ → Prop := fun _ i _ => 1 ≤ i

private lemma FillBound_walk (V : Finset (Site 1)) (ν : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (x : Site 1) :
    walkOdo 1 V ν a x
      = ⨆ (l : List (Site 1)) (_ : FillSplit_Leg FillBound_one V (ν, a) l), (l.count x : ℕ∞) := by
  have h : ∀ l : List (Site 1), Legal 1 V (ν, fun y k => some (a y k)) l
      = FillSplit_Leg FillBound_one V (ν, a) l := by
    intro l
    unfold Legal
    have e := FillSplit_runList (ν, a)
    simp only at e
    simp only [e]
    rfl
  unfold walkOdo odoV
  simp only [h]

/-- If `x` is empty after the filling of `ν`, the walk count of `ν` at `x` is at most that of one
particle per site in the unused directions. -/
private lemma FillBound_empty (V : Finset (Site 1)) (ν : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (l₀ : List (Site 1))
    (h0 : FillSplit_Leg FillSplit_two V (ν, a) l₀)
    (hst : ∀ y ∈ V, ¬ 2 ≤ (mRun (ν, a) l₀).1 y) (x : Site 1)
    (hx : (mRun (ν, a) l₀).1 x = 0)
    (hfin : ∀ y ∈ V, walkOdo 1 V (fun _ => 1) (shiftArr (fun y => l₀.count y) a) y ≠ ⊤) :
    walkOdo 1 V ν a x
      ≤ walkOdo 1 V (fun _ => 1) (shiftArr (fun y => l₀.count y) a) x := by
  have one1 : ∀ (y : Site 1) (i d : ℕ), FillBound_one y i d → 1 ≤ i := fun _ _ _ h => h
  have onem : ∀ (y : Site 1) (i i' d : ℕ), i ≤ i' → FillBound_one y i d → FillBound_one y i' d :=
    fun _ _ _ _ h h2 => le_trans (show 1 ≤ _ from h2) h
  -- no particle left `x`
  have hx0 : l₀.count x = 0 := by
    have key : ∀ l, FillSplit_Leg FillSplit_two V (ν, a) l → 0 < l.count x →
        1 ≤ (mRun (ν, a) l).1 x := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l b ih =>
        intro hl hpos
        rw [FillSplit_leg_snoc] at hl
        obtain ⟨hl, -, hb⟩ := hl
        change 2 ≤ _ at hb
        have hne : nbr b (a b ((mRun (ν, a) l).2 b)) ≠ b := nbr_ne b _
        rw [FillSplit_snoc]
        simp only [mStep]
        by_cases hz : x = nbr b (a b ((mRun (ν, a) l).2 b))
        · rw [← hz, Function.update_self]
          omega
        · rw [Function.update_of_ne hz]
          by_cases hxb : x = b
          · subst hxb
            rw [Function.update_self]
            omega
          · rw [Function.update_of_ne hxb]
            refine ih hl ?_
            rw [List.count_append, List.count_singleton] at hpos
            simpa [Ne.symm hxb] using hpos
    by_contra h
    have := key l₀ h0 (Nat.pos_of_ne_zero h)
    omega
  set ω' : SStacks 1 := FillSplit_rest (ν, a) l₀ with hω'
  set b := shiftArr (fun y => l₀.count y) a with hb
  have hle1 : ∀ y ∈ V, ω'.1 y ≤ 1 := fun y hy => by
    change (mRun (ν, a) l₀).1 y ≤ 1
    have := hst y hy
    omega
  -- lists from the filled configuration are lists from one particle per site
  have hup : ∀ m, FillSplit_Leg FillBound_one V ω' m →
      FillSplit_Leg FillBound_one V (fun _ => 1, b) m := by
    intro m hm k hk
    refine ⟨(hm k hk).1, ?_⟩
    have hmem := (hm k hk).1
    have h1 := FillSplit_agree V ω'.1 (fun y => min (ω'.1 y) 1) b
      (fun y hy => (min_eq_left (hle1 y hy)).symm) (m.take k) _ hmem
    have h2 := FillSplit_more (fun y => min (ω'.1 y) 1) (fun _ => 1) b
      (fun y => min_le_right _ _) (m.take k) (m[k])
    have h3 : 1 ≤ (mRun (ω'.1, b) (m.take k)).1 m[k] := (hm k hk).2
    change 1 ≤ (mRun (fun _ => 1, b) (m.take k)).1 m[k]
    omega
  have hbound : ∀ m, FillSplit_Leg FillBound_one V (fun _ => 1, b) m → ∀ y,
      (m.count y : ℕ∞) ≤ walkOdo 1 V (fun _ => 1) b y := by
    intro m hm y
    rw [FillBound_walk]
    exact le_iSup₂ (f := fun (l : List (Site 1))
      (_ : FillSplit_Leg FillBound_one V (fun _ => 1, b) l) => (l.count y : ℕ∞)) m hm
  obtain ⟨m, hm, hmst⟩ := FillSplit_stable FillBound_one V ω' [] (FillSplit_leg_nil _ _ _)
    (∑ y ∈ V, (walkOdo 1 V (fun _ => 1) b y).toNat) (fun m hm => by
      rw [List.nil_append] at hm
      refine FillSplit_length (FillSplit_mem hm) _ fun y => ?_
      by_cases hy : y ∈ V
      · simpa using ENat.toNat_le_toNat (hbound m (hup m hm) y) (hfin y hy)
      · rw [List.count_eq_zero.2 fun h => hy (FillSplit_mem hm y h)]
        exact Nat.zero_le _)
  rw [List.nil_append] at hm hmst
  have h0one : FillSplit_Leg FillBound_one V (ν, a) l₀ := fun k hk =>
    ⟨(h0 k hk).1, le_trans one_le_two (h0 k hk).2⟩
  have hboth : FillSplit_Leg FillBound_one V (ν, a) (l₀ ++ m) :=
    (FillSplit_leg_restart _ _ _ _ _).2 ⟨h0one, hm⟩
  have hbothst : ∀ y ∈ V, ¬ FillBound_one y ((mRun (ν, a) (l₀ ++ m)).1 y)
      ((l₀ ++ m).count y) := by
    intro y hy
    rw [FillSplit_restart]
    exact hmst y hy
  refine le_trans ?_ (hbound m (hup m hm) x)
  rw [FillBound_walk]
  refine iSup₂_le fun l hl => ?_
  have h := FillSplit_least one1 one1 onem hl hboth hbothst x
  rw [List.count_append, hx0, Nat.zero_add] at h
  exact_mod_cast h

/-! ### The interval -/

private lemma FillBound_card (m : ℕ) : (cube 1 m).card = m := by
  simp [cube, Fintype.card_piFinset]

/-- A walk count is far from its mean with probability at most `2 exp(-(c/128) k/m)`, when the
distance `t` is large in the sense `k (w + t) ≤ 64 t²`. -/
private lemma FillBound_tail (c : ℝ) (hc : 0 < c) (m k : ℕ) (hm : 1 ≤ m) (w t : ℝ)
    (hw : 0 ≤ w) (ht : 0 < t) (h : (k : ℝ) * (w + t) ≤ 64 * t ^ 2) :
    2 * Real.exp (-c * t ^ 2 / (2 * (m : ℝ) * (w + t)))
      ≤ 2 * Real.exp (-(c / 128 * k / m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hwt : 0 < w + t := by linarith
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
  rw [neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ hm0 (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h (mul_pos hc hm0).le
  nlinarith

/-! ### The proof -/

theorem FillBound_holds : FillBound := by
  have hG : Green1 := Green1_holds
  obtain ⟨c, hc, walk⟩ := Walk1_holds hG
  refine ⟨32, 4, c / 128, by norm_num, by norm_num, by positivity, fun m hm h k hk hmean => ?_⟩
  set V := cube 1 m with hV
  set h' : Site 1 → ℕ := fun x => h x / 2 with hh'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hmm : (m : ℝ) ^ 2 ≤ (k : ℝ) / 32 := by linarith
  obtain ⟨hpot, hgreen⟩ := hG m hm V V (isSeg_cube m) subset_rfl
  have hone : ∀ j : V, meanVisits 1 V (fun _ => 1) j ≤ (m : ℝ) ^ 2 := by
    intro j
    have e : meanVisits 1 V (fun _ => 1) j = pot 1 V (fun _ => 1) j := by
      simp only [meanVisits, Nat.cast_one]
    exact e ▸ hpot j
  have hnn : ∀ (g : Site 1 → ℕ) (j : V), 0 ≤ meanVisits 1 V g j := fun g j =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hgreen j i).1 (Nat.cast_nonneg _)
  have hhalf : ∀ j : V, (k : ℝ) / 8 ≤ meanVisits 1 V h' j := by
    intro j
    have e : meanVisits 1 V h j ≤ 2 * meanVisits 1 V h' j + meanVisits 1 V (fun _ => 1) j := by
      unfold meanVisits pot Matrix.mulVec dotProduct
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : h i ≤ 2 * (h i / 2) + 1 := by omega
      have h2 : (h i : ℝ) ≤ 2 * ((h i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_left h2 (hgreen j i).1
      simp only [hh', Nat.cast_one]
      linarith
    have := hmean j
    have := hone j
    linarith
  set B1 : V → Set (Site 1 → ℕ → Fin 1 × Bool) := fun j =>
    {a | ∀ n : ℕ, walkOdo 1 V h' a j = n →
      meanVisits 1 V h' j - (k : ℝ) / 16 ≤ |(n : ℝ) - meanVisits 1 V h' j|} with hB1
  set B2 : V → Set (Site 1 → ℕ → Fin 1 × Bool) := fun j =>
    {a | ∀ n : ℕ, walkOdo 1 V (fun _ => 1) a j = n →
      (k : ℝ) / 16 - meanVisits 1 V (fun _ => 1) j
        ≤ |(n : ℝ) - meanVisits 1 V (fun _ => 1) j|} with hB2
  set e : ℝ := 2 * Real.exp (-(c / 128 * k / m)) with he
  have tail1 : ∀ j : V, arrowMeasure 1 (B1 j) ≤ ENNReal.ofReal e := by
    intro j
    have h8 := hhalf j
    have ht : 0 < meanVisits 1 V h' j - (k : ℝ) / 16 := by linarith
    refine le_trans (walk m hm V (isSeg_cube m) h' j _ ht) (ENNReal.ofReal_le_ofReal ?_)
    refine FillBound_tail c hc m k hm _ _ (hnn _ _) ht ?_
    set w := meanVisits 1 V h' j
    have h1 : (k : ℝ) * (w + (w - k / 16)) ≤ k * (2 * w) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos.le
    have h2 : (w / 2) ^ 2 ≤ (w - k / 16) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : (k : ℝ) * w ≤ (8 * w) * w :=
      mul_le_mul_of_nonneg_right (by linarith) (hnn _ _)
    nlinarith
  have tail2 : ∀ j : V, arrowMeasure 1 (B2 j) ≤ ENNReal.ofReal e := by
    intro j
    have h1 := hone j
    have ht : 0 < (k : ℝ) / 16 - meanVisits 1 V (fun _ => 1) j := by linarith
    refine le_trans (walk m hm V (isSeg_cube m) (fun _ => 1) j _ ht)
      (ENNReal.ofReal_le_ofReal ?_)
    refine FillBound_tail c hc m k hm _ _ (hnn _ _) ht ?_
    set w := meanVisits 1 V (fun _ => 1) j
    have h2 : ((k : ℝ) / 32) ^ 2 ≤ ((k : ℝ) / 16 - w) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e1 : w + ((k : ℝ) / 16 - w) = k / 16 := by ring
    rw [e1]
    nlinarith
  have hsub : {a : Site 1 → ℕ → Fin 1 × Bool | ¬ Filled V (half (h, a))}
      ⊆ (⋃ j, B1 j) ∪ ⋃ f : V → ℕ,
        FillBound_event V h' (fun y => if hy : y ∈ V then f ⟨y, hy⟩ else 0)
          ∩ shiftArr (fun y => if hy : y ∈ V then f ⟨y, hy⟩ else 0) ⁻¹' (⋃ j, B2 j) := by
    intro a ha
    by_cases h1 : a ∈ ⋃ j, B1 j
    · exact Or.inl h1
    refine Or.inr ?_
    have ehalf : half (h, a) = (h', a) := rfl
    change ¬ Filled V (half (h, a)) at ha
    rw [ehalf] at ha
    have hwalk : ∀ j : V, ∃ n : ℕ, walkOdo 1 V h' a j = n ∧ (k : ℝ) / 16 < n := by
      intro j
      have hj : ¬ a ∈ B1 j := fun h => h1 (Set.mem_iUnion.2 ⟨j, h⟩)
      rw [hB1] at hj
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hj
      obtain ⟨n, hn, hlt⟩ := hj
      refine ⟨n, hn, ?_⟩
      have := neg_le_abs ((n : ℝ) - meanVisits 1 V h' j)
      linarith
    have two1 : ∀ (y : Site 1) (i d : ℕ), FillSplit_two y i d → 1 ≤ i := fun _ i _ h => by
      change 2 ≤ i at h
      omega
    -- the filling of the half
    have hlen : ∀ l, FillSplit_Leg FillSplit_two V (h', a) l → ∀ y,
        l.count y ≤ (walkOdo 1 V h' a y).toNat := by
      intro l hl y
      by_cases hy : y ∈ V
      · obtain ⟨n, hn, -⟩ := hwalk ⟨y, hy⟩
        have h2 : (l.count y : ℕ∞) ≤ walkOdo 1 V h' a y := by
          rw [FillBound_walk]
          exact le_iSup₂ (f := fun (l : List (Site 1))
            (_ : FillSplit_Leg FillBound_one V (h', a) l) => (l.count y : ℕ∞)) l
            (fun i hi => ⟨(hl i hi).1, le_trans one_le_two (hl i hi).2⟩)
        exact ENat.toNat_le_toNat h2 (by rw [hn]; exact ENat.natCast_ne_top _)
          |>.trans_eq' (ENat.toNat_natCast _).symm
      · rw [List.count_eq_zero.2 fun h => hy (FillSplit_mem hl y h)]
        exact Nat.zero_le _
    obtain ⟨l, hl, hst⟩ := FillSplit_stable FillSplit_two V (h', a) [] (FillSplit_leg_nil _ _ _)
      (∑ y ∈ V, (walkOdo 1 V h' a y).toNat) (fun l hl => by
        rw [List.nil_append] at hl
        exact FillSplit_length (FillSplit_mem hl) _ (hlen l hl))
    rw [List.nil_append] at hl hst
    have hstab : ∀ y ∈ V, ¬ 2 ≤ (mRun (h', a) l).1 y := hst
    have hE : a ∈ FillBound_event V h' (fun y => l.count y) := ⟨l, hl, fun _ => rfl, hstab⟩
    have hodo := FillBound_event_odo V h' _ a hE
    have eu : (fun y => if hy : y ∈ V then (fun v : V => l.count (v : Site 1)) ⟨y, hy⟩ else 0)
        = fun y => l.count y := by
      funext y
      by_cases hy : y ∈ V
      · rw [dite_eq_left hy]
      · rw [dite_eq_right hy, List.count_eq_zero.2 fun h => hy (FillSplit_mem hl y h)]
    refine Set.mem_iUnion.2 ⟨fun v => l.count (v : Site 1), ?_⟩
    rw [eu]
    refine ⟨hE, ?_⟩
    -- some site is empty
    have hex : ∃ x ∈ V, (mRun (h', a) l).1 x = 0 := by
      by_contra hcon
      refine ha fun y hy => ?_
      have e1 : (fun z => (fOdo V (h', a) z).toNat) = fun z => l.count z := by
        funext z
        rw [hodo, ENat.toNat_natCast]
      have b := FillSplit_balance two1 hl y
      have h0 : (mRun (h', a) l).1 y ≠ 0 := fun h => hcon ⟨y, hy, h⟩
      have h2 := hstab y hy
      rw [e1]
      unfold endConf
      dsimp only at b ⊢
      omega
    obtain ⟨x, hx, hx0⟩ := hex
    by_contra hB
    change ¬ shiftArr (fun y => l.count y) a ∈ ⋃ j, B2 j at hB
    have hrest : ∀ j : V, ∃ n : ℕ,
        walkOdo 1 V (fun _ => 1) (shiftArr (fun y => l.count y) a) j = n ∧ (n : ℝ) < k / 16 := by
      intro j
      have hj : ¬ shiftArr (fun y => l.count y) a ∈ B2 j := fun h => hB (Set.mem_iUnion.2 ⟨j, h⟩)
      rw [hB2] at hj
      simp only [Set.mem_ofPred_eq, not_forall, not_le] at hj
      obtain ⟨n, hn, hlt⟩ := hj
      refine ⟨n, hn, ?_⟩
      have := le_abs_self ((n : ℝ) - meanVisits 1 V (fun _ => 1) j)
      linarith
    have hcmp := FillBound_empty V h' a l hl hstab x hx0 fun y hy => by
      obtain ⟨n, hn, -⟩ := hrest ⟨y, hy⟩
      change walkOdo 1 V (fun _ => 1) (shiftArr (fun y => l.count y) a) y = n at hn
      rw [hn]
      exact ENat.natCast_ne_top _
    obtain ⟨n, hn, hlt⟩ := hwalk ⟨x, hx⟩
    obtain ⟨n', hn', hlt'⟩ := hrest ⟨x, hx⟩
    change walkOdo 1 V h' a x = n at hn
    change walkOdo 1 V (fun _ => 1) (shiftArr (fun y => l.count y) a) x = n' at hn'
    rw [hn, hn', ENat.natCast_le_natCast] at hcmp
    have : (n : ℝ) ≤ n' := by exact_mod_cast hcmp
    linarith
  have hsum : ∀ B : V → Set (Site 1 → ℕ → Fin 1 × Bool),
      (∀ j, arrowMeasure 1 (B j) ≤ ENNReal.ofReal e) →
        arrowMeasure 1 (⋃ j, B j) ≤ ENNReal.ofReal (m * e) := by
    intro B hB
    refine le_trans (measure_iUnion_fintype_le _ _) (le_trans (Finset.sum_le_sum fun j _ => hB j) ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hV, FillBound_card, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc arrowMeasure 1 {a | ¬ Filled V (half (h, a))}
      ≤ _ := measure_mono hsub
    _ ≤ arrowMeasure 1 (⋃ j, B1 j) + _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (m * e) + ENNReal.ofReal (m * e) :=
        add_le_add (hsum B1 tail1) (le_trans (FillBound_fresh V h' _) (hsum B2 tail2))
    _ = ENNReal.ofReal (4 * m * Real.exp (-(c / 128 * k / m))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), he]
        congr 1
        ring

end ArwPaired

#print axioms ArwPaired.FillBound_holds
