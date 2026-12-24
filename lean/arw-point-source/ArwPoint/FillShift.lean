/-
The instructions which the filling leaves unused have the law of fresh instructions: the event that
the filling odometer equals a given function reads only the instructions below that function.
-/
import ArwPoint.FillAbelian
import ArwDensity.StackProb
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity

namespace ArwPoint

variable {d : ℕ}

/-! ### The filling reads finitely many instructions -/

private lemma runList_local (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d) (l : List (Site d))
    (e : ∀ y k, k < l.count y → ins y k = ins' y k) :
    runList d (h, ins) l = runList d (h, ins') l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have ih := ih fun y k hk => e y k (by rw [List.count_append]; omega)
    have ea : ins a (l.count a) = ins' a (l.count a) :=
      e a _ (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [runList_snoc, runList_snoc, ← ih]
    unfold toppleAt
    rw [runList_snd]
    change (useInstr d a (ins a (l.count a)) _, _) = (useInstr d a (ins' a (l.count a)) _, _)
    rw [ea]

private lemma fillLegal_local (V : Finset (Site d)) (h : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (l : List (Site d)) (e : ∀ y k, k < l.count y → ins y k = ins' y k)
    (hl : FillLegal d V (h, ins) l) : FillLegal d V (h, ins') l := by
  intro k hk
  have er : runList d (h, ins) (l.take k) = runList d (h, ins') (l.take k) :=
    runList_local h ins ins' _ fun y j hj =>
      e y j (lt_of_lt_of_le hj ((List.take_sublist k l).count_le y))
  rw [← er]
  exact hl k hk

/-- A set of instruction lists which is decided by finitely many entries is measurable. -/
private lemma measurableSet_of_entries (S : Finset (Site d × ℕ)) (A : Set (Site d → ℕ → Instr d))
    (hA : ∀ ins ins', (∀ p ∈ S, ins p.1 p.2 = ins' p.1 p.2) → ins ∈ A → ins' ∈ A) :
    MeasurableSet A := by
  set r : (Site d → ℕ → Instr d) → (S → Instr d) := fun ins p => ins p.1.1 p.1.2 with hr
  have hm : Measurable r := Measurable.of_eval fun p =>
    (measurable_pi_apply p.1.2).comp (measurable_pi_apply p.1.1)
  have e : A = r ⁻¹' (r '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) fun ins hins => ?_
    obtain ⟨ins', h', he⟩ := hins
    exact hA ins' ins (fun p hp => congrFun he ⟨p, hp⟩) h'
  rw [e]
  exact hm (Set.toFinite (r '' A)).measurableSet

private lemma measurableSet_fillLegal (V : Finset (Site d)) (h : Site d → ℕ) (l : List (Site d)) :
    MeasurableSet {ins : Site d → ℕ → Instr d | FillLegal d V (h, ins) l} := by
  refine measurableSet_of_entries (l.toFinset ×ˢ Finset.range l.length) _ fun ins ins' e hl =>
    fillLegal_local V h ins ins' l (fun y k hk => ?_) hl
  refine e (y, k) (Finset.mem_product.2 ⟨?_, ?_⟩)
  · exact List.mem_toFinset.2 (List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le k) hk))
  · exact Finset.mem_range.2 (lt_of_lt_of_le hk List.count_le_length)

private lemma measurable_fillOdo (V : Finset (Site d)) (h : Site d → ℕ) (x : Site d) :
    Measurable fun ins : Site d → ℕ → Instr d => fillOdo d V (h, ins) x := by
  have hle : ∀ a : ℕ∞, MeasurableSet {ins : Site d → ℕ → Instr d | fillOdo d V (h, ins) x ≤ a} := by
    intro a
    have e : {ins : Site d → ℕ → Instr d | fillOdo d V (h, ins) x ≤ a}
        = ⋂ l : List (Site d),
          ({ins | FillLegal d V (h, ins) l}ᶜ ∪ {_ins | (l.count x : ℕ∞) ≤ a}) := by
      ext ins
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun H l => ?_, fun H => iSup₂_le fun l hl => ?_⟩
      · by_cases hl : FillLegal d V (h, ins) l
        · exact Or.inr (le_trans (fill_le hl x) H)
        · exact Or.inl hl
      · exact (H l).resolve_left (not_not_intro hl)
    rw [e]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_fillLegal V h l).compl.union (MeasurableSet.const _)
  refine measurable_to_countable' fun b => ?_
  have e : (fun ins : Site d → ℕ → Instr d => fillOdo d V (h, ins) x) ⁻¹' {b}
      = {ins | fillOdo d V (h, ins) x ≤ b} \
        ⋃ (a : ℕ∞) (_ : a < b), {ins | fillOdo d V (h, ins) x ≤ a} := by
    ext ins
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, not_exists, not_le]
    exact ⟨fun hb => ⟨hb.le, fun a ha => hb ▸ ha⟩,
      fun hb => le_antisymm hb.1 (not_lt.1 fun hc => lt_irrefl _ (hb.2 _ hc))⟩
  rw [e]
  exact (hle b).diff (MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hle a)

/-! ### The event that the filling odometer is `u` -/

/-- The instructions for which some filling list with counts `u` leaves at most one particle at
every site of `V`. -/
private def filled (d : ℕ) (V : Finset (Site d)) (h u : Site d → ℕ) : Set (Site d → ℕ → Instr d) :=
  {ins | ∃ l, FillLegal d V (h, ins) l ∧ (∀ x, l.count x = u x) ∧
    ∀ x ∈ V, partCount d (h, ins) u x ≤ 1}

private lemma mem_filled_iff (V : Finset (Site d)) (h u : Site d → ℕ) (ins : Site d → ℕ → Instr d) :
    ins ∈ filled d V h u ↔ ∀ x, fillOdo d V (h, ins) x = (u x : ℕ∞) := by
  constructor
  · rintro ⟨l, hl, hc, hp⟩ x
    refine le_antisymm (iSup₂_le fun l' (hl' : FillLegal d V (h, ins) l') => ?_) ?_
    · obtain ⟨m, hm, hc'⟩ := fill_join hl hl'
      cases m with
      | nil =>
        have := hc' x
        rw [List.append_nil] at this
        rw [← hc x]
        exact ENat.natCast_le_natCast.2 (by omega)
      | cons a m =>
        have h1 := hm l.length (by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.take_left] at h1
        have h2 := hp a h1.1
        have e : (fun y => l.count y) = u := funext hc
        rw [fill_two hl, e] at h1
        omega
    · rw [← hc x]
      exact fill_le hl x
  · intro hu
    obtain ⟨l, hl, hmax⟩ := fill_max V (h, ins) fun x => by
      rw [hu x]
      exact ENat.natCast_ne_top _
    have hc : ∀ x, l.count x = u x := fun x => by
      have := (hmax x).symm.trans (hu x)
      exact_mod_cast this
    refine ⟨l, hl, hc, fun x hx => ?_⟩
    have e : (fun y => l.count y) = u := funext hc
    rw [← e]
    exact (fill_final hl hmax x hx).1

private lemma filled_local (V : Finset (Site d)) (h u : Site d → ℕ) (ins ins' : Site d → ℕ → Instr d)
    (e : ∀ y k, k < u y → ins y k = ins' y k) (hA : ins ∈ filled d V h u) :
    ins' ∈ filled d V h u := by
  obtain ⟨l, hl, hc, hp⟩ := hA
  refine ⟨l, fillLegal_local V h ins ins' l (fun y k hk => e y k (by rwa [hc y] at hk)) hl, hc,
    fun x hx => ?_⟩
  have h1 : ∀ y, jumpsTo d (h, ins') y x (u y) = jumpsTo d (h, ins) y x (u y) := fun y => by
    unfold jumpsTo
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    change (∃ p, ins' y j = some p ∧ _) ↔ (∃ p, ins y j = some p ∧ _)
    rw [e y j (Finset.mem_range.1 hj)]
  have h2 : jumpsOut d (h, ins') x (u x) = jumpsOut d (h, ins) x (u x) := by
    unfold jumpsOut
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    change ins' x j ≠ none ↔ ins x j ≠ none
    rw [e x j (Finset.mem_range.1 hj)]
  have h3 : partCount d (h, ins') u x = partCount d (h, ins) u x := by
    unfold partCount
    rw [Finset.sum_congr rfl fun y _ => h1 y, h2]
  rw [h3]
  exact hp x hx

private lemma measurableSet_filled (V : Finset (Site d)) (h u : Site d → ℕ) :
    MeasurableSet (filled d V h u) := by
  have e : filled d V h u = ⋂ x : Site d, {ins | fillOdo d V (h, ins) x = (u x : ℕ∞)} := by
    ext ins
    rw [mem_filled_iff, Set.mem_iInter]
    rfl
  rw [e]
  exact MeasurableSet.iInter fun x =>
    measurable_fillOdo V h x (MeasurableSet.of_discrete (s := {(u x : ℕ∞)}))

/-! ### Independence of the instructions -/

section

variable (lam : ℝ)

private lemma map_uncurry_instrMeasure [NeZero d] (hlam : 0 < lam) :
    (instrMeasure d lam).map (fun ins (p : Site d × ℕ) => ins p.1 p.2)
      = Measure.infinitePi fun _ : Site d × ℕ => instrLaw d lam := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  exact Measure.infinitePi_map_curry_symm fun (_ : Site d) (_ : ℕ) => instrLaw d lam

private lemma isProbabilityMeasure_instrMeasure [NeZero d] (hlam : 0 < lam) :
    IsProbabilityMeasure (instrMeasure d lam) := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  unfold instrMeasure
  infer_instance

private lemma iIndepFun_entries [NeZero d] (hlam : 0 < lam) :
    iIndepFun (fun (p : Site d × ℕ) (ins : Site d → ℕ → Instr d) => ins p.1 p.2)
      (instrMeasure d lam) := by
  have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
  have := isProbabilityMeasure_instrMeasure (d := d) lam hlam
  have hm : ∀ p : Site d × ℕ, Measurable fun ins : Site d → ℕ → Instr d => ins p.1 p.2 :=
    fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have law : ∀ p : Site d × ℕ,
      (instrMeasure d lam).map (fun ins => ins p.1 p.2) = instrLaw d lam := by
    intro p
    have e : (fun ins : Site d → ℕ → Instr d => ins p.1 p.2)
        = (fun f : Site d × ℕ → Instr d => f p) ∘ fun ins p => ins p.1 p.2 := rfl
    rw [e, ← Measure.map_map (measurable_pi_apply p) (Measurable.of_eval hm),
      map_uncurry_instrMeasure lam hlam, Measure.infinitePi_map_eval]
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2 ?_
  rw [map_uncurry_instrMeasure lam hlam]
  exact congrArg _ (funext fun p => (law p).symm)

/-- Removing a fixed number of instructions at every site does not change their law. -/
private lemma shiftIns_preserving [NeZero d] (hlam : 0 < lam) (u : Site d → ℕ) :
    MeasurePreserving (shiftIns d u) (instrMeasure d lam) (instrMeasure d lam) := by
  have := isProbabilityMeasure_instrMeasure (d := d) lam hlam
  have hT : Measurable (shiftIns d u) := Measurable.of_eval fun y => Measurable.of_eval fun k =>
    (measurable_pi_apply (u y + k)).comp (measurable_pi_apply y)
  refine ⟨hT, ?_⟩
  set g : Site d × ℕ → Site d × ℕ := fun p => (p.1, u p.1 + p.2) with hg
  have ginj : Function.Injective g := by
    rintro ⟨y, k⟩ ⟨z, j⟩ e
    simp only [hg, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    exact Prod.ext rfl (by simpa using e)
  have ind := iIndepFun_entries (d := d) lam hlam
  have hm : ∀ p : Site d × ℕ, Measurable fun ins : Site d → ℕ → Instr d => ins p.1 p.2 :=
    fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have h1 := (ind.precomp ginj).map_fun_eq_infinitePi_map fun p => hm (g p)
  have h2 := ind.map_fun_eq_infinitePi_map hm
  refine (MeasurableEquiv.curry (Site d) ℕ (Instr d)).symm.map_measurableEquiv_injective ?_
  change ((instrMeasure d lam).map (shiftIns d u)).map
      (fun (ins : Site d → ℕ → Instr d) (p : Site d × ℕ) => ins p.1 p.2)
    = (instrMeasure d lam).map
      (fun (ins : Site d → ℕ → Instr d) (p : Site d × ℕ) => ins p.1 p.2)
  rw [Measure.map_map (Measurable.of_eval hm) hT]
  change (instrMeasure d lam).map
    (fun (ins : Site d → ℕ → Instr d) (p : Site d × ℕ) => ins (g p).1 (g p).2) = _
  rw [h1, h2]
  refine congrArg _ (funext fun p => ?_)
  have law : ∀ q : Site d × ℕ,
      (instrMeasure d lam).map (fun ins => ins q.1 q.2) = instrLaw d lam := by
    intro q
    have e : (fun ins : Site d → ℕ → Instr d => ins q.1 q.2)
        = (fun f : Site d × ℕ → Instr d => f q) ∘ fun ins p => ins p.1 p.2 := rfl
    have := isProbabilityMeasure_instrLaw d lam (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) hlam
    rw [e, ← Measure.map_map (measurable_pi_apply q) (Measurable.of_eval hm),
      map_uncurry_instrMeasure lam hlam, Measure.infinitePi_map_eval]
  rw [law, law]

/-- An event which reads only the instructions below `u` is independent of the instructions from
`u` on. -/
private lemma fresh_indep [NeZero d] (hlam : 0 < lam) (u : Site d → ℕ)
    (A B : Set (Site d → ℕ → Instr d)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hloc : ∀ ins ins', (∀ y k, k < u y → ins y k = ins' y k) → ins ∈ A → ins' ∈ A) :
    instrMeasure d lam (A ∩ shiftIns d u ⁻¹' B)
      = instrMeasure d lam A * instrMeasure d lam (shiftIns d u ⁻¹' B) := by
  set m : Site d × ℕ → MeasurableSpace (Site d → ℕ → Instr d) := fun p =>
    MeasurableSpace.comap (fun ins => ins p.1 p.2) inferInstance with hm
  have hle : ∀ p, m p ≤ MeasurableSpace.pi := fun p =>
    Measurable.comap_le (show Measurable fun ins : Site d → ℕ → Instr d => ins p.1 p.2 from
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  have hind : iIndep m (instrMeasure d lam) :=
    (iIndepFun_iff_iIndep _ _ _).1 (iIndepFun_entries lam hlam)
  set S : Set (Site d × ℕ) := {p | p.2 < u p.1} with hS
  have key := indep_iSup_of_disjoint hle hind (disjoint_compl_right (a := S))
  have entry : ∀ (T : Set (Site d × ℕ)) (p : Site d × ℕ), p ∈ T →
      Measurable[⨆ q ∈ T, m q] fun ins : Site d → ℕ → Instr d => ins p.1 p.2 := fun T p hp =>
    Measurable.of_comap_le (le_iSup₂ (f := fun q (_ : q ∈ T) => m q) p hp)
  set e : (Site d → ℕ → Instr d) → Site d → ℕ → Instr d :=
    fun ins y k => if k < u y then ins y k else none with he
  have hem : Measurable[⨆ q ∈ S, m q] e := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ S, m q) _ _ fun k => ?_
    by_cases hk : k < u y
    · have : (fun ins => e ins y k) = fun ins => ins y k := funext fun _ => ite_eq_left hk
      rw [this]
      exact entry S (y, k) hk
    · have : (fun ins => e ins y k) = fun _ => none := funext fun _ => ite_eq_right hk
      rw [this]
      exact measurable_const
  have hsm : Measurable[⨆ q ∈ Sᶜ, m q] (shiftIns d u) := by
    refine @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun y =>
      @Measurable.of_eval _ _ _ (⨆ q ∈ Sᶜ, m q) _ _ fun k => ?_
    refine entry Sᶜ (y, u y + k) ?_
    change ¬ u y + k < u y
    omega
  have eA : A = e ⁻¹' A := by
    ext ins
    have h1 : ∀ y k, k < u y → ins y k = e ins y k := fun y k hk => (ite_eq_left hk).symm
    exact ⟨hloc ins (e ins) h1, hloc (e ins) ins fun y k hk => (h1 y k hk).symm⟩
  have mA : MeasurableSet[⨆ q ∈ S, m q] A := by
    rw [eA]
    exact hem hA
  exact (Indep_iff _ _ _).1 key A _ mA (hsm hB)

end

/-! ### The piece -/

theorem FillShift_holds : FillShift := by
  intro d _ lam hlam V h hfin
  have := isProbabilityMeasure_instrMeasure (d := d) lam hlam
  set μ := instrMeasure d lam with hμ
  set T : (Site d → ℕ → Instr d) → Site d → ℕ → Instr d :=
    fun ins => shiftIns d (fun y => (fillOdo d V (h, ins) y).toNat) ins with hTdef
  have hT : Measurable T := by
    refine Measurable.of_eval fun y => Measurable.of_eval fun k => ?_
    have h1 : Measurable fun p : (Site d → ℕ → Instr d) × ℕ => p.1 y (p.2 + k) :=
      measurable_from_prod_countable_left fun n =>
        (measurable_pi_apply (n + k)).comp (measurable_pi_apply y)
    have h2 : Measurable fun ins : Site d → ℕ → Instr d => (fillOdo d V (h, ins) y).toNat :=
      (measurable_of_countable ENat.toNat).comp (measurable_fillOdo V h y)
    exact h1.comp (measurable_id.prodMk h2)
  refine ⟨hT, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply hT hB]
  set uf : (V → ℕ) → Site d → ℕ := fun f y => if hy : y ∈ V then f ⟨y, hy⟩ else 0 with huf
  set F : (V → ℕ) → Set (Site d → ℕ → Instr d) := fun f => filled d V h (uf f) with hF
  have hFm : ∀ f, MeasurableSet (F f) := fun f => measurableSet_filled V h (uf f)
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro f g hfg
    refine Set.disjoint_left.2 fun ins h1 h2 => hfg (funext fun v => ?_)
    have e := ((mem_filled_iff V h _ ins).1 h1 v).symm.trans ((mem_filled_iff V h _ ins).1 h2 v)
    have e' : uf f v = uf g v := by exact_mod_cast e
    simpa [huf, v.2] using e'
  have hcover : ∀ᵐ ins ∂μ, ins ∈ ⋃ f, F f := by
    filter_upwards [hfin] with ins hins
    obtain ⟨l, hl, hmax⟩ := fill_max V (h, ins) fun x =>
      ne_top_of_le_ne_top (hins x) (fillOdo_le_odoV V (h, ins) x)
    refine Set.mem_iUnion.2 ⟨fun v => l.count (v : Site d), (mem_filled_iff V h _ ins).2 fun x => ?_⟩
    rw [hmax x]
    by_cases hx : x ∈ V
    · simp only [huf, dite_eq_left hx]
    · have h0 : fillOdo d V (h, ins) x = 0 := by
        refine le_antisymm (le_trans (fillOdo_le_odoV V (h, ins) x) ?_) zero_le
        rw [odoV_eq_zero_of_notMem _ hx]
      rw [← hmax x, h0]
      simp only [huf, dite_eq_right hx, Nat.cast_zero]
  have hnull : μ (⋃ f, F f)ᶜ = 0 := by
    rw [← ae_iff.1 hcover]
    rfl
  have split : ∀ A : Set (Site d → ℕ → Instr d), MeasurableSet A → μ A = ∑' f, μ (F f ∩ A) := by
    intro A hA
    have e : (⋃ f, F f) ∩ A = ⋃ f, F f ∩ A := Set.iUnion_inter _ _
    rw [← measure_iUnion (fun f g hfg => (hdisj hfg).mono Set.inter_subset_left
      Set.inter_subset_left) (fun f => (hFm f).inter hA), ← e]
    exact (Measure.measure_inter_eq_of_ae hcover).symm
  have one : ∑' f, μ (F f) = 1 := by
    have := split Set.univ MeasurableSet.univ
    simp only [Set.inter_univ, measure_univ] at this
    exact this.symm
  have each : ∀ f, μ (F f ∩ T ⁻¹' B) = μ (F f) * μ B := by
    intro f
    have e : F f ∩ T ⁻¹' B = F f ∩ shiftIns d (uf f) ⁻¹' B := by
      ext ins
      refine and_congr_right fun hins => ?_
      have eu : (fun y => (fillOdo d V (h, ins) y).toNat) = uf f := funext fun y => by
        rw [(mem_filled_iff V h _ ins).1 hins y, ENat.toNat_natCast]
      simp only [Set.mem_preimage, hTdef, eu]
    have pres := shiftIns_preserving (d := d) lam hlam (uf f)
    rw [e, fresh_indep lam hlam (uf f) (F f) B (hFm f) hB
      (fun ins ins' hi => filled_local V h (uf f) ins ins' hi),
      pres.measure_preimage hB.nullMeasurableSet]
  rw [split _ (hT hB), tsum_congr each, ENNReal.tsum_mul_right, one, one_mul]

end ArwPoint
