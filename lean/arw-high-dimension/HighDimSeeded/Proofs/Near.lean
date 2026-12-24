/-
Close relatives seldom meet: the steps of the vertices of the generation `T + h` are integrated
out, the marks of the earlier generations being fixed.
-/
import HighDimSeeded.Proofs.Shared.Close

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

variable {d : ℕ}

/-- A function of the marks at the vertices of `s` is measurable. -/
lemma Near_meas {γ : Type*} [MeasurableSpace γ] (f : Marks d → γ) (s : Finset ℕ)
    (hf : ∀ ω ω' : Marks d, (∀ i ∈ s, ω i = ω' i) → f ω = f ω') :
    Measurable[Filtration.piFinset s] f ∧ Measurable f := by
  classical
  let e : (s → Mark d) → Marks d := fun y i =>
    if hi : i ∈ s then y ⟨i, hi⟩ else (0, false, false, false)
  have h1 : f = (f ∘ e) ∘ s.restrict := by
    funext ω
    refine hf _ _ fun i hi => ?_
    simp [e, hi, Finset.restrict]
  have h2 : Measurable (f ∘ e) := measurable_of_countable _
  constructor
  · rw [h1]
    exact h2.comp (comap_measurable _)
  · rw [h1]
    exact h2.comp (Finset.measurable_restrict s)

/-- Comparison of two integrals through the integrals over the coordinates in `V`. -/
lemma Near_marg (lam r : ℝ) (s V : Finset ℕ) (hV : V ⊆ s) (f g : Marks d → ℝ≥0∞)
    (hf : Measurable[Filtration.piFinset s] f) (hf' : Measurable f)
    (hg : Measurable[Filtration.piFinset s] g) (hg' : Measurable g)
    (H : ∀ x, lmarginal (fun _ => markLaw d lam r 1) V f x
      ≤ lmarginal (fun _ => markLaw d lam r 1) V g x) :
    ∫⁻ ω, f ω ∂marksLaw d lam r 1 ≤ ∫⁻ ω, g ω ∂marksLaw d lam r 1 := by
  let x0 : Marks d := fun _ => (0, false, false, false)
  unfold marksLaw
  rw [lintegral_infinitePi_of_piFinset _ hf x0,
    lintegral_infinitePi_of_piFinset _ hg x0]
  have e : s = (s \ V) ∪ V := (Finset.sdiff_union_of_subset hV).symm
  rw [e, lmarginal_union _ f hf' Finset.sdiff_disjoint,
    lmarginal_union _ g hg' Finset.sdiff_disjoint]
  exact lmarginal_mono H x0

lemma Near_step_le (hd : 0 < d) (z : Site d) : stepLaw d {z} ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hinj : Function.Injective fun e : Fin d × Bool => nbr (0 : Site d) e := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [nbr, Pi.zero_apply, zero_add] at h
    have hij : i = j := by
      by_contra hne
      have := congrFun h i
      rw [Function.update_self, Function.update_of_ne hne] at this
      cases a <;> simp at this
    subst hij
    have := congrFun h i
    rw [Function.update_self, Function.update_self] at this
    cases a <;> cases b <;> simp_all
  unfold stepLaw
  rw [ite_eq_left hd, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
  refine mul_le_of_le_one_right' ?_
  simp only [Measure.dirac_apply, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  rw [Finset.sum_boole]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_one.2 fun a ha b hb => ?_)) Nat.cast_one.le
  rw [Finset.mem_filter] at ha hb
  exact hinj (ha.2.trans hb.2.symm)

/-- One collision has probability at most `1 / (2 d)`. -/
lemma Near_collide (hd : 0 < d) (lam r : ℝ) (V : Finset ℕ) (u v : ℕ) (hv : v ∈ V)
    (hne : u ≠ v) (hgen : gen u ≤ gen v) (x : Marks d) :
    lmarginal (fun _ => markLaw d lam r 1) V
        ({ω : Marks d | pos ω u = pos ω v}.indicator 1) x ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h0 : gen 0 = 0 := by simp [gen, Nat.log2_def]
    have h1 := VStep.gen_bounds u
    have h2 : gen u = 0 := by omega
    rw [h2] at h1
    simp at h1
    exact hne h1
  have hE : MeasurableSet {ω : Marks d | pos ω u = pos ω v} := by
    have : {ω : Marks d | pos ω u = pos ω v}
        = (fun ω : Marks d => (pos ω u, pos ω v)) ⁻¹' {p | p.1 = p.2} := rfl
    rw [this]
    exact ((TailJ_pos_meas u).prodMk (TailJ_pos_meas v)) MeasurableSet.of_discrete
  have hbound : ∀ y : Marks d, ∫⁻ m, ({ω : Marks d | pos ω u = pos ω v}.indicator 1)
      (Function.update y v m) ∂markLaw d lam r 1 ≤ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
    intro y
    have hg := Close_gen_parent hv0
    have hpv : parent v ≠ v := fun h => by rw [h] at hg; omega
    have hsub : ∀ m : Mark d, ({ω : Marks d | pos ω u = pos ω v}.indicator
        (1 : Marks d → ℝ≥0∞)) (Function.update y v m)
        ≤ (({pos y u - pos y (parent v)} : Set (Site d)) ×ˢ Set.univ).indicator
            (1 : Mark d → ℝ≥0∞) m := by
      intro m
      by_cases hm : Function.update y v m ∈ {ω : Marks d | pos ω u = pos ω v}
      swap
      · rw [Set.indicator_of_notMem hm]
        exact zero_le
      rw [Set.indicator_of_mem hm]
      have h1 : pos (Function.update y v m) u = pos y u := by
        refine Close_pos_agree _ _ u fun i hi => Function.update_of_ne ?_ _ _
        rintro rfl
        rcases hi with hi | hi
        · omega
        · exact hne hi.symm
      have h2 : pos (Function.update y v m) (parent v) = pos y (parent v) := by
        refine Close_pos_agree _ _ _ fun i hi => Function.update_of_ne ?_ _ _
        rintro rfl
        rcases hi with hi | hi
        · omega
        · exact hpv hi.symm
      have h3 : pos (Function.update y v m) u = pos (Function.update y v m) v := hm
      rw [h1, Close_pos_succ _ hv0, h2, Function.update_self] at h3
      have : m ∈ ({pos y u - pos y (parent v)} : Set (Site d)) ×ˢ Set.univ := by
        refine ⟨?_, trivial⟩
        rw [Set.mem_singleton_iff, h3]
        abel
      rw [Set.indicator_of_mem this]
      exact le_rfl
    refine le_trans (lintegral_mono hsub) ?_
    rw [lintegral_indicator_one MeasurableSet.of_discrete]
    unfold markLaw
    rw [Measure.prod_prod, measure_univ, mul_one]
    exact Near_step_le hd _
  have e : V = insert v (V.erase v) := (Finset.insert_erase hv).symm
  rw [e, lmarginal_insert' _ (measurable_one.indicator hE) (Finset.notMem_erase v V)]
  refine le_trans (lmarginal_mono (g := fun _ => ((2 * d : ℕ) : ℝ≥0∞)⁻¹) hbound x) ?_
  unfold lmarginal
  rw [lintegral_const, measure_univ, mul_one]

/-! ## Dependence on the marks -/

lemma Near_alive_agree (g : ℕ) (ω ω' : Marks d) (h1 : ∀ i, gen i < g → ω i = ω' i)
    (h2 : ∀ i, gen i = g → (ω i).2.2.2 = (ω' i).2.2.2) (v : ℕ) (hv : gen v ≤ g) :
    Alive true ⊤ ω v ↔ Alive true ⊤ ω' v := by
  unfold Alive
  rcases hv.lt_or_eq with hv | hv
  · rw [TailJ_data_congr true ⊤ ω ω' v fun i hi => h1 i ((Close_gen_mono hi).trans_lt hv)]
  by_cases h0 : v = 0
  · subst h0
    rw [data.eq_def true ⊤ ω 0, data.eq_def true ⊤ ω' 0]
    simp
  have hg := Close_gen_parent h0
  have hp : data true ⊤ ω (parent v) = data true ⊤ ω' (parent v) :=
    TailJ_data_congr true ⊤ ω ω' _ fun i hi =>
      h1 i ((Close_gen_mono hi).trans_lt (by omega))
  rw [data.eq_def true ⊤ ω v, data.eq_def true ⊤ ω' v]
  simp only [h0, dite_false, hp, h1 (parent v) (by omega), h2 v hv]

open scoped Classical in
lemma Near_Ng_agree (g : ℕ) (ω ω' : Marks d) (h1 : ∀ i, gen i < g → ω i = ω' i)
    (h2 : ∀ i, gen i = g → (ω i).2.2.2 = (ω' i).2.2.2) (j : ℕ) (hj : j ≤ g) :
    Ng ω j = Ng ω' j := by
  unfold Ng
  refine congrArg _ (Finset.filter_congr fun v hv => ?_)
  rw [Close_mem_genSet] at hv
  exact Near_alive_agree g ω ω' h1 h2 v (hv ▸ hj)

lemma Near_stop_iff (k h t : ℕ) (ω ω' : Marks d) (H : ∀ j ≤ t + h, Ng ω j = Ng ω' j) :
    stopT k h ω = t ↔ stopT k h ω' = t := by
  unfold stopT
  rw [Nat.find_eq_iff, Nat.find_eq_iff, H _ le_rfl]
  refine and_congr_right fun _ => forall₂_congr fun n hn => ?_
  rw [H (n + h) (by omega)]

open scoped Classical in
theorem NearStmt_holds : NearStmt := by
  intro d lam r k h hd
  set μ := marksLaw d lam r 1 with hμ
  set c : ℝ≥0∞ := (Qh h : ℝ≥0∞) / ((2 * d : ℕ) : ℝ≥0∞) with hc
  have h2d : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by omega : 2 * d ≠ 0)
  set B : ℕ → Set (Marks d) := fun t =>
    {ω | stopT k h ω = t ∧ (2 * d) ^ m₀ k ≤ Ng ω (t + h)} with hB
  set A : ℕ → Set (Marks d) := fun t =>
    {ω | ω ∈ B t ∧ Ng ω (t + h) < 2 * nearCount h (t + h) ω} with hA
  have key : ∀ t, μ (A t) ≤ c * μ (B t) ∧ MeasurableSet (B t) := by
    intro t
    set g := t + h with hg
    set s : Finset ℕ := Finset.range (2 ^ (g + 1) - 1) with hs
    set V : Finset ℕ := genSet g with hV
    have hmem : ∀ i, gen i ≤ g → i ∈ s := fun i hi =>
      Finset.mem_range.2 ((VStep.gen_lt_iff i (g + 1)).2 (by omega))
    have hVs : V ⊆ s := fun i hi => hmem i ((Close_mem_genSet i g).1 hi).le
    have hsame : ∀ ω ω' : Marks d, (∀ i ∈ s, ω i = ω' i) →
        (∀ i, gen i < g → ω i = ω' i) ∧ (∀ i, gen i = g → (ω i).2.2.2 = (ω' i).2.2.2) :=
      fun ω ω' H => ⟨fun i hi => H i (hmem i hi.le), fun i hi => by rw [H i (hmem i hi.le)]⟩
    have hBiff : ∀ ω ω' : Marks d, (∀ i, gen i < g → ω i = ω' i) →
        (∀ i, gen i = g → (ω i).2.2.2 = (ω' i).2.2.2) → (ω ∈ B t ↔ ω' ∈ B t) := by
      intro ω ω' h1 h2
      have hN := Near_Ng_agree g ω ω' h1 h2
      simp only [hB, Set.mem_ofPred_eq]
      rw [Near_stop_iff k h t ω ω' hN, hN _ le_rfl]
    have hAdep : ∀ ω ω' : Marks d, (∀ i ∈ s, ω i = ω' i) → (ω ∈ A t ↔ ω' ∈ A t) := by
      intro ω ω' H
      obtain ⟨h1, h2⟩ := hsame ω ω' H
      have hpos : ∀ u, gen u ≤ g → pos ω u = pos ω' u := fun u hu =>
        Close_pos_agree _ _ u fun i hi => H i (hmem i (by
          rcases hi with hi | rfl <;> omega))
      have hal := Near_alive_agree g ω ω' h1 h2
      have hnc : nearCount h g ω = nearCount h g ω' := by
        unfold nearCount
        refine congrArg _ (Finset.filter_congr fun v hv => ?_)
        rw [Close_mem_genSet] at hv
        unfold NearHit
        refine and_congr (hal v hv.le) (exists_congr fun u => and_congr_right fun _ =>
          and_congr_right fun hu => ?_)
        rw [hal u hu, hpos u hu, hpos v hv.le]
      simp only [hA, Set.mem_ofPred_eq]
      rw [← hg, hBiff ω ω' h1 h2, Near_Ng_agree g ω ω' h1 h2 g le_rfl, hnc]
    have hind : ∀ (S : Set (Marks d)), (∀ ω ω' : Marks d, (∀ i ∈ s, ω i = ω' i) →
        (ω ∈ S ↔ ω' ∈ S)) →
        Measurable[Filtration.piFinset s] (S.indicator (1 : Marks d → ℝ≥0∞)) ∧
          Measurable (S.indicator (1 : Marks d → ℝ≥0∞)) ∧ MeasurableSet S := by
      intro S hS
      have h1 := Near_meas (S.indicator (1 : Marks d → ℝ≥0∞)) s fun ω ω' H => by
        simp only [Set.indicator_apply, hS ω ω' H, Pi.one_apply]
      have h2 := (Near_meas (fun ω : Marks d => decide (ω ∈ S)) s fun ω ω' H => by
        simp only [hS ω ω' H]).2
      refine ⟨h1.1, h1.2, ?_⟩
      have : S = (fun ω : Marks d => decide (ω ∈ S)) ⁻¹' {true} := by
        ext ω
        simp
      rw [this]
      exact h2 (measurableSet_singleton _)
    obtain ⟨mA, mA', sA⟩ := hind (A t) hAdep
    obtain ⟨mB, mB', sB⟩ := hind (B t) fun ω ω' H =>
      hBiff ω ω' (hsame ω ω' H).1 (hsame ω ω' H).2
    refine ⟨?_, sB⟩
    have hrhs : c * μ (B t) = ∫⁻ ω, c * (B t).indicator 1 ω ∂μ := by
      rw [lintegral_const_mul c mB', lintegral_indicator_one sB]
    rw [hrhs, ← lintegral_indicator_one sA, hμ]
    refine Near_marg lam r s V hVs _ _ mA mA' (mB.const_mul c) (mB'.const_mul c) fun x => ?_
    set ν := Measure.pi (fun _ : V => markLaw d lam r 1) with hν
    set x' : Marks d := fun i =>
      if i ∈ V then ((x i).1, (x i).2.1, (x i).2.2.1, true) else x i with hx'
    have hret : ∀ᵐ y ∂ν, ∀ i : V, (y i).2.2.2 = true := by
      rw [ae_all_iff]
      intro i
      have hmark : ∀ᵐ m ∂markLaw d lam r 1, m.2.2.2 = true := by
        have h1 : ∀ᵐ b ∂coin01 1, b = true := by
          have : coin01 1 = Measure.dirac true := by
            simp [coin01, ArwThreshold.coin]
          rw [this, ae_dirac_eq]
          exact rfl
        unfold markLaw
        exact Measure.quasiMeasurePreserving_snd.ae
          (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h1))
      exact (measurePreserving_eval (fun _ : V => markLaw d lam r 1) i).quasiMeasurePreserving.ae
        hmark
    have hz : ∀ y : V → Mark d, (∀ i : V, (y i).2.2.2 = true) →
        (∀ i, gen i < g → Function.updateFinset x V y i = x' i) ∧
        (∀ i, gen i = g → (Function.updateFinset x V y i).2.2.2 = (x' i).2.2.2) := by
      intro y hy
      constructor
      · intro i hi
        have : i ∉ V := fun h' => by
          rw [hV, Close_mem_genSet] at h'
          omega
        simp [Function.updateFinset, hx', this]
      · intro i hi
        have : i ∈ V := (Close_mem_genSet i g).2 hi
        simp [Function.updateFinset, hx', this, hy ⟨i, this⟩]
    unfold lmarginal
    rw [← hν]
    by_cases hBx : x' ∈ B t
    swap
    · refine le_trans (le_of_eq (lintegral_congr_ae (g := fun _ => 0) ?_)) (by simp)
      filter_upwards [hret] with y hy
      have : Function.updateFinset x V y ∉ A t := fun h' =>
        hBx ((hBiff _ _ (hz y hy).1 (hz y hy).2).1 h'.1)
      rw [Set.indicator_of_notMem this]
    have hR : ∫⁻ y, c * (B t).indicator 1 (Function.updateFinset x V y) ∂ν = c := by
      have : ∫⁻ y, c * (B t).indicator 1 (Function.updateFinset x V y) ∂ν = ∫⁻ _, c ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hret] with y hy
        rw [Set.indicator_of_mem ((hBiff _ _ (hz y hy).1 (hz y hy).2).2 hBx), Pi.one_apply,
          mul_one]
      rw [this, lintegral_const, measure_univ, mul_one]
    rw [hR]
    set n := Ng x' g with hn
    have hn0 : n ≠ 0 := by
      have h1 : (2 * d) ^ m₀ k ≤ n := hBx.2
      have h2 : 0 < (2 * d) ^ m₀ k := pow_pos (by omega) _
      omega
    set W : Finset ℕ := V.filter fun v => Alive true ⊤ x' v with hW
    have hWn : W.card = n := rfl
    set K := ∑ j ∈ Finset.range (8 * Sh h + 1), 3 ^ j with hK
    set R : ℕ → Finset ℕ := fun v =>
      (Close_ball (8 * Sh h) v).filter fun u => u ≠ v ∧ gen u ≤ g with hRd
    set E : ℕ → ℕ → Marks d → ℝ≥0∞ := fun u v =>
      {ω : Marks d | pos ω u = pos ω v}.indicator 1 with hEd
    have hEm : ∀ u v, Measurable fun y : V → Mark d => E u v (Function.updateFinset x V y) :=
      fun u v => measurable_of_countable _
    have hpt : ∀ᵐ y ∂ν, (n : ℝ≥0∞) * (A t).indicator 1 (Function.updateFinset x V y)
        ≤ 2 * ∑ v ∈ W, ∑ u ∈ R v, E u v (Function.updateFinset x V y) := by
      filter_upwards [hret] with y hy
      set z := Function.updateFinset x V y with hzd
      by_cases hzA : z ∈ A t
      swap
      · rw [Set.indicator_of_notMem hzA, mul_zero]
        exact zero_le
      rw [Set.indicator_of_mem hzA, Pi.one_apply, mul_one]
      have h1 := (hz y hy).1
      have h2 := (hz y hy).2
      have hNz : Ng z g = n := Near_Ng_agree g z x' h1 h2 g le_rfl
      have hlt : n < 2 * nearCount h g z := hNz ▸ hzA.2
      have hcount : (nearCount h g z : ℝ≥0∞) ≤ ∑ v ∈ W, ∑ u ∈ R v, E u v z := by
        have hsub : (V.filter fun v => Alive true ⊤ z v ∧ NearHit h g z v)
            = W.filter fun v => NearHit h g z v := by
          rw [hW, Finset.filter_filter]
          refine Finset.filter_congr fun v hv => and_congr_left' ?_
          rw [hV, Close_mem_genSet] at hv
          exact Near_alive_agree g z x' h1 h2 v hv.le
        unfold nearCount
        rw [← hV, hsub, ← Finset.sum_boole]
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with hN
        swap
        · exact zero_le
        obtain ⟨u, hne, hgu, _, hcl, hp⟩ := hN
        have huR : u ∈ R v := Finset.mem_filter.2 ⟨Close_mem_ball hcl, hne, hgu⟩
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) huR)
        rw [hEd]
        exact le_of_eq (Set.indicator_of_mem (s := {ω : Marks d | pos ω u = pos ω v}) hp 1).symm
      calc (n : ℝ≥0∞) ≤ 2 * (nearCount h g z : ℝ≥0∞) := by exact_mod_cast hlt.le
        _ ≤ _ := mul_le_mul_right hcount 2
    have hint := lintegral_mono_ae hpt
    have hAm : Measurable fun y : V → Mark d =>
        (A t).indicator (1 : Marks d → ℝ≥0∞) (Function.updateFinset x V y) :=
      measurable_of_countable _
    rw [lintegral_const_mul _ hAm, lintegral_const_mul _ (by
        exact measurable_of_countable _), lintegral_finsetSum _ (fun v _ => by
        exact measurable_of_countable _)] at hint
    have hsum : ∑ v ∈ W, ∫⁻ y, ∑ u ∈ R v, E u v (Function.updateFinset x V y) ∂ν
        ≤ (n : ℝ≥0∞) * ((K : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹) := by
      rw [← hWn, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv => ?_
      have hvV : v ∈ V := (Finset.mem_filter.1 hv).1
      have hgv : gen v = g := (Close_mem_genSet v g).1 hvV
      rw [lintegral_finsetSum _ (fun u _ => hEm u v)]
      have hcard : (R v).card ≤ K := (Finset.card_filter_le _ _).trans (Close_card_ball _ _)
      refine le_trans (Finset.sum_le_card_nsmul _ _ ((2 * d : ℕ) : ℝ≥0∞)⁻¹ fun u hu => ?_) ?_
      · rw [hRd] at hu
        obtain ⟨-, hne, hgu⟩ := Finset.mem_filter.1 hu
        exact Near_collide hd lam r V u v hvV hne (hgv ▸ hgu) x
      · rw [nsmul_eq_mul]
        exact mul_le_mul_left (by exact_mod_cast hcard) _
    have hfin : (n : ℝ≥0∞) * ∫⁻ y, (A t).indicator 1 (Function.updateFinset x V y) ∂ν
        ≤ (n : ℝ≥0∞) * c := by
      refine hint.trans (le_trans (mul_le_mul_right hsum 2) ?_)
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      rw [hc, div_eq_mul_inv, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      have : 2 * K ≤ Qh h := by
        unfold Qh
        omega
      exact_mod_cast this
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hn0) (ENNReal.natCast_ne_top n)).1 hfin
  -- the sum over the value of the stopping time
  set I := Finset.range ((2 * d) ^ a₀ k + 1) with hI
  have hstop : ∀ ω : Marks d, stopT k h ω ∈ I := fun ω => by
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    unfold stopT
    exact Nat.find_le (Or.inr (Or.inr rfl))
  have hU : {ω : Marks d | Up k h ω} = ⋃ t ∈ I, B t := by
    ext ω
    simp only [Set.mem_iUnion, hB, Set.mem_ofPred_eq, Up]
    constructor
    · intro hu
      exact ⟨_, hstop ω, rfl, hu⟩
    · rintro ⟨t, -, rfl, hu⟩
      exact hu
  have hL : {ω : Marks d | Up k h ω ∧ Ng ω (stopT k h ω + h)
      < 2 * nearCount h (stopT k h ω + h) ω} = ⋃ t ∈ I, A t := by
    ext ω
    simp only [Set.mem_iUnion, hA, hB, Set.mem_ofPred_eq, Up]
    constructor
    · rintro ⟨hu, hlt⟩
      exact ⟨_, hstop ω, ⟨rfl, hu⟩, hlt⟩
    · rintro ⟨t, -, ⟨rfl, hu⟩, hlt⟩
      exact ⟨hu, hlt⟩
  have hmain : μ (⋃ t ∈ I, A t) ≤ c * μ (⋃ t ∈ I, B t) := by
    rw [measure_biUnion_finset (s := I) (f := B) (fun a _ b _ hab => ?_) (fun t _ => (key t).2),
      Finset.mul_sum]
    · exact (measure_biUnion_finset_le I A).trans (Finset.sum_le_sum fun t _ => (key t).1)
    · exact Set.disjoint_left.2 fun ω ha hb => hab (ha.1.symm.trans hb.1)
  rw [hL, hU]
  have hctop : c ≠ ∞ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) h2d
  have hprob : IsProbabilityMeasure μ := by
    rw [hμ]; unfold marksLaw; infer_instance
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hctop (measure_ne_top μ _)) hmain
  rw [ENNReal.toReal_mul] at this
  have hcr : c.toReal = (Qh h : ℝ) / (2 * d) := by
    rw [hc, ENNReal.toReal_div]
    simp
  rw [hcr] at this
  exact this

end ArwHighDim.Seeded
