/-
`q` repeated coordinate axes in the retention tree cost a factor `O(D^{-q})`.  The retention tree
reads the retention bits only.  The indicator of `q` repetitions is at most a sum over `q` pairs of
vertices, the later ones distinct, of the event that each pair steps along one axis.  Given that the
vertices involved are retained, their steps are independent and uniform, and `q` of the axes are
determined by earlier ones.
-/
import HighDimSeeded.UpperReturns
import HighDimSeeded.Proofs.PointBound

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

namespace AxisRep

open ArwHighDim.LoopAux

/-! ### The ancestors of a vertex -/

private lemma iter_le (m k : ℕ) : parent^[m] k ≤ k - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    unfold parent at ih ⊢
    omega

/-- The vertices whose retention bits decide whether `k` is retained. -/
private def anc (k : ℕ) : Finset ℕ :=
  ((Finset.range (k + 1)).image fun m => parent^[m] k).filter (· ≠ 0)

private lemma self_mem_anc {k : ℕ} (hk : k ≠ 0) : k ∈ anc k :=
  Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos k), rfl⟩, hk⟩

private lemma retained_iff {d : ℕ} (ω : Marks d) (k : ℕ) :
    Retained ω k ↔ ∀ c ∈ anc k, (ω c).2.2.2 = true := by
  constructor
  · intro h c hc
    obtain ⟨hc1, hc0⟩ := Finset.mem_filter.1 hc
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hc1
    exact h m hc0
  · intro h m hm
    refine h _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨m, Finset.mem_range.2 ?_, rfl⟩, hm⟩)
    have := iter_le m k
    omega

/-! ### Measurability -/

private def Share {d : ℕ} (ω : Marks d) (j k : ℕ) : Prop :=
  ∃ i : Fin d, (ω j).1 i ≠ 0 ∧ (ω k).1 i ≠ 0

private lemma meas_bit {d : ℕ} (c : ℕ) : MeasurableSet {ω : Marks d | (ω c).2.2.2 = true} := by
  have h : Measurable fun ω : Marks d => (ω c).2.2.2 :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply c)
  exact h (measurableSet_singleton true)

private lemma meas_retained {d : ℕ} (k : ℕ) : MeasurableSet {ω : Marks d | Retained ω k} := by
  have : {ω : Marks d | Retained ω k} = ⋂ c ∈ anc k, {ω : Marks d | (ω c).2.2.2 = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, retained_iff]
  rw [this]
  exact Finset.measurableSet_biInter _ fun c _ => meas_bit c

private lemma meas_share {d : ℕ} (j k : ℕ) : MeasurableSet {ω : Marks d | Share ω j k} := by
  have h : ∀ (c : ℕ) (i : Fin d), MeasurableSet {ω : Marks d | (ω c).1 i ≠ 0} := by
    intro c i
    have h : Measurable fun ω : Marks d => (ω c).1 i :=
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply c))
    exact (h (measurableSet_singleton 0)).compl
  have : {ω : Marks d | Share ω j k} =
      ⋃ i : Fin d, {ω : Marks d | (ω j).1 i ≠ 0} ∩ {ω : Marks d | (ω k).1 i ≠ 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Share]
  rw [this]
  exact MeasurableSet.iUnion fun i => (h j i).inter (h k i)

/-! ### The law of the marks -/

private lemma stp_injective {d : ℕ} : Function.Injective (stp : Fin d × Bool → Site d) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have h1 := congrFun h i
  simp only [stp, Pi.single_eq_same] at h1
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same] at h1
    cases a <;> cases b <;> simp_all [sg]
  · rw [Pi.single_eq_of_ne hij] at h1
    cases a <;> simp [sg] at h1

private lemma stp_ne {d : ℕ} (t : Fin d × Bool) (i : Fin d) : stp t i ≠ 0 ↔ i = t.1 := by
  by_cases h : i = t.1
  · subst h
    rcases t with ⟨k, b⟩
    cases b <;> simp [stp, sg]
  · simp [stp, h]

private lemma markLaw_bit (d : ℕ) (lam r p : ℝ) :
    markLaw d lam r p {m | m.2.2.2 = true} = coin01 p {true} := by
  have : {m : Mark d | m.2.2.2 = true} =
      Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {true})) := by
    ext m
    simp
  rw [this, markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul]

private lemma stepLaw_stp {d : ℕ} (hd : 0 < d) (t : Fin d × Bool) :
    stepLaw d {stp t} = ((2 * d : ℕ) : ℝ≥0∞)⁻¹ := by
  have hm : Measurable (stp : Fin d × Bool → Site d) := measurable_of_countable _
  rw [PointBound.stepLaw_eq_map hd, Measure.map_apply hm (measurableSet_singleton _)]
  have : stp ⁻¹' {stp t} = ({t} : Set (Fin d × Bool)) := by
    ext s
    simp [stp_injective.eq_iff]
  rw [this, PointBound.unif_singleton]

private lemma markLaw_step {d : ℕ} (lam r p : ℝ) (hd : 0 < d) (t : Fin d × Bool) :
    markLaw d lam r p {m | m.1 = stp t ∧ m.2.2.2 = true} =
      ((2 * d : ℕ) : ℝ≥0∞)⁻¹ * coin01 p {true} := by
  have : {m : Mark d | m.1 = stp t ∧ m.2.2.2 = true} =
      {stp t} ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {true})) := by
    ext m
    simp
  rw [this, markLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, stepLaw_stp hd]
  simp only [measure_univ, one_mul]

private lemma markLaw_bad {d : ℕ} (lam r p : ℝ) (hd : 0 < d) :
    markLaw d lam r p {m | ∀ t, m.1 ≠ stp t} = 0 := by
  have hm : Measurable (stp : Fin d × Bool → Site d) := measurable_of_countable _
  have : {m : Mark d | ∀ t, m.1 ≠ stp t} = (Set.range stp)ᶜ ×ˢ Set.univ := by
    ext m
    simp [eq_comm]
  have h0 : stepLaw d (Set.range (stp : Fin d × Bool → Site d))ᶜ = 0 := by
    rw [PointBound.stepLaw_eq_map hd, Measure.map_apply hm (Set.to_countable _).measurableSet]
    have : stp ⁻¹' (Set.range (stp : Fin d × Bool → Site d))ᶜ = ∅ := by
      ext s
      simp
    rw [this, measure_empty]
  rw [this, markLaw, Measure.prod_prod, h0, zero_mul]

/-! ### Counting the step words -/

private lemma card_good {d q : ℕ} (U : Finset ℕ) (j k : Fin q → ℕ) (hj : ∀ l, j l ∈ U)
    (hk : ∀ l, k l ∈ U) (hlt : ∀ l, j l < k l) (hinj : Function.Injective k) :
    q ≤ U.card ∧
      (Finset.univ.filter fun e : U → Fin d × Bool =>
        ∀ l, (e ⟨j l, hj l⟩).1 = (e ⟨k l, hk l⟩).1).card ≤
        (2 * d) ^ (U.card - q) * 2 ^ q := by
  have hsub : Finset.univ.image k ⊆ U := fun c hc => by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hc
    exact hk l
  have hcard : (Finset.univ.image k).card = q := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard ▸ Finset.card_le_card hsub, ?_⟩
  set V := U \ Finset.univ.image k with hV
  have hVU : ∀ c ∈ V, c ∈ U := fun c hc => (Finset.mem_sdiff.1 hc).1
  let f : (U → Fin d × Bool) → (V → Fin d × Bool) × (Fin q → Bool) := fun e =>
    (fun c => e ⟨c.1, hVU c.1 c.2⟩, fun l => (e ⟨k l, hk l⟩).2)
  have hV' : V.card = U.card - q := by rw [hV, Finset.card_sdiff_of_subset hsub, hcard]
  have htot : (Finset.univ : Finset ((V → Fin d × Bool) × (Fin q → Bool))).card =
      (2 * d) ^ (U.card - q) * 2 ^ q := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe, hV', mul_comm d 2]
  rw [← htot]
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) fun e he e' he' h => ?_
  rw [Finset.coe_filter] at he he'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have key : ∀ c (hc : c ∈ U), e ⟨c, hc⟩ = e' ⟨c, hc⟩ := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc
      by_cases hK : c ∈ Finset.univ.image k
      · obtain ⟨l, _, rfl⟩ := Finset.mem_image.1 hK
        refine Prod.ext ?_ (congrFun h2 l)
        rw [← he.2 l, ← he'.2 l, ih _ (hlt l) (hj l)]
      · exact congrFun h1 ⟨c, Finset.mem_sdiff.2 ⟨hc, hK⟩⟩
  funext c
  exact key c.1 c.2

private lemma arith {d n q : ℕ} (hd : 0 < d) (hq : q ≤ n) (β : ℝ≥0∞) :
    (((2 * d) ^ (n - q) * 2 ^ q : ℕ) : ℝ≥0∞) * (((2 * d : ℕ) : ℝ≥0∞)⁻¹ * β) ^ n =
      ((d : ℝ≥0∞)⁻¹) ^ q * β ^ n := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + q := ⟨n - q, by omega⟩
  have h0 : ((2 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 2 * d ≠ 0)
  have h1 : ((2 * d : ℕ) : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)
  have h2 : (2 : ℝ≥0∞) * ((2 * d : ℕ) : ℝ≥0∞)⁻¹ = (d : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
    ← h2, mul_pow]
  generalize hx : ((2 * d : ℕ) : ℝ≥0∞) = x at h1 ⊢
  have h3 : x ^ s * (x⁻¹) ^ s = 1 := by rw [← mul_pow, h1, one_pow]
  calc x ^ s * 2 ^ q * ((x⁻¹) ^ (s + q) * β ^ (s + q))
      = (x ^ s * (x⁻¹) ^ s) * (2 ^ q * (x⁻¹) ^ q * β ^ (s + q)) := by
        rw [pow_add x⁻¹]
        ring
    _ = 2 ^ q * (x⁻¹) ^ q * β ^ (s + q) := by rw [h3, one_mul]

/-! ### One choice of the vertices -/

private lemma measure_share {d m q : ℕ} (lam r p : ℝ) (hd : 0 < d) (a : Fin m → ℕ)
    (b : Fin q → ℕ × ℕ) (hb : ∀ l, (b l).1 ≠ 0 ∧ (b l).1 < (b l).2)
    (hinj : Function.Injective fun l => (b l).2) :
    marksLaw d lam r p {ω | ((∀ i, Retained ω (a i)) ∧
          ∀ l, Retained ω (b l).1 ∧ Retained ω (b l).2) ∧ ∀ l, Share ω (b l).1 (b l).2} ≤
      ((d : ℝ≥0∞)⁻¹) ^ q * marksLaw d lam r p
        {ω | (∀ i, Retained ω (a i)) ∧ ∀ l, Retained ω (b l).1 ∧ Retained ω (b l).2} := by
  classical
  set U := (Finset.univ.biUnion fun i => anc (a i)) ∪
    Finset.univ.biUnion (fun l => anc (b l).1 ∪ anc (b l).2) with hU
  have hj : ∀ l, (b l).1 ∈ U := fun l => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_union_left _ (self_mem_anc (hb l).1)⟩)
  have hk : ∀ l, (b l).2 ∈ U := fun l => Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_union_right _
      (self_mem_anc (by have := (hb l).2; omega))⟩)
  have hF : {ω : Marks d | (∀ i, Retained ω (a i)) ∧
        ∀ l, Retained ω (b l).1 ∧ Retained ω (b l).2} =
      Set.pi ↑U fun _ => {x : Mark d | x.2.2.2 = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, retained_iff, hU, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hb⟩ c (⟨i, hc⟩ | ⟨l, hc | hc⟩)
      · exact ha i c hc
      · exact (hb l).1 c hc
      · exact (hb l).2 c hc
    · intro h
      exact ⟨fun i c hc => h c (Or.inl ⟨i, hc⟩), fun l =>
        ⟨fun c hc => h c (Or.inr ⟨l, Or.inl hc⟩), fun c hc => h c (Or.inr ⟨l, Or.inr hc⟩)⟩⟩
  have hbit : MeasurableSet {x : Mark d | x.2.2.2 = true} :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton true)
  have hstep : ∀ t : Fin d × Bool, MeasurableSet {x : Mark d | x.1 = stp t ∧ x.2.2.2 = true} :=
    fun t => (measurable_fst (measurableSet_singleton (stp t))).inter hbit
  have hμF : marksLaw d lam r p (Set.pi ↑U fun _ => {x : Mark d | x.2.2.2 = true}) =
      (coin01 p {true}) ^ U.card := by
    rw [marksLaw, Measure.infinitePi_pi _ fun _ _ => hbit]
    simp only [markLaw_bit, Finset.prod_const]
  let cyl : (U → Fin d × Bool) → Set (Marks d) := fun e =>
    Set.pi ↑U fun c => if h : c ∈ U then {x | x.1 = stp (e ⟨c, h⟩) ∧ x.2.2.2 = true} else Set.univ
  have hcyl : ∀ e, marksLaw d lam r p (cyl e) =
      (((2 * d : ℕ) : ℝ≥0∞)⁻¹ * coin01 p {true}) ^ U.card := by
    intro e
    rw [marksLaw, Measure.infinitePi_pi]
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun c hc => ?_
      rw [dite_eq_left hc, markLaw_step lam r p hd]
    · intro c hc
      rw [dite_eq_left hc]
      exact hstep _
  have hbad : ∀ c : ℕ, marksLaw d lam r p {ω | ∀ t, (ω c).1 ≠ stp t} = 0 := by
    intro c
    have hm : MeasurableSet {x : Mark d | ∀ t, x.1 ≠ stp t} := by
      have : {x : Mark d | ∀ t, x.1 ≠ stp t} = ⋂ t, (Prod.fst ⁻¹' {stp t})ᶜ := by
        ext x
        simp
      rw [this]
      exact MeasurableSet.iInter fun t => (measurable_fst (measurableSet_singleton _)).compl
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r p) c).measure_preimage
      hm.nullMeasurableSet
    rw [markLaw_bad lam r p hd] at this
    exact this
  set G := Finset.univ.filter fun e : U → Fin d × Bool =>
    ∀ l, (e ⟨(b l).1, hj l⟩).1 = (e ⟨(b l).2, hk l⟩).1 with hG
  have hsub : {ω : Marks d | ((∀ i, Retained ω (a i)) ∧
          ∀ l, Retained ω (b l).1 ∧ Retained ω (b l).2) ∧ ∀ l, Share ω (b l).1 (b l).2} ⊆
      (⋃ e ∈ G, cyl e) ∪ ⋃ c ∈ U, {ω : Marks d | ∀ t, (ω c).1 ≠ stp t} := by
    rintro ω ⟨hret, hsh⟩
    by_cases hgood : ∀ c ∈ U, ∃ t, (ω c).1 = stp t
    · refine Or.inl ?_
      have hbits : ω ∈ Set.pi ↑U fun _ => {x : Mark d | x.2.2.2 = true} := hF ▸ hret
      choose e he using fun c : U => hgood c.1 c.2
      refine Set.mem_biUnion (x := e) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun l => ?_⟩) ?_
      · obtain ⟨i, h1, h2⟩ := hsh l
        rw [he ⟨_, hj l⟩, stp_ne] at h1
        rw [he ⟨_, hk l⟩, stp_ne] at h2
        exact h1.symm.trans h2
      · intro c hc
        simp only [Finset.mem_coe.1 hc, dite_true]
        exact ⟨he ⟨c, hc⟩, hbits c hc⟩
    · refine Or.inr ?_
      push Not at hgood
      obtain ⟨c, hc, h⟩ := hgood
      exact Set.mem_biUnion hc h
  have hcount := card_good (d := d) U (fun l => (b l).1) (fun l => (b l).2) hj hk
    (fun l => (hb l).2) hinj
  rw [hF, hμF]
  calc marksLaw d lam r p _
      ≤ marksLaw d lam r p (⋃ e ∈ G, cyl e) +
          marksLaw d lam r p (⋃ c ∈ U, {ω : Marks d | ∀ t, (ω c).1 ≠ stp t}) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ∑ e ∈ G, marksLaw d lam r p (cyl e) := by
        have h0 : marksLaw d lam r p (⋃ c ∈ U, {ω : Marks d | ∀ t, (ω c).1 ≠ stp t}) = 0 :=
          (measure_biUnion_null_iff U.countable_toSet).2 fun c _ => hbad c
        rw [h0, add_zero]
        exact measure_biUnion_finset_le _ _
    _ = (G.card : ℝ≥0∞) * (((2 * d : ℕ) : ℝ≥0∞)⁻¹ * coin01 p {true}) ^ U.card := by
        simp only [hcyl, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((2 * d) ^ (U.card - q) * 2 ^ q : ℕ) : ℝ≥0∞) *
          (((2 * d : ℕ) : ℝ≥0∞)⁻¹ * coin01 p {true}) ^ U.card := by
        gcongr
        exact hcount.2
    _ = ((d : ℝ≥0∞)⁻¹) ^ q * (coin01 p {true}) ^ U.card := arith hd hcount.1 _

/-! ### The sum over the choices -/

private lemma tsum_pow_fin {ι : Type*} (f : ι → ℝ≥0∞) (m : ℕ) :
    (∑' k, f k) ^ m = ∑' a : Fin m → ι, ∏ i, f (a i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑' a : Fin (m + 1) → ι, ∏ i, f (a i) =
        ∑' x : ι × (Fin m → ι), f x.1 * ∏ i, f (x.2 i) := by
      rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ι).tsum_eq]
      refine tsum_congr fun x => ?_
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [h, ENNReal.tsum_prod', pow_succ', ih, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun k => (ENNReal.tsum_mul_left).symm

private def Ret {d m q : ℕ} (a : Fin m → ℕ) (b : Fin q → ℕ × ℕ) : Set (Marks d) :=
  {ω | (∀ i, Retained ω (a i)) ∧ ∀ l, Retained ω (b l).1 ∧ Retained ω (b l).2}

private def Hit {d m q : ℕ} (a : Fin m → ℕ) (b : Fin q → ℕ × ℕ) : Set (Marks d) :=
  {ω | (((∀ l, (b l).1 ≠ 0 ∧ (b l).1 < (b l).2) ∧ Function.Injective fun l => (b l).2) ∧
    ω ∈ Ret a b) ∧ ∀ l, Share ω (b l).1 (b l).2}

private lemma meas_Ret {d m q : ℕ} (a : Fin m → ℕ) (b : Fin q → ℕ × ℕ) :
    MeasurableSet (Ret (d := d) a b) := by
  have : Ret (d := d) a b = (⋂ i, {ω | Retained ω (a i)}) ∩
      ⋂ l, {ω | Retained ω (b l).1} ∩ {ω | Retained ω (b l).2} := by
    ext ω
    simp only [Ret, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  exact (MeasurableSet.iInter fun i => meas_retained _).inter
    (MeasurableSet.iInter fun l => (meas_retained _).inter (meas_retained _))

private lemma meas_Hit {d m q : ℕ} (a : Fin m → ℕ) (b : Fin q → ℕ × ℕ) :
    MeasurableSet (Hit (d := d) a b) := by
  by_cases h : (∀ l, (b l).1 ≠ 0 ∧ (b l).1 < (b l).2) ∧ Function.Injective fun l => (b l).2
  · have : Hit (d := d) a b = Ret a b ∩ ⋂ l, {ω | Share ω (b l).1 (b l).2} := by
      ext ω
      simp only [Hit, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_left' (and_iff_right h)
    rw [this]
    exact (meas_Ret a b).inter (MeasurableSet.iInter fun l => meas_share _ _)
  · have : Hit (d := d) a b = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => h hω.1.1
    rw [this]
    exact MeasurableSet.empty

private lemma measure_Hit {d m q : ℕ} (lam r p : ℝ) (hd : 0 < d) (a : Fin m → ℕ)
    (b : Fin q → ℕ × ℕ) :
    marksLaw d lam r p (Hit a b) ≤ ((d : ℝ≥0∞)⁻¹) ^ q * marksLaw d lam r p (Ret a b) := by
  by_cases h : (∀ l, (b l).1 ≠ 0 ∧ (b l).1 < (b l).2) ∧ Function.Injective fun l => (b l).2
  · refine le_trans (measure_mono fun ω hω => ?_) (measure_share lam r p hd a b h.1 h.2)
    exact ⟨hω.1.2, hω.2⟩
  · have : Hit (d := d) a b = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => h hω.1.1
    rw [this, measure_empty]
    exact bot_le

private lemma sum_Ret {d : ℕ} (ω : Marks d) (m q : ℕ) :
    ∑' a : Fin m → ℕ, ∑' b : Fin q → ℕ × ℕ, (Ret a b).indicator (1 : Marks d → ℝ≥0∞) ω =
      retSize ω ^ (m + 2 * q) := by
  classical
  set f : ℕ → ℝ≥0∞ := fun k => if Retained ω k then 1 else 0 with hf
  have hS : retSize ω = ∑' k, f k := rfl
  have hprod : ∀ {n : ℕ} (c : Fin n → ℕ),
      ∏ i, f (c i) = if ∀ i, Retained ω (c i) then 1 else 0 := by
    intro n c
    simp only [hf, Finset.prod_boole, Finset.mem_univ, true_implies]
  have h2 : ∀ (a : Fin m → ℕ) (b : Fin q → ℕ × ℕ),
      (Ret a b).indicator (1 : Marks d → ℝ≥0∞) ω =
        (∏ i, f (a i)) * ∏ l, f (b l).1 * f (b l).2 := by
    intro a b
    rw [Finset.prod_mul_distrib, hprod, hprod (fun l => (b l).1), hprod (fun l => (b l).2),
      Set.indicator_apply]
    by_cases ha : ∀ i, Retained ω (a i) <;> by_cases h1 : ∀ l, Retained ω (b l).1 <;>
      by_cases h2 : ∀ l, Retained ω (b l).2 <;> simp [Ret, ha, h1, h2, forall_and]
  have hpair : ∑' z : ℕ × ℕ, f z.1 * f z.2 = (∑' k, f k) ^ 2 := by
    rw [ENNReal.tsum_prod', sq, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun k => by simp only [ENNReal.tsum_mul_left]
  simp only [h2, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [← tsum_pow_fin f m, ← tsum_pow_fin (fun z : ℕ × ℕ => f z.1 * f z.2) q, hpair, ← pow_mul,
    ← pow_add, hS]

open scoped Classical in
private lemma point_le {d : ℕ} (ω : Marks d) (m q : ℕ) :
    retSize ω ^ m * (if (q : ℕ∞) ≤ axisReps ω then 1 else 0) ≤
      ∑' a : Fin m → ℕ, ∑' b : Fin q → ℕ × ℕ, (Hit a b).indicator (1 : Marks d → ℝ≥0∞) ω := by
  split
  swap
  · rw [mul_zero]
    exact bot_le
  rename_i h
  rw [mul_one]
  obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq h
  have hfin : t.Finite := Set.finite_of_encard_eq_coe hcard
  have hc : hfin.toFinset.card = q := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hcard] at this
    exact_mod_cast this.symm
  let k : Fin q → ℕ := fun l => (hfin.toFinset.equivFin.symm (Fin.cast hc.symm l)).1
  have hk : ∀ l, k l ∈ t := fun l =>
    hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm (Fin.cast hc.symm l)).2
  have hinj : Function.Injective k := fun x y e => by
    have := hfin.toFinset.equivFin.symm.injective (Subtype.ext e)
    exact Fin.cast_injective _ this
  choose j hjk hj0 hjr hsh using fun l => (ht (hk l)).2.2
  let b : Fin q → ℕ × ℕ := fun l => (j l, k l)
  have hr : retSize ω = ∑' n, if Retained ω n then (1 : ℝ≥0∞) else 0 := rfl
  rw [hr, tsum_pow_fin]
  refine ENNReal.tsum_le_tsum fun a => le_trans ?_ (ENNReal.le_tsum b)
  rw [Finset.prod_boole, Set.indicator_apply]
  split
  · rename_i ha
    rw [ite_eq_left, Pi.one_apply]
    refine ⟨⟨⟨fun l => ⟨hj0 l, hjk l⟩, hinj⟩, fun i => ha i (Finset.mem_univ _),
      fun l => ⟨hjr l, (ht (hk l)).2.1⟩⟩, hsh⟩
  · exact bot_le

end AxisRep

open AxisRep in
theorem AxisRepStmt_holds : AxisRepStmt := by
  classical
  intro sub lam hlam p hp hp8 q m
  obtain ⟨C, hC⟩ := sub lam hlam p hp hp8 (m + 2 * q)
  refine ⟨max C 0 * 2 ^ q, fun d r hd hr => ?_⟩
  have hmom : ∫⁻ ω, retSize ω ^ (m + 2 * q) ∂marksLaw d lam r p ≤ ENNReal.ofReal C :=
    (hC d r 0 hd hr).2
  set μ := marksLaw d lam r p with hμ
  have hsum : ∀ S : (Fin m → ℕ) → (Fin q → ℕ × ℕ) → Set (Marks d),
      (∀ a b, MeasurableSet (S a b)) →
      ∫⁻ ω, ∑' a, ∑' b, (S a b).indicator 1 ω ∂μ = ∑' a, ∑' b, μ (S a b) := by
    intro S hS
    have h1 : ∀ a b, Measurable ((S a b).indicator (1 : Marks d → ℝ≥0∞)) := fun a b =>
      measurable_one.indicator (hS a b)
    rw [lintegral_tsum fun a => (Measurable.tsum (h1 a)).aemeasurable]
    refine tsum_congr fun a => ?_
    rw [lintegral_tsum fun b => (h1 a b).aemeasurable]
    exact tsum_congr fun b => lintegral_indicator_one (hS a b)
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hτ : ((d : ℝ≥0∞)⁻¹) ^ q = ENNReal.ofReal (2 ^ q * tauOf d ^ q) := by
    have e : (2 : ℝ) * tauOf d = (d : ℝ)⁻¹ := by
      unfold tauOf
      field_simp
    rw [← mul_pow, e, ENNReal.ofReal_pow (inv_nonneg.2 hd0.le), ENNReal.ofReal_inv_of_pos hd0,
      ENNReal.ofReal_natCast]
  have hτ0 : 0 ≤ tauOf d := by
    unfold tauOf
    positivity
  calc ∫⁻ ω, retSize ω ^ m * (if (q : ℕ∞) ≤ axisReps ω then 1 else 0) ∂μ
      ≤ ∫⁻ ω, ∑' a : Fin m → ℕ, ∑' b : Fin q → ℕ × ℕ, (Hit a b).indicator 1 ω ∂μ :=
        lintegral_mono fun ω => point_le ω m q
    _ = ∑' a : Fin m → ℕ, ∑' b : Fin q → ℕ × ℕ, μ (Hit a b) := hsum _ meas_Hit
    _ ≤ ∑' a : Fin m → ℕ, ∑' b : Fin q → ℕ × ℕ, ((d : ℝ≥0∞)⁻¹) ^ q * μ (Ret a b) :=
        ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => measure_Hit lam r p hd a b
    _ = ((d : ℝ≥0∞)⁻¹) ^ q * ∫⁻ ω, retSize ω ^ (m + 2 * q) ∂μ := by
        simp only [ENNReal.tsum_mul_left]
        rw [← hsum _ meas_Ret]
        simp only [sum_Ret]
    _ ≤ ((d : ℝ≥0∞)⁻¹) ^ q * ENNReal.ofReal (max C 0) := by
        gcongr
        exact hmom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (max C 0 * 2 ^ q * tauOf d ^ q) := by
        rw [hτ, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end ArwHighDim.Seeded
