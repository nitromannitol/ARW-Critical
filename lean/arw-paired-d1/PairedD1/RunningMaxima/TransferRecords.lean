import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

/-
Lines 1295 and 1312: from the family to the laws of two independent maps. The existence of a
running maximum in an interval is replaced, for responses which are continuous from below and
upper semicontinuous, by a countable condition: the maximum over the interval is at least the
supremum before it. The probability over the second map is then a Borel function of the first
map and the inputs, and only the projection in the inputs is analytic.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ArwHyper.RunningMaxima

/-! ### One function -/

/-- The value at `y` is the limit along rationals from below. -/
def TransferRecordsPiece_Left (g : ℝ → ℝ) (y : ℝ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, ∀ r : ℚ, y - 1 / ((m : ℝ) + 1) < r → (r : ℝ) < y →
    |g r - g y| < 1 / ((n : ℝ) + 1)

/-- Upper semicontinuity along one sequence. -/
def TransferRecordsPiece_Usc (g : ℝ → ℝ) (u : ℕ → ℝ) (y : ℝ) : Prop :=
  Tendsto u atTop (𝓝 y) → ∀ n : ℕ, ∃ N : ℕ, ∀ k, N ≤ k → g (u k) < g y + 1 / ((n : ℝ) + 1)

/-- Both properties for a family of functions. -/
def TransferRecordsPiece_Good (g : ℝ → ℝ → ℝ) : Prop :=
  (∀ a y, TransferRecordsPiece_Left (g a) y) ∧ ∀ a u y, TransferRecordsPiece_Usc (g a) u y

lemma TransferRecordsPiece_left_of {g : ℝ → ℝ} {y : ℝ} (h : Tendsto g (𝓝[<] y) (𝓝 (g y))) :
    TransferRecordsPiece_Left g y := by
  intro n
  have h1 : ∀ᶠ x in 𝓝[<] y, |g x - g y| < 1 / ((n : ℝ) + 1) := by
    have := Metric.tendsto_nhds.1 h (1 / ((n : ℝ) + 1)) (by positivity)
    simpa only [Real.dist_eq] using this
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (show l < y from hl))
  exact ⟨m, fun r h2 h3 => hsub ⟨by linarith, h3⟩⟩

lemma TransferRecordsPiece_usc_of {g : ℝ → ℝ} (h : UpperSemicontinuous g) (u : ℕ → ℝ) (y : ℝ) :
    TransferRecordsPiece_Usc g u y := by
  intro hu n
  have h1 := h y (g y + 1 / ((n : ℝ) + 1)) (lt_add_of_pos_right _ (by positivity))
  exact eventually_atTop.1 (hu.eventually h1)

lemma TransferRecordsPiece_usc {g : ℝ → ℝ}
    (h : ∀ u y, TransferRecordsPiece_Usc g u y) : UpperSemicontinuous g := by
  intro y r hr
  refine eventually_iff_seq_eventually.2 fun u hu => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
  obtain ⟨N, hN⟩ := h u y hu n
  exact eventually_atTop.2 ⟨N, fun k hk => (hN k hk).trans (by linarith)⟩

/-! ### The countable condition -/

/-- The supremum of `S` before `s` is at most its maximum over `[s, s + h]`. -/
def TransferRecordsPiece_Q (S : ℝ → ℝ) (s h : ℝ) : Prop :=
  ∀ r : ℚ, (r : ℝ) < s → ∀ n : ℕ,
    S r < S s + 1 / ((n : ℝ) + 1) ∨
      ∃ c : ℚ, s < c ∧ (c : ℝ) < s + h ∧ S r < S c + 1 / ((n : ℝ) + 1)

lemma TransferRecordsPiece_Q_of {g1 g2 : ℝ → ℝ} (l1 : ∀ y, TransferRecordsPiece_Left g1 y)
    (l2 : ∀ y, TransferRecordsPiece_Left g2 y) {s h : ℝ}
    (hz : ∃ z ∈ Set.Icc s (s + h), Variance.RunMax (fun y => g1 y + g2 y) z) :
    TransferRecordsPiece_Q (fun y => g1 y + g2 y) s h := by
  obtain ⟨z, hz, hmax⟩ := hz
  intro r hr n
  have h1 : g1 r + g2 r ≤ g1 z + g2 z := hmax r (lt_of_lt_of_le hr hz.1)
  rcases eq_or_lt_of_le hz.1 with rfl | hlt
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact Or.inl (by linarith)
  right
  obtain ⟨m1, hm1⟩ := l1 z (2 * n + 1)
  obtain ⟨m2, hm2⟩ := l2 z (2 * n + 1)
  have e : (1 : ℝ) / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
    rw [div_div]
    push_cast
    ring
  have p1 : (0 : ℝ) < 1 / ((m1 : ℝ) + 1) := by positivity
  have p2 : (0 : ℝ) < 1 / ((m2 : ℝ) + 1) := by positivity
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show max s (max (z - 1 / ((m1 : ℝ) + 1))
      (z - 1 / ((m2 : ℝ) + 1))) < z from max_lt hlt (max_lt (by linarith) (by linarith)))
  obtain ⟨hcs, hc3⟩ := max_lt_iff.1 hc1
  obtain ⟨hc4, hc5⟩ := max_lt_iff.1 hc3
  refine ⟨c, hcs, lt_of_lt_of_le hc2 hz.2, ?_⟩
  have a1 := (abs_lt.1 (hm1 c hc4 hc2)).1
  have a2 := (abs_lt.1 (hm2 c hc5 hc2)).1
  rw [e] at a1 a2
  change g1 r + g2 r < g1 c + g2 c + 1 / ((n : ℝ) + 1)
  linarith

lemma TransferRecordsPiece_of_Q {g1 g2 : ℝ → ℝ} (l1 : ∀ y, TransferRecordsPiece_Left g1 y)
    (l2 : ∀ y, TransferRecordsPiece_Left g2 y)
    (u1 : UpperSemicontinuous g1) (u2 : UpperSemicontinuous g2) {s h : ℝ} (hh : 0 ≤ h)
    (hQ : TransferRecordsPiece_Q (fun y => g1 y + g2 y) s h) :
    ∃ z ∈ Set.Icc s (s + h), Variance.RunMax (fun y => g1 y + g2 y) z := by
  obtain ⟨z, hz, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (Set.nonempty_Icc.2 (le_add_of_nonneg_right hh)) isCompact_Icc
    ((u1.add u2).upperSemicontinuousOn (Set.Icc s (s + h)))
  refine ⟨z, hz, fun y hy => ?_⟩
  have hI : ∀ x ∈ Set.Icc s (s + h), g1 x + g2 x ≤ g1 z + g2 z := fun x hx => hmax hx
  change g1 y + g2 y ≤ g1 z + g2 z
  rcases le_or_gt s y with hsy | hys
  · exact hI y ⟨hsy, hy.le.trans hz.2⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨m1, hm1⟩ := l1 y n
  obtain ⟨m2, hm2⟩ := l2 y n
  have p1 : (0 : ℝ) < 1 / ((m1 : ℝ) + 1) := by positivity
  have p2 : (0 : ℝ) < 1 / ((m2 : ℝ) + 1) := by positivity
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (y - 1 / ((m1 : ℝ) + 1))
      (y - 1 / ((m2 : ℝ) + 1)) < y from max_lt (by linarith) (by linarith))
  obtain ⟨hr3, hr4⟩ := max_lt_iff.1 hr1
  have a1 := (abs_lt.1 (hm1 r hr3 hr2)).1
  have a2 := (abs_lt.1 (hm2 r hr4 hr2)).1
  have hr5 : g1 r + g2 r < g1 z + g2 z + 1 / ((n : ℝ) + 1) := by
    rcases hQ r (hr2.trans hys) n with h1 | ⟨c, hc1, hc2, h1⟩
    · have := hI s ⟨le_rfl, le_add_of_nonneg_right hh⟩
      change g1 r + g2 r < g1 s + g2 s + _ at h1
      linarith
    · have := hI c ⟨hc1.le, hc2.le⟩
      change g1 r + g2 r < g1 c + g2 c + _ at h1
      linarith
  linarith

/-! ### Measurability -/

lemma TransferRecordsPiece_meas_ev (hEv : EvMeasurableStmt) {α : Type*} [MeasurableSpace α]
    {d : α → MapData} {a c : α → ℝ} (hd : Measurable d) (ha : Measurable a)
    (hc : Measurable c) : Measurable fun x => (d x).ev (a x) (c x) := by
  have h : Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := hEv
  exact h.comp (hd.prodMk (ha.prodMk hc))

/-- The data for which the two properties fail form an analytic set. -/
lemma TransferRecordsPiece_analytic {g : MapData × ℝ × ℝ → ℝ} (hg : Measurable g) :
    AnalyticSet {d | ¬ TransferRecordsPiece_Good fun a y => g (d, a, y)} := by
  set S1 : Set (MapData × (ℝ × ℝ)) :=
    {x | ¬ TransferRecordsPiece_Left (fun y => g (x.1, x.2.1, y)) x.2.2} with hS1
  set S2 : Set (MapData × (ℝ × (ℕ → ℝ) × ℝ)) :=
    {x | ¬ TransferRecordsPiece_Usc (fun y => g (x.1, x.2.1, y)) x.2.2.1 x.2.2.2} with hS2
  have m1 : MeasurableSet S1 := by
    have h0 : ∀ {w : MapData × (ℝ × ℝ) → ℝ}, Measurable w →
        Measurable fun x => g (x.1, x.2.1, w x) := fun hw =>
      hg.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk hw))
    have hy : Measurable fun x : MapData × (ℝ × ℝ) => x.2.2 := measurable_snd.snd
    refine MeasurableSet.compl (measurableSet_setOfPred.2 ?_)
    refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun r => ?_
    refine Measurable.imp ?_ (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt (hy.sub_const _) measurable_const)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const hy)
    · exact measurableSet_setOfPred.1
        (measurableSet_lt ((h0 measurable_const).sub (h0 hy)).norm measurable_const)
  have m2 : MeasurableSet S2 := by
    have h0 : ∀ {w : MapData × (ℝ × (ℕ → ℝ) × ℝ) → ℝ}, Measurable w →
        Measurable fun x => g (x.1, x.2.1, w x) := fun hw =>
      hg.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk hw))
    have hy : Measurable fun x : MapData × (ℝ × (ℕ → ℝ) × ℝ) => x.2.2.2 :=
      measurable_snd.snd.snd
    have hu : ∀ k, Measurable fun x : MapData × (ℝ × (ℕ → ℝ) × ℝ) => x.2.2.1 k := fun k =>
      (measurable_pi_apply k).comp measurable_snd.snd.fst
    refine MeasurableSet.compl (measurableSet_setOfPred.2 ?_)
    refine Measurable.imp (measurableSet_setOfPred.1 (measurableSet_tendsto_fun hu hy)) ?_
    refine Measurable.forall fun n => Measurable.exists fun N => Measurable.forall fun k => ?_
    refine Measurable.imp measurable_const ?_
    exact measurableSet_setOfPred.1 (measurableSet_lt (h0 (hu k)) ((h0 hy).add_const _))
  have e : {d | ¬ TransferRecordsPiece_Good fun a y => g (d, a, y)}
      = Prod.fst '' S1 ∪ Prod.fst '' S2 := by
    ext d
    constructor
    · intro h
      rcases not_and_or.1 h with h | h
      · simp only [not_forall] at h
        obtain ⟨a, y, h⟩ := h
        exact Or.inl ⟨(d, a, y), h, rfl⟩
      · simp only [not_forall] at h
        obtain ⟨a, u, y, h⟩ := h
        exact Or.inr ⟨(d, a, u, y), by simpa only [hS2, Set.mem_ofPred_eq, not_forall] using h, rfl⟩
    · rintro (⟨⟨d', a, y⟩, h, rfl⟩ | ⟨⟨d', a, u, y⟩, h, rfl⟩) hgood
      · exact h (hgood.1 a y)
      · exact h (hgood.2 a u y)
  rw [e, Set.union_eq_iUnion]
  exact AnalyticSet.iUnion (Bool.forall_bool.2
    ⟨m2.analyticSet.image_of_continuous continuous_fst,
      m1.analyticSet.image_of_continuous continuous_fst⟩)

/-- An analytic set which is almost never hit is null for the law. -/
lemma TransferRecordsPiece_null (hAn : AnalyticPiece) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → MapData} (hf : Measurable f) {N : Set MapData}
    (hN : AnalyticSet N) (h : ∀ᵐ ω ∂P, f ω ∉ N) : P.map f N = 0 := by
  rw [Measure.map_apply₀ hf.aemeasurable (hAn _ _ N hN)]
  exact measure_eq_zero_iff_ae_notMem.2 h

/-! ### The proof -/

theorem TransferRecordsPiece_holds : TransferRecordsPiece := by
  intro hAn hEv hData Ω _ P _ F G q κ hU hrec M
  obtain ⟨C, c, L0, hC, hc, h⟩ := hrec M
  refine ⟨C, c, L0, hC, hc, fun L hL T1 T2 hT1 hT2 h1 h2 h3 h4 => ?_⟩
  have hfam := hU.family.toMapFamily
  have hT1' : -T1 < 0 := by linarith
  obtain ⟨hm1, hae1⟩ := hData Ω P F G hfam (-T1) 0 hT1'
  obtain ⟨hm2, hae2⟩ := hData Ω P F G hfam 0 T2 hT2
  have hlaw : mapLaw P F G T1 = P.map (dataOf F G (-T1) 0) := by
    have := hfam.law (-T1) 0 T1 hT1'
    rw [neg_add_cancel, zero_add] at this
    exact this
  rw [hlaw]
  unfold mapLaw
  set f1 := dataOf F G (-T1) 0 with hf1
  set f2 := dataOf F G 0 T2 with hf2
  set g1 : MapData × ℝ × ℝ → ℝ := fun x => (x.1.ev x.2.1 x.2.2).2 with hg1
  set g2 : MapData × ℝ × ℝ → ℝ := fun x => (x.1.ev x.2.2 x.2.1).1 with hg2
  have mg1 : Measurable g1 := (TransferRecordsPiece_meas_ev hEv measurable_fst
    measurable_snd.fst measurable_snd.snd).snd
  have mg2 : Measurable g2 := (TransferRecordsPiece_meas_ev hEv measurable_fst
    measurable_snd.snd measurable_snd.fst).fst
  have good1 : ∀ᵐ ω ∂P, TransferRecordsPiece_Good fun a y => g1 (f1 ω, a, y) := by
    filter_upwards [hae1, hfam.usc (-T1) 0 hT1', hU.family.sepCont (-T1) 0 hT1']
      with ω hω husc hsep
    have e : (fun a y => g1 (f1 ω, a, y)) = fun a y => G (-T1) 0 a y ω := by
      funext a y
      exact congrArg Prod.snd (hω a y)
    rw [e]
    refine ⟨fun a y => TransferRecordsPiece_left_of (hsep a y).1.snd_nhds, fun a u y hu => ?_⟩
    refine TransferRecordsPiece_usc_of (g := fun y => G (-T1) 0 a y ω) (fun x r hr => ?_) u y hu
    exact ((continuous_const.prodMk continuous_id).tendsto x).eventually (husc.2 (a, x) r hr)
  have good2 : ∀ᵐ ω ∂P, TransferRecordsPiece_Good fun b y => g2 (f2 ω, b, y) := by
    filter_upwards [hae2, hfam.usc 0 T2 hT2, hU.family.sepCont 0 T2 hT2] with ω hω husc hsep
    have e : (fun b y => g2 (f2 ω, b, y)) = fun b y => F 0 T2 y b ω := by
      funext b y
      exact congrArg Prod.fst (hω y b)
    rw [e]
    refine ⟨fun b y => TransferRecordsPiece_left_of (hsep y b).2.fst_nhds, fun b u y hu => ?_⟩
    refine TransferRecordsPiece_usc_of (g := fun y => F 0 T2 y b ω) (fun x r hr => ?_) u y hu
    exact ((continuous_id.prodMk continuous_const).tendsto x).eventually (husc.1 (x, b) r hr)
  set N1 : Set MapData := {d | ¬ TransferRecordsPiece_Good fun a y => g1 (d, a, y)} with hN1
  set N2 : Set MapData := {d | ¬ TransferRecordsPiece_Good fun b y => g2 (d, b, y)} with hN2
  have null1 : P.map f1 N1 = 0 :=
    TransferRecordsPiece_null hAn hm1 (TransferRecordsPiece_analytic mg1)
      (good1.mono fun ω hω hn => hn hω)
  have null2 : P.map f2 N2 = 0 :=
    TransferRecordsPiece_null hAn hm2 (TransferRecordsPiece_analytic mg2)
      (good2.mono fun ω hω hn => hn hω)
  set w : ℝ := (2 : ℝ) ^ (-(L : ℤ)) with hw
  have hw0 : 0 ≤ w := by positivity
  set B : Set ((MapData × (ℝ × ℝ × ℝ)) × MapData) :=
    {x | TransferRecordsPiece_Q
      (fun y => g1 (x.1.1, x.1.2.1, y) + g2 (x.2, x.1.2.2.1, y)) x.1.2.2.2 w} with hB
  have mB : MeasurableSet B := by
    have hs : Measurable fun x : (MapData × (ℝ × ℝ × ℝ)) × MapData => x.1.2.2.2 :=
      measurable_fst.snd.snd.snd
    have hS : ∀ {v : (MapData × (ℝ × ℝ × ℝ)) × MapData → ℝ}, Measurable v →
        Measurable fun x => g1 (x.1.1, x.1.2.1, v x) + g2 (x.2, x.1.2.2.1, v x) := fun hv =>
      (mg1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk hv))).add
        (mg2.comp (measurable_snd.prodMk (measurable_fst.snd.snd.fst.prodMk hv)))
    refine measurableSet_setOfPred.2 (Measurable.forall fun r => ?_)
    refine Measurable.imp
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const hs)) ?_
    refine Measurable.forall fun n => Measurable.or ?_ (Measurable.exists fun v => ?_)
    · exact measurableSet_setOfPred.1
        (measurableSet_lt (hS measurable_const) ((hS hs).add_const _))
    refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt hs measurable_const))
      (Measurable.and ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hs.add_const _))
    · exact measurableSet_setOfPred.1
        (measurableSet_lt (hS measurable_const) ((hS measurable_const).add_const _))
  set ε : ℝ≥0∞ := ENNReal.ofReal (C * Real.exp (-(c * L / Real.log (2 + L)))) with hε
  set T : Set (MapData × (ℝ × ℝ × ℝ)) :=
    {p | |p.2.1| ≤ (L : ℝ) ^ M ∧ |p.2.2.1| ≤ (L : ℝ) ^ M ∧ |p.2.2.2| ≤ (L : ℝ) ^ M ∧
      ε < P.map f2 (Prod.mk p ⁻¹' B)} with hT
  have mT : MeasurableSet T :=
    (measurableSet_le measurable_snd.fst.norm measurable_const).inter <|
    (measurableSet_le measurable_snd.snd.fst.norm measurable_const).inter <|
    (measurableSet_le measurable_snd.snd.snd.norm measurable_const).inter <|
    measurableSet_lt measurable_const (measurable_measure_prodMk_left mB)
  set Bad : Set MapData := Prod.fst '' T with hBad
  have nBad : NullMeasurableSet Bad (P.map f1) :=
    hAn _ _ _ (mT.analyticSet.image_of_continuous continuous_fst)
  refine le_trans (measure_mono (t := Bad ∪ N1) ?_) ((measure_union_le _ _).trans ?_)
  · intro d hd
    by_cases hg : TransferRecordsPiece_Good fun a y => g1 (d, a, y)
    swap
    · exact Or.inr hg
    left
    simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at hd
    obtain ⟨a, b, s, ha, hb, hs, hlt⟩ := hd
    refine ⟨(d, a, b, s), ⟨ha, hb, hs, lt_of_lt_of_le hlt ?_⟩, rfl⟩
    refine (measure_mono (t := Prod.mk (d, a, b, s) ⁻¹' B ∪ N2) fun e he => ?_).trans
      ((measure_union_le _ _).trans_eq (by rw [null2, add_zero]))
    by_cases hg' : TransferRecordsPiece_Good fun b y => g2 (e, b, y)
    · exact Or.inl (TransferRecordsPiece_Q_of (g1 := fun y => g1 (d, a, y))
        (g2 := fun y => g2 (e, b, y)) (hg.1 a) (hg'.1 b) he)
    · exact Or.inr hg'
  rw [null1, add_zero, Measure.map_apply₀ hm1.aemeasurable nBad]
  refine le_trans (measure_mono_ae ?_) (h L hL T1 T2 hT1 hT2 h1 h2 h3 h4)
  filter_upwards [hae1, good1] with ω hω hg hmem
  obtain ⟨⟨d, a, b, s⟩, ⟨ha, hb, hs, hlt⟩, hd⟩ := hmem
  change d = f1 ω at hd
  subst hd
  intro hall
  refine absurd (lt_of_lt_of_le hlt (le_trans ?_ (hall a b s ha hb hs))) (lt_irrefl _)
  rw [Measure.map_apply hm2 (measurable_prodMk_left mB)]
  refine measure_mono_ae ?_
  filter_upwards [hae2, good2] with ω' hω' hg' hQ
  have hz := TransferRecordsPiece_of_Q (g1 := fun y => g1 (f1 ω, a, y))
    (g2 := fun y => g2 (f2 ω', b, y)) (hg.1 a) (hg'.1 b)
    (TransferRecordsPiece_usc (hg.2 a)) (TransferRecordsPiece_usc (hg'.2 b)) hw0 hQ
  have e : (fun y => g1 (f1 ω, a, y) + g2 (f2 ω', b, y))
      = fun y => G (-T1) 0 a y ω + F 0 T2 y b ω' := by
    funext y
    exact congrArg₂ (· + ·) (congrArg Prod.snd (hω a y)) (congrArg Prod.fst (hω' y b))
  rwa [e] at hz

end ArwHyper.RunningMaxima

