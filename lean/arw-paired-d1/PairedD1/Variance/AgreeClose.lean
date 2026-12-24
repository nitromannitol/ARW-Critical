/-
The first claim of `hyperuniformity:le:agree`, the approximation of the difference
of the two conditional expectations by the quantity built from independent copies.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.Variance.Analytic
import PairedD1.Variance.Agree

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### Functions approached from the left along rationals -/

/-- At every point, values at rationals just to the left are not much smaller. -/
def AgreeClosePiece_LeftQ (h : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, ∀ n m : ℕ, ∃ q : ℚ, c - 1 / ((m : ℝ) + 1) < q ∧ (q : ℝ) < c ∧
    h c - 1 / ((n : ℝ) + 1) < h q

lemma AgreeClosePiece_leftQ_use {h : ℝ → ℝ} (hl : AgreeClosePiece_LeftQ h) (c : ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ q : ℚ, c - δ < q ∧ (q : ℝ) < c ∧ h c - ε < h q := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨q, h1, h2, h3⟩ := hl c n m
  exact ⟨q, by linarith, h2, by linarith⟩

lemma AgreeClosePiece_near_left {g : ℝ → ℝ} {c ε δ : ℝ} (hg : Tendsto g (𝓝[<] c) (𝓝 (g c)))
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ a, c - δ' < a → a < c → g c - ε < g a := by
  have h1 : ∀ᶠ a in 𝓝[<] c, g c - ε < g a := hg (Ioi_mem_nhds (by linarith))
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
  have hlc : l < c := hl
  refine ⟨min δ (c - l), lt_min hδ (by linarith), min_le_left _ _, fun a ha hac => ?_⟩
  exact hsub ⟨by linarith [min_le_right δ (c - l)], hac⟩

lemma AgreeClosePiece_leftQ_add {h g : ℝ → ℝ} (hh : AgreeClosePiece_LeftQ h)
    (hg : ∀ c, Tendsto g (𝓝[<] c) (𝓝 (g c))) :
    AgreeClosePiece_LeftQ fun x => h x + g x := by
  intro c n m
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) / 2 := by positivity
  obtain ⟨δ, hδ, hδm, hδg⟩ := AgreeClosePiece_near_left (hg c) hn
    (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  obtain ⟨q, h1, h2, h3⟩ := AgreeClosePiece_leftQ_use hh c hn hδ
  have h4 := hδg q h1 h2
  exact ⟨q, by linarith, h2, by linarith⟩

lemma AgreeClosePiece_leftQ_of_tendsto {g : ℝ → ℝ}
    (hg : ∀ c, Tendsto g (𝓝[<] c) (𝓝 (g c))) : AgreeClosePiece_LeftQ g := by
  intro c n m
  obtain ⟨δ, hδ, hδm, hδg⟩ := AgreeClosePiece_near_left (hg c)
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show c - δ < c by linarith)
  exact ⟨q, by linarith, h2, hδg q h1 h2⟩

/-- The supremum up to `v` over rational points, on the extended line. -/
noncomputable def AgreeClosePiece_E (h : ℝ → ℝ) (v : ℝ) : EReal :=
  ⨆ q : ℚ, if (q : ℝ) ≤ v then (h q : EReal) else ⊥

lemma AgreeClosePiece_le_E {h : ℝ → ℝ} {v : ℝ} {q : ℚ} (hq : (q : ℝ) ≤ v) :
    (h q : EReal) ≤ AgreeClosePiece_E h v :=
  le_iSup_of_le q (by rw [ite_eq_left hq])

lemma AgreeClosePiece_sup {h : ℝ → ℝ} (hl : AgreeClosePiece_LeftQ h) (v : ℝ) :
    sSup (h '' Iic v) = (AgreeClosePiece_E h v).toReal := by
  have hne : (h '' Iic v).Nonempty := ⟨h v, v, le_refl v, rfl⟩
  have hqz : ∀ z ≤ v, ∀ ε > (0 : ℝ), ∃ q : ℚ, (q : ℝ) ≤ v ∧ h z - ε < h q := by
    intro z hz ε hε
    obtain ⟨q, _, h2, h3⟩ := AgreeClosePiece_leftQ_use hl z hε one_pos
    exact ⟨q, h2.le.trans hz, h3⟩
  by_cases hb : BddAbove (h '' Iic v)
  · have h1 : AgreeClosePiece_E h v ≤ ((sSup (h '' Iic v) : ℝ) : EReal) := by
      refine iSup_le fun q => ?_
      split_ifs with hq
      · exact EReal.coe_le_coe_iff.2 (le_csSup hb ⟨q, hq, rfl⟩)
      · exact bot_le
    obtain ⟨q₀, hq₀, _⟩ := hqz v le_rfl 1 one_pos
    have hbot : AgreeClosePiece_E h v ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (AgreeClosePiece_le_E hq₀)
    have htop : AgreeClosePiece_E h v ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
    have hE := EReal.coe_toReal htop hbot
    refine le_antisymm (csSup_le hne ?_) ?_
    · rintro x ⟨z, hz, rfl⟩
      refine le_of_forall_sub_le fun ε hε => ?_
      obtain ⟨q, hqv, hlt⟩ := hqz z hz ε hε
      have h2 : h q ≤ (AgreeClosePiece_E h v).toReal := by
        have h3 := AgreeClosePiece_le_E (h := h) hqv
        rw [← hE] at h3
        exact EReal.coe_le_coe_iff.1 h3
      linarith
    · rw [← EReal.coe_le_coe_iff, hE]
      exact h1
  · rw [Real.sSup_of_not_bddAbove hb]
    have h1 : AgreeClosePiece_E h v = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]
      intro y
      obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := not_bddAbove_iff.1 hb (y + 1)
      obtain ⟨q, hqv, hlt⟩ := hqz z hz 1 one_pos
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) (AgreeClosePiece_le_E hqv)
    rw [h1, EReal.toReal_top]

lemma AgreeClosePiece_meas_E {X : Type*} [MeasurableSpace X] (H : X → ℝ → ℝ) (V : X → ℝ)
    (hH : ∀ q : ℚ, Measurable fun x => H x q) (hV : Measurable V) :
    Measurable fun x => AgreeClosePiece_E (H x) (V x) :=
  Measurable.iSup fun q => Measurable.ite (measurableSet_le measurable_const hV)
    (hH q).coe_real_ereal measurable_const

/-! ### The first point of a closed set given by an upper semicontinuous function -/

def AgreeClosePiece_Qc (f : ℝ → ℝ) (lo y : ℝ) : Prop :=
  lo ≤ y ∧ (0 ≤ f lo ∨ ∀ n : ℕ, ∃ q : ℚ, lo < q ∧ (q : ℝ) ≤ y ∧ -(1 / ((n : ℝ) + 1)) < f q)

lemma AgreeClosePiece_Qc_iff {f : ℝ → ℝ} (hu : UpperSemicontinuous f)
    (hl : AgreeClosePiece_LeftQ f) (lo y : ℝ) :
    AgreeClosePiece_Qc f lo y ↔ ∃ r ∈ Icc lo y, 0 ≤ f r := by
  constructor
  · rintro ⟨hly, h0 | h⟩
    · exact ⟨lo, ⟨le_rfl, hly⟩, h0⟩
    choose q h1 h2 h3 using h
    have hmem : ∀ n, (q n : ℝ) ∈ Icc lo y := fun n => ⟨(h1 n).le, h2 n⟩
    obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    refine ⟨r, hr, ?_⟩
    by_contra hc
    push Not at hc
    have h4 : ∀ᶠ x in 𝓝 r, f x < f r / 2 := hu r (f r / 2) (by linarith)
    have h5 : ∀ᶠ n in atTop, f (q (φ n)) < f r / 2 := hlim.eventually h4
    have h6 : Tendsto (fun n => -(1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa [Function.comp_def] using h.neg
    have h7 : ∀ᶠ n in atTop, f r / 2 < -(1 / ((φ n : ℝ) + 1)) :=
      h6.eventually (lt_mem_nhds (by linarith))
    obtain ⟨n, hn5, hn7⟩ := (h5.and h7).exists
    linarith [h3 (φ n)]
  · rintro ⟨r, ⟨h1, h2⟩, h0⟩
    refine ⟨h1.trans h2, ?_⟩
    rcases h1.lt_or_eq with h | h
    · right
      intro n
      obtain ⟨q, hq1, hq2, hq3⟩ := AgreeClosePiece_leftQ_use hl r
        (ε := 1 / ((n : ℝ) + 1)) (δ := r - lo) (by positivity) (by linarith)
      exact ⟨q, by linarith, hq2.le.trans h2, by linarith⟩
    · left
      rw [h]
      exact h0

lemma AgreeClosePiece_meas_first {X : Type*} [MeasurableSpace X] (f : X → ℝ → ℝ) (lo hi : ℝ)
    (hm : ∀ y : ℝ, Measurable fun x => f x y) (hu : ∀ x, UpperSemicontinuous (f x))
    (hl : ∀ x, AgreeClosePiece_LeftQ (f x)) :
    MeasurableSet {x | {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty} ∧
      Measurable fun x => sInf {r | r ∈ Icc lo hi ∧ 0 ≤ f x r} := by
  have hQ : ∀ y, MeasurableSet {x | AgreeClosePiece_Qc (f x) lo y} := by
    intro y
    refine (MeasurableSet.const (lo ≤ y)).inter
      ((measurableSet_le measurable_const (hm lo)).union ?_)
    have h : MeasurableSet (⋂ n : ℕ, ⋃ q : ℚ, {x | lo < (q : ℝ)} ∩ ({_x : X | (q : ℝ) ≤ y} ∩
        {x | -(1 / ((n : ℝ) + 1)) < f x q})) :=
      MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q =>
        (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
          (measurableSet_lt measurable_const (hm q)))
    have e : {x | ∀ n : ℕ, ∃ q : ℚ, lo < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ -(1 / ((n : ℝ) + 1)) < f x q}
        = ⋂ n : ℕ, ⋃ q : ℚ, {x | lo < (q : ℝ)} ∩ ({_x : X | (q : ℝ) ≤ y} ∩
          {x | -(1 / ((n : ℝ) + 1)) < f x q}) := by
      ext x
      simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    change MeasurableSet
      {x | ∀ n : ℕ, ∃ q : ℚ, lo < (q : ℝ) ∧ (q : ℝ) ≤ y ∧ -(1 / ((n : ℝ) + 1)) < f x q}
    rw [e]
    exact h
  have hNE : {x | {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty}
      = {x | AgreeClosePiece_Qc (f x) lo hi} := by
    ext x
    exact (AgreeClosePiece_Qc_iff (hu x) (hl x) lo hi).symm
  have hNm : MeasurableSet {x | {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty} := hNE ▸ hQ hi
  refine ⟨hNm, measurable_of_Iio fun t => ?_⟩
  have h1 : (fun x => sInf {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}) ⁻¹' Iio t
      = ({x | {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty} ∩
          ⋃ q : ℚ, {x | (q : ℝ) < t ∧ AgreeClosePiece_Qc (f x) lo (min q hi)}) ∪
        ({x | {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty}ᶜ ∩ {_x | (0 : ℝ) < t}) := by
    ext x
    by_cases hx : {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty
    · have hbdd : BddBelow {r | r ∈ Icc lo hi ∧ 0 ≤ f x r} := ⟨lo, fun r hr => hr.1.1⟩
      have h2 : sInf {r | r ∈ Icc lo hi ∧ 0 ≤ f x r} < t ↔
          ∃ q : ℚ, (q : ℝ) < t ∧ AgreeClosePiece_Qc (f x) lo (min q hi) := by
        rw [csInf_lt_iff hbdd hx]
        constructor
        · rintro ⟨r, hr, hrt⟩
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrt
          exact ⟨q, hq2, (AgreeClosePiece_Qc_iff (hu x) (hl x) _ _).2
            ⟨r, ⟨hr.1.1, le_min hq1.le hr.1.2⟩, hr.2⟩⟩
        · rintro ⟨q, hq, h⟩
          obtain ⟨r, hr, h0⟩ := (AgreeClosePiece_Qc_iff (hu x) (hl x) _ _).1 h
          exact ⟨r, ⟨⟨hr.1, hr.2.trans (min_le_right _ _)⟩, h0⟩,
            lt_of_le_of_lt (hr.2.trans (min_le_left _ _)) hq⟩
      simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff,
        mem_ofPred_eq, h2, hx, true_and, not_true_eq_false, false_and, or_false]
    · have h2 : sInf {r | r ∈ Icc lo hi ∧ 0 ≤ f x r} = 0 := by
        rw [not_nonempty_iff_eq_empty.1 hx, Real.sInf_empty]
      simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq, h2, hx, false_and, not_false_eq_true, true_and, false_or]
  rw [h1]
  refine (hNm.inter (MeasurableSet.iUnion fun q => ?_)).union
    (hNm.compl.inter (MeasurableSet.const _))
  exact (MeasurableSet.const _).inter (hQ _)

/-! ### Maps whose values are regular enough -/

/-- The properties of a single map that hold almost surely for all real inputs. -/
def AgreeClosePiece_Nice (d : MapData) : Prop :=
  (UpperSemicontinuous fun p : ℝ × ℝ => (d.ev p.1 p.2).1) ∧
  (UpperSemicontinuous fun p : ℝ × ℝ => (d.ev p.1 p.2).2) ∧
  (∀ q : ℚ, ∀ a : ℝ, Tendsto (fun a' => d.ev a' q) (𝓝[<] a) (𝓝 (d.ev a q))) ∧
  ∀ c : ℝ, Antitone fun a => (d.ev a c).2

lemma AgreeClosePiece_nice_ae {μ : ℚ → Measure MapData} (l0 : Laws μ) (l : ℚ) (hl : 0 < l) :
    ∀ᵐ d ∂μ l, AgreeClosePiece_Nice d := by
  have h1 : ∀ᵐ d ∂μ l, ∀ q : ℚ, ∀ a : ℝ,
      Tendsto (fun a' => d.ev a' q) (𝓝[<] a) (𝓝 (d.ev a q)) :=
    ae_all_iff.2 fun q => l0.lineRight l hl q
  filter_upwards [l0.usc l hl, h1, l0.opposite l hl] with d h2 h3 h4
  exact ⟨h2.1, h2.2, h3, h4.2⟩

lemma AgreeClosePiece_meas_ev (hEv : EvMeasurableStmt) {X : Type*} [MeasurableSpace X]
    {D : X → MapData} {α β : X → ℝ} (hD : Measurable D) (hα : Measurable α)
    (hβ : Measurable β) : Measurable fun x => (D x).ev (α x) (β x) := by
  have h : Measurable fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2 := hEv
  exact h.comp (hD.prodMk (hα.prodMk hβ))

/-- The set of pairs of a map and a left input at which the right response is approached from the
left along rationals has full measure. -/
lemma AgreeClosePiece_leftQ_ae (hEv : EvMeasurableStmt) {μ : ℚ → Measure MapData} (l0 : Laws μ)
    (l : ℚ) (hl : 0 < l) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂(μ l).prod ν, AgreeClosePiece_LeftQ fun c => (x.1.ev x.2 c).2 := by
  have := l0.prob l hl
  set B : Set ((MapData × ℝ) × ℝ) := {y | ∃ n m : ℕ, ∀ q : ℚ,
    (q : ℝ) ≤ y.2 - 1 / ((m : ℝ) + 1) ∨ y.2 ≤ (q : ℝ) ∨
      (y.1.1.ev y.1.2 q).2 ≤ (y.1.1.ev y.1.2 y.2).2 - 1 / ((n : ℝ) + 1)} with hBdef
  have hB : MeasurableSet B := by
    have h1 : ∀ q : ℚ, Measurable fun y : (MapData × ℝ) × ℝ => (y.1.1.ev y.1.2 q).2 := fun q =>
      (AgreeClosePiece_meas_ev hEv (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_const).snd
    have h2 : Measurable fun y : (MapData × ℝ) × ℝ => (y.1.1.ev y.1.2 y.2).2 :=
      (AgreeClosePiece_meas_ev hEv (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd).snd
    simp only [hBdef, ofPred_exists, ofPred_forall]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m =>
      MeasurableSet.iInter fun q => ?_
    refine (measurableSet_le measurable_const (measurable_snd.sub_const _)).union
      ((measurableSet_le measurable_snd measurable_const).union
        (measurableSet_le (h1 q) (h2.sub_const _)))
  have key : ∀ x : MapData × ℝ, (¬ AgreeClosePiece_LeftQ fun c => (x.1.ev x.2 c).2)
      ↔ ∃ c, (x, c) ∈ B := by
    intro x
    unfold AgreeClosePiece_LeftQ
    simp only [hBdef, mem_ofPred_eq, not_forall, not_exists, not_and, not_lt]
    refine exists_congr fun c => exists_congr fun n => exists_congr fun m =>
      forall_congr' fun q => ?_
    constructor
    · intro h
      by_cases h1 : c - 1 / ((m : ℝ) + 1) < q
      · by_cases h2 : (q : ℝ) < c
        · exact Or.inr (Or.inr (h h1 h2))
        · exact Or.inr (Or.inl (not_lt.1 h2))
      · exact Or.inl (not_lt.1 h1)
    · rintro (h | h | h) h1 h2
      · exact absurd h1 (not_lt.2 h)
      · exact absurd h2 (not_lt.2 h)
      · exact h
  have ha : AnalyticSet (Prod.fst '' B) := hB.analyticSet_image measurable_fst
  have hn := Lib_Analytic_nullMeasurableSet ha ((μ l).prod ν)
  obtain ⟨t, hsub, htm, hteq⟩ := hn.exists_measurable_subset_ae_eq
  have h0 : ((μ l).prod ν) t = 0 := by
    rw [Measure.prod_apply_symm htm]
    have h1 : ∀ a : ℝ, μ l ((fun d => (d, a)) ⁻¹' t) = 0 := by
      intro a
      have h2 : ∀ᵐ d ∂μ l, AgreeClosePiece_LeftQ fun c => (d.ev a c).2 := by
        filter_upwards [l0.lineLeft l hl a] with d hd
        exact AgreeClosePiece_leftQ_of_tendsto fun c => (continuous_snd.tendsto _).comp (hd c)
      refine measure_mono_null (fun d hd => ?_) (ae_iff.1 h2)
      obtain ⟨⟨x, c⟩, hc, hx⟩ := hsub hd
      have hx' : x = (d, a) := hx
      subst hx'
      exact (key (d, a)).2 ⟨c, hc⟩
    simp [h1]
  have h3 : ((μ l).prod ν) (Prod.fst '' B) = 0 := by rw [← measure_congr hteq]; exact h0
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h3
  obtain ⟨c, hc⟩ := (key x).1 hx
  exact ⟨(x, c), hc, rfl⟩

lemma AgreeClosePiece_good {α : Type*} [MeasurableSpace α] {ν : Measure α} {P : α → Prop}
    (h : ∀ᵐ x ∂ν, P x) : ∃ s, MeasurableSet s ∧ (∀ x ∈ s, P x) ∧ ∀ᵐ x ∂ν, x ∈ s := by
  obtain ⟨s, hsub, hsm, hs0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨sᶜ, hsm.compl, fun x hx => by_contra fun hP => hx (hsub hP), ?_⟩
  exact measure_eq_zero_iff_ae_notMem.1 hs0

/-! ### Measurability of the two suprema -/

lemma AgreeClosePiece_leftQ_sum {pb r : MapData} {a : ℝ}
    (h1 : AgreeClosePiece_LeftQ fun c => (pb.ev a c).2) (h2 : AgreeClosePiece_Nice r) :
    AgreeClosePiece_LeftQ (sumHJ pb r a) := by
  refine AgreeClosePiece_leftQ_add h1 fun c => ?_
  have h := h2.2.2.1 0 c
  rw [Rat.cast_zero] at h
  exact (continuous_fst.tendsto _).comp h

lemma AgreeClosePiece_meas_sumHJ (hEv : EvMeasurableStmt) {X : Type*} [MeasurableSpace X]
    {PB R : X → MapData} {α : X → ℝ} (hPB : Measurable PB) (hR : Measurable R)
    (hα : Measurable α) (z : ℝ) : Measurable fun x => sumHJ (PB x) (R x) (α x) z :=
  (AgreeClosePiece_meas_ev hEv hPB hα measurable_const).snd.add
    (AgreeClosePiece_meas_ev hEv hR measurable_const measurable_const).fst

lemma AgreeClosePiece_meas_Mval (hEv : EvMeasurableStmt) {X : Type*} [MeasurableSpace X]
    {PB R : X → MapData} {α V : X → ℝ} (hPB : Measurable PB) (hR : Measurable R)
    (hα : Measurable α) (hV : Measurable V)
    (h1 : ∀ x, AgreeClosePiece_LeftQ fun c => ((PB x).ev (α x) c).2)
    (h2 : ∀ x, AgreeClosePiece_Nice (R x)) :
    Measurable fun x => Mval (PB x) (R x) (α x) (V x) := by
  have h : (fun x => Mval (PB x) (R x) (α x) (V x))
      = fun x => (AgreeClosePiece_E (sumHJ (PB x) (R x) (α x)) (V x)).toReal := by
    funext x
    exact AgreeClosePiece_sup (AgreeClosePiece_leftQ_sum (h1 x) (h2 x)) _
  rw [h]
  exact measurable_ereal_toReal.comp (AgreeClosePiece_meas_E _ V
    (fun q => AgreeClosePiece_meas_sumHJ hEv hPB hR hα q) hV)

lemma AgreeClosePiece_meas_Mcopy (hEv : EvMeasurableStmt) {X : Type*} [MeasurableSpace X]
    {P E R : X → MapData} {α V : X → ℝ} (hP : Measurable P) (hE : Measurable E)
    (hR : Measurable R) (hα : Measurable α) (hV : Measurable V) (lo hi : ℝ) (C : Set ℝ)
    (h1 : ∀ x, AgreeClosePiece_Nice (P x)) (h2 : ∀ x, AgreeClosePiece_Nice (E x))
    (h3 : ∀ x, AgreeClosePiece_LeftQ fun c => ((P x).ev (α x) c).2) :
    Measurable fun x => Mcopy (P x) (E x) (R x) (Icc lo hi) C (α x) (V x) := by
  classical
  have hterm : ∀ z : ℚ, Measurable fun x => Hcopy (P x) (E x) (Icc lo hi) (α x) z
      + (((R x).ev (z : ℝ) 0).1 : EReal) := by
    intro z
    set f : X → ℝ → ℝ := fun x r => ((P x).ev (α x) r).2 + ((E x).ev r z).1 with hf
    have hfm : ∀ y : ℝ, Measurable fun x => f x y := fun y =>
      (AgreeClosePiece_meas_ev hEv hP hα measurable_const).snd.add
        (AgreeClosePiece_meas_ev hEv hE measurable_const measurable_const).fst
    have hfu : ∀ x, UpperSemicontinuous (f x) := by
      intro x
      refine UpperSemicontinuous.add (fun r y hy => ?_) (fun r y hy => ?_)
      · exact ((continuous_const.prodMk continuous_id).tendsto r).eventually
          ((h1 x).2.1 (α x, r) y hy)
      · exact ((continuous_id.prodMk continuous_const).tendsto r).eventually
          ((h2 x).1 (r, (z : ℝ)) y hy)
    have hfl : ∀ x, AgreeClosePiece_LeftQ (f x) := fun x =>
      AgreeClosePiece_leftQ_add (h3 x) fun c => (continuous_fst.tendsto _).comp ((h2 x).2.2.1 z c)
    obtain ⟨hNm, hIm⟩ := AgreeClosePiece_meas_first f lo hi hfm hfu hfl
    have heq : (fun x => Hcopy (P x) (E x) (Icc lo hi) (α x) z
          + (((R x).ev (z : ℝ) 0).1 : EReal))
        = fun x => if x ∈ {x | {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}.Nonempty}
            then ((((E x).ev (sInf {r | r ∈ Icc lo hi ∧ 0 ≤ f x r}) z).2
              + ((R x).ev (z : ℝ) 0).1 : ℝ) : EReal) else ⊥ := by
      funext x
      simp only [Hcopy, mem_ofPred_eq, hf]
      split_ifs
      · rw [EReal.coe_add]
      · rw [EReal.bot_add]
    rw [heq]
    refine Measurable.ite hNm (Measurable.coe_real_ereal ?_) measurable_const
    exact (AgreeClosePiece_meas_ev hEv hE hIm measurable_const).snd.add
      (AgreeClosePiece_meas_ev hEv hR measurable_const measurable_const).fst
  have h : (fun x => Mcopy (P x) (E x) (R x) (Icc lo hi) C (α x) (V x))
      = fun x => ⨆ z : ℚ, if (z : ℝ) ∈ C ∧ (z : ℝ) ≤ V x
          then Hcopy (P x) (E x) (Icc lo hi) (α x) z + (((R x).ev (z : ℝ) 0).1 : EReal)
          else ⊥ := by
    funext x
    unfold Mcopy
    rw [iSup_subtype]
    refine iSup_congr fun z => ?_
    by_cases hz : (z : ℝ) ∈ C ∧ (z : ℝ) ≤ V x
    · rw [ite_eq_left hz, iSup_pos hz]
    · rw [ite_eq_right hz, iSup_neg hz]
  rw [h]
  refine Measurable.iSup fun z => Measurable.ite ?_ (hterm z) measurable_const
  exact (MeasurableSet.const ((z : ℝ) ∈ C)).inter (measurableSet_le measurable_const hV)

lemma AgreeClosePiece_meas_gcut (l δ : ℝ) : Measurable (gcut l δ) := by
  unfold gcut
  fun_prop

lemma AgreeClosePiece_meas_gE (l δ : ℝ) : Measurable (gE l δ) := by
  unfold gE
  exact Measurable.ite (measurableSet_singleton ⊥) measurable_const
    (Measurable.ite (measurableSet_singleton ⊤) measurable_const
      ((AgreeClosePiece_meas_gcut l δ).comp measurable_ereal_toReal))

lemma AgreeClosePiece_gcut_mem (l δ y : ℝ) : 0 ≤ gcut l δ y ∧ gcut l δ y ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-! ### The offsets at which a fixed point is in no open cell -/

lemma AgreeClosePiece_count (k : ℕ) (hk : 1 ≤ k) (z : ℝ) (hz : |z| ≤ Lg k ^ 20)
    (s : Finset (Fin (k ^ 4)))
    (hs : ∀ i ∈ s, ∀ n : cells k i, z ∉ cellC k i n) : (s.card : ℝ) ≤ (k : ℝ) ^ 3 + 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK : 0 < k ^ 4 := pow_pos hk 4
  have hKr : ((k ^ 4 : ℕ) : ℝ) = (k : ℝ) ^ 4 := by push_cast; ring
  set t : ℝ := (k : ℝ) ^ 4 * Int.fract (z * (k : ℝ) ^ 2) with ht
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have htK : t < (k : ℝ) ^ 4 := by
    have h := Int.fract_lt_one (z * (k : ℝ) ^ 2)
    calc t < (k : ℝ) ^ 4 * 1 := mul_lt_mul_of_pos_left h (by positivity)
      _ = _ := mul_one _
  set u : ℕ := ⌊t⌋₊ with hu
  have huK : u < k ^ 4 := by
    rw [hu, Nat.floor_lt ht0, hKr]
    exact htK
  set τ : ℝ := t - u with hτ
  have hτ0 : 0 ≤ τ := by
    have := Nat.floor_le ht0
    rw [hτ, hu]
    linarith
  have hτ1 : τ < 1 := by
    have := Nat.lt_floor_add_one t
    rw [hτ, hu]
    linarith
  let J : Fin (k ^ 4) → ℕ := fun i => if i.val ≤ u then u - i.val else u + k ^ 4 - i.val
  have hJlt : ∀ i, J i < k ^ 4 := by
    intro i
    have := i.isLt
    simp only [J]
    split_ifs <;> omega
  have hJinj : Function.Injective J := by
    intro i i' h
    have h1 := i.isLt
    have h2 := i'.isLt
    simp only [J] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have hbad : ∀ i ∈ s, (J i : ℝ) ≤ (k : ℝ) ^ 3 / 2
      ∨ (k : ℝ) ^ 4 - (k : ℝ) ^ 3 / 2 - 1 ≤ J i := by
    intro i hi
    set x : ℝ := z * (k : ℝ) ^ 2 - (i.val : ℝ) / (k : ℝ) ^ 4 with hx
    have hiK : (i.val : ℝ) < (k : ℝ) ^ 4 := by rw [← hKr]; exact_mod_cast i.isLt
    have hfr : Int.fract x = ((J i : ℝ) + τ) / (k : ℝ) ^ 4 := by
      have hJ1 : (J i : ℝ) + 1 ≤ (k : ℝ) ^ 4 := by
        rw [← hKr]; exact_mod_cast hJlt i
      rw [Int.fract_eq_iff]
      refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) (by positivity), ?_, ?_⟩
      · rw [div_lt_one (by positivity)]
        linarith
      have hz2 : z * (k : ℝ) ^ 2 = ⌊z * (k : ℝ) ^ 2⌋ + t / (k : ℝ) ^ 4 := by
        rw [ht, mul_div_cancel_left₀ _ (by positivity : (k : ℝ) ^ 4 ≠ 0)]
        exact (Int.floor_add_fract _).symm
      by_cases h : i.val ≤ u
      · refine ⟨⌊z * (k : ℝ) ^ 2⌋, ?_⟩
        have hJ : (J i : ℝ) = (u : ℝ) - i.val := by
          simp only [J, h, ite_true]
          rw [Nat.cast_sub h]
        have h2 : (J i : ℝ) + τ = t - i.val := by rw [hJ, hτ]; ring
        rw [hx, h2, sub_div]
        linarith
      · refine ⟨⌊z * (k : ℝ) ^ 2⌋ - 1, ?_⟩
        have hJ : (J i : ℝ) = (u : ℝ) + (k : ℝ) ^ 4 - i.val := by
          simp only [J, h, ite_false]
          rw [Nat.cast_sub (by have := i.isLt; omega), Nat.cast_add, hKr]
        have h2 : (J i : ℝ) + τ = t - i.val + (k : ℝ) ^ 4 := by rw [hJ, hτ]; ring
        rw [hx, h2, add_div, sub_div, div_self (by positivity : (k : ℝ) ^ 4 ≠ 0),
          Int.cast_sub, Int.cast_one]
        linarith
    have hnot : ¬ (1 / (2 * (k : ℝ)) < Int.fract x ∧ Int.fract x < 1 - 1 / (2 * (k : ℝ))) := by
      rintro ⟨h1, h2⟩
      have hw : gridW k = ((k : ℝ) ^ 2)⁻¹ := rfl
      have hmg : marg k / 2 = gridW k * (1 / (2 * (k : ℝ))) := by
        unfold marg gridW
        field_simp
      have hw0 : 0 < gridW k := by rw [hw]; positivity
      have hzx : z = offs k i + gridW k * (⌊x⌋ + Int.fract x) := by
        rw [Int.floor_add_fract, hx, offs, hw]
        field_simp
        ring
      have hmem : z ∈ cellC k i ⌊x⌋ := by
        unfold cellC
        rw [hmg]
        have h3 := mul_lt_mul_of_pos_left h1 hw0
        have h4 := mul_lt_mul_of_pos_left h2 hw0
        constructor <;> nlinarith [hzx]
      have hcell : ⌊x⌋ ∈ cells k i := by
        have hz' := abs_le.1 hz
        have hm0 : 0 ≤ marg k := by unfold marg; positivity
        rw [cells, Finset.mem_Icc]
        constructor
        · have h5 : (-(Lg k ^ 20) - offs k i) / gridW k ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) := by
            rw [div_le_iff₀ hw0]
            push_cast
            nlinarith [hmem.2]
          have := Int.ceil_le.2 h5
          omega
        · rw [Int.le_floor, le_div_iff₀ hw0]
          nlinarith [hmem.1]
      exact hs i hi ⟨⌊x⌋, hcell⟩ hmem
    have hhalf : (k : ℝ) ^ 4 * (1 / (2 * (k : ℝ))) = (k : ℝ) ^ 3 / 2 := by
      field_simp
    rw [hfr, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h | h
    · left
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 4), mul_comm, hhalf] at h
      linarith
    · right
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 4), sub_mul, one_mul,
        mul_comm (1 / (2 * (k : ℝ))), hhalf] at h
      linarith
  have hx0 : (0 : ℝ) ≤ (k : ℝ) ^ 3 / 2 := by positivity
  set lo : ℕ := ⌊(k : ℝ) ^ 3 / 2⌋₊ + 1 with hlo
  set hi : ℕ := ⌈(k : ℝ) ^ 4 - (k : ℝ) ^ 3 / 2 - 1⌉₊ with hhi
  have hsub : s.image J ⊆ Finset.range lo ∪ Finset.Ico hi (k ^ 4) := by
    intro j hj
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    rcases hbad i hi' with h | h
    · exact Or.inl (Nat.lt_succ_of_le (Nat.le_floor h))
    · exact Or.inr ⟨Nat.ceil_le.2 h, hJlt i⟩
  have hcard : s.card ≤ lo + (k ^ 4 - hi) := by
    rw [← Finset.card_image_of_injective s hJinj]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range, Nat.card_Ico]
  have h1 : (lo : ℝ) ≤ (k : ℝ) ^ 3 / 2 + 1 := by
    rw [hlo, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hx0]
  have h2 : ((k ^ 4 - hi : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 / 2 + 1 := by
    rcases le_total hi (k ^ 4) with h | h
    · rw [Nat.cast_sub h, hKr]
      have := Nat.le_ceil ((k : ℝ) ^ 4 - (k : ℝ) ^ 3 / 2 - 1)
      rw [← hhi] at this
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      linarith
  have h3 : (s.card : ℝ) ≤ (lo : ℝ) + ((k ^ 4 - hi : ℕ) : ℝ) := by exact_mod_cast hcard
  linarith

/-! ### Averages over the left input, the rest and the window -/

/-- The uniform law on `[0, δ]`. -/
noncomputable def AgreeClosePiece_unif (δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal δ⁻¹ • volume.restrict (Icc 0 δ)

lemma AgreeClosePiece_prob {δ : ℝ} (hδ : 0 < δ) :
    IsProbabilityMeasure (AgreeClosePiece_unif δ) := by
  constructor
  rw [AgreeClosePiece_unif, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), inv_mul_cancel₀ hδ.ne',
    ENNReal.ofReal_one]

lemma AgreeClosePiece_avgA {δ : ℝ} (hδ : 0 < δ) (h : ℝ → ℝ) :
    avgA δ h = ∫ a, h a ∂AgreeClosePiece_unif δ := by
  rw [avgA, AgreeClosePiece_unif, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 hδ.le), smul_eq_mul]

lemma AgreeClosePiece_mem_unif (δ : ℝ) : ∀ᵐ a ∂AgreeClosePiece_unif δ, a ∈ Icc 0 δ :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

lemma AgreeClosePiece_nu_univ (L : ℝ) (r : MapData) : nu L r univ ≤ ENNReal.ofReal (L ^ 20) := by
  unfold nu
  split_ifs with h
  · rwa [Measure.restrict_apply_univ]
  · simp

lemma AgreeClosePiece_nu_window (L : ℝ) (r : MapData) :
    ∀ᵐ v ∂nu L r, v ∈ Ico (-(L ^ 10)) (L ^ 10) := by
  unfold nu
  split_ifs
  · exact ae_restrict_mem measurableSet_Ico
  · simp

noncomputable def AgreeClosePiece_Phi {Ω : Type*} (να : Measure ℝ) (ρ : Measure MapData)
    (κ : Kernel MapData ℝ) (f : ((Ω × ℝ) × MapData) × ℝ → ℝ) (ω : Ω) : ℝ :=
  ∫ a, ∫ r, ∫ v, f (((ω, a), r), v) ∂κ r ∂ρ ∂να

section Phi

variable {Ω : Type*} [MeasurableSpace Ω] (να : Measure ℝ) [IsProbabilityMeasure να]
  (ρ : Measure MapData) [IsProbabilityMeasure ρ] (κ : Kernel MapData ℝ) [IsFiniteKernel κ]

lemma AgreeClosePiece_Phi_meas₁ {f : ((Ω × ℝ) × MapData) × ℝ → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun z : (Ω × ℝ) × MapData => ∫ v, f (z, v) ∂κ z.2 :=
  StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd) hf

lemma AgreeClosePiece_Phi_meas₂ {f : ((Ω × ℝ) × MapData) × ℝ → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x : Ω × ℝ => ∫ r, ∫ v, f ((x, r), v) ∂κ r ∂ρ :=
  StronglyMeasurable.integral_prod_right' (ν := ρ) (AgreeClosePiece_Phi_meas₁ κ hf)

lemma AgreeClosePiece_Phi_meas {f : ((Ω × ℝ) × MapData) × ℝ → ℝ} (hf : StronglyMeasurable f) :
    StronglyMeasurable (AgreeClosePiece_Phi να ρ κ f) :=
  StronglyMeasurable.integral_prod_right' (ν := να) (AgreeClosePiece_Phi_meas₂ ρ κ hf)

lemma AgreeClosePiece_Phi_sub {f g : ((Ω × ℝ) × MapData) × ℝ → ℝ} (hf : StronglyMeasurable f)
    (hg : StronglyMeasurable g) {B M : ℝ} (hB : 0 ≤ B) (hfB : ∀ y, ‖f y‖ ≤ B)
    (hgB : ∀ y, ‖g y‖ ≤ B) (hM : 0 ≤ M) (hκ : ∀ r, κ r univ ≤ ENNReal.ofReal M) (ω : Ω) :
    AgreeClosePiece_Phi να ρ κ f ω - AgreeClosePiece_Phi να ρ κ g ω
      = AgreeClosePiece_Phi να ρ κ (fun y => f y - g y) ω := by
  have hr : ∀ r, (κ r).real univ ≤ M := fun r => ENNReal.toReal_le_of_le_ofReal hM (hκ r)
  have h1 : ∀ h : ((Ω × ℝ) × MapData) × ℝ → ℝ, StronglyMeasurable h → (∀ y, ‖h y‖ ≤ B) →
      ∀ a r, Integrable (fun v => h (((ω, a), r), v)) (κ r) := fun h hh hhB a r =>
    Integrable.of_bound (hh.comp_measurable measurable_prodMk_left).aestronglyMeasurable B
      (ae_of_all _ fun v => hhB _)
  have h2 : ∀ h : ((Ω × ℝ) × MapData) × ℝ → ℝ, StronglyMeasurable h → (∀ y, ‖h y‖ ≤ B) →
      ∀ a r, ‖∫ v, h (((ω, a), r), v) ∂κ r‖ ≤ B * M := fun h hh hhB a r =>
    (norm_integral_le_of_norm_le_const (ae_of_all _ fun v => hhB _)).trans
      (mul_le_mul_of_nonneg_left (hr r) hB)
  have h3 : ∀ h : ((Ω × ℝ) × MapData) × ℝ → ℝ, StronglyMeasurable h → (∀ y, ‖h y‖ ≤ B) →
      ∀ a, Integrable (fun r => ∫ v, h (((ω, a), r), v) ∂κ r) ρ := fun h hh hhB a =>
    Integrable.of_bound
      ((AgreeClosePiece_Phi_meas₁ κ hh).comp_measurable
        measurable_prodMk_left).aestronglyMeasurable (B * M)
      (ae_of_all _ fun r => h2 h hh hhB a r)
  have h4 : ∀ h : ((Ω × ℝ) × MapData) × ℝ → ℝ, StronglyMeasurable h → (∀ y, ‖h y‖ ≤ B) →
      Integrable (fun a => ∫ r, ∫ v, h (((ω, a), r), v) ∂κ r ∂ρ) να := by
    intro h hh hhB
    refine Integrable.of_bound ((AgreeClosePiece_Phi_meas₂ ρ κ hh).comp_measurable
      measurable_prodMk_left).aestronglyMeasurable (B * M) (ae_of_all _ fun a => ?_)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun r => h2 h hh hhB a r)).trans ?_
    rw [probReal_univ, mul_one]
  unfold AgreeClosePiece_Phi
  rw [← integral_sub (h4 f hf hfB) (h4 g hg hgB)]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [← integral_sub (h3 f hf hfB a) (h3 g hg hgB a)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  exact (integral_sub (h1 f hf hfB a r) (h1 g hg hgB a r)).symm

omit [MeasurableSpace Ω] [IsProbabilityMeasure να] [IsProbabilityMeasure ρ]
  [IsFiniteKernel κ] in
lemma AgreeClosePiece_Phi_enorm (f : ((Ω × ℝ) × MapData) × ℝ → ℝ) (ω : Ω) :
    ‖AgreeClosePiece_Phi να ρ κ f ω‖ₑ
      ≤ ∫⁻ a, ∫⁻ r, ∫⁻ v, ‖f (((ω, a), r), v)‖ₑ ∂κ r ∂ρ ∂να :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun _ =>
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun _ =>
      enorm_integral_le_lintegral_enorm _))

end Phi

/-! ### The two integrands as measurable functions -/

lemma AgreeClosePiece_meas_glue (hGM : GlueMeasurableStmt) {X : Type*} [MeasurableSpace X]
    {D D' : X → MapData} (hD : Measurable D) (hD' : Measurable D') :
    Measurable fun x => glue (D x) (D' x) := by
  have h : Measurable fun p : MapData × MapData => glue p.1 p.2 := hGM
  exact h.comp (hD.prodMk hD')

lemma AgreeClosePiece_ext {Z : Type*} [MeasurableSpace Z] {G : Set Z} (hG : MeasurableSet G)
    (f : Z → ℝ) (hf : Measurable fun z : G => f z) : Measurable (G.indicator f) := by
  refine measurable_of_restrict_of_restrict_compl hG ?_ ?_
  · have h : (fun z : G => G.indicator f z) = fun z : G => f z :=
      funext fun z => indicator_of_mem z.2 f
    change Measurable fun z : G => G.indicator f z
    rw [h]
    exact hf
  · have h : (fun z : (Gᶜ : Set Z) => G.indicator f z) = fun _ => (0 : ℝ) :=
      funext fun z => indicator_of_notMem z.2 f
    change Measurable fun z : (Gᶜ : Set Z) => G.indicator f z
    rw [h]
    exact measurable_const

/-- The integrand of `D~`. -/
noncomputable def AgreeClosePiece_F (T : ℚ) (k j i : ℕ) (δ C₃ : ℝ) (p b₀ : MapData)
    (e : cells k i → MapData) (r : MapData) (a v : ℝ) : ℝ :=
  max (-(C₃ * Real.sqrt (stepLen T k) * Lg k)) (min (C₃ * Real.sqrt (stepLen T k) * Lg k)
    (gE (postLen T k j) δ (⨆ n : cells k i, Mcopy p (e n) r (cellI k i n) (cellC k i n) a v)
      - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)))

/-- The integrand of `D`. -/
noncomputable def AgreeClosePiece_D (l δ : ℝ) (p b b₀ r : MapData) (a v : ℝ) : ℝ :=
  gcut l δ (Mval (glue p b) r a v) - gcut l δ (Mval (glue p b₀) r a v)

lemma AgreeClosePiece_D_le (l δ : ℝ) (p b b₀ r : MapData) (a v : ℝ) :
    ‖AgreeClosePiece_D l δ p b b₀ r a v‖ ≤ 1 := by
  have h1 := AgreeClosePiece_gcut_mem l δ (Mval (glue p b) r a v)
  have h2 := AgreeClosePiece_gcut_mem l δ (Mval (glue p b₀) r a v)
  rw [Real.norm_eq_abs, AgreeClosePiece_D, abs_le]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

lemma AgreeClosePiece_F_le {T : ℚ} {k j i : ℕ} {δ C₃ : ℝ}
    (hA : 0 ≤ C₃ * Real.sqrt (stepLen T k) * Lg k) (p b₀ : MapData)
    (e : cells k i → MapData) (r : MapData) (a v : ℝ) :
    ‖AgreeClosePiece_F T k j i δ C₃ p b₀ e r a v‖ ≤ C₃ * Real.sqrt (stepLen T k) * Lg k := by
  rw [Real.norm_eq_abs, AgreeClosePiece_F, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

section
attribute [local irreducible] glue Mval Mcopy gcut gE

/-- Measurable versions of both integrands on any space carrying the maps with their laws. -/
lemma AgreeClosePiece_rep (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (l0 : Laws μ) (T : ℚ) (k j i : ℕ) {δ C₃ : ℝ} (hδ : 0 < δ)
    (ht : 0 < preLen T k j) (hm : 0 < stepLen T k) (hl : 0 < postLen T k j)
    (hA : 0 ≤ C₃ * Real.sqrt (stepLen T k) * Lg k) {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (P B B₀ : Ω → MapData)
    (E : Ω → cells k i → MapData)
    (hP : MeasurePreserving P ρ (μ (preLen T k j)))
    (hB : MeasurePreserving B ρ (μ (stepLen T k)))
    (hB₀ : MeasurePreserving B₀ ρ (μ (stepLen T k)))
    (_hE : Measurable E) (hEn : ∀ n, MeasurePreserving (fun ω => E ω n) ρ (μ (stepLen T k)))
    (hPB : MeasurePreserving (fun ω => (P ω, B ω)) ρ
      ((μ (preLen T k j)).prod (μ (stepLen T k))))
    (hPB₀ : MeasurePreserving (fun ω => (P ω, B₀ ω)) ρ
      ((μ (preLen T k j)).prod (μ (stepLen T k)))) :
    ∃ F₁ F₂ : ((Ω × ℝ) × MapData) × ℝ → ℝ, StronglyMeasurable F₁ ∧ StronglyMeasurable F₂ ∧
      (∀ y, ‖F₁ y‖ ≤ 1) ∧ (∀ y, ‖F₂ y‖ ≤ C₃ * Real.sqrt (stepLen T k) * Lg k) ∧
      ∀ᵐ ω ∂ρ, ∀ᵐ a ∂AgreeClosePiece_unif δ, ∀ᵐ r ∂μ (postLen T k j), ∀ v : ℝ,
        F₁ (((ω, a), r), v) = AgreeClosePiece_D (postLen T k j) δ (P ω) (B ω) (B₀ ω) r a v ∧
        F₂ (((ω, a), r), v)
          = AgreeClosePiece_F T k j i δ C₃ (P ω) (B₀ ω) (E ω) r a v := by
  classical
  have := l0.prob _ ht
  have := l0.prob _ hm
  have := l0.prob _ hl
  have := AgreeClosePiece_prob hδ
  have htm : 0 < preLen T k j + stepLen T k := add_pos ht hm
  have := l0.prob _ htm
  have hglue : MeasurePreserving (fun x : MapData × MapData => glue x.1 x.2)
      ((μ (preLen T k j)).prod (μ (stepLen T k))) (μ (preLen T k j + stepLen T k)) :=
    ⟨AgreeClosePiece_meas_glue hGM measurable_fst measurable_snd, (l0.glued _ _ ht hm).symm⟩
  obtain ⟨Nt, hNtm, hNt, hNtae⟩ := AgreeClosePiece_good (AgreeClosePiece_nice_ae l0 _ ht)
  obtain ⟨Nm, hNmm, hNm, hNmae⟩ := AgreeClosePiece_good (AgreeClosePiece_nice_ae l0 _ hm)
  obtain ⟨Nl, hNlm, hNl, hNlae⟩ := AgreeClosePiece_good (AgreeClosePiece_nice_ae l0 _ hl)
  obtain ⟨Tt, hTtm, hTt, hTtae⟩ := AgreeClosePiece_good
    (AgreeClosePiece_leftQ_ae hEv l0 _ ht (AgreeClosePiece_unif δ))
  obtain ⟨Ts, hTsm, hTs, hTsae⟩ := AgreeClosePiece_good
    (AgreeClosePiece_leftQ_ae hEv l0 _ htm (AgreeClosePiece_unif δ))
  set G : Set ((Ω × ℝ) × MapData) := {z | P z.1.1 ∈ Nt ∧ B z.1.1 ∈ Nm ∧ B₀ z.1.1 ∈ Nm ∧
    (∀ n, E z.1.1 n ∈ Nm) ∧ z.2 ∈ Nl ∧ (P z.1.1, z.1.2) ∈ Tt ∧
    (glue (P z.1.1) (B z.1.1), z.1.2) ∈ Ts ∧ (glue (P z.1.1) (B₀ z.1.1), z.1.2) ∈ Ts}
    with hGdef
  have hω : Measurable fun z : (Ω × ℝ) × MapData => z.1.1 := measurable_fst.comp measurable_fst
  have ha : Measurable fun z : (Ω × ℝ) × MapData => z.1.2 := measurable_snd.comp measurable_fst
  have hGm : MeasurableSet G := by
    have h1 : ∀ n : cells k i, MeasurableSet {z : (Ω × ℝ) × MapData | E z.1.1 n ∈ Nm} :=
      fun n => (hEn n).measurable.comp hω hNmm
    have h2 : MeasurableSet {z : (Ω × ℝ) × MapData | ∀ n, E z.1.1 n ∈ Nm} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter h1
    exact (hP.measurable.comp hω hNtm).inter ((hB.measurable.comp hω hNmm).inter
      ((hB₀.measurable.comp hω hNmm).inter (h2.inter ((measurable_snd hNlm).inter
      ((((hP.measurable.comp hω).prodMk ha) hTtm).inter
      ((((AgreeClosePiece_meas_glue hGM (hP.measurable.comp hω) (hB.measurable.comp hω)).prodMk
        ha) hTsm).inter
      (((AgreeClosePiece_meas_glue hGM (hP.measurable.comp hω) (hB₀.measurable.comp hω)).prodMk
        ha) hTsm)))))))
  set S : Set (((Ω × ℝ) × MapData) × ℝ) := Prod.fst ⁻¹' G with hS
  have hSm : MeasurableSet S := measurable_fst hGm
  have hmz : Measurable fun y : S => y.1.1 := measurable_fst.comp measurable_subtype_coe
  have hmv : Measurable fun y : S => y.1.2 := measurable_snd.comp measurable_subtype_coe
  have hmω : Measurable fun y : S => y.1.1.1.1 := hω.comp hmz
  have hma : Measurable fun y : S => y.1.1.1.2 := ha.comp hmz
  have hmr : Measurable fun y : S => y.1.1.2 := measurable_snd.comp hmz
  have hmP : Measurable fun y : S => P y.1.1.1.1 := hP.measurable.comp hmω
  have hmB : Measurable fun y : S => B y.1.1.1.1 := hB.measurable.comp hmω
  have hmB₀ : Measurable fun y : S => B₀ y.1.1.1.1 := hB₀.measurable.comp hmω
  have hg : ∀ y : S, y.1.1 ∈ G := fun y => y.2
  have hM : ∀ (B' : Ω → MapData), Measurable (fun y : S => B' y.1.1.1.1) →
      (∀ y : S, (glue (P y.1.1.1.1) (B' y.1.1.1.1), y.1.1.1.2) ∈ Ts) →
      Measurable fun y : S => gcut (postLen T k j) δ
        (Mval (glue (P y.1.1.1.1) (B' y.1.1.1.1)) y.1.1.2 y.1.1.1.2 y.1.2) := by
    intro B' hB' hB'T
    exact (AgreeClosePiece_meas_gcut _ _).comp (AgreeClosePiece_meas_Mval hEv
      (AgreeClosePiece_meas_glue hGM hmP hB') hmr hma hmv (fun y => hTs _ (hB'T y))
      (fun y => hNl _ (hg y).2.2.2.2.1))
  have hF₁ : Measurable fun y : S => AgreeClosePiece_D (postLen T k j) δ (P y.1.1.1.1)
      (B y.1.1.1.1) (B₀ y.1.1.1.1) y.1.1.2 y.1.1.1.2 y.1.2 :=
    (hM B hmB fun y => (hg y).2.2.2.2.2.2.1).sub (hM B₀ hmB₀ fun y => (hg y).2.2.2.2.2.2.2)
  have hF₂ : Measurable fun y : S => AgreeClosePiece_F T k j i δ C₃ (P y.1.1.1.1)
      (B₀ y.1.1.1.1) (E y.1.1.1.1) y.1.1.2 y.1.1.1.2 y.1.2 := by
    have hsup : Measurable fun y : S => ⨆ n : cells k i, Mcopy (P y.1.1.1.1) (E y.1.1.1.1 n)
        y.1.1.2 (cellI k i n) (cellC k i n) y.1.1.1.2 y.1.2 :=
      Measurable.iSup fun n => AgreeClosePiece_meas_Mcopy hEv hmP
        ((hEn n).measurable.comp hmω) hmr hma hmv _ _ (cellC k i n)
        (fun y => hNt _ (hg y).1) (fun y => hNm _ ((hg y).2.2.2.1 n))
        (fun y => hTt _ (hg y).2.2.2.2.2.1)
    exact measurable_const.max (measurable_const.min
      (((AgreeClosePiece_meas_gE _ _).comp hsup).sub
        (hM B₀ hmB₀ fun y => (hg y).2.2.2.2.2.2.2)))
  refine ⟨S.indicator fun y => AgreeClosePiece_D (postLen T k j) δ (P y.1.1.1) (B y.1.1.1)
      (B₀ y.1.1.1) y.1.2 y.1.1.2 y.2,
    S.indicator fun y => AgreeClosePiece_F T k j i δ C₃ (P y.1.1.1) (B₀ y.1.1.1) (E y.1.1.1)
      y.1.2 y.1.1.2 y.2,
    (AgreeClosePiece_ext hSm _ hF₁).stronglyMeasurable,
    (AgreeClosePiece_ext hSm _ hF₂).stronglyMeasurable, fun y => ?_, fun y => ?_, ?_⟩
  · exact (norm_indicator_le_norm_self _ _).trans (AgreeClosePiece_D_le _ _ _ _ _ _ _ _)
  · exact (norm_indicator_le_norm_self _ _).trans (AgreeClosePiece_F_le hA _ _ _ _ _ _)
  have hpair : ∀ (s : ℚ) (f : Ω → MapData), MeasurePreserving f ρ (μ s) →
      ∀ U : Set (MapData × ℝ), (∀ᵐ x ∂(μ s).prod (AgreeClosePiece_unif δ), x ∈ U) → 0 < s →
      ∀ᵐ ω ∂ρ, ∀ᵐ a ∂AgreeClosePiece_unif δ, (f ω, a) ∈ U := by
    intro s f hf U hU hs
    have := l0.prob s hs
    exact Measure.ae_ae_of_ae_prod
      ((hf.prod (MeasurePreserving.id (AgreeClosePiece_unif δ))).quasiMeasurePreserving.ae hU)
  have h1 : ∀ᵐ ω ∂ρ, P ω ∈ Nt := hP.quasiMeasurePreserving.ae hNtae
  have h2 : ∀ᵐ ω ∂ρ, B ω ∈ Nm := hB.quasiMeasurePreserving.ae hNmae
  have h3 : ∀ᵐ ω ∂ρ, B₀ ω ∈ Nm := hB₀.quasiMeasurePreserving.ae hNmae
  have h4 : ∀ᵐ ω ∂ρ, ∀ n, E ω n ∈ Nm :=
    ae_all_iff.2 fun n => (hEn n).quasiMeasurePreserving.ae hNmae
  have h5 := hpair _ P hP Tt hTtae ht
  have h6 := hpair _ (fun ω => glue (P ω) (B ω)) (hglue.comp hPB) Ts hTsae htm
  have h7 := hpair _ (fun ω => glue (P ω) (B₀ ω)) (hglue.comp hPB₀) Ts hTsae htm
  filter_upwards [h1, h2, h3, h4, h5, h6, h7] with ω e1 e2 e3 e4 e5 e6 e7
  filter_upwards [e5, e6, e7] with a f5 f6 f7
  filter_upwards [hNlae] with r hr v
  have hmem : (((ω, a), r), v) ∈ S := ⟨e1, e2, e3, e4, hr, f5, f6, f7⟩
  exact ⟨indicator_of_mem hmem _, indicator_of_mem hmem _⟩

end

/-! ### Small facts for the bound -/

lemma AgreeClosePiece_meas_fval (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (l0 : Laws μ) (δ : ℝ) {t l : ℚ} (ht : 0 < t) (hl : 0 < l) :
    Measurable fun x : MapData × MapData => fval μ δ t l x.1 x.2 := by
  have := l0.prob l hl
  have hY : Measurable (Yof δ) := by
    have h0 : StronglyMeasurable fun x : (MapData × ℝ) × ℝ => (x.1.1.ev x.1.2 x.2).2 :=
      (AgreeClosePiece_meas_ev hEv (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst) measurable_snd).snd.stronglyMeasurable
    have h1 := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 δ)) h0
    have h2 := StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 δ)) h1
    exact h2.measurable.const_mul _
  have h : (fun x : MapData × MapData => fval μ δ t l x.1 x.2)
      = fun x => ∫ r, Yof δ (glue (glue x.1 x.2) r) ∂μ l := by
    funext x
    simp only [fval, lawAt, join3, ht.ne', hl.ne', ite_false]
  rw [h]
  have h3 : StronglyMeasurable fun y : (MapData × MapData) × MapData =>
      Yof δ (glue (glue y.1.1 y.1.2) y.2) :=
    (hY.comp (AgreeClosePiece_meas_glue hGM (AgreeClosePiece_meas_glue hGM
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
      measurable_snd)).stronglyMeasurable
  exact (StronglyMeasurable.integral_prod_right' (ν := μ l) h3).measurable

/-- If a maximiser up to `v` lies in an open cell, the supremum over the rationals in the cells is
the supremum over all rationals. -/
lemma AgreeClosePiece_sup_cells {h : ℝ → ℝ} (hl : AgreeClosePiece_LeftQ h) (v z : ℝ)
    (hz : z ≤ v) (hmax : ∀ y ≤ v, h y ≤ h z) (C : ℚ → Prop) [DecidablePred C] (lo hi : ℝ)
    (hmem : z ∈ Ioo lo hi) (hC : ∀ q : ℚ, (q : ℝ) ∈ Ioo lo hi → C q) :
    (⨆ q : ℚ, if C q ∧ (q : ℝ) ≤ v then (h q : EReal) else ⊥) = AgreeClosePiece_E h v := by
  refine le_antisymm (iSup_mono fun q => ?_) ?_
  · by_cases h1 : C q ∧ (q : ℝ) ≤ v
    · rw [ite_eq_left h1, ite_eq_left h1.2]
    · rw [ite_eq_right h1]
      exact bot_le
  have h2 : AgreeClosePiece_E h v ≤ (h z : EReal) := by
    refine iSup_le fun q => ?_
    split_ifs with hq
    · exact EReal.coe_le_coe_iff.2 (hmax _ hq)
    · exact bot_le
  refine h2.trans (not_lt.1 fun hlt => ?_)
  obtain ⟨x, hx1, hx2⟩ := EReal.exists_between_coe_real hlt
  have hx : x < h z := EReal.coe_lt_coe_iff.1 hx2
  obtain ⟨q, hq1, hq2, hq3⟩ := AgreeClosePiece_leftQ_use hl z
    (ε := h z - x) (δ := z - lo) (by linarith) (by linarith [hmem.1])
  have hqC : C q := hC q ⟨by linarith, hq2.trans hmem.2⟩
  have h3 : (h q : EReal) ≤ ⨆ q : ℚ, if C q ∧ (q : ℝ) ≤ v then (h q : EReal) else ⊥ :=
    le_iSup_of_le q (by rw [ite_eq_left ⟨hqC, hq2.le.trans hz⟩])
  have h4 : (h q : EReal) < (x : EReal) := lt_of_le_of_lt h3 hx1
  have h5 := EReal.coe_lt_coe_iff.1 h4
  linarith

lemma AgreeClosePiece_cell_bound {k i : ℕ} (hk : 1 ≤ k) (n : cells k i) {z : ℝ}
    (hz : z ∈ cellC k i n) : |z| ≤ Lg k ^ 20 + 1 := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : gridW k = ((k : ℝ) ^ 2)⁻¹ := rfl
  have hw0 : 0 < gridW k := by rw [hw]; positivity
  have hw1 : gridW k ≤ 1 := by
    rw [hw]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hk0)
  have hm0 : 0 ≤ marg k := by unfold marg; positivity
  have hn := Finset.mem_Icc.1 n.2
  have h1 : (-(Lg k ^ 20) - offs k i) / gridW k ≤ ((n : ℤ) : ℝ) + 1 := by
    have h := Int.ceil_le.1 (show ⌈(-(Lg k ^ 20) - offs k i) / gridW k⌉ ≤ (n : ℤ) + 1 by omega)
    exact_mod_cast h
  have h2 : ((n : ℤ) : ℝ) ≤ (Lg k ^ 20 - offs k i) / gridW k := Int.le_floor.1 hn.2
  rw [div_le_iff₀ hw0] at h1
  rw [le_div_iff₀ hw0] at h2
  unfold cellC at hz
  rw [abs_le]
  constructor <;> nlinarith [hz.1, hz.2]

lemma AgreeClosePiece_sq {x y : ℝ} :
    ENNReal.ofReal ((x + y) ^ 2) ≤ 2 * ENNReal.ofReal (x ^ 2) + 2 * ENNReal.ofReal (y ^ 2) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - y)])

/-- The real inequality behind the bound of the square of `D - D~`. -/
lemma AgreeClosePiece_real {d A M x z : ℝ} (_hA : 0 ≤ A) (_hM : 0 ≤ M) (hx0 : 0 ≤ x) (hx : x ≤ M)
    (hz0 : 0 ≤ z) (hz : z ≤ 3) (h : |d| ≤ 2 * A * x + (1 + A) * M * z) :
    d ^ 2 ≤ 8 * A ^ 2 * M * x + 6 * (1 + A) ^ 2 * M ^ 2 * z := by
  have h1 : d ^ 2 ≤ (2 * A * x + (1 + A) * M * z) ^ 2 := by
    rw [← sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : x * x ≤ M * x := mul_le_mul_of_nonneg_right hx hx0
  have h3 : z * z ≤ 3 * z := mul_le_mul_of_nonneg_right hz hz0
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * A ^ 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * ((1 + A) * M) ^ 2 by positivity)
  nlinarith [sq_nonneg (2 * A * x - (1 + A) * M * z)]

/-! ### The right inputs covered by the cells -/

section
attribute [local irreducible] glue Mval gcut

open scoped Classical in
/-- The supremum of `H + J` over the rational points of the open cells. -/
noncomputable def AgreeClosePiece_S (k i : ℕ) (p b r : MapData) (a v : ℝ) : EReal :=
  ⨆ z : ℚ, if (∃ n : cells k i, (z : ℝ) ∈ cellC k i n) ∧ (z : ℝ) ≤ v
    then (sumHJ (glue p b) r a z : EReal) else ⊥

lemma AgreeClosePiece_sup_copy {k i : ℕ} (p b : MapData) (e : cells k i → MapData) (r : MapData)
    (a v : ℝ) (h : ∀ n : cells k i, ∀ z : ℚ, (z : ℝ) ∈ cellC k i n →
      Hcopy p (e n) (cellI k i n) a z + ((r.ev z 0).1 : EReal)
        = (sumHJ (glue p b) r a z : EReal)) :
    (⨆ n : cells k i, Mcopy p (e n) r (cellI k i n) (cellC k i n) a v)
      = AgreeClosePiece_S k i p b r a v := by
  classical
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun z => ?_)
  · unfold Mcopy
    refine iSup_le fun z => ?_
    rw [h n z.1 z.2.1]
    unfold AgreeClosePiece_S
    refine le_iSup_of_le z.1 ?_
    rw [ite_eq_left ⟨⟨n, z.2.1⟩, z.2.2⟩]
  · split_ifs with hz
    · obtain ⟨⟨n, hn⟩, hv⟩ := hz
      refine le_iSup_of_le n ?_
      rw [← h n z hn]
      exact le_iSup (fun z : {z : ℚ // (z : ℝ) ∈ cellC k i n ∧ (z : ℝ) ≤ v} =>
        Hcopy p (e n) (cellI k i n) a (z.1 : ℝ) + ((r.ev (z.1 : ℝ) 0).1 : EReal)) ⟨z, hn, hv⟩
    · exact bot_le

lemma AgreeClosePiece_E_max {h : ℝ → ℝ} (hl : AgreeClosePiece_LeftQ h) (v z : ℝ) (hz : z ≤ v)
    (hmax : ∀ y ≤ v, h y ≤ h z) : AgreeClosePiece_E h v = (h z : EReal) := by
  refine le_antisymm (iSup_le fun q => ?_) (not_lt.1 fun hlt => ?_)
  · split_ifs with hq
    · exact EReal.coe_le_coe_iff.2 (hmax _ hq)
    · exact bot_le
  obtain ⟨x, hx1, hx2⟩ := EReal.exists_between_coe_real hlt
  have hx : x < h z := EReal.coe_lt_coe_iff.1 hx2
  obtain ⟨q, _, hq2, hq3⟩ := AgreeClosePiece_leftQ_use hl z (ε := h z - x) (δ := 1)
    (by linarith) one_pos
  have h3 := AgreeClosePiece_le_E (h := h) (v := v) (q := q) (hq2.le.trans hz)
  have h4 := EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt h3 hx1)
  linarith

lemma AgreeClosePiece_S_eq {k i : ℕ} {p b r : MapData} {a v z : ℝ}
    (hl : AgreeClosePiece_LeftQ (sumHJ (glue p b) r a)) (hz : z ≤ v)
    (hmax : ∀ y ≤ v, sumHJ (glue p b) r a y ≤ sumHJ (glue p b) r a z)
    (n : cells k i) (hn : z ∈ cellC k i n) :
    AgreeClosePiece_S k i p b r a v = AgreeClosePiece_E (sumHJ (glue p b) r a) v := by
  classical
  unfold cellC at hn
  unfold AgreeClosePiece_S
  convert AgreeClosePiece_sup_cells hl v z hz hmax
    (fun q : ℚ => ∃ n : cells k i, (q : ℝ) ∈ cellC k i n) _ _ hn (fun q hq => ⟨n, hq⟩)

lemma AgreeClosePiece_clip {A x : ℝ} (h : |x| ≤ A) : max (-A) (min A x) = x := by
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

open scoped Classical in
/-- Where the cut is near, the copies agree and the maximum is in the window, the two integrands
differ only where the cells miss the maximum. -/
lemma AgreeClosePiece_point {T : ℚ} {k j i : ℕ} {δ C₃ C₃m : ℝ} (hC : C₃m ≤ C₃)
    (hC0 : 0 ≤ C₃m) (hL : 0 ≤ Lg k) (hk : 1 ≤ k) (p b b₀ : MapData) (e : cells k i → MapData)
    (r : MapData) (a v : ℝ)
    (hcop : ∀ n : cells k i, ∀ x ∈ cellI k i n, ∀ y ∈ cellI k i n, b.ev x y = (e n).ev x y)
    (hgl : Lib_Agree_Glued p b)
    (hnear : ∀ a z r : ℝ, |a| ≤ 1 → |z| ≤ Lg k ^ 20 + 1 → (p.ev a r).2 + (b.ev r z).1 = 0 →
      |r - z| < marg k / 4)
    (ha : |a| ≤ 1) (hlq : AgreeClosePiece_LeftQ (sumHJ (glue p b) r a))
    (hmax : MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20))
    (hdiff : |gcut (postLen T k j) δ (Mval (glue p b) r a v)
        - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)|
      ≤ C₃m * Real.sqrt (stepLen T k) * Lg k) :
    |AgreeClosePiece_D (postLen T k j) δ p b b₀ r a v
        - AgreeClosePiece_F T k j i δ C₃ p b₀ e r a v|
      ≤ if AgreeClosePiece_S k i p b r a v ≠ AgreeClosePiece_E (sumHJ (glue p b) r a) v
        then 2 * (C₃ * Real.sqrt (stepLen T k) * Lg k) else 0 := by
  have hcells : ∀ n : cells k i, ∀ z : ℚ, (z : ℝ) ∈ cellC k i n →
      Hcopy p (e n) (cellI k i n) a z + ((r.ev z 0).1 : EReal)
        = (sumHJ (glue p b) r a z : EReal) := by
    intro n z hz
    rw [Lib_Agree_Hcopy (g := glue p b) (b := b) hz (hgl.cut a z)
      (fun r' h0 => hnear a z r' ha (AgreeClosePiece_cell_bound hk n hz) h0) (hcop n),
      sumHJ, EReal.coe_add]
  have hS := AgreeClosePiece_sup_copy p b e r a v hcells
  set A : ℝ := C₃ * Real.sqrt (stepLen T k) * Lg k with hAdef
  have hA0 : C₃m * Real.sqrt (stepLen T k) * Lg k ≤ A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)) hL
  have hA : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg hC0 (Real.sqrt_nonneg _)) hL) hA0
  have hD : |AgreeClosePiece_D (postLen T k j) δ p b b₀ r a v| ≤ A := hdiff.trans hA0
  unfold AgreeClosePiece_F
  rw [hS, ← hAdef]
  split_ifs with h
  · have h1 : |max (-A) (min A (gE (postLen T k j) δ (AgreeClosePiece_S k i p b r a v)
        - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)))| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    exact (abs_sub _ _).trans (by linarith)
  · rw [not_not] at h
    obtain ⟨z, hz, hzm⟩ := hmax.1
    have hM : Mval (glue p b) r a v = sumHJ (glue p b) r a z := by
      unfold Mval
      refine IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, fun w hw => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hw
      exact hzm y hy
    have hg : gE (postLen T k j) δ (AgreeClosePiece_S k i p b r a v)
        = gcut (postLen T k j) δ (Mval (glue p b) r a v) := by
      rw [h, AgreeClosePiece_E_max hlq v z hz hzm, hM, gE, ite_eq_right (EReal.coe_ne_bot _),
        ite_eq_right (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [hg]
    have h2 := AgreeClosePiece_clip hD
    unfold AgreeClosePiece_D at h2 ⊢
    rw [h2, sub_self, abs_zero]

open scoped Classical in
lemma AgreeClosePiece_miss_card {k : ℕ} (hk : 1 ≤ k) {p b r : MapData} {a v : ℝ}
    (hlq : AgreeClosePiece_LeftQ (sumHJ (glue p b) r a))
    (hmax : MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20)) :
    ((Finset.univ.filter fun i : Fin (k ^ 4) => AgreeClosePiece_S k i p b r a v
        ≠ AgreeClosePiece_E (sumHJ (glue p b) r a) v).card : ℝ) ≤ (k : ℝ) ^ 3 + 2 := by
  obtain ⟨⟨z, hz, hzm⟩, hW⟩ := hmax
  refine AgreeClosePiece_count k hk z (hW z hz hzm) _ fun i hi n hn => ?_
  exact (Finset.mem_filter.1 hi).2 (AgreeClosePiece_S_eq hlq hz hzm n hn)

/-- The space of the inputs, of `a`, of the rest and of `v`. -/
abbrev AgreeClosePiece_Y : Type := (((MapData × MapData) × ℝ) × MapData) × ℝ

/-- The space of the four maps of `MaxStmt`. -/
abbrev AgreeClosePiece_Q : Type := MapData × (MapData × (MapData × MapData))

/-- Where the cells miss the supremum. -/
def AgreeClosePiece_Miss (k i : ℕ) : Set ((((MapData × MapData) × ℝ) × MapData) × ℝ) :=
  {y | AgreeClosePiece_S k i y.1.1.1.1 y.1.1.1.2 y.1.2 y.1.1.2 y.2
    ≠ AgreeClosePiece_E (sumHJ (glue y.1.1.1.1 y.1.1.1.2) y.1.2 y.1.1.2) y.2}

lemma AgreeClosePiece_Miss_meas (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    (k i : ℕ) : MeasurableSet (AgreeClosePiece_Miss k i) := by
  classical
  have hs : ∀ q : ℚ, Measurable fun y : (((MapData × MapData) × ℝ) × MapData) × ℝ =>
      sumHJ (glue y.1.1.1.1 y.1.1.1.2) y.1.2 y.1.1.2 q := fun q =>
    AgreeClosePiece_meas_sumHJ hEv (AgreeClosePiece_meas_glue hGM (by fun_prop) (by fun_prop))
      (by fun_prop) (by fun_prop) q
  have h1 : Measurable fun y : (((MapData × MapData) × ℝ) × MapData) × ℝ =>
      AgreeClosePiece_S k i y.1.1.1.1 y.1.1.1.2 y.1.2 y.1.1.2 y.2 :=
    Measurable.iSup fun z => Measurable.ite
      ((MeasurableSet.const _).inter (measurableSet_le measurable_const measurable_snd))
      (hs z).coe_real_ereal measurable_const
  have h2 : Measurable fun y : (((MapData × MapData) × ℝ) × MapData) × ℝ =>
      AgreeClosePiece_E (sumHJ (glue y.1.1.1.1 y.1.1.1.2) y.1.2 y.1.1.2) y.2 :=
    AgreeClosePiece_meas_E _ _ hs measurable_snd
  have h : AgreeClosePiece_Miss k i
      = {y | AgreeClosePiece_S k i y.1.1.1.1 y.1.1.1.2 y.1.2 y.1.1.2 y.2
          < AgreeClosePiece_E (sumHJ (glue y.1.1.1.1 y.1.1.1.2) y.1.2 y.1.1.2) y.2} ∪
        {y | AgreeClosePiece_E (sumHJ (glue y.1.1.1.1 y.1.1.1.2) y.1.2 y.1.1.2) y.2
          < AgreeClosePiece_S k i y.1.1.1.1 y.1.1.1.2 y.1.2 y.1.1.2 y.2} := by
    ext y
    exact ne_iff_lt_or_gt
  rw [h]
  exact (measurableSet_lt h1 h2).union (measurableSet_lt h2 h1)

/-- The `ν`-measure of the values at which offset number `i` misses the supremum. -/
noncomputable def AgreeClosePiece_X (να : Measure ℝ) (ρ : Measure MapData)
    (κ : Kernel MapData ℝ) (k i : ℕ) (x : MapData × MapData) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ r, ∫⁻ v, (AgreeClosePiece_Miss k i).indicator 1 (((x, a), r), v) ∂κ r ∂ρ ∂να

section X

variable (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt) (να : Measure ℝ) [SFinite να]
  (ρ : Measure MapData) [SFinite ρ] (κ : Kernel MapData ℝ) [IsFiniteKernel κ] (k i : ℕ)
include hEv hGM

omit [SFinite να] [SFinite ρ] in
lemma AgreeClosePiece_X_meas₁ :
    Measurable fun z : ((MapData × MapData) × ℝ) × MapData =>
      ∫⁻ v, (AgreeClosePiece_Miss k i).indicator 1 (z, v) ∂κ z.2 :=
  Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
    (measurable_const.indicator (AgreeClosePiece_Miss_meas hEv hGM k i))

omit [SFinite να] in
lemma AgreeClosePiece_X_meas₂ :
    Measurable fun z : (MapData × MapData) × ℝ =>
      ∫⁻ r, ∫⁻ v, (AgreeClosePiece_Miss k i).indicator 1 ((z, r), v) ∂κ r ∂ρ :=
  Measurable.lintegral_prod_right' (ν := ρ) (AgreeClosePiece_X_meas₁ hEv hGM κ k i)

lemma AgreeClosePiece_X_meas : Measurable (AgreeClosePiece_X να ρ κ k i) :=
  Measurable.lintegral_prod_right' (ν := να) (AgreeClosePiece_X_meas₂ hEv hGM ρ κ k i)

end X

lemma AgreeClosePiece_sq_enorm {d A M : ℝ} {X Z : ℝ≥0∞} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hX : X ≤ ENNReal.ofReal M) (hZ : Z ≤ 3)
    (h : ‖d‖ₑ ≤ ENNReal.ofReal (2 * A) * X + ENNReal.ofReal (1 + A) * ENNReal.ofReal M * Z) :
    ENNReal.ofReal (d ^ 2) ≤ ENNReal.ofReal (8 * A ^ 2 * M) * X
      + ENNReal.ofReal (6 * (1 + A) ^ 2 * M ^ 2) * Z := by
  have hXt : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX
  have hZt : Z ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.ofNat_ne_top) hZ
  obtain ⟨x, hx0, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ X = ENNReal.ofReal x :=
    ⟨X.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hXt).symm⟩
  obtain ⟨z, hz0, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ Z = ENNReal.ofReal z :=
    ⟨Z.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hZt).symm⟩
  have hx : x ≤ M := (ENNReal.ofReal_le_ofReal_iff hM).1 hX
  have hz : z ≤ 3 := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3] at hZ
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hZ
  have h1A : 0 ≤ 1 + A := by linarith
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul h1A, ← ENNReal.ofReal_mul (mul_nonneg h1A hM),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg h1A hM) hz0)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (by positivity) (mul_nonneg (mul_nonneg h1A hM) hz0))).1 h
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (AgreeClosePiece_real hA hM hx0 hx hz0 hz h')

lemma AgreeClosePiece_iter {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite ν] [SFinite τ]
    (g : α × (β × γ) → ℝ≥0∞) (hg : AEMeasurable g (μ.prod (ν.prod τ))) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, g (a, (b, c)) ∂τ ∂ν ∂μ = ∫⁻ z, g z ∂μ.prod (ν.prod τ) := by
  rw [lintegral_prod g hg]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hg.ae_eq_mk] with a h
  have ha : AEMeasurable (fun y => g (a, y)) (ν.prod τ) :=
    ⟨fun y => hg.mk g (a, y), hg.measurable_mk.comp measurable_prodMk_left, h⟩
  exact (lintegral_prod _ ha).symm

lemma AgreeClosePiece_Dval_eq {μ : ℚ → Measure MapData} {δ : ℝ} (hδ : 0 < δ) (T : ℚ) (k j : ℕ)
    (κ : Kernel MapData ℝ) (hκ : ∀ᵐ r ∂μ (postLen T k j), κ r = nu (Lg k) r)
    {Ω : Type*} (F : ((Ω × ℝ) × MapData) × ℝ → ℝ) (ω : Ω) (p b b₀ : MapData)
    (h : ∀ᵐ a ∂AgreeClosePiece_unif δ, ∀ᵐ r ∂μ (postLen T k j), ∀ v : ℝ,
      F (((ω, a), r), v) = AgreeClosePiece_D (postLen T k j) δ p b b₀ r a v) :
    Dval μ δ T k j p b b₀
      = AgreeClosePiece_Phi (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ F ω := by
  unfold Dval AgreeClosePiece_Phi
  rw [AgreeClosePiece_avgA hδ]
  refine integral_congr_ae ?_
  filter_upwards [h] with a ha
  refine integral_congr_ae ?_
  filter_upwards [ha, hκ] with r hr hk
  rw [hk]
  exact integral_congr_ae (ae_of_all _ fun v => (hr v).symm)

lemma AgreeClosePiece_Dtil_eq {μ : ℚ → Measure MapData} {δ C₃ : ℝ} (hδ : 0 < δ) (T : ℚ)
    (k j i : ℕ) (κ : Kernel MapData ℝ) (hκ : ∀ᵐ r ∂μ (postLen T k j), κ r = nu (Lg k) r)
    {Ω : Type*} (F : ((Ω × ℝ) × MapData) × ℝ → ℝ) (ω : Ω) (p b₀ : MapData)
    (e : cells k i → MapData)
    (h : ∀ᵐ a ∂AgreeClosePiece_unif δ, ∀ᵐ r ∂μ (postLen T k j), ∀ v : ℝ,
      F (((ω, a), r), v) = AgreeClosePiece_F T k j i δ C₃ p b₀ e r a v) :
    Dtil μ δ T k j i C₃ p b₀ e
      = AgreeClosePiece_Phi (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ F ω := by
  unfold Dtil AgreeClosePiece_Phi
  rw [AgreeClosePiece_avgA hδ]
  refine integral_congr_ae ?_
  filter_upwards [h] with a ha
  refine integral_congr_ae ?_
  filter_upwards [ha, hκ] with r hr hk
  rw [hk]
  exact integral_congr_ae (ae_of_all _ fun v => (hr v).symm)

/-! ### One offset -/

/-- The integral of `|D - D~|` at fixed maps, bounded by the misses and by the bad events. -/
lemma AgreeClosePiece_pt (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (l0 : Laws μ) (T : ℚ) (k j i : ℕ) {δ C₃ C₃m : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hl : 0 < postLen T k j) (hC : C₃m ≤ C₃) (hC0 : 0 ≤ C₃m) (hL : 0 ≤ Lg k)
    (hk : 1 ≤ k) (hA : 0 ≤ C₃ * Real.sqrt (stepLen T k) * Lg k)
    (Cp : Set (MapData × (cells k i → MapData)))
    (hCp : ∀ q ∉ Cp, ∀ n : cells k i, ∀ x ∈ cellI k i n, ∀ y ∈ cellI k i n,
      q.1.ev x y = (q.2 n).ev x y)
    (R : Set (MapData × MapData))
    (hR : ∀ x ∉ R, ∀ a z r : ℝ, |a| ≤ 1 → |z| ≤ Lg k ^ 20 + 1 →
      (x.1.ev a r).2 + (x.2.ev r z).1 = 0 → |r - z| < marg k / 4)
    (W : Set AgreeClosePiece_Q) (hWm : MeasurableSet W)
    (hW : ∀ p b b₀ r : MapData, (p, (b, (b₀, r))) ∉ W → ∀ a ∈ Icc 0 δ, ∀ v : ℝ,
      |v| ≤ Lg k ^ 10 →
        MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20) ∧
        MaximizersIn (sumHJ (glue p b₀) r a) v (Lg k ^ 20) ∧
        |gcut (postLen T k j) δ (Mval (glue p b) r a v)
            - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)|
          ≤ C₃m * Real.sqrt (stepLen T k) * Lg k)
    (κ : Kernel MapData ℝ) [IsFiniteKernel κ]
    (hκb : ∀ r, κ r univ ≤ ENNReal.ofReal (Lg k ^ 20))
    (hκ : ∀ᵐ r ∂μ (postLen T k j), κ r = nu (Lg k) r)
    (p b b₀ : MapData) (e : cells k i → MapData) (hgl : Lib_Agree_Glued p b)
    (hlq : ∀ᵐ a ∂AgreeClosePiece_unif δ,
      AgreeClosePiece_LeftQ fun c => ((glue p b).ev a c).2)
    (Δ : ℝ → MapData → ℝ → ℝ)
    (hΔ : ∀ᵐ a ∂AgreeClosePiece_unif δ, ∀ᵐ r ∂μ (postLen T k j), ∀ v : ℝ,
      Δ a r v = AgreeClosePiece_D (postLen T k j) δ p b b₀ r a v
        - AgreeClosePiece_F T k j i δ C₃ p b₀ e r a v) :
    ∫⁻ a, ∫⁻ r, ∫⁻ v, ‖Δ a r v‖ₑ ∂κ r ∂μ (postLen T k j) ∂AgreeClosePiece_unif δ
      ≤ ENNReal.ofReal (2 * (C₃ * Real.sqrt (stepLen T k) * Lg k))
          * AgreeClosePiece_X (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ k i (p, b)
        + ENNReal.ofReal (1 + C₃ * Real.sqrt (stepLen T k) * Lg k) * ENNReal.ofReal (Lg k ^ 20)
          * (Cp.indicator 1 (b, e) + R.indicator 1 (p, b)
            + ∫⁻ r, W.indicator 1 (p, (b, (b₀, r))) ∂μ (postLen T k j)) := by
  classical
  have := l0.prob _ hl
  have := AgreeClosePiece_prob hδ
  set A : ℝ := C₃ * Real.sqrt (stepLen T k) * Lg k with hAdef
  set M : ℝ := Lg k ^ 20 with hMdef
  set να := AgreeClosePiece_unif δ with hνα
  have hWi : Measurable (W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞)) :=
    measurable_one.indicator hWm
  set c0 : ℝ≥0∞ := Cp.indicator 1 (b, e) + R.indicator 1 (p, b) with hc0
  set I : ℝ → MapData → ℝ≥0∞ := fun a r => ∫⁻ v,
    (AgreeClosePiece_Miss k i).indicator 1 ((((p, b), a), r), v) ∂κ r with hI
  set c : MapData → ℝ≥0∞ := fun r => c0 + W.indicator 1 (p, (b, (b₀, r))) with hc
  have hcm : Measurable c := measurable_const.add (hWi.comp (by fun_prop))
  have hIm : ∀ a, Measurable (I a) := fun a =>
    (AgreeClosePiece_X_meas₁ hEv hGM κ k i).comp (measurable_prodMk_left (x := ((p, b), a)))
  have hIm2 : Measurable fun a => ∫⁻ r, I a r ∂μ (postLen T k j) :=
    (AgreeClosePiece_X_meas₂ hEv hGM (μ (postLen T k j)) κ k i).comp
      (measurable_prodMk_left (x := (p, b)))
  have hZr : ∫⁻ r, c r ∂μ (postLen T k j)
      = c0 + ∫⁻ r, W.indicator 1 (p, (b, (b₀, r))) ∂μ (postLen T k j) := by
    rw [hc, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hstep : ∀ᵐ a ∂να, ∫⁻ r, ∫⁻ v, ‖Δ a r v‖ₑ ∂κ r ∂μ (postLen T k j)
      ≤ ENNReal.ofReal (2 * A) * (∫⁻ r, I a r ∂μ (postLen T k j))
        + ENNReal.ofReal (1 + A) * ENNReal.ofReal M * ∫⁻ r, c r ∂μ (postLen T k j) := by
    filter_upwards [hΔ, hlq, AgreeClosePiece_mem_unif δ] with a ha hl4 haI
    have haa : |a| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [haI.1], haI.2.trans hδ1⟩
    have h10 : ∀ᵐ r ∂μ (postLen T k j), ∫⁻ v, ‖Δ a r v‖ₑ ∂κ r
        ≤ ENNReal.ofReal (2 * A) * I a r
          + ENNReal.ofReal (1 + A) * ENNReal.ofReal M * c r := by
      filter_upwards [ha, hκ, AgreeClosePiece_nice_ae l0 _ hl] with r hr hkr hnice
      have hwin : ∀ᵐ v ∂κ r, v ∈ Ico (-(Lg k ^ 10)) (Lg k ^ 10) := by
        rw [hkr]
        exact AgreeClosePiece_nu_window _ _
      have h11 : ∀ᵐ v ∂κ r, ‖Δ a r v‖ₑ
          ≤ ENNReal.ofReal (2 * A)
              * (AgreeClosePiece_Miss k i).indicator 1 ((((p, b), a), r), v)
            + ENNReal.ofReal (1 + A) * c r := by
        filter_upwards [hwin] with v hv
        have hv' : |v| ≤ Lg k ^ 10 := abs_le.2 ⟨hv.1, hv.2.le⟩
        rw [hr v]
        by_cases hbad : (b, e) ∈ Cp ∨ (p, b) ∈ R ∨ (p, (b, (b₀, r))) ∈ W
        · have h12 : 1 ≤ c r := by
            simp only [hc, hc0]
            rcases hbad with hb | hb | hb
            · refine le_add_right (le_add_right (le_of_eq ?_))
              rw [indicator_of_mem hb, Pi.one_apply]
            · refine le_add_right (le_add_left (le_of_eq ?_))
              rw [indicator_of_mem hb, Pi.one_apply]
            · refine le_add_left (le_of_eq ?_)
              rw [indicator_of_mem hb, Pi.one_apply]
          refine le_trans ?_ (le_add_left (le_mul_of_one_le_right' h12))
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add ?_ ?_))
          · exact AgreeClosePiece_D_le _ _ _ _ _ _ _ _
          · exact AgreeClosePiece_F_le hA _ _ _ _ _ _
        · simp only [not_or] at hbad
          obtain ⟨hb1', hb2', hb3'⟩ := hbad
          have h13 := hW _ _ _ _ hb3' a haI v hv'
          have h14 := AgreeClosePiece_point (T := T) (k := k) (j := j) (i := i) (δ := δ)
            hC hC0 hL hk p b b₀ e r a v (hCp _ hb1') hgl (hR _ hb2') haa
            (AgreeClosePiece_leftQ_sum hl4 hnice) h13.1 h13.2.2
          refine le_trans ?_ (le_add_right le_rfl)
          rw [Real.enorm_eq_ofReal_abs]
          refine (ENNReal.ofReal_le_ofReal h14).trans ?_
          split_ifs with hmiss
          · have h16 : ((((p, b), a), r), v) ∈ AgreeClosePiece_Miss k i := hmiss
            rw [indicator_of_mem h16, Pi.one_apply, mul_one]
          · simp
      refine (lintegral_mono_ae h11).trans ?_
      have h17 : Measurable fun v => (AgreeClosePiece_Miss k i).indicator
          (1 : AgreeClosePiece_Y → ℝ≥0∞) ((((p, b), a), r), v) :=
        (measurable_one.indicator (AgreeClosePiece_Miss_meas hEv hGM k i)).comp
          measurable_prodMk_left
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ h17, lintegral_const]
      refine add_le_add le_rfl ?_
      rw [mul_right_comm]
      exact mul_le_mul' (mul_le_mul' le_rfl (hκb r)) le_rfl
    refine (lintegral_mono_ae h10).trans (le_of_eq ?_)
    rw [lintegral_add_left ((hIm a).const_mul _), lintegral_const_mul _ (hIm a),
      lintegral_const_mul _ hcm]
  refine (lintegral_mono_ae hstep).trans (le_of_eq ?_)
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hIm2, lintegral_const,
    measure_univ, mul_one, hZr]
  rfl

section
attribute [local irreducible] fval Dval Dtil AgreeClosePiece_Phi

set_option maxHeartbeats 1000000 in
-- one long proof with many integrals over products
/-- The bound for one offset number, with the three bad events given as measurable sets. -/
lemma AgreeClosePiece_one (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (l0 : Laws μ) (T : ℚ) (k j i : ℕ) {δ C₃ C₃m : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : 0 < preLen T k j) (hm : 0 < stepLen T k) (hl : 0 < postLen T k j)
    (hC : C₃m ≤ C₃) (hC0 : 0 ≤ C₃m) (hL : 0 ≤ Lg k) (hk : 1 ≤ k)
    (Γ : Measure (MapData × (cells k i → MapData))) [IsProbabilityMeasure Γ]
    (hfst : Γ.map Prod.fst = μ (stepLen T k))
    (hsnd : Γ.map Prod.snd = Measure.pi fun _ => μ (stepLen T k))
    (Cp : Set (MapData × (cells k i → MapData))) (hCpm : MeasurableSet Cp)
    (hCp : ∀ q ∉ Cp, ∀ n : cells k i, ∀ x ∈ cellI k i n, ∀ y ∈ cellI k i n,
      q.1.ev x y = (q.2 n).ev x y)
    (R : Set (MapData × MapData)) (hRm : MeasurableSet R)
    (hR : ∀ x ∉ R, ∀ a z r : ℝ, |a| ≤ 1 → |z| ≤ Lg k ^ 20 + 1 →
      (x.1.ev a r).2 + (x.2.ev r z).1 = 0 → |r - z| < marg k / 4)
    (W : Set (MapData × (MapData × (MapData × MapData)))) (hWm : MeasurableSet W)
    (hW : ∀ p b b₀ r : MapData, (p, (b, (b₀, r))) ∉ W → ∀ a ∈ Icc 0 δ, ∀ v : ℝ,
      |v| ≤ Lg k ^ 10 →
        MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20) ∧
        MaximizersIn (sumHJ (glue p b₀) r a) v (Lg k ^ 20) ∧
        |gcut (postLen T k j) δ (Mval (glue p b) r a v)
            - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)|
          ≤ C₃m * Real.sqrt (stepLen T k) * Lg k)
    (κ : Kernel MapData ℝ) [IsFiniteKernel κ]
    (hκb : ∀ r, κ r univ ≤ ENNReal.ofReal (Lg k ^ 20))
    (hκ : ∀ᵐ r ∂μ (postLen T k j), κ r = nu (Lg k) r)
    (hDval : AEMeasurable (fun q : MapData × MapData × MapData => Dval μ δ T k j q.1 q.2.1 q.2.2)
      ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))))
    {B1 : ℝ≥0∞}
    (hfD : ∫⁻ q, ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.1
          - fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.2
          - Dval μ δ T k j q.1 q.2.1 q.2.2) ^ 2)
        ∂(μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k))) ≤ B1) :
    ∫⁻ p, ∫⁻ b₀, ∫⁻ q, ENNReal.ofReal
          ((fval μ δ (preLen T k j) (postLen T k j) p q.1
            - fval μ δ (preLen T k j) (postLen T k j) p b₀
            - Dtil μ δ T k j i C₃ p b₀ q.2) ^ 2)
          ∂Γ ∂μ (stepLen T k) ∂μ (preLen T k j)
      ≤ 2 * B1 + 2 * (ENNReal.ofReal
            (8 * (C₃ * Real.sqrt (stepLen T k) * Lg k) ^ 2 * Lg k ^ 20)
          * ∫⁻ x, AgreeClosePiece_X (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ k i x
              ∂(μ (preLen T k j)).prod (μ (stepLen T k))
        + ENNReal.ofReal
            (6 * (1 + C₃ * Real.sqrt (stepLen T k) * Lg k) ^ 2 * (Lg k ^ 20) ^ 2)
          * (Γ Cp + ((μ (preLen T k j)).prod (μ (stepLen T k))) R
            + ∫⁻ p, ∫⁻ b, ∫⁻ b₀, ∫⁻ r, W.indicator 1 (p, (b, (b₀, r)))
                ∂μ (postLen T k j) ∂μ (stepLen T k) ∂μ (stepLen T k) ∂μ (preLen T k j))) := by
  classical
  have := l0.prob _ ht
  have := l0.prob _ hm
  have := l0.prob _ hl
  have := AgreeClosePiece_prob hδ
  have htm : 0 < preLen T k j + stepLen T k := add_pos ht hm
  have := l0.prob _ htm
  set A : ℝ := C₃ * Real.sqrt (stepLen T k) * Lg k with hAdef
  set M : ℝ := Lg k ^ 20 with hMdef
  have hM : 0 ≤ M := pow_nonneg hL _
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg (hC0.trans hC) (Real.sqrt_nonneg _)) hL
  set ρ := (μ (preLen T k j)).prod ((μ (stepLen T k)).prod Γ) with hρ
  have hΓfst : MeasurePreserving Prod.fst Γ (μ (stepLen T k)) := ⟨measurable_fst, hfst⟩
  have hΓsnd : MeasurePreserving Prod.snd Γ (Measure.pi fun _ => μ (stepLen T k)) :=
    ⟨measurable_snd, hsnd⟩
  have hsw : MeasurePreserving
      (fun y : MapData × (MapData × (cells k i → MapData)) => (y.2.1, y.1))
      ((μ (stepLen T k)).prod Γ) ((μ (stepLen T k)).prod (μ (stepLen T k))) :=
    Measure.measurePreserving_swap.comp
      ((MeasurePreserving.id (μ (stepLen T k))).prod hΓfst)
  have h3 : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) =>
        (ω.1, (ω.2.2.1, ω.2.1))) ρ
      ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))) :=
    (MeasurePreserving.id (μ (preLen T k j))).prod hsw
  have hP : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => ω.1) ρ
      (μ (preLen T k j)) := measurePreserving_fst
  have hsnd2 : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => ω.2.2) ρ Γ :=
    measurePreserving_snd.comp measurePreserving_snd
  have hB : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => ω.2.2.1) ρ
      (μ (stepLen T k)) := hΓfst.comp hsnd2
  have hB₀ : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => ω.2.1) ρ
      (μ (stepLen T k)) := measurePreserving_fst.comp measurePreserving_snd
  have hEn : ∀ n : cells k i, MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => ω.2.2.2 n) ρ
      (μ (stepLen T k)) := fun n =>
    ((measurePreserving_eval (fun _ : cells k i => μ (stepLen T k)) n).comp hΓsnd).comp hsnd2
  have hPB : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => (ω.1, ω.2.2.1)) ρ
      ((μ (preLen T k j)).prod (μ (stepLen T k))) :=
    (MeasurePreserving.id (μ (preLen T k j))).prod (hΓfst.comp measurePreserving_snd)
  have hPB₀ : MeasurePreserving
      (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) => (ω.1, ω.2.1)) ρ
      ((μ (preLen T k j)).prod (μ (stepLen T k))) :=
    (MeasurePreserving.id (μ (preLen T k j))).prod measurePreserving_fst
  obtain ⟨F₁, F₂, hF₁, hF₂, hb1, hb2, hae⟩ := AgreeClosePiece_rep hEv hGM l0 T k j i
    (C₃ := C₃) hδ ht hm hl hA ρ (fun ω => ω.1) (fun ω => ω.2.2.1) (fun ω => ω.2.1)
    (fun ω => ω.2.2.2) hP hB hB₀ (by fun_prop) hEn hPB hPB₀
  set να := AgreeClosePiece_unif δ with hνα
  set Φ₁ := AgreeClosePiece_Phi να (μ (postLen T k j)) κ F₁ with hΦ₁
  set Φ₂ := AgreeClosePiece_Phi να (μ (postLen T k j)) κ F₂ with hΦ₂
  have hΦ₁m : Measurable Φ₁ := (AgreeClosePiece_Phi_meas να _ κ hF₁).measurable
  have hΦ₂m : Measurable Φ₂ := (AgreeClosePiece_Phi_meas να _ κ hF₂).measurable
  have hDeq : ∀ᵐ ω ∂ρ, Dval μ δ T k j ω.1 ω.2.2.1 ω.2.1 = Φ₁ ω ∧
      Dtil μ δ T k j i C₃ ω.1 ω.2.1 ω.2.2.2 = Φ₂ ω := by
    filter_upwards [hae] with ω h
    constructor
    · exact AgreeClosePiece_Dval_eq hδ T k j κ hκ F₁ ω _ _ _
        (h.mono fun a ha => ha.mono fun r hr v => (hr v).1)
    · exact AgreeClosePiece_Dtil_eq hδ T k j i κ hκ F₂ ω _ _ _
        (h.mono fun a ha => ha.mono fun r hr v => (hr v).2)
  have hfm := AgreeClosePiece_meas_fval hEv hGM l0 δ ht hl
  set f0 : MapData × (MapData × (MapData × (cells k i → MapData))) → ℝ := fun ω =>
    fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.2.1
      - fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.1 with hf0
  have hf0m : Measurable f0 :=
    (hfm.comp hPB.measurable).sub (hfm.comp hPB₀.measurable)
  set u1 : MapData × (MapData × (MapData × (cells k i → MapData))) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((f0 ω - Φ₁ ω) ^ 2) with hu1
  set u2 : MapData × (MapData × (MapData × (cells k i → MapData))) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((Φ₁ ω - Φ₂ ω) ^ 2) with hu2
  have hu1m : Measurable u1 := ((hf0m.sub hΦ₁m).pow_const 2).ennreal_ofReal
  have hu2m : Measurable u2 := ((hΦ₁m.sub hΦ₂m).pow_const 2).ennreal_ofReal
  -- the iterated integral is an integral over the product
  have hgae : (fun ω => ENNReal.ofReal ((f0 ω - Φ₂ ω) ^ 2)) =ᵐ[ρ] fun ω =>
      ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.2.1
        - fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.1
        - Dtil μ δ T k j i C₃ ω.1 ω.2.1 ω.2.2.2) ^ 2) := by
    filter_upwards [hDeq] with ω h
    rw [h.2]
  have hgm : AEMeasurable (fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) =>
      ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.2.1
        - fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.1
        - Dtil μ δ T k j i C₃ ω.1 ω.2.1 ω.2.2.2) ^ 2)) ρ :=
    (((hf0m.sub hΦ₂m).pow_const 2).ennreal_ofReal.aemeasurable).congr hgae
  have hit := AgreeClosePiece_iter (μ (preLen T k j)) (μ (stepLen T k)) Γ _ hgm
  dsimp only at hit
  rw [hit]
  have hle : ∫⁻ ω, ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.2.1
        - fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.1
        - Dtil μ δ T k j i C₃ ω.1 ω.2.1 ω.2.2.2) ^ 2) ∂ρ
      ≤ ∫⁻ ω, (2 * u1 ω + 2 * u2 ω) ∂ρ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hDeq] with ω h
    rw [h.2]
    have h4 : f0 ω - Φ₂ ω = (f0 ω - Φ₁ ω) + (Φ₁ ω - Φ₂ ω) := by ring
    change ENNReal.ofReal ((f0 ω - Φ₂ ω) ^ 2) ≤ _
    rw [h4]
    exact AgreeClosePiece_sq
  refine hle.trans ?_
  rw [lintegral_add_left (hu1m.const_mul _), lintegral_const_mul _ hu1m,
    lintegral_const_mul _ hu2m]
  refine add_le_add (mul_le_mul_right ?_ 2) (mul_le_mul_right ?_ 2)
  · -- the part that `MaxStmt` bounds
    have hh : AEMeasurable (fun q : MapData × MapData × MapData =>
        ENNReal.ofReal ((fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.1
          - fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.2
          - Dval μ δ T k j q.1 q.2.1 q.2.2) ^ 2))
        ((μ (preLen T k j)).prod ((μ (stepLen T k)).prod (μ (stepLen T k)))) := by
      have h5 : Measurable fun q : MapData × MapData × MapData =>
          fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.1
            - fval μ δ (preLen T k j) (postLen T k j) q.1 q.2.2 :=
        (hfm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
          (hfm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      exact ((h5.aemeasurable.sub hDval).pow_const 2).ennreal_ofReal
    have h6 := lintegral_map' (μ := ρ)
      (g := fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) =>
        (ω.1, (ω.2.2.1, ω.2.1))) (h3.map_eq.symm ▸ hh) h3.measurable.aemeasurable
    rw [h3.map_eq] at h6
    have h7 : ∫⁻ ω, u1 ω ∂ρ = ∫⁻ ω, ENNReal.ofReal
        ((fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.2.1
          - fval μ δ (preLen T k j) (postLen T k j) ω.1 ω.2.1
          - Dval μ δ T k j ω.1 ω.2.2.1 ω.2.1) ^ 2) ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hDeq] with ω h
      rw [h.1]
    exact h7.le.trans (h6.symm.le.trans hfD)
  · -- the part where the copies replace the path
    have hcut : ∀ᵐ ω ∂ρ, Lib_Agree_Glued ω.1 ω.2.2.1 :=
      hPB.quasiMeasurePreserving.ae (Lib_Agree_cut hGM l0 ht hm)
    have hglue : MeasurePreserving (fun x : MapData × MapData => glue x.1 x.2)
        ((μ (preLen T k j)).prod (μ (stepLen T k))) (μ (preLen T k j + stepLen T k)) :=
      ⟨AgreeClosePiece_meas_glue hGM measurable_fst measurable_snd, (l0.glued _ _ ht hm).symm⟩
    have hlq : ∀ᵐ ω ∂ρ, ∀ᵐ a ∂να,
        AgreeClosePiece_LeftQ fun c => ((glue ω.1 ω.2.2.1).ev a c).2 := by
      have h7 := AgreeClosePiece_leftQ_ae hEv l0 _ htm να
      exact Measure.ae_ae_of_ae_prod (((hglue.comp hPB).prod
        (MeasurePreserving.id να)).quasiMeasurePreserving.ae h7)
    set X : MapData × (MapData × (MapData × (cells k i → MapData))) → ℝ≥0∞ := fun ω =>
      AgreeClosePiece_X να (μ (postLen T k j)) κ k i (ω.1, ω.2.2.1) with hX
    set w : MapData × (MapData × MapData) → ℝ≥0∞ := fun y =>
      ∫⁻ r, W.indicator 1 (y.1, (y.2.1, (y.2.2, r))) ∂μ (postLen T k j) with hw
    set Z : MapData × (MapData × (MapData × (cells k i → MapData))) → ℝ≥0∞ := fun ω =>
      Cp.indicator 1 ω.2.2 + R.indicator 1 (ω.1, ω.2.2.1) + w (ω.1, (ω.2.2.1, ω.2.1)) with hZ
    have hXm : Measurable X :=
      (AgreeClosePiece_X_meas hEv hGM να _ κ k i).comp hPB.measurable
    have hWi : Measurable (W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞)) :=
      measurable_one.indicator hWm
    have hwm : Measurable w := by
      have h8 : Measurable fun z : (MapData × (MapData × MapData)) × MapData =>
          W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞) (z.1.1, (z.1.2.1, (z.1.2.2, z.2))) :=
            hWi.comp (by fun_prop)
      exact h8.lintegral_prod_right'
    have hCm : Measurable fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) =>
        Cp.indicator (1 : MapData × (cells k i → MapData) → ℝ≥0∞) ω.2.2 :=
      (measurable_one.indicator hCpm).comp hsnd2.measurable
    have hRm' : Measurable fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) =>
        R.indicator (1 : MapData × MapData → ℝ≥0∞) (ω.1, ω.2.2.1) :=
      (measurable_one.indicator hRm).comp hPB.measurable
    have hZm : Measurable Z := (hCm.add hRm').add (hwm.comp h3.measurable)
    have hXle : ∀ ω, X ω ≤ ENNReal.ofReal M := by
      intro ω
      refine (lintegral_mono fun a => (lintegral_mono (g := fun _ => ENNReal.ofReal M)
        fun r => ?_)).trans (by simp)
      refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun v => ?_).trans ?_
      · exact indicator_le_self' (fun _ _ => zero_le) _
      · rw [lintegral_one]
        exact hκb r
    have hwle : ∀ y, w y ≤ 1 := by
      intro y
      refine (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun r => ?_).trans (by simp)
      exact indicator_le_self' (fun _ _ => zero_le) _
    have hZle : ∀ ω, Z ω ≤ 3 := by
      intro ω
      have h9 : (3 : ℝ≥0∞) = 1 + 1 + 1 := by norm_num
      rw [h9]
      exact add_le_add (add_le_add (indicator_le_self' (fun _ _ => zero_le) _)
        (indicator_le_self' (fun _ _ => zero_le) _)) (hwle _)
    have hpt : ∀ᵐ ω ∂ρ, u2 ω ≤ ENNReal.ofReal (8 * A ^ 2 * M) * X ω
        + ENNReal.ofReal (6 * (1 + A) ^ 2 * M ^ 2) * Z ω := by
      filter_upwards [hae, hcut, hlq] with ω h1 h2 h4
      refine AgreeClosePiece_sq_enorm hA hM (hXle ω) (hZle ω) ?_
      have h5 : Φ₁ ω - Φ₂ ω = AgreeClosePiece_Phi να (μ (postLen T k j)) κ
          (fun y => F₁ y - F₂ y) ω :=
        AgreeClosePiece_Phi_sub να _ κ hF₁ hF₂ (B := 1 + A) (M := M) (by linarith)
          (fun y => (hb1 y).trans (by linarith)) (fun y => (hb2 y).trans (by linarith))
          hM hκb ω
      rw [h5]
      refine (AgreeClosePiece_Phi_enorm να _ κ _ ω).trans ?_
      refine AgreeClosePiece_pt hEv hGM l0 T k j i hδ hδ1 hl hC hC0 hL hk hA Cp hCp R hR W hWm
        hW κ hκb hκ ω.1 ω.2.2.1 ω.2.1 ω.2.2.2 h2 h4
        (fun a r v => F₁ (((ω, a), r), v) - F₂ (((ω, a), r), v)) ?_
      filter_upwards [h1] with a ha
      filter_upwards [ha] with r hr v
      rw [(hr v).1, (hr v).2]
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (hXm.const_mul _), lintegral_const_mul _ hXm,
      lintegral_const_mul _ hZm]
    refine add_le_add (mul_le_mul_right (le_of_eq ?_) _) (mul_le_mul_right (le_of_eq ?_) _)
    · exact hPB.lintegral_comp (AgreeClosePiece_X_meas hEv hGM να _ κ k i)
    have h18 : ∫⁻ ω, Cp.indicator 1 ω.2.2 ∂ρ = Γ Cp := by
      rw [hsnd2.lintegral_comp (measurable_one.indicator hCpm), lintegral_indicator_one hCpm]
    have h19 : ∫⁻ ω, R.indicator 1 (ω.1, ω.2.2.1) ∂ρ
        = ((μ (preLen T k j)).prod (μ (stepLen T k))) R := by
      rw [hPB.lintegral_comp (measurable_one.indicator hRm), lintegral_indicator_one hRm]
    have h20 : ∫⁻ ω, w (ω.1, (ω.2.2.1, ω.2.1)) ∂ρ
        = ∫⁻ p, ∫⁻ b, ∫⁻ b₀, w (p, (b, b₀))
            ∂μ (stepLen T k) ∂μ (stepLen T k) ∂μ (preLen T k j) := by
      rw [h3.lintegral_comp hwm]
      exact (AgreeClosePiece_iter _ _ _ w hwm.aemeasurable).symm
    change ∫⁻ ω, Cp.indicator 1 ω.2.2 + R.indicator 1 (ω.1, ω.2.2.1)
      + w (ω.1, (ω.2.2.1, ω.2.1)) ∂ρ = _
    have h21 : Measurable fun ω : MapData × (MapData × (MapData × (cells k i → MapData))) =>
        Cp.indicator (1 : MapData × (cells k i → MapData) → ℝ≥0∞) ω.2.2
          + R.indicator 1 (ω.1, ω.2.2.1) :=
          hCm.add hRm'
    rw [lintegral_add_left h21, lintegral_add_left hCm, h18, h19, h20]

end

/-! ### All offsets together -/

/-- The sum over the offsets of the values missed. -/
lemma AgreeClosePiece_sum_X (hEv : EvMeasurableStmt) (hGM : GlueMeasurableStmt)
    {μ : ℚ → Measure MapData} (l0 : Laws μ) (T : ℚ) (k j : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ht : 0 < preLen T k j) (hm : 0 < stepLen T k) (hl : 0 < postLen T k j) (hk : 1 ≤ k)
    (W : Set (MapData × (MapData × (MapData × MapData)))) (hWm : MeasurableSet W)
    (hW : ∀ p b b₀ r : MapData, (p, (b, (b₀, r))) ∉ W → ∀ a ∈ Icc 0 δ, ∀ v : ℝ,
      |v| ≤ Lg k ^ 10 → MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20))
    (κ : Kernel MapData ℝ) [IsFiniteKernel κ]
    (hκb : ∀ r, κ r univ ≤ ENNReal.ofReal (Lg k ^ 20))
    (hκ : ∀ᵐ r ∂μ (postLen T k j), κ r = nu (Lg k) r) :
    ∑ i : Fin (k ^ 4), ∫⁻ x, AgreeClosePiece_X (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ
          k i x ∂(μ (preLen T k j)).prod (μ (stepLen T k))
      ≤ ENNReal.ofReal (Lg k ^ 20) * (ENNReal.ofReal ((k : ℝ) ^ 3 + 2)
        + ENNReal.ofReal ((k : ℝ) ^ 4)
          * ∫⁻ p, ∫⁻ b, ∫⁻ b₀, ∫⁻ r, W.indicator 1 (p, (b, (b₀, r)))
              ∂μ (postLen T k j) ∂μ (stepLen T k) ∂μ (stepLen T k) ∂μ (preLen T k j)) := by
  classical
  have := l0.prob _ ht
  have := l0.prob _ hm
  have := l0.prob _ hl
  have := AgreeClosePiece_prob hδ
  have htm : 0 < preLen T k j + stepLen T k := add_pos ht hm
  have := l0.prob _ htm
  set να := AgreeClosePiece_unif δ with hνα
  set M : ℝ := Lg k ^ 20 with hMdef
  have hWi : Measurable (W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞)) :=
    measurable_one.indicator hWm
  set w : (MapData × MapData) × MapData → ℝ≥0∞ := fun z =>
    ∫⁻ b₀, W.indicator 1 (z.1.1, (z.1.2, (b₀, z.2))) ∂μ (stepLen T k) with hw
  have hwm : Measurable w := by
    have h : Measurable fun y : ((MapData × MapData) × MapData) × MapData =>
        W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞) (y.1.1.1, (y.1.1.2, (y.2, y.1.2))) :=
          hWi.comp (by fun_prop)
    exact h.lintegral_prod_right'
  set V : MapData × MapData → ℝ≥0∞ := fun x => ∫⁻ r, w (x, r) ∂μ (postLen T k j) with hV
  have hVm : Measurable V := hwm.lintegral_prod_right'
  rw [← lintegral_finsetSum _ fun (i : Fin (k ^ 4)) _ =>
    AgreeClosePiece_X_meas hEv hGM να (μ (postLen T k j)) κ k i]
  have hpt : ∀ᵐ x ∂(μ (preLen T k j)).prod (μ (stepLen T k)),
      ∑ i : Fin (k ^ 4), AgreeClosePiece_X να (μ (postLen T k j)) κ k i x
        ≤ ENNReal.ofReal M * (ENNReal.ofReal ((k : ℝ) ^ 3 + 2)
          + ENNReal.ofReal ((k : ℝ) ^ 4) * V x) := by
    have hglue : MeasurePreserving (fun x : MapData × MapData => glue x.1 x.2)
        ((μ (preLen T k j)).prod (μ (stepLen T k))) (μ (preLen T k j + stepLen T k)) :=
      ⟨AgreeClosePiece_meas_glue hGM measurable_fst measurable_snd, (l0.glued _ _ ht hm).symm⟩
    have hlq : ∀ᵐ x ∂(μ (preLen T k j)).prod (μ (stepLen T k)), ∀ᵐ a ∂να,
        AgreeClosePiece_LeftQ fun c => ((glue x.1 x.2).ev a c).2 := by
      have h := AgreeClosePiece_leftQ_ae hEv l0 _ htm να
      exact Measure.ae_ae_of_ae_prod
        ((hglue.prod (MeasurePreserving.id να)).quasiMeasurePreserving.ae h)
    filter_upwards [hlq] with x hx
    have hm1 : ∀ i : Fin (k ^ 4), Measurable fun z : ℝ × MapData => ∫⁻ v,
        (AgreeClosePiece_Miss k i).indicator 1 (((x, z.1), z.2), v) ∂κ z.2 := fun i =>
      (AgreeClosePiece_X_meas₁ hEv hGM κ k i).comp
        (show Measurable fun z : ℝ × MapData => ((x, z.1), z.2) by fun_prop)
    have hm0 : ∀ (i : Fin (k ^ 4)) (a : ℝ) (r : MapData), Measurable fun v =>
        (AgreeClosePiece_Miss k i).indicator (1 : AgreeClosePiece_Y → ℝ≥0∞) (((x, a), r), v) :=
          fun i a r =>
      (measurable_one.indicator (AgreeClosePiece_Miss_meas hEv hGM k i)).comp
        measurable_prodMk_left
    have hm2 : ∀ (i : Fin (k ^ 4)) (a : ℝ), Measurable fun r => ∫⁻ v,
        (AgreeClosePiece_Miss k i).indicator 1 (((x, a), r), v) ∂κ r := fun i a =>
      (hm1 i).comp measurable_prodMk_left
    unfold AgreeClosePiece_X
    rw [← lintegral_finsetSum _ fun i _ => (hm1 i).lintegral_prod_right']
    refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M
      * (ENNReal.ofReal ((k : ℝ) ^ 3 + 2) + ENNReal.ofReal ((k : ℝ) ^ 4) * V x)) ?_)
      (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [hx, AgreeClosePiece_mem_unif δ] with a ha haI
    rw [← lintegral_finsetSum _ fun i _ => hm2 i a]
    have hwx : Measurable fun r => w (x, r) := hwm.comp measurable_prodMk_left
    refine le_trans (lintegral_mono_ae (g := fun r => ENNReal.ofReal M
      * (ENNReal.ofReal ((k : ℝ) ^ 3 + 2) + ENNReal.ofReal ((k : ℝ) ^ 4) * w (x, r))) ?_)
      (le_of_eq ?_)
    swap
    · have hm3 : Measurable fun r => ENNReal.ofReal ((k : ℝ) ^ 3 + 2)
          + ENNReal.ofReal ((k : ℝ) ^ 4) * w (x, r) := measurable_const.add (hwx.const_mul _)
      rw [lintegral_const_mul _ hm3,
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hwx]
    filter_upwards [hκ, AgreeClosePiece_nice_ae l0 _ hl] with r hkr hnice
    rw [← lintegral_finsetSum _ fun i _ => hm0 i a r]
    have hwin : ∀ᵐ v ∂κ r, v ∈ Ico (-(Lg k ^ 10)) (Lg k ^ 10) := by
      rw [hkr]
      exact AgreeClosePiece_nu_window _ _
    refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((k : ℝ) ^ 3 + 2)
      + ENNReal.ofReal ((k : ℝ) ^ 4) * w (x, r)) ?_) ?_
    swap
    · rw [lintegral_const, mul_comm]
      exact mul_le_mul_left (hκb r) _
    filter_upwards [hwin] with v hv
    have hv' : |v| ≤ Lg k ^ 10 := abs_le.2 ⟨hv.1, hv.2.le⟩
    have hlqs := AgreeClosePiece_leftQ_sum (r := r) ha hnice
    have hsum : ∑ i : Fin (k ^ 4),
        (AgreeClosePiece_Miss k i).indicator (1 : AgreeClosePiece_Y → ℝ≥0∞)
          (((x, a), r), v)
        = ((Finset.univ.filter fun i : Fin (k ^ 4) => AgreeClosePiece_S k i x.1 x.2 r a v
            ≠ AgreeClosePiece_E (sumHJ (glue x.1 x.2) r a) v).card : ℝ≥0∞) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h16 : ((((x, a), r), v) ∈ AgreeClosePiece_Miss k i) ↔ AgreeClosePiece_S k i x.1 x.2 r a v
          ≠ AgreeClosePiece_E (sumHJ (glue x.1 x.2) r a) v := Iff.rfl
      by_cases h : AgreeClosePiece_S k i x.1 x.2 r a v
          ≠ AgreeClosePiece_E (sumHJ (glue x.1 x.2) r a) v
      · rw [indicator_of_mem (h16.2 h), ite_eq_left h, Pi.one_apply]
      · rw [indicator_of_notMem (mt h16.1 h), ite_eq_right h]
    rw [hsum]
    by_cases hM : MaximizersIn (sumHJ (glue x.1 x.2) r a) v (Lg k ^ 20)
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (AgreeClosePiece_miss_card hk hlqs hM)
    · refine le_add_left ?_
      have h1 : w (x, r) = 1 := by
        have h2 : ∀ b₀, W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞) (x.1, (x.2, (b₀, r))) = 1 := by
          intro b₀
          have h3 : (x.1, (x.2, (b₀, r))) ∈ W := by
            by_contra hc
            exact hM (hW _ _ _ _ hc a haI v hv')
          rw [indicator_of_mem h3, Pi.one_apply]
        simp only [hw, h2, lintegral_one, measure_univ]
      rw [h1, mul_one]
      have h4 : (Finset.univ.filter fun i : Fin (k ^ 4) => AgreeClosePiece_S k i x.1 x.2 r a v
          ≠ AgreeClosePiece_E (sumHJ (glue x.1 x.2) r a) v).card ≤ k ^ 4 :=
        (Finset.card_filter_le _ _).trans (by simp)
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      exact_mod_cast h4
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  have hm4 : Measurable fun x => ENNReal.ofReal ((k : ℝ) ^ 3 + 2)
      + ENNReal.ofReal ((k : ℝ) ^ 4) * V x := measurable_const.add (hVm.const_mul _)
  rw [lintegral_const_mul _ hm4,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ hVm]
  congr 3
  have h5 : ∫⁻ x, V x ∂(μ (preLen T k j)).prod (μ (stepLen T k))
      = ∫⁻ p, ∫⁻ b, V (p, b) ∂μ (stepLen T k) ∂μ (preLen T k j) :=
    lintegral_prod _ hVm.aemeasurable
  rw [h5]
  refine lintegral_congr fun p => lintegral_congr fun b => ?_
  simp only [hV, hw]
  refine lintegral_lintegral_swap ?_
  have h6 : Measurable fun y : MapData × MapData =>
      W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞) (p, (b, (y.2, y.1))) := hWi.comp (by fun_prop)
  exact h6.aemeasurable

/-- The arithmetic of the last step. -/
lemma AgreeClosePiece_arith {T C Cg C₃ L x : ℝ} (hT : 0 < T) (hC : 0 < C) (hCg : 0 < Cg)
    (hC₃ : 0 ≤ C₃) (hL : 1 ≤ L) (hx : 1 ≤ x) :
    x ^ 4 * (2 * (C * ((x ^ 4) ^ 20)⁻¹)
        + 2 * ((6 * (1 + C₃ * Real.sqrt (T / x ^ 4) * L) ^ 2 * (L ^ 20) ^ 2)
          * (((x ^ 4) ^ 60)⁻¹ + 2 * (Cg * (x ^ 280)⁻¹) + C * ((x ^ 4) ^ 50)⁻¹)))
      + 2 * ((8 * (C₃ * Real.sqrt (T / x ^ 4) * L) ^ 2 * L ^ 20)
          * (L ^ 20 * (x ^ 3 + 2 + x ^ 4 * (C * ((x ^ 4) ^ 50)⁻¹))))
      ≤ ((2 * C / T + 16 * C₃ ^ 2 * (3 + C)
          + 12 * (1 + C₃ * Real.sqrt T) ^ 2 * (1 + 2 * Cg + C) / T) * (L ^ 42 / x))
        * (T / x ^ 4) * x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  have hm0 : 0 ≤ T / x ^ 4 := by positivity
  have hpow : ∀ n : ℕ, 5 ≤ n → (x ^ n)⁻¹ ≤ (x ^ 5)⁻¹ := fun n hn =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hx hn)
  have hL42 : 1 ≤ L ^ 42 := one_le_pow₀ hL
  have h1 : 2 * (C * ((x ^ 4) ^ 20)⁻¹) ≤ 2 * C * L ^ 42 * (x ^ 5)⁻¹ := by
    have h := hpow 80 (by norm_num)
    rw [← pow_mul]
    have h' : C * (x ^ (4 * 20))⁻¹ ≤ C * L ^ 42 * (x ^ 5)⁻¹ := by
      refine mul_le_mul (le_mul_of_one_le_right hC.le hL42) h (by positivity) (by positivity)
    linarith
  have hsq : Real.sqrt (T / x ^ 4) ≤ Real.sqrt T :=
    Real.sqrt_le_sqrt (div_le_self hT.le (one_le_pow₀ hx))
  have hA1 : 1 + C₃ * Real.sqrt (T / x ^ 4) * L ≤ (1 + C₃ * Real.sqrt T) * L := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₃) hL0.le
    nlinarith
  have hp : ((x ^ 4) ^ 60)⁻¹ + 2 * (Cg * (x ^ 280)⁻¹) + C * ((x ^ 4) ^ 50)⁻¹
      ≤ (1 + 2 * Cg + C) * (x ^ 5)⁻¹ := by
    rw [← pow_mul, ← pow_mul]
    have h2 := hpow (4 * 60) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left (hpow 280 (by norm_num)) hCg.le
    have h4 := mul_le_mul_of_nonneg_left (hpow (4 * 50) (by norm_num)) hC.le
    linarith
  have h5 : 2 * ((6 * (1 + C₃ * Real.sqrt (T / x ^ 4) * L) ^ 2 * (L ^ 20) ^ 2)
        * (((x ^ 4) ^ 60)⁻¹ + 2 * (Cg * (x ^ 280)⁻¹) + C * ((x ^ 4) ^ 50)⁻¹))
      ≤ 12 * (1 + C₃ * Real.sqrt T) ^ 2 * (1 + 2 * Cg + C) * L ^ 42 * (x ^ 5)⁻¹ := by
    have h6 : (1 + C₃ * Real.sqrt (T / x ^ 4) * L) ^ 2 ≤ ((1 + C₃ * Real.sqrt T) * L) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA1 2
    have h7 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6
      (by norm_num : (0 : ℝ) ≤ 6)) (by positivity : (0 : ℝ) ≤ (L ^ 20) ^ 2)) hp
      (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left h7 zero_le_two).trans (le_of_eq ?_)
    ring
  have h8 : x ^ 3 + 2 + x ^ 4 * (C * ((x ^ 4) ^ 50)⁻¹) ≤ (3 + C) * x ^ 3 := by
    have h9 : x ^ 4 * ((x ^ 4) ^ 50)⁻¹ ≤ x ^ 3 := by
      have h10 : x ^ 4 ≤ (x ^ 4) ^ 50 := le_self_pow₀ (one_le_pow₀ hx) (by norm_num)
      have h11 : x ^ 4 * ((x ^ 4) ^ 50)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact h10
      exact h11.trans (one_le_pow₀ hx)
    have h12 := mul_le_mul_of_nonneg_left h9 hC.le
    have h13 : 1 ≤ x ^ 3 := one_le_pow₀ hx
    nlinarith
  have h14 : 2 * ((8 * (C₃ * Real.sqrt (T / x ^ 4) * L) ^ 2 * L ^ 20)
        * (L ^ 20 * (x ^ 3 + 2 + x ^ 4 * (C * ((x ^ 4) ^ 50)⁻¹))))
      ≤ 16 * C₃ ^ 2 * (3 + C) * (L ^ 42 / x) * (T / x ^ 4) * x ^ 4 := by
    have h15 : (C₃ * Real.sqrt (T / x ^ 4) * L) ^ 2 = C₃ ^ 2 * (T / x ^ 4) * L ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hm0]
    rw [h15]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h8 (by positivity)) (by positivity)) zero_le_two).trans
      (le_of_eq ?_)
    field_simp
    ring
  have h16 : (2 * C / T * (L ^ 42 / x)) * (T / x ^ 4) = 2 * C * L ^ 42 * (x ^ 5)⁻¹ := by
    field_simp
  have h17 : (12 * (1 + C₃ * Real.sqrt T) ^ 2 * (1 + 2 * Cg + C) / T * (L ^ 42 / x))
        * (T / x ^ 4)
      = 12 * (1 + C₃ * Real.sqrt T) ^ 2 * (1 + 2 * Cg + C) * L ^ 42 * (x ^ 5)⁻¹ := by
    field_simp
  have h18 := mul_le_mul_of_nonneg_left (add_le_add h1 h5) hx4.le
  rw [← h16, ← h17] at h18
  refine (add_le_add h18 h14).trans (le_of_eq ?_)
  ring

theorem AgreeClosePiece_holds : AgreeClosePiece := by
  intro hEv hGM μ l0 lp hMax δ hδ hδ1 T hT
  obtain ⟨C, C₃m, hC, hC₃m, hmax⟩ := hMax δ hδ hδ1 T hT
  obtain ⟨K, Cg, hK, hCg, htail⟩ := goodEvent_tail lp T hT
  refine ⟨C₃m, fun C₃ hC₃ ε hε => ?_⟩
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set K0 : ℝ := 2 * C / T + 16 * C₃ ^ 2 * (3 + C)
    + 12 * (1 + C₃ * Real.sqrt T) ^ 2 * (1 + 2 * Cg + C) / T with hK0
  have hlim : Tendsto (fun k : ℕ => K0 * (Lg k ^ 42 / k)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 42 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := h.const_mul (K0 * 4 ^ 42)
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, Lg, Real.log_pow]
    push_cast
    ring
  filter_upwards [hmax, Lib_Agree_near T hT K hK, hlim.eventually (eventually_le_nhds hε),
    eventually_ge_atTop 2] with k hkmax hknear hksmall hk2
  intro j hj Γ hΓ
  obtain ⟨hDval, hfD, hbad⟩ := hkmax j hj
  have hL1 : 1 ≤ Lg k := goodEvent_one_le_Lg hk2
  have hL0 : 0 ≤ Lg k := zero_le_one.trans hL1
  have hk1 : 1 ≤ k := by omega
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hm : 0 < stepLen T k := div_pos hT (pow_pos hkq 4)
  have hpos : ∀ q : ℚ, (Lg k ^ 4)⁻¹ ≤ (q : ℝ) → 0 < q := by
    intro q hq
    have h : (0 : ℝ) < q :=
      lt_of_lt_of_le (inv_pos.2 (pow_pos (lt_of_lt_of_le one_pos hL1) 4)) hq
    exact_mod_cast h
  have ht : 0 < preLen T k j := hpos _ hj.2.1
  have hl : 0 < postLen T k j := hpos _ hj.2.2
  have := l0.prob _ ht
  have := l0.prob _ hm
  have := l0.prob _ hl
  have := AgreeClosePiece_prob hδ
  have hj1 : 1 ≤ j := by
    by_contra h
    have h0 : j = 0 := by omega
    rw [h0] at ht
    simp [preLen] at ht
  have htlow : T / (k : ℚ) ^ 4 ≤ preLen T k j :=
    le_mul_of_one_le_left hm.le (by exact_mod_cast hj1)
  have htT : preLen T k j ≤ T := by
    have h : (j : ℚ) ≤ (k : ℚ) ^ 4 := by exact_mod_cast hj.1.le
    have h2 := mul_le_mul_of_nonneg_right h hm.le
    refine h2.trans (le_of_eq ?_)
    unfold stepLen
    field_simp
  have hmT : stepLen T k ≤ T :=
    div_le_self hT.le (one_le_pow₀ (by exact_mod_cast hk1))
  have hmr : ((stepLen T k : ℚ) : ℝ) = (T : ℝ) / (k : ℝ) ^ 4 := by simp [stepLen]
  have hA : 0 ≤ C₃ * Real.sqrt (stepLen T k) * Lg k :=
    mul_nonneg (mul_nonneg (hC₃m.le.trans hC₃) (Real.sqrt_nonneg _)) hL0
  obtain ⟨κ, hκb, hκ⟩ := Lib_Agree_nu hEv (μ (postLen T k j))
    ((AgreeClosePiece_nice_ae l0 _ hl).mono fun r h => h.2.2.2 0) (Lg k)
  have : IsFiniteKernel κ := ⟨⟨_, ENNReal.ofReal_lt_top, hκb⟩⟩
  refine ⟨fun i => ?_, ?_⟩
  · set ρ := (μ (preLen T k j)).prod
      ((μ (stepLen T k)).prod (Measure.pi fun _ : cells k i => μ (stepLen T k))) with hρ
    have hsnd2 : MeasurePreserving
        (fun ω : MapData × (MapData × (cells k i → MapData)) => ω.2.2) ρ
        (Measure.pi fun _ : cells k i => μ (stepLen T k)) :=
      measurePreserving_snd.comp measurePreserving_snd
    have hB₀ : MeasurePreserving
        (fun ω : MapData × (MapData × (cells k i → MapData)) => ω.2.1) ρ (μ (stepLen T k)) :=
      measurePreserving_fst.comp measurePreserving_snd
    have hPB₀ : MeasurePreserving
        (fun ω : MapData × (MapData × (cells k i → MapData)) => (ω.1, ω.2.1)) ρ
        ((μ (preLen T k j)).prod (μ (stepLen T k))) :=
      (MeasurePreserving.id (μ (preLen T k j))).prod measurePreserving_fst
    obtain ⟨F₁, F₂, _, hF₂, _, _, hae⟩ := AgreeClosePiece_rep hEv hGM l0 T k j i
      (C₃ := C₃) hδ ht hm hl hA ρ (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.1)
      (fun ω => ω.2.2) measurePreserving_fst hB₀ hB₀ (by fun_prop)
      (fun n => (measurePreserving_eval (fun _ : cells k i => μ (stepLen T k)) n).comp hsnd2)
      hPB₀ hPB₀
    refine (AgreeClosePiece_Phi_meas (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ
      hF₂).measurable.aemeasurable.congr ?_
    filter_upwards [hae] with ω h
    exact (AgreeClosePiece_Dtil_eq hδ T k j i κ hκ F₂ ω _ _ _
      (h.mono fun a ha => ha.mono fun r hr v => (hr v).2)).symm
  -- the three bad events
  set bad : Set (MapData × (MapData × (MapData × MapData))) :=
    {q | ¬ ∀ a ∈ Set.Icc 0 δ, ∀ v : ℝ, |v| ≤ Lg k ^ 10 →
      MaximizersIn (sumHJ (glue q.1 q.2.1) q.2.2.2 a) v (Lg k ^ 20) ∧
      MaximizersIn (sumHJ (glue q.1 q.2.2.1) q.2.2.2 a) v (Lg k ^ 20) ∧
      |gcut (postLen T k j) δ (Mval (glue q.1 q.2.1) q.2.2.2 a v)
          - gcut (postLen T k j) δ (Mval (glue q.1 q.2.2.1) q.2.2.2 a v)|
        ≤ C₃m * Real.sqrt (stepLen T k) * Lg k} with hbaddef
  set ν4 := (μ (preLen T k j)).prod
    ((μ (stepLen T k)).prod ((μ (stepLen T k)).prod (μ (postLen T k j)))) with hν4
  set W := toMeasurable ν4 bad with hWdef
  have hWm : MeasurableSet W := measurableSet_toMeasurable _ _
  have hW : ∀ p b b₀ r : MapData, (p, (b, (b₀, r))) ∉ W → ∀ a ∈ Icc 0 δ, ∀ v : ℝ,
      |v| ≤ Lg k ^ 10 →
        MaximizersIn (sumHJ (glue p b) r a) v (Lg k ^ 20) ∧
        MaximizersIn (sumHJ (glue p b₀) r a) v (Lg k ^ 20) ∧
        |gcut (postLen T k j) δ (Mval (glue p b) r a v)
            - gcut (postLen T k j) δ (Mval (glue p b₀) r a v)|
          ≤ C₃m * Real.sqrt (stepLen T k) * Lg k := by
    intro p b b₀ r h
    have h' : (p, (b, (b₀, r))) ∉ bad := fun hc => h (subset_toMeasurable _ _ hc)
    exact not_not.1 h'
  set pw : ℝ≥0∞ := ∫⁻ p, ∫⁻ b, ∫⁻ b₀, ∫⁻ r, W.indicator 1 (p, (b, (b₀, r)))
    ∂μ (postLen T k j) ∂μ (stepLen T k) ∂μ (stepLen T k) ∂μ (preLen T k j) with hpw
  have hpwle : pw ≤ ENNReal.ofReal (C * (((k : ℝ) ^ 4) ^ 50)⁻¹) := by
    have hWi : Measurable (W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞)) :=
      measurable_one.indicator hWm
    have h : pw = ν4 W := by
      rw [← lintegral_indicator_one hWm, hν4, lintegral_prod _ hWi.aemeasurable, hpw]
      refine lintegral_congr fun p => ?_
      have h2 : Measurable fun y : MapData × (MapData × MapData) =>
          W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞) (p, y) := hWi.comp measurable_prodMk_left
      rw [lintegral_prod _ h2.aemeasurable]
      refine lintegral_congr fun b => ?_
      have h3 : Measurable fun y : MapData × MapData =>
          W.indicator (1 : AgreeClosePiece_Q → ℝ≥0∞) (p, (b, y)) := h2.comp measurable_prodMk_left
      exact (lintegral_prod _ h3.aemeasurable).symm
    rw [h, hWdef, measure_toMeasurable]
    exact hbad
  set row : Set (MapData × MapData) :=
    {x | ¬ (GoodAt K k (preLen T k j) x.1 ∧ GoodAt K k (stepLen T k) x.2)} with hrow
  set R := toMeasurable ((μ (preLen T k j)).prod (μ (stepLen T k))) row with hRdef
  have hRm : MeasurableSet R := measurableSet_toMeasurable _ _
  have hR : ∀ x ∉ R, ∀ a z r : ℝ, |a| ≤ 1 → |z| ≤ Lg k ^ 20 + 1 →
      (x.1.ev a r).2 + (x.2.ev r z).1 = 0 → |r - z| < marg k / 4 := by
    intro x hx
    have h' : x ∉ row := fun hc => hx (subset_toMeasurable _ _ hc)
    have h := not_not.1 h'
    exact hknear (preLen T k j) hj.2.1 htT x.1 x.2 h.1 h.2
  have hexp : Real.exp (-(70 * Lg k)) = ((k : ℝ) ^ 280)⁻¹ := by
    have h : 70 * Lg k = Real.log ((k : ℝ) ^ 280) := by
      rw [Lg, Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [Real.exp_neg, h, Real.exp_log (pow_pos (by linarith) _)]
  have hRle : ((μ (preLen T k j)).prod (μ (stepLen T k))) R
      ≤ ENNReal.ofReal (2 * (Cg * ((k : ℝ) ^ 280)⁻¹)) := by
    rw [hRdef, measure_toMeasurable]
    have h1 := htail k hk2 (preLen T k j) htlow htT
    have h2 := htail k hk2 (stepLen T k) le_rfl hmT
    rw [hexp] at h1 h2
    have hsub : row ⊆ ({e | ¬ GoodAt K k (preLen T k j) e} ×ˢ univ)
        ∪ (univ ×ˢ {e | ¬ GoodAt K k (stepLen T k) e}) := by
      intro x hx
      rcases not_and_or.1 hx with h | h
      · exact Or.inl ⟨h, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul,
      two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add h1 h2
  -- the bound for each offset
  have hone : ∀ i : Fin (k ^ 4), ∫⁻ p, ∫⁻ b₀, ∫⁻ q, ENNReal.ofReal
          ((fval μ δ (preLen T k j) (postLen T k j) p q.1
            - fval μ δ (preLen T k j) (postLen T k j) p b₀
            - Dtil μ δ T k j i C₃ p b₀ q.2) ^ 2)
          ∂Γ i ∂μ (stepLen T k) ∂μ (preLen T k j)
      ≤ 2 * ENNReal.ofReal (C * (((k : ℝ) ^ 4) ^ 20)⁻¹) + 2 * (ENNReal.ofReal
            (8 * (C₃ * Real.sqrt (stepLen T k) * Lg k) ^ 2 * Lg k ^ 20)
          * ∫⁻ x, AgreeClosePiece_X (AgreeClosePiece_unif δ) (μ (postLen T k j)) κ k i x
              ∂(μ (preLen T k j)).prod (μ (stepLen T k))
        + ENNReal.ofReal
            (6 * (1 + C₃ * Real.sqrt (stepLen T k) * Lg k) ^ 2 * (Lg k ^ 20) ^ 2)
          * ENNReal.ofReal ((((k : ℝ) ^ 4) ^ 60)⁻¹ + 2 * (Cg * ((k : ℝ) ^ 280)⁻¹)
              + C * (((k : ℝ) ^ 4) ^ 50)⁻¹)) := by
    intro i
    obtain ⟨hfst, hsnd, hcp⟩ := hΓ i
    have : IsProbabilityMeasure (Γ i) := by
      constructor
      have h := congrArg (fun m : Measure MapData => m univ) hfst
      simp only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
        measure_univ] at h
      exact h
    set cp : Set (MapData × (cells k i → MapData)) :=
      {q | ∃ n : cells k i, ∃ a ∈ cellI k i n, ∃ c ∈ cellI k i n, q.1.ev a c ≠ (q.2 n).ev a c}
      with hcpdef
    set Cp := toMeasurable (Γ i) cp with hCpdef
    have hCp : ∀ q ∉ Cp, ∀ n : cells k i, ∀ x ∈ cellI k i n, ∀ y ∈ cellI k i n,
        q.1.ev x y = (q.2 n).ev x y := by
      intro q hq n x hx y hy
      by_contra hc
      exact hq (subset_toMeasurable _ _ ⟨n, x, hx, y, hy, hc⟩)
    have h := AgreeClosePiece_one hEv hGM l0 T k j i (C₃ := C₃) hδ hδ1 ht hm hl hC₃ hC₃m.le
      hL0 hk1 (Γ i) hfst hsnd Cp (measurableSet_toMeasurable _ _) hCp R hRm hR W hWm hW κ hκb hκ
      hDval hfD
    refine h.trans (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl
      (mul_le_mul_right ?_ _)) 2))
    have h1 : Γ i Cp ≤ ENNReal.ofReal ((((k : ℝ) ^ 4) ^ 60)⁻¹) := by
      rw [hCpdef, measure_toMeasurable]
      exact hcp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (add_le_add h1 hRle) hpwle
  have hX := AgreeClosePiece_sum_X hEv hGM l0 T k j hδ ht hm hl hk1 W hWm
    (fun p b b₀ r h a ha v hv => (hW p b b₀ r h a ha v hv).1) κ hκb hκ
  have hKe : ((k : ℝ≥0∞) ^ 4) = ENNReal.ofReal ((k : ℝ) ^ 4) := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hKe]
  refine ENNReal.div_le_of_le_mul ?_
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const,
    Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  set b1 : ℝ := C * (((k : ℝ) ^ 4) ^ 20)⁻¹ with hb1
  set c1 : ℝ := 8 * (C₃ * Real.sqrt (stepLen T k) * Lg k) ^ 2 * Lg k ^ 20 with hc1
  set c2 : ℝ := 6 * (1 + C₃ * Real.sqrt (stepLen T k) * Lg k) ^ 2 * (Lg k ^ 20) ^ 2 with hc2
  set pp : ℝ := (((k : ℝ) ^ 4) ^ 60)⁻¹ + 2 * (Cg * ((k : ℝ) ^ 280)⁻¹)
    + C * (((k : ℝ) ^ 4) ^ 50)⁻¹ with hpp
  set sx : ℝ := Lg k ^ 20 * ((k : ℝ) ^ 3 + 2 + (k : ℝ) ^ 4 * (C * (((k : ℝ) ^ 4) ^ 50)⁻¹))
    with hsx
  have hb10 : 0 ≤ b1 := by positivity
  have hc10 : 0 ≤ c1 := mul_nonneg (by positivity) (pow_nonneg hL0 _)
  have hc20 : 0 ≤ c2 := by positivity
  have hpp0 : 0 ≤ pp := by positivity
  have hsx0 : 0 ≤ sx := mul_nonneg (pow_nonneg hL0 _) (by positivity)
  have hSX : ∑ i : Fin (k ^ 4), ∫⁻ x, AgreeClosePiece_X (AgreeClosePiece_unif δ)
        (μ (postLen T k j)) κ k i x ∂(μ (preLen T k j)).prod (μ (stepLen T k))
      ≤ ENNReal.ofReal sx := by
    refine hX.trans ?_
    rw [hsx, ENNReal.ofReal_mul (pow_nonneg hL0 _),
      ENNReal.ofReal_add (show 0 ≤ (k : ℝ) ^ 3 + 2 by positivity) (by positivity),
      ENNReal.ofReal_mul (show 0 ≤ (k : ℝ) ^ 4 by positivity)]
    exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hpwle _)) _
  have hcard : ((k ^ 4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) ^ 4) := by
    rw [Nat.cast_pow, hKe]
  rw [hcard]
  have hreal : (k : ℝ) ^ 4 * (2 * b1 + 2 * (c2 * pp)) + 2 * (c1 * sx)
      ≤ ε * (stepLen T k : ℝ) * (k : ℝ) ^ 4 := by
    have h := AgreeClosePiece_arith (T := (T : ℝ)) (C := C) (Cg := Cg) (C₃ := C₃) (L := Lg k)
      (x := (k : ℝ)) hTr hC hCg (hC₃m.le.trans hC₃) hL1 hkr
    rw [← hmr] at h
    rw [← hK0] at h
    refine le_trans h ?_
    have h2 : (0 : ℝ) ≤ (stepLen T k : ℝ) := by exact_mod_cast hm.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hksmall h2) (by positivity)
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hk40 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
  have h1 := mul_nonneg hk40 hb10
  have h2 := mul_nonneg hc10 hsx0
  have h3 := mul_nonneg hk40 (mul_nonneg hc20 hpp0)
  have hfinal : 2 * (ENNReal.ofReal ((k : ℝ) ^ 4) * ENNReal.ofReal b1)
      + 2 * (ENNReal.ofReal c1 * ENNReal.ofReal sx
        + ENNReal.ofReal ((k : ℝ) ^ 4) * (ENNReal.ofReal c2 * ENNReal.ofReal pp))
      = ENNReal.ofReal (2 * ((k : ℝ) ^ 4 * b1) + 2 * (c1 * sx + (k : ℝ) ^ 4 * (c2 * pp))) := by
    rw [htwo, ← ENNReal.ofReal_mul hk40, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul hc10, ← ENNReal.ofReal_mul hc20, ← ENNReal.ofReal_mul hk40,
      ← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two h1) (mul_nonneg zero_le_two (add_nonneg h2 h3))]
  have h2m : (0 : ℝ) ≤ ε * (stepLen T k : ℝ) :=
    mul_nonneg hε.le (by exact_mod_cast hm.le)
  rw [← ENNReal.ofReal_mul h2m]
  have hreal' : 2 * ((k : ℝ) ^ 4 * b1) + 2 * (c1 * sx + (k : ℝ) ^ 4 * (c2 * pp))
      ≤ ε * (stepLen T k : ℝ) * (k : ℝ) ^ 4 := le_of_eq_of_le (by ring) hreal
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hreal')
  rw [← hfinal]
  exact add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hSX) le_rfl))

end

end ArwHyper.Variance

