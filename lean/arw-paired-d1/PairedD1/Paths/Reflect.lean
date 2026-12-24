/-
The reflected family `(reflect G, reflect F)` has all the properties of a limit family: the
interval `(x, y]` with inputs `(a, c)` is read as `(-y, -x]` with inputs `(c, a)`, the two
responses exchange, and paths are traversed backwards.

The one point that is not a relabelling is the evaluation of the data of a map at real inputs,
which is a limit: exchanging the inputs commutes with it where the limit exists. That it exists at
all inputs at once holds almost surely for the family, hence for the law of its data.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import PairedD1.Variance.Analytic

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

private lemma ReflectStmt_len (x y : ℚ) :
    ((-x : ℚ) : ℝ) - ((-y : ℚ) : ℝ) = (y : ℝ) - x := by
  push_cast
  ring

private lemma ReflectStmt_big {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (x y : ℚ) (a c : ℝ)
    (ω : Ω) :
    bigger (resid (reflect G) (reflect F) x y a c ω) = bigger (resid F G (-y) (-x) c a ω) := by
  simp only [bigger, resid, reflect, ReflectStmt_len]
  exact max_comm _ _

/-- Exchanging the two inputs and the two responses in the data of a map. -/
private def ReflectStmt_swap (d : MapData) : MapData := fun p => (d p.swap).swap

private lemma ReflectStmt_swap_meas : Measurable ReflectStmt_swap :=
  Measurable.of_eval fun p => measurable_swap.comp (measurable_pi_apply p.swap)

private lemma ReflectStmt_data_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : MapFamily P F G) {x y : ℚ} (hxy : x < y) :
    Measurable (dataOf F G x y) := by
  refine Measurable.of_eval fun p => ?_
  have hm : Measurable fun ω : Ω => ((((p.1 : ℝ), (p.2 : ℝ)), ω) : (ℝ × ℝ) × Ω) :=
    measurable_const.prodMk measurable_id
  exact ((h.measF x y hxy).comp hm).prodMk ((h.measG x y hxy).comp hm)

private lemma ReflectStmt_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : MapFamily P F G) {x y : ℚ} (hxy : x < y) :
    P.map (dataOf (reflect G) (reflect F) x y)
      = (P.map (dataOf F G (-y) (-x))).map ReflectStmt_swap := by
  rw [Measure.map_map ReflectStmt_swap_meas (ReflectStmt_data_meas h (neg_lt_neg hxy))]
  rfl

private lemma ReflectStmt_below_lt (a : ℝ) (n : ℕ) : (below a n : ℝ) < a := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.ceil_lt_add_one (a * 2 ^ n)
  simp only [below, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [div_lt_iff₀ h2]
  push_cast
  linarith

private lemma ReflectStmt_below_tendsto (a : ℝ) :
    Tendsto (fun n => (below a n : ℝ)) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n : ℕ => a - (1 / 2 : ℝ) ^ n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_)
    fun n => (ReflectStmt_below_lt a n).le
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Int.le_ceil (a * 2 ^ n)
  simp only [below, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [le_div_iff₀ h2, sub_mul, ← mul_pow]
  norm_num
  linarith

/-- The data along pairs from below converge, at all real inputs, for the law of the data. -/
private lemma ReflectStmt_conv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : MapFamily P F G) {x y : ℚ}
    (hxy : x < y) :
    ∀ᵐ d ∂P.map (dataOf F G x y), ∀ w : ℝ × ℝ,
      ∃ L, Tendsto (fun n => d (below w.1 n, below w.2 n)) atTop (𝓝 L) := by
  set B : Set (MapData × (ℝ × ℝ)) :=
    {z | ∃ L, Tendsto (fun n => z.1 (below z.2.1 n, below z.2.2 n)) atTop (𝓝 L)}ᶜ with hBdef
  have hev : Measurable fun z : MapData × (ℚ × ℚ) => z.1 z.2 :=
    measurable_from_prod_countable_left fun p => measurable_pi_apply p
  have hbelow : ∀ n, Measurable fun a : ℝ => below a n := fun n =>
    (measurable_of_countable fun m : ℤ => ((m - 1 : ℤ) : ℚ) / 2 ^ n).comp
      (Int.measurable_ceil.comp (measurable_id.mul_const _))
  have hB : MeasurableSet B := by
    refine (measurableSet_exists_tendsto fun n => ?_).compl
    have h1 : Measurable fun z : MapData × (ℝ × ℝ) => z.1 (below z.2.1 n, below z.2.2 n) :=
      hev.comp (measurable_fst.prodMk
        (((hbelow n).comp (measurable_fst.comp measurable_snd)).prodMk
          ((hbelow n).comp (measurable_snd.comp measurable_snd))))
    exact h1
  have hP : ∀ᵐ ω ∂P, ∀ w, (dataOf F G x y ω, w) ∉ B := by
    filter_upwards [h.fromBelow x y hxy] with ω hω w
    have hb : Tendsto (fun n => ((below w.1 n : ℝ), (below w.2 n : ℝ))) atTop
        (𝓝[Iio w.1 ×ˢ Iio w.2] (w.1, w.2)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(ReflectStmt_below_tendsto _).prodMk_nhds (ReflectStmt_below_tendsto _),
          Eventually.of_forall fun n => ⟨ReflectStmt_below_lt _ _, ReflectStmt_below_lt _ _⟩⟩
    exact fun hc => hc ⟨_, (hω w.1 w.2).comp hb⟩
  filter_upwards [Lib_Analytic_ae_map (ReflectStmt_data_meas h hxy).aemeasurable hB hP]
    with d hd w
  exact not_not.1 (hd w)

private lemma ReflectStmt_ev {d : MapData}
    (hd : ∀ w : ℝ × ℝ, ∃ L, Tendsto (fun n => d (below w.1 n, below w.2 n)) atTop (𝓝 L))
    (a c : ℝ) : (ReflectStmt_swap d).ev a c = (d.ev c a).swap := by
  obtain ⟨L, hL⟩ := hd (c, a)
  have h' : Tendsto (fun n => ReflectStmt_swap d (below a n, below c n)) atTop (𝓝 L.swap) :=
    (continuous_swap.tendsto L).comp hL
  rw [MapData.ev, MapData.ev, h'.limUnder_eq, hL.limUnder_eq]

private lemma ReflectStmt_maps {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : MapFamily P F G) :
    MapFamily P (reflect G) (reflect F) where
  measF x y hxy := (h.measG (-y) (-x) (neg_lt_neg hxy)).comp
    ((measurable_swap.comp measurable_fst).prodMk measurable_snd)
  measG x y hxy := (h.measF (-y) (-x) (neg_lt_neg hxy)).comp
    ((measurable_swap.comp measurable_fst).prodMk measurable_snd)
  usc x y hxy := by
    filter_upwards [h.usc (-y) (-x) (neg_lt_neg hxy)] with ω hω
    exact ⟨hω.2.comp continuous_swap, hω.1.comp continuous_swap⟩
  fromBelow x y hxy := by
    filter_upwards [h.fromBelow (-y) (-x) (neg_lt_neg hxy)] with ω hω a c
    have hs : Tendsto Prod.swap (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝[Iio c ×ˢ Iio a] (c, a)) :=
      continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun p hp => ⟨hp.2, hp.1⟩
    exact (continuous_swap.tendsto _).comp ((hω c a).comp hs)
  lineLeft x y hxy a := by
    filter_upwards [h.lineRight (-y) (-x) (neg_lt_neg hxy) a] with ω hω c
    exact (continuous_swap.tendsto _).comp (hω c)
  lineRight x y hxy c := by
    filter_upwards [h.lineLeft (-y) (-x) (neg_lt_neg hxy) c] with ω hω a
    exact (continuous_swap.tendsto _).comp (hω a)
  cutAt x w y hxw hwy a c := by
    filter_upwards [h.cutAt (-y) (-w) (-x) (neg_lt_neg hwy) (neg_lt_neg hxw) c a] with ω hω
    obtain ⟨r, h1, h2, h3, h4⟩ := hω
    refine ⟨r, ?_, (add_comm _ _).trans h2, h4, h3⟩
    have e : {s : ℝ | 0 ≤ reflect F x w a s ω + reflect G w y s c ω}
        = {s : ℝ | 0 ≤ G (-y) (-w) c s ω + F (-w) (-x) s a ω} := by
      ext s
      change 0 ≤ F (-w) (-x) s a ω + G (-y) (-w) c s ω ↔ 0 ≤ G (-y) (-w) c s ω + F (-w) (-x) s a ω
      rw [add_comm]
    rw [e]
    exact h1
  law x y r hxy := by
    have hxy' : x + r < y + r := by linarith
    rw [ReflectStmt_law h hxy', ReflectStmt_law h hxy, neg_add, neg_add,
      h.law (-y) (-x) (-r) (neg_lt_neg hxy)]
  indep k p hp := by
    have hq : StrictMono fun j : Fin (k + 1) => -p j.rev := fun i j hij =>
      neg_lt_neg (hp (Fin.rev_lt_rev.2 hij))
    have h1 := (h.indep k _ hq).precomp Fin.rev_injective
    have e1 : ∀ i : Fin k, i.rev.castSucc.rev = i.succ := fun i => by
      rw [Fin.rev_castSucc, Fin.rev_rev]
    have e2 : ∀ i : Fin k, i.rev.succ.rev = i.castSucc := fun i => by
      rw [Fin.rev_succ, Fin.rev_rev]
    refine h1.comp (fun i f (s : {s : ℚ × ℚ // p i.castSucc ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ p i.succ})
      (a c : ℝ) => (f ⟨(-s.1.2, -s.1.1), ?_, neg_lt_neg s.2.2.1, ?_⟩ c a).swap) fun i => ?_
    · rw [e1]
      exact neg_le_neg s.2.2.2
    · rw [e2]
      exact neg_le_neg s.2.1
    · exact Measurable.of_eval fun s => Measurable.of_eval fun a =>
        Measurable.of_eval fun c => measurable_swap.comp
          ((measurable_pi_apply a).comp ((measurable_pi_apply c).comp (measurable_pi_apply _)))

private lemma ReflectStmt_paths {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} (h : PathProp P F G q) :
    PathProp P (reflect G) (reflect F) q := by
  filter_upwards [h] with ω hω x y hxy a c
  obtain ⟨p, p', hp, hH⟩ := hω (-y) (-x) (neg_lt_neg hxy) c a
  have hneg : MapsTo (fun u : ℝ => -u) (Icc (x : ℝ) y)
      (Icc ((-y : ℚ) : ℝ) ((-x : ℚ) : ℝ)) := fun u hu => by
    push_cast
    exact ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩
  have hsw : ∀ X Y : ℝ,
      Tendsto Prod.swap (𝓝[Ioi X ×ˢ Ioi Y] (X, Y)) (𝓝[Ioi Y ×ˢ Ioi X] (Y, X)) := fun X Y =>
    continuous_swap.continuousWithinAt.tendsto_nhdsWithin fun w hw => ⟨hw.2, hw.1⟩
  refine ⟨fun u => p (-u), fun u => -p' (-u), ?_, ?_⟩
  · constructor
    · intro u hu
      have h1 := (hp.deriv (-u) (hneg hu)).comp u (hasDerivAt_neg u).hasDerivWithinAt hneg
      exact h1.congr_deriv (mul_neg_one _)
    · exact (hp.cont.comp continuousOn_neg hneg).neg
    · have h1 := hp.right
      push_cast at h1
      exact h1
    · have h1 := hp.left
      push_cast at h1
      exact h1
    · have h1 := hp.derivRight
      push_cast at h1
      change -p' (-(x : ℝ)) = -G (-y) (-x) c a ω
      rw [h1]
    · have h1 := hp.derivLeft
      push_cast at h1
      change -p' (-(y : ℝ)) = F (-y) (-x) c a ω
      rw [h1, neg_neg]
    · intro s t hs hst ht
      have h1 := hp.highG (-t) (-s) (neg_le_neg ht) (neg_lt_neg hst) (neg_le_neg hs)
      push_cast at h1
      exact neg_le_neg h1
    · intro s t hs hst ht ε hε
      have h1 := hp.lowG (-t) (-s) (neg_le_neg ht) (neg_lt_neg hst) (neg_le_neg hs) ε hε
      push_cast at h1
      filter_upwards [(hsw _ _).eventually h1] with w hw
      rw [neg_neg]
      exact hw
    · intro s t hs hst ht ε hε
      have h1 := hp.highF (-t) (-s) (neg_le_neg ht) (neg_lt_neg hst) (neg_le_neg hs) ε hε
      push_cast at h1
      filter_upwards [(hsw _ _).eventually h1] with w hw
      exact hw
    · intro s t hs hst ht
      have h1 := hp.lowF (-t) (-s) (neg_le_neg ht) (neg_lt_neg hst) (neg_le_neg hs)
      push_cast at h1
      exact neg_le.1 h1
  · intro β e hβ hq
    obtain ⟨C, hC⟩ := hH β e hβ hq
    refine ⟨C, fun u hu v hv => ?_⟩
    have h1 := hC (-u) (hneg hu) (-v) (hneg hv)
    simpa only [edist_neg_neg] using h1

private lemma ReflectStmt_glue {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (h : GlueProp P F G) :
    GlueProp P (reflect G) (reflect F) := by
  filter_upwards [h] with ω hω k p hp s hpos
  have hq : StrictMono fun j : Fin (k + 2) => -p j.rev := fun i j hij =>
    neg_lt_neg (hp (Fin.rev_lt_rev.2 hij))
  have h1 := hω k _ hq (fun j => s j.rev) fun i => by
    have e1 : i.castSucc.castSucc.rev = i.rev.succ.succ := by
      rw [Fin.rev_castSucc, Fin.rev_castSucc]
    have e2 : i.castSucc.succ.rev = i.rev.castSucc.succ := by
      rw [Fin.rev_succ, Fin.rev_castSucc, Fin.succ_castSucc]
    have e3 : i.succ.succ.rev = i.rev.castSucc.castSucc := by
      rw [Fin.rev_succ, Fin.rev_succ]
    simp only [e1, e2, e3]
    rw [add_comm]
    exact hpos i.rev
  have e4 : (1 : Fin (k + 2)).rev = (Fin.last k).castSucc := by
    rw [← Fin.succ_zero_eq_one, Fin.rev_succ, Fin.rev_zero]
  have e5 : (Fin.last k).castSucc.rev = 1 := by rw [← e4, Fin.rev_rev]
  simp only [Fin.rev_zero, Fin.rev_last, e4, e5] at h1
  exact ⟨h1.2, h1.1⟩

private lemma ReflectStmt_sep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} (hm : MapFamily P F G)
    (h : SepProp P F G q) : SepProp P (reflect G) (reflect F) q := by
  obtain ⟨C₀, C, hC₀, hC, hs⟩ := h
  refine ⟨C₀, C, hC₀, hC, fun l hl k α γ h' t hh ht hsep => ?_⟩
  obtain ⟨Ω', mΩ', μ, M, N, hμ, hM, hN, hMlaw, hNlaw, hind, hbad⟩ :=
    hs l hl k γ α h' t hh ht fun i j hij lam hlam => by
      have h1 := hsep i j hij (1 - lam) ⟨by linarith [hlam.2], by linarith [hlam.1]⟩
      rw [show (1 - lam) * (γ i - γ j) + lam * (α i - α j)
        = (1 - (1 - lam)) * (α i - α j) + (1 - lam) * (γ i - γ j) by ring]
      exact h1
  have hlaw : (mapLaw P F G l).map ReflectStmt_swap = mapLaw P (reflect G) (reflect F) l := by
    have h1 := hm.law 0 l (-l) hl
    rw [zero_add, add_neg_cancel] at h1
    unfold mapLaw
    rw [ReflectStmt_law hm hl, neg_zero, h1]
  have hconv : ∀ Z : Ω' → MapData, Measurable Z → μ.map Z = mapLaw P F G l →
      ∀ᵐ w ∂μ, ∀ a c : ℝ, (ReflectStmt_swap (Z w)).ev a c = ((Z w).ev c a).swap := by
    intro Z hZ hZlaw
    have h1 := ReflectStmt_conv hm hl
    change ∀ᵐ d ∂mapLaw P F G l, _ at h1
    rw [← hZlaw] at h1
    filter_upwards [ae_of_ae_map hZ.aemeasurable h1] with w hw a c
    exact ReflectStmt_ev hw a c
  refine ⟨Ω', mΩ', μ, fun w => ReflectStmt_swap (M w), fun j w => ReflectStmt_swap (N j w), hμ,
    ReflectStmt_swap_meas.comp hM, fun j => ReflectStmt_swap_meas.comp (hN j), ?_, fun j => ?_,
    hind.comp (fun _ => ReflectStmt_swap) fun _ => ReflectStmt_swap_meas, ?_⟩
  · rw [← hlaw, ← hMlaw, Measure.map_map ReflectStmt_swap_meas hM]
    rfl
  · rw [← hlaw, ← hNlaw j, Measure.map_map ReflectStmt_swap_meas (hN j)]
    rfl
  · refine (measure_mono_ae ?_).trans hbad
    filter_upwards [hconv M hM hMlaw, ae_all_iff.2 fun j => hconv (N j) (hN j) (hNlaw j)]
      with w h1 h2
    intro hw
    obtain ⟨j, a, c, ha, hc, hne⟩ := hw
    refine ⟨j, c, a, hc, ha, fun he => hne ?_⟩
    rw [h1, h2 j, he]

/-- The reflected family has all the properties too. -/
theorem ReflectStmt_holds : ReflectStmt := by
  intro Ω _ P _ F G q κ h
  have hm : MapFamily P F G := h.toMapFamily
  have hdata : ∀ {k : ℕ} (x y : Fin k → ℚ), (∀ i, x i < y i) → ∀ a c : Fin k → ℝ,
      Measurable fun ω i => (F (x i) (y i) (a i) (c i) ω, G (x i) (y i) (a i) (c i) ω) := by
    intro k x y hxy a c
    refine Measurable.of_eval fun i => ?_
    have h1 : Measurable fun ω : Ω => (((a i, c i), ω) : (ℝ × ℝ) × Ω) :=
      measurable_const.prodMk measurable_id
    exact ((hm.measF _ _ (hxy i)).comp h1).prodMk ((hm.measG _ _ (hxy i)).comp h1)
  refine
    { ReflectStmt_maps hm with
      q_pos := h.q_pos
      q_small := h.q_small
      opposite := ?_, smallRise := ?_, sepCont := ?_, contAt := ?_, cutCont := ?_, shift := ?_
      inputShift := ?_, moment := ?_, allMoments := ?_, boxTail := ?_, lengthOne := ?_
      random := ?_, tail := ?_
      path := ReflectStmt_paths h.path
      glueUp := ReflectStmt_glue h.glueUp
      sep := ReflectStmt_sep hm h.sep }
  · intro x y hxy
    filter_upwards [h.opposite (-y) (-x) (neg_lt_neg hxy)] with ω hω
    exact ⟨hω.2, hω.1⟩
  · intro x y hxy
    filter_upwards [h.smallRise (-y) (-x) (neg_lt_neg hxy)] with ω hω M ε hε
    obtain ⟨δ, hδ, h'⟩ := hω M ε hε
    refine ⟨δ, hδ, fun w w' h1 h2 h3 h4 hle h5 h6 => ?_⟩
    have h7 := h' w.swap w'.swap h2 h1 h4 h3 ⟨hle.2, hle.1⟩ h6 h5
    exact ⟨h7.2, h7.1⟩
  · intro x y hxy
    filter_upwards [h.sepCont (-y) (-x) (neg_lt_neg hxy)] with ω hω a c
    exact ⟨(continuous_swap.tendsto _).comp (hω c a).2,
      (continuous_swap.tendsto _).comp (hω c a).1⟩
  · intro x y hxy a c
    filter_upwards [h.contAt (-y) (-x) (neg_lt_neg hxy) c a] with ω hω
    exact continuous_swap.continuousAt.comp
      (ContinuousAt.comp (x := (a, c)) hω continuous_swap.continuousAt)
  · intro x w y hxw hwy a c
    filter_upwards [h.cutCont (-y) (-w) (-x) (neg_lt_neg hwy) (neg_lt_neg hxw) c a] with ω hω
    obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := hω
    refine ⟨r, ?_, (add_comm _ _).trans h2, h4, h3, h6, h5⟩
    have e : {s : ℝ | 0 ≤ reflect F x w a s ω + reflect G w y s c ω}
        = {s : ℝ | 0 ≤ G (-y) (-w) c s ω + F (-w) (-x) s a ω} := by
      ext s
      change 0 ≤ F (-w) (-x) s a ω + G (-y) (-w) c s ω ↔ 0 ≤ G (-y) (-w) c s ω + F (-w) (-x) s a ω
      rw [add_comm]
    rw [e]
    exact h1
  · intro r k x y hxy a c
    have hS : Measurable fun (f : Fin k → ℝ × ℝ) i => (f i).swap :=
      Measurable.of_eval fun i => measurable_swap.comp (measurable_pi_apply i)
    have hx1 : ∀ i, -y i + -r < -x i + -r := fun i => by linarith [hxy i]
    have hx0 : ∀ i, -y i < -x i := fun i => neg_lt_neg (hxy i)
    have h0 := h.shift (-r) k (fun i => -y i) (fun i => -x i) hx0 c a
    have e1 : (fun ω i => (reflect G (x i + r) (y i + r) (a i) (c i) ω,
          reflect F (x i + r) (y i + r) (a i) (c i) ω))
        = (fun (f : Fin k → ℝ × ℝ) i => (f i).swap) ∘ fun ω i =>
          (F (-y i + -r) (-x i + -r) (c i) (a i) ω,
            G (-y i + -r) (-x i + -r) (c i) (a i) ω) := by
      funext ω i
      simp only [reflect, neg_add, Function.comp, Prod.swap_prod_mk]
    have e2 : (fun ω i => (reflect G (x i) (y i) (a i) (c i) ω,
          reflect F (x i) (y i) (a i) (c i) ω))
        = (fun (f : Fin k → ℝ × ℝ) i => (f i).swap) ∘ fun ω i =>
          (F (-y i) (-x i) (c i) (a i) ω, G (-y i) (-x i) (c i) (a i) ω) := rfl
    rw [e1, e2, ← Measure.map_map hS (hdata _ _ hx1 c a),
      ← Measure.map_map hS (hdata _ _ hx0 c a), h0]
  · intro x y hxy α γ
    have hlt : -y < -x := neg_lt_neg hxy
    have hS : Measurable fun (f : ℝ × ℝ → ℝ × ℝ) (w : ℝ × ℝ) => (f w.swap).swap :=
      Measurable.of_eval fun w => measurable_swap.comp (measurable_pi_apply w.swap)
    have hres : ∀ u v : ℝ,
        Measurable fun ω (w : ℝ × ℝ) => resid F G (-y) (-x) (w.1 + u) (w.2 + v) ω := by
      intro u v
      refine Measurable.of_eval fun w => ?_
      have h1 : Measurable fun ω : Ω => (((w.1 + u, w.2 + v), ω) : (ℝ × ℝ) × Ω) :=
        measurable_const.prodMk measurable_id
      exact (((hm.measF _ _ hlt).comp h1).sub_const _).prodMk
        (((hm.measG _ _ hlt).comp h1).sub_const _)
    have hres0 : Measurable fun ω (w : ℝ × ℝ) => resid F G (-y) (-x) w.1 w.2 ω := by
      simpa only [add_zero] using hres 0 0
    have h0 := h.inputShift (-y) (-x) hlt γ α
    have e : ∀ u v : ℝ,
        (fun ω (w : ℝ × ℝ) => resid (reflect G) (reflect F) x y (w.1 + u) (w.2 + v) ω)
          = (fun (f : ℝ × ℝ → ℝ × ℝ) (w : ℝ × ℝ) => (f w.swap).swap) ∘
            fun ω (w : ℝ × ℝ) => resid F G (-y) (-x) (w.1 + v) (w.2 + u) ω := by
      intro u v
      funext ω w
      simp only [resid, reflect, ReflectStmt_len, Function.comp, Prod.swap_prod_mk,
        Prod.fst_swap, Prod.snd_swap]
    have e0 : (fun ω (w : ℝ × ℝ) => resid (reflect G) (reflect F) x y w.1 w.2 ω)
        = (fun (f : ℝ × ℝ → ℝ × ℝ) (w : ℝ × ℝ) => (f w.swap).swap) ∘
          fun ω (w : ℝ × ℝ) => resid F G (-y) (-x) w.1 w.2 ω := by
      simpa only [add_zero] using e 0 0
    rw [e α γ, e0, ← Measure.map_map hS (hres γ α), ← Measure.map_map hS hres0, h0]
  · intro x y hxy a c
    have h0 := h.moment (-y) (-x) (neg_lt_neg hxy) c a
    simp only [ReflectStmt_len] at h0
    simpa only [ReflectStmt_big] using h0
  · intro M
    obtain ⟨C, hC⟩ := h.allMoments M
    refine ⟨C, fun x y hxy a c => ?_⟩
    have h0 := hC (-y) (-x) (neg_lt_neg hxy) c a
    simp only [ReflectStmt_len] at h0
    simpa only [ReflectStmt_big] using h0
  · obtain ⟨C, hC, hb⟩ := h.boxTail
    refine ⟨C, hC, fun x y hxy a₀ c₀ t ht => ?_⟩
    have h0 := hb (-y) (-x) (neg_lt_neg hxy) c₀ a₀ t ht
    simp only [ReflectStmt_len] at h0
    refine (measure_mono ?_).trans h0
    rintro ω ⟨a, c, ha, hc, hlt⟩
    rw [ReflectStmt_big] at hlt
    exact ⟨c, a, hc, ha, hlt⟩
  · have h01 : (0 : ℚ) < 1 := one_pos
    have hlaw := h.law 0 1 (-1) h01
    rw [zero_add, add_neg_cancel] at hlaw
    have hX : ∀ v : ℝ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp
          (bigger (reflect G 0 1 0 0 ω, reflect F 0 1 0 0 ω) / v)) ∂P
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (bigger (F 0 1 0 0 ω, G 0 1 0 0 ω) / v)) ∂P := by
      intro v
      set f : MapData → ℝ≥0∞ := fun d =>
        ENNReal.ofReal (Real.exp (bigger (d (0, 0)) / v)) with hfdef
      have hf : Measurable f := by
        have h1 : Measurable fun d : MapData => d (0, 0) := measurable_pi_apply _
        exact ((((measurable_fst.comp h1).norm.max (measurable_snd.comp h1).norm).div_const
          v).exp).ennreal_ofReal
      have h1 : ∀ ω, ENNReal.ofReal (Real.exp
          (bigger (reflect G 0 1 0 0 ω, reflect F 0 1 0 0 ω) / v))
          = f (dataOf F G (-1) 0 ω) := by
        intro ω
        simp only [hfdef, dataOf, bigger, reflect, neg_zero, Rat.cast_zero]
        rw [max_comm]
      have h2 : ∀ ω, ENNReal.ofReal (Real.exp (bigger (F 0 1 0 0 ω, G 0 1 0 0 ω) / v))
          = f (dataOf F G 0 1 ω) := by
        intro ω
        simp only [hfdef, dataOf, Rat.cast_zero]
      simp only [h1, h2]
      have h3 : (-1 : ℚ) < 0 := by norm_num
      rw [← lintegral_map hf (ReflectStmt_data_meas hm h3),
        ← lintegral_map hf (ReflectStmt_data_meas hm h01), hlaw]
    rw [← h.lengthOne]
    unfold normExp
    simp only [hX]
  · intro hκ
    obtain ⟨x, y, a, c, hxy, hne⟩ := h.random hκ
    refine ⟨-y, -x, c, a, neg_lt_neg hxy, fun ⟨v, hv⟩ => hne ⟨v.swap, ?_⟩⟩
    filter_upwards [hv] with ω hω
    simp only [reflect, neg_neg] at hω
    rw [← hω, Prod.swap_prod_mk]
  · obtain ⟨C, hC, hb⟩ := h.tail
    refine ⟨C, hC, fun x y hxy α γ t ht => ?_⟩
    have h0 := hb (-y) (-x) (neg_lt_neg hxy) γ α t ht
    simp only [ReflectStmt_len] at h0
    refine (measure_mono ?_).trans h0
    rintro ω ⟨a, c, hlt⟩
    rw [ReflectStmt_big] at hlt
    refine ⟨c, a, ?_⟩
    rwa [add_comm |c - γ|]

end ArwHyper.Paths

