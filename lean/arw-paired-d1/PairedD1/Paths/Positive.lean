/-
Positive mass: a family of response maps with paths, a nondegenerate unit and a unit function
that grows more slowly than the power `2/3` carries a pulse at some length.

The proof is by contradiction. Without a pulse, the loss statement gives a nonpositive mass and a
length `l` on which the mass drops by at least `τ` with probability at least `p₀`, uniformly over
boxes of inputs. Take `K` consecutive intervals of length `l` and the interpolating path of
`[0, l K]` with zero end inputs. Its derivative is nonincreasing, its end values are the two
responses of the long interval, and on every interval the derivative drops by at least the mass
lost there. The responses of the long interval are at most `K ^ (2/3)` except with probability
at most `1/4`, by the exponential moment and the growth bound on the unit. The net statement
gives a set of `exp (p₀ ^ 2 K / 4)` value lists that comes within `η / 2` of every such path.
For each list, the intervals whose maps lose mass on the corresponding boxes are independent,
so by the sub-Gaussian tail bound for bounded independent variables fewer than half of the
expected number of them occur only with probability `exp (-p₀ ^ 2 K / 2)`. Outside these
events the total drop of the derivative is more than `τ p₀ K / 2`, which exceeds `2 K ^ (2/3)`
for large `K`. The three exceptional events then cover the whole space while their
probabilities add up to at most `1/2`. All premises are used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Paths.Statements
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Paths

/-- The rational input pair `(a, c)` lies in the box with centre `(α, γ)` and radius `η`, open
below and closed above. -/
private def boxCond (η α γ : ℝ) (a c : ℚ) : Prop :=
  α - η < a ∧ (a : ℝ) ≤ α + η ∧ γ - η < c ∧ (c : ℝ) ≤ γ + η

/-- The mass of the interval `(x, x + l]` is at most `-τ` at all rational inputs of a box. -/
private def lossSet {Ω : Type} (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (x l : ℚ) (η τ α γ : ℝ) :
    Set Ω :=
  {ω | ∀ a c : ℚ, boxCond η α γ a c → F x (x + l) a c ω + G x (x + l) a c ω ≤ -τ}

/-- The interval of index `i` among the pieces of length `l`. -/
private abbrev Seg (l : ℚ) {K : ℕ} (i : Fin K) : Type :=
  {s : ℚ × ℚ // l * ((i.castSucc : ℕ) : ℚ) ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ l * ((i.succ : ℕ) : ℚ)}

private lemma measurableSet_box {β : Type} [MeasurableSpace β] (f : ℚ → ℚ → β → ℝ)
    (hf : ∀ a c, Measurable (f a c)) (Q : ℚ → ℚ → Prop) (τ : ℝ) :
    MeasurableSet {w | ∀ a c : ℚ, Q a c → f a c w ≤ -τ} := by
  refine Measurable.setOf (Measurable.forall fun a => Measurable.forall fun c => ?_)
  exact measurable_const.imp
    (measurableSet_setOfPred.1 (measurableSet_le (hf a c) measurable_const))

private lemma meas_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hm : MapFamily P F G) {x y : ℚ} (hxy : x < y) (a c : ℝ) :
    Measurable (fun ω => F x y a c ω) ∧ Measurable (fun ω => G x y a c ω) := by
  have h : Measurable fun ω : Ω => (((a, c) : ℝ × ℝ), ω) := measurable_const.prodMk measurable_id
  exact ⟨(hm.measF x y hxy).comp h, (hm.measG x y hxy).comp h⟩

private lemma measurableSet_lossSet {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hm : MapFamily P F G) {x l : ℚ} (hl : 0 < l)
    (η τ α γ : ℝ) : MeasurableSet (lossSet F G x l η τ α γ) := by
  have hxy : x < x + l := lt_add_of_pos_right x hl
  exact measurableSet_box (fun (a c : ℚ) ω => F x (x + l) a c ω + G x (x + l) a c ω)
    (fun a c => (meas_at hm hxy a c).1.add (meas_at hm hxy a c).2)
    (fun a c => boxCond η α γ a c) τ

private lemma rat_seq_below (x b : ℝ) (hb : b < x) : ∃ r : ℕ → ℚ,
    (∀ n, b < r n ∧ (r n : ℝ) < x) ∧ Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) := by
  have h : ∀ n : ℕ, ∃ r : ℚ, max b (x - 1 / ((n : ℝ) + 1)) < r ∧ (r : ℝ) < x := fun n =>
    exists_rat_btwn (max_lt hb (sub_lt_self x (by positivity)))
  choose r hr using h
  refine ⟨r, fun n => ⟨(le_max_left _ _).trans_lt (hr n).1, (hr n).2⟩, ?_⟩
  have h1 : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => ((le_max_right _ _).trans_lt (hr n).1).le) fun n => (hr n).2.le

private lemma rat_seq_above (x b : ℝ) (hb : x < b) : ∃ r : ℕ → ℚ,
    (∀ n, x < r n ∧ (r n : ℝ) < b) ∧ Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨r, hr, ht⟩ := rat_seq_below (-x) (-b) (neg_lt_neg hb)
  refine ⟨fun n => -r n, fun n => ⟨?_, ?_⟩, ?_⟩
  · push_cast; linarith [(hr n).2]
  · push_cast; linarith [(hr n).1]
  · simpa using ht.neg

/-- The bound on a box at rational inputs passes to real inputs, by the limits from below. -/
private lemma loss_real {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {x y : ℚ} {ω : Ω}
    {η τ α γ : ℝ}
    (hb : ∀ a c : ℝ, Tendsto (fun p : ℝ × ℝ => (F x y p.1 p.2 ω, G x y p.1 p.2 ω))
      (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (F x y a c ω, G x y a c ω)))
    (hω : ∀ a c : ℚ, boxCond η α γ a c → F x y a c ω + G x y a c ω ≤ -τ) {a c : ℝ}
    (ha : α - η < a) (ha' : a ≤ α + η) (hc : γ - η < c) (hc' : c ≤ γ + η) :
    F x y a c ω + G x y a c ω ≤ -τ := by
  obtain ⟨r, hr, hrt⟩ := rat_seq_below a (α - η) ha
  obtain ⟨u, hu, hut⟩ := rat_seq_below c (γ - η) hc
  have hlim : Tendsto (fun n => ((r n : ℝ), (u n : ℝ))) atTop (𝓝[Iio a ×ˢ Iio c] (a, c)) :=
    tendsto_nhdsWithin_iff.2
      ⟨hrt.prodMk_nhds hut, Eventually.of_forall fun n => Set.mk_mem_prod (hr n).2 (hu n).2⟩
  have h2 := (continuous_add.tendsto _).comp ((hb a c).comp hlim)
  refine le_of_tendsto' h2 fun n => hω (r n) (u n) ⟨(hr n).1, ?_, (hu n).1, ?_⟩
  · linarith [(hr n).2]
  · linarith [(hu n).2]

/-- A continuous function that is nonincreasing between rational points is nonincreasing. -/
private lemma antitoneOn_of_rat {f : ℝ → ℝ} {x y : ℚ} (hf : ContinuousOn f (Icc (x : ℝ) y))
    (h : ∀ s t : ℚ, x ≤ s → s < t → t ≤ y → f t ≤ f s) : AntitoneOn f (Icc (x : ℝ) y) := by
  intro s hs t ht hst
  rcases hst.lt_or_eq with hlt | rfl
  · obtain ⟨u, hu, hut⟩ := rat_seq_above s ((s + t) / 2) (by linarith)
    obtain ⟨v, hv, hvt⟩ := rat_seq_below t ((s + t) / 2) (by linarith)
    have hu' : Tendsto (fun n => f (u n)) atTop (𝓝 (f s)) :=
      (hf s hs).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n =>
        ⟨by linarith [hs.1, (hu n).1], by linarith [ht.2, (hu n).2]⟩⟩)
    have hv' : Tendsto (fun n => f (v n)) atTop (𝓝 (f t)) :=
      (hf t ht).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hvt, Eventually.of_forall fun n =>
        ⟨by linarith [hs.1, (hv n).1], by linarith [ht.2, (hv n).2]⟩⟩)
    refine le_of_tendsto_of_tendsto' hv' hu' fun n => h (u n) (v n) ?_ ?_ ?_
    · exact_mod_cast (show (x : ℝ) ≤ u n by linarith [hs.1, (hu n).1])
    · exact_mod_cast (show (u n : ℝ) < v n by linarith [(hu n).2, (hv n).1])
    · exact_mod_cast (show (v n : ℝ) ≤ y by linarith [ht.2, (hv n).2])
  · exact le_rfl

/-- The sub-Gaussian tail bound for independent events of probability at least `p₀`: fewer than
`p₀ K / 2` of them occur with probability at most `exp (-p₀ ^ 2 K / 2)`. -/
private lemma count_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 0 < K) (A : Fin K → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hind : iIndepFun (fun i => (A i).indicator (1 : Ω → ℝ)) P) {p₀ : ℝ} (hp0 : 0 ≤ p₀)
    (hp : ∀ i, ENNReal.ofReal p₀ ≤ P (A i)) :
    P {ω | ∑ i, (A i).indicator (1 : Ω → ℝ) ω ≤ p₀ * K / 2}
      ≤ ENNReal.ofReal (Real.exp (-(p₀ ^ 2 * K / 2))) := by
  let Y : Fin K → Ω → ℝ := fun i ω => P.real (A i) - (A i).indicator (1 : Ω → ℝ) ω
  have hmeasI : ∀ i, Measurable ((A i).indicator (1 : Ω → ℝ)) := fun i =>
    measurable_one.indicator (hA i)
  have hmY : ∀ i, Measurable (Y i) := fun i => measurable_const.sub (hmeasI i)
  have hY : iIndepFun Y P :=
    hind.comp (fun i x => P.real (A i) - x) fun _ => measurable_const.sub measurable_id
  have hbd : ∀ i ω, (A i).indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := by
    intro i ω
    by_cases h : ω ∈ A i
    · rw [Set.indicator_of_mem h, Pi.one_apply]; exact ⟨zero_le_one, le_rfl⟩
    · rw [Set.indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  have hIcc : ∀ i ω, Y i ω ∈ Icc (P.real (A i) - 1) (P.real (A i)) := fun i ω =>
    ⟨show P.real (A i) - 1 ≤ P.real (A i) - (A i).indicator (1 : Ω → ℝ) ω by
        linarith [(hbd i ω).2],
      show P.real (A i) - (A i).indicator (1 : Ω → ℝ) ω ≤ P.real (A i) by
        linarith [(hbd i ω).1]⟩
  have hint : ∀ i, ∫ ω, Y i ω ∂P = 0 := by
    intro i
    have h1 : ∫ ω, Y i ω ∂P
        = ∫ _ω, P.real (A i) ∂P - ∫ ω, (A i).indicator (1 : Ω → ℝ) ω ∂P :=
      integral_sub (integrable_const _) ((integrable_const (1 : ℝ)).indicator (hA i))
    rw [h1, integral_const, integral_indicator_one (hA i)]
    simp
  have hsub : ∀ i, HasSubgaussianMGF (Y i) ((‖(1 : ℝ)‖₊ / 2) ^ 2) P := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (X := Y i)
      (hmY i).aemeasurable (ae_of_all _ (hIcc i)) (hint i)
    rwa [sub_sub_cancel] at h
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY (s := Finset.univ)
    (fun i _ => hsub i) (ε := p₀ * K / 2) (div_nonneg (mul_nonneg hp0 hKpos.le) zero_le_two)
  have hc : (((‖(1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
  have hsum : ((∑ _i : Fin K, (‖(1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = K / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, hc]
    ring
  have hexp : -(p₀ * K / 2) ^ 2 / (2 * ((∑ _i : Fin K, (‖(1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))
      = -(p₀ ^ 2 * K / 2) := by
    rw [hsum, div_eq_iff (mul_pos two_pos (div_pos hKpos (by norm_num))).ne']
    ring
  have hr : ∀ i, p₀ ≤ P.real (A i) := fun i =>
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P (A i))).1 (hp i)
  have hsub_set : {ω | ∑ i, (A i).indicator (1 : Ω → ℝ) ω ≤ p₀ * K / 2}
      ⊆ {ω | p₀ * K / 2 ≤ ∑ i, Y i ω} := by
    intro ω hω
    have h1 : ∑ i, Y i ω = ∑ i, P.real (A i) - ∑ i, (A i).indicator (1 : Ω → ℝ) ω :=
      Finset.sum_sub_distrib ..
    have h2 : ∑ _i : Fin K, p₀ ≤ ∑ i, P.real (A i) := Finset.sum_le_sum fun i _ => hr i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : ∑ i, (A i).indicator (1 : Ω → ℝ) ω ≤ p₀ * K / 2 := hω
    show p₀ * K / 2 ≤ ∑ i, Y i ω
    linarith
  calc P {ω | ∑ i, (A i).indicator (1 : Ω → ℝ) ω ≤ p₀ * K / 2}
      ≤ P {ω | p₀ * K / 2 ≤ ∑ i, Y i ω} := measure_mono hsub_set
    _ = ENNReal.ofReal (P.real {ω | p₀ * K / 2 ≤ ∑ i, Y i ω}) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(p₀ ^ 2 * K / 2))) :=
      ENNReal.ofReal_le_ofReal (hH.trans (Real.exp_le_exp.2 hexp.le))

/-- The events of mass loss on the consecutive intervals of length `l` are independent. -/
private lemma indep_loss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} (hm : MapFamily P F G) {l : ℚ} (hl : 0 < l) (K : ℕ)
    (η τ : ℝ) (z : Fin (K + 1) → ℝ) :
    iIndepFun (fun i : Fin K =>
      (lossSet F G (l * (i : ℕ)) l η τ (z i.castSucc) (z i.succ)).indicator (1 : Ω → ℝ)) P := by
  have hp : StrictMono fun j : Fin (K + 1) => l * ((j : ℕ) : ℚ) :=
    fun a b hab => mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Fin.lt_def.1 hab)) hl
  have h := hm.indep K _ hp
  let s₀ : ∀ i : Fin K, Seg l i := fun i =>
    ⟨(l * (i : ℕ), l * (i : ℕ) + l), by simp, lt_add_of_pos_right _ hl, by simp [mul_add]⟩
  let S : ∀ i : Fin K, Set (Seg l i → ℝ → ℝ → ℝ × ℝ) := fun i =>
    {f | ∀ a c : ℚ, boxCond η (z i.castSucc) (z i.succ) a c →
      (f (s₀ i) a c).1 + (f (s₀ i) a c).2 ≤ -τ}
  have hev : ∀ (i : Fin K) (a c : ℝ),
      Measurable fun f : Seg l i → ℝ → ℝ → ℝ × ℝ => f (s₀ i) a c := fun i a c =>
    (measurable_pi_apply c).comp ((measurable_pi_apply a).comp (measurable_pi_apply (s₀ i)))
  have hS : ∀ i, MeasurableSet (S i) := fun i =>
    measurableSet_box (fun (a c : ℚ) (f : Seg l i → ℝ → ℝ → ℝ × ℝ) =>
        (f (s₀ i) a c).1 + (f (s₀ i) a c).2)
      (fun a c => (hev i a c).fst.add (hev i a c).snd)
      (fun a c => boxCond η (z i.castSucc) (z i.succ) a c) τ
  exact h.comp (fun i f => (S i).indicator (1 : (Seg l i → ℝ → ℝ → ℝ × ℝ) → ℝ) f) fun i =>
    measurable_one.indicator (hS i)

/-- The first moment bound for the exponential moment: the responses of `(x, y]` at zero inputs
exceed `t ≥ 7 q (y - x)` with probability at most `1/4`. -/
private lemma tail_quarter {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {q : ℝ → ℝ} {κ : ℝ}
    (hR : RowBase P F G q κ) {x y : ℚ} (hxy : x < y) {t : ℝ} (ht : 7 * q (y - x) ≤ t) :
    P {ω | t < bigger (F x y 0 0 ω, G x y 0 0 ω)} ≤ ENNReal.ofReal (1 / 4) := by
  have hq : 0 < q (y - x) := hR.q_pos _ (sub_pos.2 (Rat.cast_lt.2 hxy))
  have hm := meas_at hR.toMapFamily hxy 0 0
  have hres : Measurable fun ω => resid F G x y 0 0 ω :=
    (hm.1.sub measurable_const).prodMk (hm.2.sub measurable_const)
  have hbig : Continuous bigger :=
    (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)
  have hmeas : Measurable fun ω =>
      ENNReal.ofReal (Real.exp (bigger (resid F G x y 0 0 ω) / q (y - x))) :=
    ((hbig.measurable.comp hres).div_const _).exp.ennreal_ofReal
  have hres_eq : ∀ ω, resid F G x y 0 0 ω = (F x y 0 0 ω, G x y 0 0 ω) := fun ω => by
    simp [resid]
  have hsub : {ω | t < bigger (F x y 0 0 ω, G x y 0 0 ω)} ⊆
      {ω | ENNReal.ofReal 8 ≤
        ENNReal.ofReal (Real.exp (bigger (resid F G x y 0 0 ω) / q (y - x)))} := by
    intro ω hω
    have hω' : t < bigger (F x y 0 0 ω, G x y 0 0 ω) := hω
    show ENNReal.ofReal 8 ≤ ENNReal.ofReal (Real.exp (bigger (resid F G x y 0 0 ω) / q (y - x)))
    rw [hres_eq ω]
    apply ENNReal.ofReal_le_ofReal
    have h7 : 7 ≤ bigger (F x y 0 0 ω, G x y 0 0 ω) / q (y - x) := by
      rw [le_div_iff₀ hq]
      linarith
    linarith [Real.add_one_le_exp (bigger (F x y 0 0 ω, G x y 0 0 ω) / q (y - x))]
  have h1 := (mul_meas_ge_le_lintegral₀ hmeas.aemeasurable (ENNReal.ofReal 8)).trans
    (hR.moment x y hxy 0 0)
  have h2 : ENNReal.ofReal 8 * P {ω | t < bigger (F x y 0 0 ω, G x y 0 0 ω)} ≤ 2 :=
    (mul_le_mul_right (measure_mono hsub) _).trans h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)] at h2 ⊢
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat 2,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma ev_pow (a b c : ℝ) (hab : a < b) :
    ∀ᶠ K : ℕ in atTop, c * (K : ℝ) ^ a ≤ (K : ℝ) ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hab)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop c, eventually_gt_atTop 0] with K hK hK0
  have hKp : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have hK' : c ≤ (K : ℝ) ^ (b - a) := hK
  have h := mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hKp.le a)
  rw [← Real.rpow_add hKp, sub_add_cancel] at h
  exact h

private lemma exp_neg_le_quarter {x : ℝ} (hx : 3 ≤ x) : Real.exp (-x) ≤ 1 / 4 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp x])

/-- The deterministic core: on the good event, the derivative of the path of `[0, l K]` drops by
at least `τ` on every interval whose map loses mass on the box around the net point, and by at
most `2 K ^ (2/3)` in total. -/
private lemma core {Ω : Type} {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {ω : Ω} {l : ℚ} {K : ℕ}
    {η τ : ℝ} (hl : 0 < l) (hη : 0 < η) (N : Finset (Fin (K + 1) → ℝ))
    (hN : ∀ p p' : ℝ → ℝ, (∀ s ∈ Icc 0 ((l : ℝ) * K),
        HasDerivWithinAt p (p' s) (Icc 0 ((l : ℝ) * K)) s) →
      AntitoneOn p' (Icc 0 ((l : ℝ) * K)) →
      (∀ s ∈ Icc 0 ((l : ℝ) * K), |p' s| ≤ (K : ℝ) ^ (2 / 3 : ℝ)) →
      p 0 = 0 → ∃ z ∈ N, ∀ i : Fin (K + 1), |p ((l : ℝ) * (i : ℕ)) - z i| ≤ η / 2)
    (hmass : ∀ x y : ℚ, x < y → ∀ a c : ℝ, F x y a c ω + G x y a c ω ≤ 0)
    {p p' : ℝ → ℝ} (hP : IsPath F G ω 0 (l * K) 0 0 p p')
    (hbelow : ∀ i : ℕ, ∀ a c : ℝ, Tendsto (fun w : ℝ × ℝ =>
        (F (l * i) (l * i + l) w.1 w.2 ω, G (l * i) (l * i + l) w.1 w.2 ω))
      (𝓝[Iio a ×ˢ Iio c] (a, c)) (𝓝 (F (l * i) (l * i + l) a c ω, G (l * i) (l * i + l) a c ω)))
    (htail : bigger (F 0 (l * K) 0 0 ω, G 0 (l * K) 0 0 ω) ≤ (K : ℝ) ^ (2 / 3 : ℝ)) :
    ∃ z ∈ N, τ * ∑ i : Fin K,
      (lossSet F G (l * (i : ℕ)) l η τ (z i.castSucc) (z i.succ)).indicator (1 : Ω → ℝ) ω
      ≤ 2 * (K : ℝ) ^ (2 / 3 : ℝ) := by
  have h0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
  have hL : ((l * K : ℚ) : ℝ) = (l : ℝ) * K := by norm_num
  have hlK : (0 : ℝ) ≤ (l : ℝ) * K := mul_nonneg (Rat.cast_nonneg.2 hl.le) (Nat.cast_nonneg K)
  have hrat : ∀ s t : ℚ, (0 : ℚ) ≤ s → s < t → t ≤ l * K → p' t ≤ p' s := by
    intro s t hs hst ht
    linarith [hP.highG s t hs hst ht, hP.lowF s t hs hst ht, hmass s t hst (p s) (p t)]
  have hanti : AntitoneOn p' (Icc 0 ((l : ℝ) * K)) := by
    have h := antitoneOn_of_rat hP.cont hrat
    rwa [h0, hL] at h
  have hderiv := hP.deriv
  rw [h0, hL] at hderiv
  have hp0 : p 0 = 0 := by
    have h := hP.left
    rwa [h0] at h
  have hp'0 : p' 0 = -F 0 (l * K) 0 0 ω := by
    have h := hP.derivLeft
    rwa [h0] at h
  have hp'L : p' ((l : ℝ) * K) = G 0 (l * K) 0 0 ω := by
    have h := hP.derivRight
    rwa [hL] at h
  have hFb : |F 0 (l * K) 0 0 ω| ≤ bigger (F 0 (l * K) 0 0 ω, G 0 (l * K) 0 0 ω) :=
    le_max_left _ _
  have hGb : |G 0 (l * K) 0 0 ω| ≤ bigger (F 0 (l * K) 0 0 ω, G 0 (l * K) 0 0 ω) :=
    le_max_right _ _
  have hbd : ∀ s ∈ Icc (0 : ℝ) ((l : ℝ) * K), |p' s| ≤ (K : ℝ) ^ (2 / 3 : ℝ) := by
    intro s hs
    have h1 : p' s ≤ p' 0 := hanti ⟨le_rfl, hlK⟩ hs hs.1
    have h2 : p' ((l : ℝ) * K) ≤ p' s := hanti hs ⟨hlK, le_rfl⟩ hs.2
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (F 0 (l * K) 0 0 ω), neg_abs_le (G 0 (l * K) 0 0 ω)]
  obtain ⟨z, hzN, hz⟩ := hN p p' hderiv hanti hbd hp0
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ n : ℕ, d n = p' ((l : ℝ) * (n : ℝ)) := ⟨_, fun _ => rfl⟩
  have hstep : ∀ i : Fin K, d ((i : ℕ) + 1) - d (i : ℕ) ≤
      -(τ * (lossSet F G (l * (i : ℕ)) l η τ (z i.castSucc) (z i.succ)).indicator
        (1 : Ω → ℝ) ω) := by
    intro i
    have hs : ((l * (i : ℕ) : ℚ) : ℝ) = (l : ℝ) * ((i : ℕ) : ℝ) := by norm_num
    have ht : ((l * (i : ℕ) + l : ℚ) : ℝ) = (l : ℝ) * (((i : ℕ) + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    have h0s : (0 : ℚ) ≤ l * (i : ℕ) := mul_nonneg hl.le (Nat.cast_nonneg _)
    have hst : l * (i : ℕ) < l * (i : ℕ) + l := lt_add_of_pos_right _ hl
    have htK : l * (i : ℕ) + l ≤ l * K := by
      have h : ((i : ℕ) : ℚ) + 1 ≤ K := by
        have hi := i.isLt
        exact_mod_cast (show (i : ℕ) + 1 ≤ K by omega)
      nlinarith
    have hG := hP.highG _ _ h0s hst htK
    have hF := hP.lowF _ _ h0s hst htK
    rw [hs, ht] at hG hF
    have hz1 := hz i.castSucc
    have hz2 := hz i.succ
    rw [Fin.val_castSucc] at hz1
    rw [Fin.val_succ] at hz2
    rw [hd, hd]
    by_cases hω : ω ∈ lossSet F G (l * (i : ℕ)) l η τ (z i.castSucc) (z i.succ)
    · have hloss := loss_real (η := η) (τ := τ) (α := z i.castSucc) (γ := z i.succ)
        (a := p ((l : ℝ) * ((i : ℕ) : ℝ))) (c := p ((l : ℝ) * (((i : ℕ) + 1 : ℕ) : ℝ)))
        (hbelow (i : ℕ)) hω (by linarith [(abs_le.1 hz1).1]) (by linarith [(abs_le.1 hz1).2])
        (by linarith [(abs_le.1 hz2).1]) (by linarith [(abs_le.1 hz2).2])
      rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, neg_zero]
      linarith [hmass _ _ hst (p ((l : ℝ) * ((i : ℕ) : ℝ)))
        (p ((l : ℝ) * (((i : ℕ) + 1 : ℕ) : ℝ)))]
  have htel : ∑ i : Fin K, (d ((i : ℕ) + 1) - d (i : ℕ)) = d K - d 0 :=
    (Fin.sum_univ_eq_sum_range (fun n => d (n + 1) - d n) K).trans (Finset.sum_range_sub d K)
  have hsum := Finset.sum_le_sum fun (i : Fin K) (_ : i ∈ Finset.univ) => hstep i
  rw [htel, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
  have hdK : d K = G 0 (l * K) 0 0 ω := by rw [hd]; exact hp'L
  have hd0 : d 0 = -F 0 (l * K) 0 0 ω := by rw [hd, Nat.cast_zero, mul_zero]; exact hp'0
  exact ⟨z, hzN, by linarith [neg_le_abs (F 0 (l * K) 0 0 ω), neg_le_abs (G 0 (l * K) 0 0 ω)]⟩

/-- Positive mass: under the loss and net statements, every family with paths, a nondegenerate
unit and a unit growing more slowly than the power `2/3` carries a pulse at some length. -/
theorem PositivePiece_holds : PositivePiece := by
  intro loss net Ω _ P _ F G q κ hR hκ hq
  obtain ⟨e, C, he, hqC⟩ := hq
  by_contra hno
  have hNP : NoPulse P F G := fun l u v p₀ hl huv hp₀ hpulse =>
    hno ⟨l, u, v, p₀, hl, huv, hp₀, hpulse⟩
  obtain ⟨hmass, l, η, τ, p₀, hl, hη, hτ, hp₀, hloss⟩ := loss Ω P F G q κ hR hκ hNP
  have hm : MapFamily P F G := hR.toMapFamily
  have hb : ∀ᵐ ω ∂P, ∀ i : ℕ, ∀ a c : ℝ, Tendsto (fun w : ℝ × ℝ =>
        (F (l * i) (l * i + l) w.1 w.2 ω, G (l * i) (l * i + l) w.1 w.2 ω))
      (𝓝[Iio a ×ˢ Iio c] (a, c))
      (𝓝 (F (l * i) (l * i + l) a c ω, G (l * i) (l * i + l) a c ω)) :=
    ae_all_iff.2 fun i => hm.fromBelow _ _ (lt_add_of_pos_right _ hl)
  obtain ⟨S, hS, hSg⟩ :=
    (Filter.Eventually.and hmass (Filter.Eventually.and hR.path hb)).exists_mem
  have hS0 : P Sᶜ = 0 := mem_ae_iff.1 hS
  have hlpos : (0 : ℝ) < l := Rat.cast_pos.2 hl
  have hev := (((((net l (η / 2) (p₀ ^ 2 / 4) hlpos (half_pos hη)
      (div_pos (pow_pos hp₀ 2) (by norm_num))).and
      ((Tendsto.const_mul_atTop hlpos (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
        1)).and (eventually_gt_atTop 0)).and (ev_pow e (2 / 3) (7 * C * (l : ℝ) ^ e) he)).and
      (ev_pow (2 / 3) 1 (4 / (τ * p₀)) (by norm_num))).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (12 / p₀ ^ 2))
  obtain ⟨K, ⟨⟨⟨⟨⟨hnet, hK1⟩, hK0⟩, hKe⟩, hKt⟩, hKp⟩⟩ := hev.exists
  obtain ⟨N, hcard, hN⟩ := hnet
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have hxy : (0 : ℚ) < l * K := mul_pos hl (Nat.cast_pos.2 hK0)
  -- The responses of the long interval.
  have hq7 : 7 * q (((l * K : ℚ) : ℝ) - ((0 : ℚ) : ℝ)) ≤ (K : ℝ) ^ (2 / 3 : ℝ) := by
    have e1 : ((l * K : ℚ) : ℝ) - ((0 : ℚ) : ℝ) = (l : ℝ) * K := by norm_num
    have h1 := hqC ((l : ℝ) * K) hK1
    rw [Real.mul_rpow hlpos.le (Nat.cast_nonneg K)] at h1
    rw [e1]
    linarith
  obtain ⟨T, hTdef⟩ : ∃ T : Set Ω,
      T = {ω | (K : ℝ) ^ (2 / 3 : ℝ) < bigger (F 0 (l * K) 0 0 ω, G 0 (l * K) 0 0 ω)} :=
    ⟨_, rfl⟩
  have hT : P T ≤ ENNReal.ofReal (1 / 4) := by
    rw [hTdef]
    exact tail_quarter hR.toRowBase hxy hq7
  -- The counting events, one for each point of the net.
  obtain ⟨Bad, hBad⟩ : ∃ Bad : (Fin (K + 1) → ℝ) → Set Ω, ∀ z, Bad z = {ω | ∑ i : Fin K,
      (lossSet F G (l * (i : ℕ)) l η τ (z i.castSucc) (z i.succ)).indicator (1 : Ω → ℝ) ω
      ≤ p₀ * K / 2} := ⟨_, fun _ => rfl⟩
  have hBadP : ∀ z, P (Bad z) ≤ ENNReal.ofReal (Real.exp (-(p₀ ^ 2 * K / 2))) := by
    intro z
    rw [hBad]
    refine count_tail hK0
      (fun i : Fin K => lossSet F G (l * (i : ℕ)) l η τ (z i.castSucc) (z i.succ))
      (fun i => measurableSet_lossSet hm hl _ _ _ _) (indep_loss hm hl K η τ z) hp₀.le
      (fun i => ?_)
    refine (hloss (l * (i : ℕ)) (z i.castSucc) (z i.succ)).trans (measure_mono ?_)
    intro ω hω a c hac
    exact hω a c (abs_le.2 ⟨by linarith [hac.1], by linarith [hac.2.1]⟩)
      (abs_le.2 ⟨by linarith [hac.2.2.1], by linarith [hac.2.2.2]⟩)
  have hunion : P (⋃ z ∈ N, Bad z) ≤ ENNReal.ofReal (1 / 4) := by
    have h3 : 3 ≤ p₀ ^ 2 * K / 4 := by
      have := (div_le_iff₀ (pow_pos hp₀ 2)).1 hKp
      linarith
    have h1 : (N.card : ℝ) * Real.exp (-(p₀ ^ 2 * K / 2))
        ≤ Real.exp (p₀ ^ 2 / 4 * K) * Real.exp (-(p₀ ^ 2 * K / 2)) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    have e2 : p₀ ^ 2 / 4 * K + -(p₀ ^ 2 * K / 2) = -(p₀ ^ 2 * K / 4) := by ring
    rw [e2] at h1
    have h2 := exp_neg_le_quarter h3
    calc P (⋃ z ∈ N, Bad z) ≤ ∑ z ∈ N, P (Bad z) := measure_biUnion_finset_le N _
      _ ≤ ∑ _z ∈ N, ENNReal.ofReal (Real.exp (-(p₀ ^ 2 * K / 2))) :=
        Finset.sum_le_sum fun z _ => hBadP z
      _ = ENNReal.ofReal (N.card * Real.exp (-(p₀ ^ 2 * K / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal (by linarith)
  -- Outside the three exceptional events, the count contradicts the total drop of the slope.
  have h4 : 2 * (K : ℝ) ^ (2 / 3 : ℝ) ≤ τ * (p₀ * K / 2) := by
    have htp : 0 < τ * p₀ := mul_pos hτ hp₀
    rw [Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ htp] at hKt
    linarith
  have hcover : (Set.univ : Set Ω) ⊆ (Sᶜ ∪ T) ∪ ⋃ z ∈ N, Bad z := by
    intro ω _
    by_cases hωS : ω ∈ S
    · by_cases hωT : ω ∈ T
      · exact Set.mem_union_left _ (Set.mem_union_right _ hωT)
      · refine Set.mem_union_right _ ?_
        rw [hTdef, Set.mem_ofPred_eq] at hωT
        have htail : bigger (F 0 (l * K) 0 0 ω, G 0 (l * K) 0 0 ω) ≤ (K : ℝ) ^ (2 / 3 : ℝ) :=
          not_lt.1 hωT
        obtain ⟨hmω, hpω, hbω⟩ := hSg ω hωS
        obtain ⟨p, p', hP, -⟩ := hpω 0 (l * K) hxy 0 0
        obtain ⟨z, hzN, hz⟩ := core (τ := τ) hl hη N hN hmω hP hbω htail
        refine Set.mem_iUnion₂.2 ⟨z, hzN, ?_⟩
        rw [hBad, Set.mem_ofPred_eq]
        by_contra hlt
        have hlt' := mul_lt_mul_of_pos_left (not_le.1 hlt) hτ
        linarith
    · exact Set.mem_union_left _ (Set.mem_union_left _ hωS)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ((Sᶜ ∪ T) ∪ ⋃ z ∈ N, Bad z) := measure_mono hcover
      _ ≤ P (Sᶜ ∪ T) + P (⋃ z ∈ N, Bad z) := measure_union_le _ _
      _ ≤ (P Sᶜ + P T) + P (⋃ z ∈ N, Bad z) := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (0 + ENNReal.ofReal (1 / 4)) + ENNReal.ofReal (1 / 4) :=
        add_le_add (add_le_add hS0.le hT) hunion
      _ = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by rw [zero_add]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.one_le_ofReal] at h1
  norm_num at h1

end ArwHyper.Paths
