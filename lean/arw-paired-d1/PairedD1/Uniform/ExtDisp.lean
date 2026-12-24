/-
The height `H_i = i - F(L(i))` of the extended interval has mean deviation at most `C √i` from
`p₀ i`, given the law of the exit counts `F` and their deviation from their mean.
-/
import PairedD1.Uniform.ExtCommon
import PairedD1.Uniform.Statements
import PairedD1.Avalanche.AvalancheBasics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory ArwStacks ArwPoint
open scoped Classical ENNReal

namespace ArwPaired

/-- The law of the phase of the bits of one site. -/
private noncomputable def phase1 : Measure Bool := (coin (1 / 2)).toMeasure

private instance : IsProbabilityMeasure phase1 := by unfold phase1; infer_instance

/-- The data of the site `0` and the stacks of the other sites. -/
private def split (n : ℕ) (ω : Env fun _ : Fin (n + 1) => Bool) :
    ((ℤ → Bool) × Bool) × Env fun _ : Fin n => Bool :=
  ((ω.1 0, ω.2 0 0), tailEnv n ω)

private lemma meas_split (n : ℕ) : Measurable (split n) := by
  have h1 : Measurable fun ω : Env fun _ : Fin (n + 1) => Bool => ω.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have h2 : Measurable fun ω : Env fun _ : Fin (n + 1) => Bool => ω.2 0 0 :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_snd)
  have h3 : Measurable (tailEnv n) :=
    (measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i.succ).comp measurable_snd)
  exact (h1.prodMk h2).prodMk h3

private lemma split_law (n : ℕ) :
    Measure.map (split n) ((ArwHyper.lineZ (n + 1)).law parityBits)
      = (ExtC.dirSite.prod phase1).prod ((ArwHyper.lineZ n).law parityBits) := by
  have hb : Measure.map (fun s : ℤ → Bool => s 0) ExtC.bitSite = phase1 := by
    unfold ExtC.bitSite phase1
    rw [Measure.map_map (measurable_pi_apply 0) ExtC.measurable_phase]
    have h : (fun s : ℤ → Bool => s 0) ∘ (fun (h : Bool) (k : ℤ) => xor h (decide (Odd k)))
        = id := by
      funext h
      simp
    rw [h, Measure.map_id]
  have hf : Measurable (Prod.map (id : (ℤ → Bool) → (ℤ → Bool)) fun s : ℤ → Bool => s 0) :=
    measurable_id.prodMap (measurable_pi_apply 0)
  have hsite : Measure.map (Prod.map id fun s : ℤ → Bool => s 0) ExtC.siteLaw
      = ExtC.dirSite.prod phase1 := by
    unfold ExtC.siteLaw
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply 0), Measure.map_id, hb]
  have h : split n = Prod.map (Prod.map id fun s : ℤ → Bool => s 0) id ∘ ExtC.split n := rfl
  rw [h, ← Measure.map_map (hf.prodMap measurable_id) (ExtC.measurable_split n),
    ExtC.map_split_law, ← Measure.map_prod_map _ _ hf measurable_id, hsite, Measure.map_id]

private lemma split_ext (n : ℕ) :
    Measure.map (split n) (extLaw n) = (ExtC.dirSite.prod phase1).prod (pileEnv n) := by
  set G := (ArwHyper.lineZ n).Gev with hGdef
  have hG : MeasurableSet G := (AllMeasurable_holds (ArwHyper.lineZ n)).2.1
  have ht : MeasurableSet (Set.univ ×ˢ G : Set (((ℤ → Bool) × Bool) × Env fun _ : Fin n => Bool)) :=
    MeasurableSet.univ.prod hG
  have hs : {ω : Env fun _ : Fin (n + 1) => Bool | tailEnv n ω ∈ G}
      = split n ⁻¹' (Set.univ ×ˢ G) := by
    ext ω
    simp [split]
  have hc : ∀ μ : Measure (Env fun _ : Fin (n + 1) => Bool),
      Measure.map (split n) (μ[|split n ⁻¹' (Set.univ ×ˢ G)])
        = (Measure.map (split n) μ)[|Set.univ ×ˢ G] := fun μ => by
    unfold ProbabilityTheory.cond
    rw [Measure.map_smul, Measure.restrict_map (meas_split n) ht,
      Measure.map_apply (meas_split n) ht]
    exact (meas_split n).aemeasurable
  unfold extLaw pileEnv Net.lawG
  rw [← hGdef, hs, hc, split_law]
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod, measure_univ, one_mul, Measure.prod_smul_right,
    ← Measure.prod_restrict, Measure.restrict_univ]

private lemma phase_ae (n : ℕ) :
    ∀ᵐ ω ∂extLaw n, ∀ k : ℤ, ω.2 0 k = xor (ω.2 0 0) (decide (Odd k)) := by
  have : IsProbabilityMeasure (parityBits (V := Fin (n + 1))) :=
    (BitLawsStationary_holds (Fin (n + 1))).2.prob
  have h := (cond_absolutelyContinuous (μ := (ArwHyper.lineZ (n + 1)).law parityBits)
    (s := {ω | tailEnv n ω ∈ (ArwHyper.lineZ n).Gev})).ae_le
    (Measure.quasiMeasurePreserving_snd.ae (AvBasics.ae_bits (n + 1)))
  filter_upwards [h] with ω hω k
  exact hω 0 k

/-- The number of reverse inputs read at the input `i` when the phase is `p`. -/
private def len (i : ℕ) (p : Bool) : ℤ :=
  (i : ℤ) + (if xor p (decide (Odd (-(i : ℤ)))) then 1 else 0) - (if p then 1 else 0)

private def ret (i : ℕ) (x : (ℤ → Bool) × Bool) : ℕ :=
  ((Finset.Ioc (-len i x.2) 0).filter fun k => x.1 k = true).card

private lemma len_bounds {i : ℕ} (hi : 1 ≤ i) (p : Bool) : 0 ≤ len i p ∧ len i p ≤ i + 1 := by
  unfold len
  constructor <;> split_ifs <;> omega

private lemma ret_le {i : ℕ} (hi : 1 ≤ i) (x : (ℤ → Bool) × Bool) : ret i x ≤ i + 1 := by
  refine (Finset.card_filter_le _ _).trans ?_
  have := len_bounds hi x.2
  rw [Int.card_Ioc]
  omega

private lemma retCount_eq {n i : ℕ} (hi : 1 ≤ i) (ω : Env fun _ : Fin (n + 1) => Bool)
    (hω : ∀ k : ℤ, ω.2 0 k = xor (ω.2 0 0) (decide (Odd k))) :
    retCount n ω i = ret i (ω.1 0, ω.2 0 0) := by
  have h0 : src (n + 1) (-(i : ℤ)) 0 = -(i : ℤ) := by simp [src]
  have hd : dL ω.2 (src (n + 1) (-(i : ℤ))) 0 = -len i (ω.2 0 0) := by
    change (src (n + 1) (-(i : ℤ)) 0 - if ω.2 0 (src (n + 1) (-(i : ℤ)) 0) then 1 else 0)
      - (0 - if ω.2 0 0 then 1 else 0) = _
    rw [h0, hω (-(i : ℤ))]
    unfold len
    ring
  have he : Finset.Ioc (0 : ℤ) (-len i (ω.2 0 0)) = ∅ :=
    Finset.Ioc_eq_empty (by have := (len_bounds hi (ω.2 0 0)).1; omega)
  unfold retCount count ret
  rw [hd, he, Finset.sum_empty, zero_sub, neg_neg]
  simp only [Set.mem_singleton_iff]
  rw [Finset.sum_boole, Int.toNat_natCast]

private lemma meas_ret (i : ℕ) : Measurable (ret i) := by
  refine measurable_from_prod_countable_left fun p => ?_
  simp only [ret, Finset.card_filter]
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable fun b : Bool => if b = true then (1 : ℕ) else 0).comp
      (measurable_pi_apply k)

/-- A sum of fair indicators deviates from half its length by at most half its square root. -/
private lemma fair_dev (s : Finset ℤ) :
    ∫ d, |((s.filter fun k => d k = true).card : ℝ) - s.card / 2| ∂ExtC.dirSite
      ≤ Real.sqrt s.card / 2 := by
  set f : Bool → ℝ := fun b => if b then 1 else 0 with hf
  set X : ℤ → (ℤ → Bool) → ℝ := fun k d => f (d k) with hX
  have hfm : Measurable f := measurable_of_countable f
  have hXm : ∀ k, Measurable (X k) := fun k => hfm.comp (measurable_pi_apply k)
  have hL : ∀ k, MemLp (X k) 2 ExtC.dirSite := fun k =>
    MemLp.of_bound (hXm k).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun d => by
      simp only [hX, hf]
      split_ifs <;> simp)
  have hind : iIndepFun X ExtC.dirSite := iIndepFun_infinitePi (fun _ => hfm)
  have hint : ∀ g : Bool → ℝ, ∀ k : ℤ, ∫ d, g (d k) ∂ExtC.dirSite = (g true + g false) / 2 := by
    intro g k
    have h1 := measurePreserving_eval_infinitePi (fun _ : ℤ => (coin (1 / 2)).toMeasure) k
    have h2 : ∫ d, g (d k) ∂ExtC.dirSite = ∫ b, g b ∂(coin (1 / 2)).toMeasure := by
      rw [← h1.map_eq, integral_map h1.measurable.aemeasurable
        (measurable_of_countable g).aestronglyMeasurable]
      rfl
    rw [h2, PMF.integral_eq_sum, Fintype.sum_bool, LineAux.coin_half, LineAux.coin_half,
      smul_eq_mul, smul_eq_mul]
    ring
  have hE : ∀ k, ∫ d, X k d ∂ExtC.dirSite = 1 / 2 := fun k => by
    rw [show (∫ d, X k d ∂ExtC.dirSite) = (f true + f false) / 2 from hint f k]
    simp [hf]
  have hV : ∀ k, variance (X k) ExtC.dirSite = 1 / 4 := fun k => by
    rw [variance_eq_sub (hL k), hE k]
    have h2 : ∫ d, (X k ^ 2) d ∂ExtC.dirSite = (f true ^ 2 + f false ^ 2) / 2 :=
      hint (fun b => f b ^ 2) k
    rw [h2]
    norm_num [hf]
  set S : (ℤ → Bool) → ℝ := ∑ k ∈ s, X k with hS
  have hSL : MemLp S 2 ExtC.dirSite := memLp_finsetSum' s fun k _ => hL k
  have hSv : variance S ExtC.dirSite = s.card / 4 := by
    rw [hS, IndepFun.variance_sum (fun k _ => hL k) fun a _ b _ hab => hind.indepFun hab,
      Finset.sum_congr rfl fun k _ => hV k, Finset.sum_const, nsmul_eq_mul]
    ring
  have hSE : ∫ d, S d ∂ExtC.dirSite = s.card / 2 := by
    simp only [hS, Finset.sum_apply]
    rw [integral_finsetSum s fun k _ => (hL k).integrable one_le_two,
      Finset.sum_congr rfl fun k _ => hE k, Finset.sum_const, nsmul_eq_mul]
    ring
  have hSS : ∀ d, ((s.filter fun k => d k = true).card : ℝ) = S d := fun d => by
    simp only [hS, hX, hf, Finset.sum_apply, Finset.sum_boole]
  set Y : (ℤ → Bool) → ℝ := fun d => |S d - s.card / 2| with hY
  have hYL : MemLp Y 2 ExtC.dirSite := (hSL.sub (memLp_const _)).norm
  have hY2 : ∫ d, (Y ^ 2) d ∂ExtC.dirSite = s.card / 4 := by
    rw [← hSv, variance_eq_integral hSL.aestronglyMeasurable.aemeasurable, hSE]
    simp only [hY, Pi.pow_apply, sq_abs]
  have h0 := variance_nonneg Y ExtC.dirSite
  rw [variance_eq_sub hYL, hY2] at h0
  simp only [hSS]
  refine (le_abs_self _).trans (Real.abs_le_sqrt (y := (s.card : ℝ) / 4) (by linarith)) |>.trans ?_
  rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

private lemma ret_dev {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun x => |(ret i x : ℝ) - i / 2|) (ExtC.dirSite.prod phase1) ∧
    ∫ x, |(ret i x : ℝ) - i / 2| ∂ExtC.dirSite.prod phase1 ≤ Real.sqrt (i + 1) / 2 + 1 / 2 := by
  have hm : Measurable fun x => |(ret i x : ℝ) - i / 2| :=
    (((measurable_of_countable fun m : ℕ => (m : ℝ)).comp (meas_ret i)).sub_const _).norm
  have hI : Integrable (fun x => |(ret i x : ℝ) - i / 2|) (ExtC.dirSite.prod phase1) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * i + 1)
      (Filter.Eventually.of_forall fun x => ?_)
    have h1 : (ret i x : ℝ) ≤ i + 1 := by exact_mod_cast ret_le hi x
    have h2 : (0 : ℝ) ≤ ret i x := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith
  refine ⟨hI, ?_⟩
  have hp : ∀ p : Bool, ∫ d, |(ret i (d, p) : ℝ) - i / 2| ∂ExtC.dirSite
      ≤ Real.sqrt (i + 1) / 2 + 1 / 2 := by
    intro p
    set s := Finset.Ioc (-len i p) 0 with hs
    have hb := len_bounds hi p
    have hc : (s.card : ℤ) = len i p := by
      rw [hs, Int.card_Ioc]
      omega
    have hcr : (s.card : ℝ) = (len i p : ℝ) := by exact_mod_cast hc
    have hcl : (s.card : ℝ) ≤ i + 1 := by
      have : (s.card : ℤ) ≤ i + 1 := hc ▸ hb.2
      exact_mod_cast this
    have hdiff : |(s.card : ℝ) / 2 - i / 2| ≤ 1 / 2 := by
      have h1 : (i : ℤ) - 1 ≤ len i p := by unfold len; split_ifs <;> omega
      have h2 : (i : ℝ) - 1 ≤ s.card := by rw [hcr]; exact_mod_cast h1
      rw [abs_le]
      constructor <;> linarith
    have hfi : Integrable (fun d => |((s.filter fun k => d k = true).card : ℝ) - s.card / 2|)
        ExtC.dirSite := by
      have hmd : Measurable fun d : ℤ → Bool => ((s.filter fun k => d k = true).card : ℝ) := by
        simp only [Finset.card_filter, Nat.cast_sum]
        exact Finset.measurable_sum _ fun k _ =>
          (measurable_of_countable fun b : Bool => ((if b = true then 1 else 0 : ℕ) : ℝ)).comp
            (measurable_pi_apply k)
      refine Integrable.of_bound (hmd.sub_const _).norm.aestronglyMeasurable (2 * s.card)
        (Filter.Eventually.of_forall fun d => ?_)
      have h1 : ((s.filter fun k => d k = true).card : ℝ) ≤ s.card := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 : (0 : ℝ) ≤ (s.filter fun k => d k = true).card := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith
    calc ∫ d, |(ret i (d, p) : ℝ) - i / 2| ∂ExtC.dirSite
        ≤ ∫ d, (|((s.filter fun k => d k = true).card : ℝ) - s.card / 2| + 1 / 2) ∂ExtC.dirSite := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun d => abs_nonneg _)
            (hfi.add (integrable_const _)) (Filter.Eventually.of_forall fun d => ?_)
          exact (abs_sub_le _ ((s.card : ℝ) / 2) _).trans (add_le_add le_rfl hdiff)
      _ = (∫ d, |((s.filter fun k => d k = true).card : ℝ) - s.card / 2| ∂ExtC.dirSite) + 1 / 2 := by
          rw [integral_add hfi (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ Real.sqrt (i + 1) / 2 + 1 / 2 := by
          refine add_le_add ((fair_dev s).trans ?_) le_rfl
          exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hcl) zero_le_two
  rw [integral_prod_symm _ hI]
  refine (integral_mono hI.integral_prod_right (integrable_const _) hp).trans ?_
  rw [integral_const, probReal_univ, one_smul]

theorem ExtDisp_holds : ExitCounts → ExitDisp → Extension → ExtDisp := by
  intro hEC hED hExt
  obtain ⟨C0, hC0, hED⟩ := hED
  refine ⟨2 * C0 + 2, by linarith, fun n i hn hi => ?_⟩
  obtain ⟨hprob, hmeas, -, -, -⟩ := hExt n hn
  have hsf : SFinite (pileEnv n) := by
    unfold pileEnv Net.lawG ProbabilityTheory.cond
    infer_instance
  have hpile : IsProbabilityMeasure (pileEnv n) := by
    have h : IsProbabilityMeasure (Measure.map (split n) (extLaw n)) := inferInstance
    rw [split_ext] at h
    have h1 := h.measure_univ
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at h1
    exact ⟨h1⟩
  set h : ℝ := (n : ℝ) / (n + 1) with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]
    linarith
  have hp0 : p0 n = 1 - h / 2 := by
    rw [hh, p0]
    field_simp
    ring
  -- the deviation of the exit count at a fixed input
  have hG : ∀ k : ℕ, Integrable (fun y => |(F n y k : ℝ) - h * k|) (pileEnv n) ∧
      ∫ y, |(F n y k : ℝ) - h * k| ∂pileEnv n ≤ C0 * Real.sqrt k := by
    intro k
    obtain ⟨hmF, hme, hmap, hint, -⟩ := (hEC n hn).2 k
    refine ⟨(hint.sub (integrable_const _)).norm, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hz : (fun y => |(F n y (0 : ℕ) : ℝ) - h * (0 : ℕ)|) =ᵐ[pileEnv n] 0 := by
        filter_upwards [(hEC n hn).1] with y hy
        simp [hy.1]
      rw [integral_congr_ae hz]
      simp
    · have hg : AEStronglyMeasurable (fun z : ℤ => |(z : ℝ) - h * k|)
          (Measure.map (fun y => F n y k) (pileEnv n)) :=
        (measurable_of_countable _).aestronglyMeasurable
      have e1 := integral_map hmF.aemeasurable hg
      rw [hmap] at e1 hg
      rw [← e1, integral_map hme.aemeasurable hg]
      exact (hED n k hn hk).2
  set μ := (ExtC.dirSite.prod phase1).prod (pileEnv n) with hμ
  set f : ((ℤ → Bool) × Bool) × (Env fun _ : Fin n => Bool) → ℝ :=
    fun z => |(F n z.2 (ret i z.1) : ℝ) - h * ret i z.1| with hf
  have hfm : Measurable f := by
    have hΦ : Measurable fun q : (Env fun _ : Fin n => Bool) × ℕ =>
        |(F n q.1 q.2 : ℝ) - h * q.2| :=
      measurable_from_prod_countable_left fun k => by
        have hk : Measurable fun y => (F n y k : ℝ) :=
          (measurable_of_countable fun z : ℤ => (z : ℝ)).comp ((hEC n hn).2 k).1
        exact ((hk.sub_const (h * (k : ℝ))).norm :)
    exact (hΦ.comp (measurable_snd.prodMk ((meas_ret i).comp measurable_fst)) :)
  set g : ℕ → ℝ := fun k => ∫ y, |(F n y k : ℝ) - h * k| ∂pileEnv n with hg
  have hgb : ∀ x, g (ret i x) ≤ C0 * Real.sqrt (i + 1) := fun x => by
    refine (hG _).2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC0.le)
    exact_mod_cast ret_le hi x
  have hgI : Integrable (fun x => g (ret i x)) (ExtC.dirSite.prod phase1) :=
    Integrable.of_bound ((measurable_of_countable g).comp (meas_ret i)).aestronglyMeasurable
      (C0 * Real.sqrt (i + 1)) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (integral_nonneg fun y => abs_nonneg _)]
        exact hgb x)
  have hfI : Integrable f μ := by
    refine (integrable_prod_iff hfm.aestronglyMeasurable).2
      ⟨Filter.Eventually.of_forall fun x => (hG (ret i x)).1, ?_⟩
    simp only [hf, Real.norm_eq_abs, abs_abs]
    exact hgI
  have hfint : ∫ z, f z ∂μ ≤ C0 * Real.sqrt (i + 1) := by
    rw [integral_prod f hfI]
    refine (integral_mono hgI (integrable_const _) hgb).trans ?_
    rw [integral_const, probReal_univ, one_smul]
  obtain ⟨hrI, hrint⟩ := ret_dev hi
  have hrI' : Integrable (fun z => |(ret i z.1 : ℝ) - i / 2|) μ := hrI.comp_fst (pileEnv n)
  have hrint' : ∫ z, |(ret i z.1 : ℝ) - i / 2| ∂μ ≤ Real.sqrt (i + 1) / 2 + 1 / 2 := by
    rw [integral_prod _ hrI']
    simpa only [integral_const, probReal_univ, one_smul] using hrint
  set G : ((ℤ → Bool) × Bool) × (Env fun _ : Fin n => Bool) → ℝ :=
    fun z => f z + |(ret i z.1 : ℝ) - i / 2| with hGdef
  have hGI : Integrable G μ := hfI.add hrI'
  have hmapG : Integrable G (Measure.map (split n) (extLaw n)) := by
    rw [split_ext]
    exact hGI
  have hGc : Integrable (fun ω => G (split n ω)) (extLaw n) :=
    (integrable_map_measure hmapG.aestronglyMeasurable (meas_split n).aemeasurable).1 hmapG
  have hGint : ∫ ω, G (split n ω) ∂extLaw n = ∫ z, G z ∂μ := by
    rw [← integral_map (meas_split n).aemeasurable hmapG.aestronglyMeasurable, split_ext]
  have hae : ∀ᵐ ω ∂extLaw n, |(hgt n ω i : ℝ) - p0 n * i| ≤ G (split n ω) := by
    filter_upwards [phase_ae n] with ω hω
    have hr := retCount_eq hi ω hω
    have e : (hgt n ω i : ℝ) - p0 n * i
        = -((F n (tailEnv n ω) (ret i (ω.1 0, ω.2 0 0)) : ℝ) - h * ret i (ω.1 0, ω.2 0 0))
          + -(h * ((ret i (ω.1 0, ω.2 0 0) : ℝ) - i / 2)) := by
      rw [hgt, hr, hp0]
      push_cast
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg h0]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hm : Measurable fun ω => (hgt n ω i : ℝ) :=
    (measurable_of_countable fun z : ℤ => (z : ℝ)).comp (hmeas i)
  have hdI : Integrable (fun ω => (hgt n ω i : ℝ) - p0 n * i) (extLaw n) :=
    hGc.mono' (hm.sub_const _).aestronglyMeasurable hae
  refine ⟨?_, ?_⟩
  · refine (hdI.add (integrable_const (p0 n * i))).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  · have hsum : ∫ z, G z ∂μ ≤ C0 * Real.sqrt (i + 1) + (Real.sqrt (i + 1) / 2 + 1 / 2) := by
      rw [integral_add hfI hrI']
      exact add_le_add hfint hrint'
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hs1 : 1 ≤ Real.sqrt i := by simpa using Real.sqrt_le_sqrt hi'
    have hs2 : Real.sqrt (i + 1) ≤ 2 * Real.sqrt i := by
      have : Real.sqrt (i + 1) ≤ Real.sqrt (2 ^ 2 * i) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq zero_le_two] at this
    have hs3 : C0 * Real.sqrt (i + 1) ≤ C0 * (2 * Real.sqrt i) :=
      mul_le_mul_of_nonneg_left hs2 hC0.le
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) hGc
      hae).trans ?_
    rw [hGint]
    linarith

end ArwPaired
