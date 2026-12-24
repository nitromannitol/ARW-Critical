/-
Line 940: the pairs of an outcome and a level at which the first
crossing is exceptional form a null measurable set.

The four functions of the cut are left continuous, so each is read off its values at the
rationals. In these values the exceptional set is measurable: both crossings are countable
infima and suprema, and continuity of a nonincreasing function at a point is a countable
condition.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

namespace L10b0Aux

/-- The values at the rationals of the four functions `(g, p, q, h)`. -/
abbrev Data : Type := (ℚ → ℝ) × (ℚ → ℝ) × (ℚ → ℝ) × (ℚ → ℝ)

/-- A function read off its values at the rationals, from the left. -/
noncomputable def lft (f : ℚ → ℝ) (t : ℝ) : ℝ := limsup (fun n => f (dyadBelow n t)) atTop

/-- The first rational level passage above `u`. -/
noncomputable def strictAt (z : Data) (u : ℝ) : EReal :=
  ⨅ (s : ℚ) (_ : u < z.2.1 s + z.2.2.1 s), (((s : ℝ)) : EReal)

/-- The first crossing of `u`, as the limit from below of the strict ones. -/
noncomputable def weakAt (z : Data) (u : ℝ) : EReal :=
  ⨆ (v : ℚ) (_ : (v : ℝ) < u), strictAt z v

/-- Continuity of a nonincreasing left continuous function, in countably many conditions. -/
def ContAt (f : ℚ → ℝ) (t : ℝ) : Prop :=
  ∀ n : ℕ, ∃ s : ℚ, t < s ∧ lft f t - f s < 1 / (n + 1)

/-- The exceptional set in terms of the rational values. -/
def Phi : Set (Data × ℝ) :=
  {p | strictAt p.1 p.2 ≠ weakAt p.1 p.2 ∨ ¬ ContAt p.1.1 (weakAt p.1 p.2).toReal ∨
    ¬ ContAt p.1.2.2.2 (weakAt p.1 p.2).toReal}

lemma measurable_lft : Measurable fun p : (ℚ → ℝ) × ℝ => lft p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h1 : Measurable fun w : (ℚ → ℝ) × ℤ => w.1 (((w.2 - 1 : ℤ) : ℚ) / 2 ^ n) :=
    measurable_from_prod_countable_left fun k =>
      measurable_pi_apply (X := fun _ : ℚ => ℝ) (((k - 1 : ℤ) : ℚ) / 2 ^ n)
  have h2 : Measurable fun p : (ℚ → ℝ) × ℝ => (p.1, ⌈p.2 * 2 ^ n⌉) :=
    measurable_fst.prodMk (measurable_snd.mul_const _).ceil
  exact h1.comp h2

lemma measurable_strictAt : Measurable fun p : Data × ℝ => strictAt p.1 p.2 := by
  refine Measurable.iInf fun s => ?_
  simp only [iInf_eq_if]
  refine Measurable.ite (measurableSet_lt measurable_snd ?_) measurable_const measurable_const
  exact ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
    ((measurable_pi_apply s).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))

lemma measurable_weakAt : Measurable fun p : Data × ℝ => weakAt p.1 p.2 := by
  refine Measurable.iSup fun v => ?_
  simp only [iSup_eq_if]
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact measurable_strictAt.comp (measurable_fst.prodMk measurable_const)

lemma measurableSet_contAt {α : Type*} [MeasurableSpace α] {f : α → ℚ → ℝ} {t : α → ℝ}
    (hf : Measurable f) (ht : Measurable t) : MeasurableSet {x | ContAt (f x) (t x)} := by
  have e : {x | ContAt (f x) (t x)} = ⋂ n : ℕ, ⋃ s : ℚ,
      {x | t x < s} ∩ {x | lft (f x) (t x) - f x s < 1 / (n + 1)} := by
    ext x
    simp [ContAt]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => ?_
  refine (measurableSet_lt ht measurable_const).inter (measurableSet_lt ?_ measurable_const)
  exact (measurable_lft.comp (hf.prodMk ht)).sub ((measurable_pi_apply s).comp hf)

lemma measurableSet_Phi : MeasurableSet Phi := by
  have hr : Measurable fun p : Data × ℝ => (weakAt p.1 p.2).toReal :=
    measurable_weakAt.ereal_toReal
  refine MeasurableSet.union ?_ (MeasurableSet.union ?_ ?_)
  · exact (measurableSet_eq_fun measurable_strictAt measurable_weakAt).compl
  · exact (measurableSet_contAt (measurable_fst.comp measurable_fst) hr).compl
  · exact (measurableSet_contAt
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))) hr).compl

/-- What holds for the four functions at almost every outcome. -/
structure Regular (g p q h : ℝ → ℝ) : Prop where
  lg : ∀ t, Tendsto g (𝓝[<] t) (𝓝 (g t))
  lp : ∀ t, Tendsto p (𝓝[<] t) (𝓝 (p t))
  lq : ∀ t, Tendsto q (𝓝[<] t) (𝓝 (q t))
  lh : ∀ t, Tendsto h (𝓝[<] t) (𝓝 (h t))
  ag : Antitone g
  ah : Antitone h
  usc : UpperSemicontinuous fun s => p s + q s
  small : ∀ M ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s s' : ℝ, |s| ≤ M → |s'| ≤ M → s ≤ s' →
    s' - s ≤ δ → (p s' + q s') - (p s + q s) ≤ ε
  bot : Tendsto (fun s => p s + q s) atBot atBot
  top : Tendsto (fun s => p s + q s) atTop atTop

/-- The exceptional event at the level `u`, as in `excLevels`. -/
def Exc (g p q h : ℝ → ℝ) (u : ℝ) : Prop :=
  sInf {s | u < p s + q s} ≠ sInf {s | u ≤ p s + q s} ∨
    ¬ ContinuousAt g (sInf {s | u ≤ p s + q s}) ∨ ¬ ContinuousAt h (sInf {s | u ≤ p s + q s})

/-- The restriction of the four functions to the rationals. -/
def data (g p q h : ℝ → ℝ) : Data :=
  (fun s => g s, fun s => p s, fun s => q s, fun s => h s)

lemma tendsto_dyadBelow (t : ℝ) :
    Tendsto (fun n => ((dyadBelow n t : ℚ) : ℝ)) atTop (𝓝[<] t) := by
  have key : ∀ n : ℕ, t - (1 / 2) ^ n ≤ ((dyadBelow n t : ℚ) : ℝ) ∧
      ((dyadBelow n t : ℚ) : ℝ) < t := by
    intro n
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have e : ((dyadBelow n t : ℚ) : ℝ) = ((⌈t * 2 ^ n⌉ : ℝ) - 1) / 2 ^ n := by
      simp [dyadBelow]
    have h3 := Int.le_ceil (t * 2 ^ n)
    have h4 := Int.ceil_lt_add_one (t * 2 ^ n)
    have h5 : (t - (1 / 2) ^ n) * 2 ^ n = t * 2 ^ n - 1 := by
      rw [sub_mul, ← mul_pow]
      norm_num
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ h2, h5]
      linarith
    · rw [div_lt_iff₀ h2]
      linarith
  have h0 : Tendsto (fun n : ℕ => t - (1 / 2) ^ n) atTop (𝓝 t) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_sub t
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (key n).2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => (key n).1)
    fun n => (key n).2.le

lemma lft_eq {f : ℝ → ℝ} (hf : ∀ t, Tendsto f (𝓝[<] t) (𝓝 (f t))) (t : ℝ) :
    lft (fun s => f s) t = f t :=
  ((hf t).comp (tendsto_dyadBelow t)).limsup_eq

lemma contAt_iff {f : ℝ → ℝ} (hf : ∀ t, Tendsto f (𝓝[<] t) (𝓝 (f t))) (ha : Antitone f)
    (t : ℝ) : ContAt (fun s => f s) t ↔ ContinuousAt f t := by
  unfold ContAt
  rw [lft_eq hf]
  constructor
  · intro H
    refine continuousAt_iff_continuous_left'_right'.2 ⟨hf t, ?_⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hts, hs⟩ := H n
    filter_upwards [Ioo_mem_nhdsGT hts] with x hx
    have h1 : f x ≤ f t := ha hx.1.le
    have h2 : f s ≤ f x := ha hx.2.le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · intro H n
    have h1 : ∀ᶠ x in 𝓝[>] t, f t - f x < 1 / (n + 1) := by
      have h2 : Tendsto (fun x => f t - f x) (𝓝[>] t) (𝓝 (f t - f t)) :=
        (H.tendsto.mono_left nhdsWithin_le_nhds).const_sub _
      rw [sub_self] at h2
      exact h2.eventually_lt_const (by positivity)
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show t < b from hb)
    exact ⟨s, hs1, hsub ⟨hs1, hs2⟩⟩

section Crossings

variable {g p q h : ℝ → ℝ} (R : Regular g p q h)
include R

lemma nonempty_strict (u : ℝ) : {s | u < p s + q s}.Nonempty :=
  (R.top.eventually_gt_atTop u).exists

lemma nonempty_weak (u : ℝ) : {s | u ≤ p s + q s}.Nonempty :=
  (R.top.eventually_ge_atTop u).exists

lemma bdd_weak (u : ℝ) : BddBelow {s | u ≤ p s + q s} := by
  obtain ⟨M, hM⟩ := eventually_atBot.1 (R.bot.eventually_lt_atBot u)
  exact ⟨M, fun s hs => le_of_not_ge fun h' => absurd (hM s h') (not_lt.2 hs)⟩

lemma bdd_strict (u : ℝ) : BddBelow {s | u < p s + q s} :=
  (bdd_weak R u).mono fun _ hs => le_of_lt (α := ℝ) hs

lemma strictAt_eq (u : ℝ) :
    strictAt (data g p q h) u = ((sInf {s | u < p s + q s} : ℝ) : EReal) := by
  refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_iInf₂ fun s hs => ?_)
  · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (nonempty_strict R u) (EReal.coe_lt_coe_iff.1 h1)
    have hev : ∀ᶠ x in 𝓝[<] s, u < p x + q x :=
      ((R.lp s).add (R.lq s)).eventually_const_lt hs
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show l < s from hl)
    have h3 : strictAt (data g p q h) u ≤ ((v : ℝ) : EReal) :=
      iInf₂_le v (hsub ⟨hv1, hv2⟩)
    exact absurd (h2.trans_le h3) (not_lt.2 (EReal.coe_le_coe_iff.2 (hv2.trans hst).le))
  · exact EReal.coe_le_coe_iff.2 (csInf_le (bdd_strict R u) hs)

lemma weakAt_eq (u : ℝ) :
    weakAt (data g p q h) u = ((sInf {s | u ≤ p s + q s} : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun v hv => ?_) (le_of_not_gt fun hlt => ?_)
  · rw [strictAt_eq R]
    exact EReal.coe_le_coe_iff.2 (csInf_le_csInf (bdd_strict R _) (nonempty_weak R u)
      fun s hs => lt_of_lt_of_le hv hs)
  · obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have htρ := EReal.coe_lt_coe_iff.1 h2
    have hbelow : ∀ s ≤ t, p s + q s < u := fun s hs => lt_of_not_ge fun h' =>
      absurd (csInf_le (bdd_weak R u) h') (not_le.2 (lt_of_le_of_lt hs htρ))
    obtain ⟨M, hM⟩ := eventually_atBot.1 (R.bot.eventually_lt_atBot (u - 1))
    obtain ⟨m, hm, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
      (s := Set.Icc (min M t) t) (f := fun s => p s + q s)
      (Set.nonempty_Icc.2 (min_le_right _ _)) isCompact_Icc (R.usc.upperSemicontinuousOn _)
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn
      (show max (p m + q m) (u - 1) < u from max_lt (hbelow m hm.2) (by linarith))
    have h3 : t ≤ sInf {s | (v : ℝ) < p s + q s} := by
      refine le_csInf (nonempty_strict R _) fun s hs => le_of_not_gt fun hst => ?_
      have hs' : (v : ℝ) < p s + q s := hs
      rcases le_or_gt (min M t) s with hc | hc
      · have h4 : p s + q s ≤ p m + q m := hmax ⟨hc, hst.le⟩
        exact absurd hs' (not_lt.2 (h4.trans ((le_max_left _ _).trans hv1.le)))
      · have h4 := hM s (le_of_lt (lt_of_lt_of_le hc (min_le_left _ _)))
        exact absurd hs' (not_lt.2 (h4.le.trans ((le_max_right _ _).trans hv1.le)))
    have h5 : (t : EReal) ≤ weakAt (data g p q h) u := by
      refine le_trans ?_ (le_iSup₂ v hv2)
      rw [strictAt_eq R]
      exact EReal.coe_le_coe_iff.2 h3
    exact absurd (lt_of_le_of_lt h5 h1) (lt_irrefl _)

lemma exc_iff (u : ℝ) : Exc g p q h u ↔ (data g p q h, u) ∈ Phi := by
  have hg : ∀ t, ContAt (data g p q h).1 t ↔ ContinuousAt g t := contAt_iff R.lg R.ag
  have hh : ∀ t, ContAt (data g p q h).2.2.2 t ↔ ContinuousAt h t := contAt_iff R.lh R.ah
  simp only [Exc, Phi, Set.mem_ofPred_eq, strictAt_eq R, weakAt_eq R, EReal.toReal_coe, hg, hh,
    ne_eq, EReal.coe_eq_coe_iff]

end Crossings

section Paths

variable {lam : Model} {S : Scales} {φ : ℕ → ℕ} (r : Rep lam S φ) (x w y : ℚ) (a c : ℝ)

/-- The values at the rationals of the four functions of the cut. -/
noncomputable def pathData (ω : r.Ω) : Data :=
  data (fun s => limF r x w a s ω) (fun s => limG r x w a s ω) (fun s => limF r w y s c ω)
    (fun s => limG r w y s c ω)

lemma measurable_ext2 {α : Type*} [MeasurableSpace α] {f : α → ℚ → ℚ → ℝ}
    (hf : ∀ a c, Measurable fun x => f x a c) (a c : ℝ) :
    Measurable fun x => ext2 (f x) a c :=
  Measurable.limsup fun _ => hf _ _

lemma measurable_limF (u v : ℚ) (b d : ℝ) : Measurable fun ω => limF r u v b d ω :=
  measurable_ext2 (fun _ _ => (measurable_pi_apply _).comp r.meas) b d

lemma measurable_limG (u v : ℚ) (b d : ℝ) : Measurable fun ω => limG r u v b d ω :=
  measurable_ext2 (fun _ _ => (measurable_pi_apply _).comp r.meas) b d

lemma measurable_pathData : Measurable (pathData r x w y a c) :=
  (Measurable.of_eval fun _ => measurable_limF r _ _ _ _).prodMk
    ((Measurable.of_eval fun _ => measurable_limG r _ _ _ _).prodMk
      ((Measurable.of_eval fun _ => measurable_limF r _ _ _ _).prodMk
        (Measurable.of_eval fun _ => measurable_limG r _ _ _ _)))

end Paths

lemma ae_regular (𝓜 : Set Model) (ext : ExtStmt) (rises : RisesStmt 𝓜) (box : BoxTailStmt 𝓜) (tails : TailsStmt 𝓜)
    {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (r : Rep lam S φ) (x w y : ℚ) (hxw : x < w) (hwy : w < y) (a c : ℝ) :
    ∀ᵐ ω ∂r.P, Regular (fun s => limF r x w a s ω) (fun s => limG r x w a s ω)
      (fun s => limF r w y s c ω) (fun s => limG r w y s c ω) := by
  have htail := tails lam b B κ q S hS φ hφ r (box lam b B κ q S hS φ hφ r) x w y hxw hwy a c
  filter_upwards [htail, rises.1 lam b B κ q S hS φ hφ r x w hxw,
    rises.1 lam b B κ q S hS φ hφ r w y hwy] with ω ht h1 h2
  obtain ⟨s1F, s1G, a1F, -, -⟩ := h1
  obtain ⟨s2F, s2G, -, a2G, -⟩ := h2
  obtain ⟨-, -, -, -, l1F, -, m1F, -⟩ := ext (fun a c => r.Y ω (vc x w a c false)) s1F
  obtain ⟨-, -, u1G, i1G, l1G, -, -, -⟩ := ext (fun a c => r.Y ω (vc x w a c true)) s1G
  obtain ⟨-, -, u2F, i2F, -, l2F, -, -⟩ := ext (fun a c => r.Y ω (vc w y a c false)) s2F
  obtain ⟨-, -, -, -, -, l2G, -, m2G⟩ := ext (fun a c => r.Y ω (vc w y a c true)) s2G
  refine ⟨fun t => l1F a t, fun t => l1G a t, fun t => l2F t c, fun t => l2G t c,
    m1F a1F a, m2G a2G c, ?_, ?_, ht.1, ht.2⟩
  · have h1 := u1G.comp (Continuous.prodMk_right a)
    have h2 := u2F.comp (Continuous.prodMk_left c)
    exact h1.add h2
  · intro M ε hε
    obtain ⟨d1, hd1, H1⟩ := i1G (max M |a|) (ε / 2) (by positivity)
    obtain ⟨d2, hd2, H2⟩ := i2F (max M |c|) (ε / 2) (by positivity)
    refine ⟨min d1 d2, lt_min hd1 hd2, fun s s' hs hs' hss hd => ?_⟩
    have e1 := H1 (a, s) (a, s') (le_max_right _ _) (hs.trans (le_max_left _ _))
      (le_max_right _ _) (hs'.trans (le_max_left _ _)) ⟨le_rfl, hss⟩
      (by simpa using hd1.le) (hd.trans (min_le_left _ _))
    have e2 := H2 (s, c) (s', c) (hs.trans (le_max_left _ _)) (le_max_right _ _)
      (hs'.trans (le_max_left _ _)) (le_max_right _ _) ⟨hss, le_rfl⟩
      (hd.trans (min_le_right _ _)) (by simpa using hd2.le)
    simp only [limF, limG]
    linarith

end L10b0Aux

open L10b0Aux in
/-- The exceptional pairs of an outcome and a level form a null measurable set. -/
theorem L10b0_holds (𝓜 : Set Model) : L10b0 𝓜 := by
  intro ext rises box tails lam b B κ q S hS φ hφ r x w y hxw hwy a c
  have hm : Measurable fun z : r.Ω × ℝ => (pathData r x w y a c z.1, z.2) :=
    ((measurable_pathData r x w y a c).comp measurable_fst).prodMk measurable_snd
  refine (hm measurableSet_Phi).nullMeasurableSet.congr ?_
  have hreg := ae_regular 𝓜 ext rises box tails hS hφ r x w y hxw hwy a c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hreg] with z hz
  exact propext (exc_iff hz z.2).symm

end ArwHyper
