/-
Activated random walk in dimension one: what the two claims on the copies on separated ranges
(lines 1746 to 1767) share. The one-cut formula of a joined map at all real left inputs at once,
the distance of the cut from the right input, the first crossing computed with a copy, the
rational suprema of `H + J`, and a measurable version of the window measure.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Statements
import PairedD1.Variance.GoodEvent

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### The cut at all real left inputs -/

/-- From the cut rule at rational left inputs to all real ones, at one rational right input. -/
theorem Lib_Agree_cut_det {p b g : MapData} {z : ℚ}
    (hpusc : UpperSemicontinuous fun q : ℝ × ℝ => (p.ev q.1 q.2).2)
    (hpfb : ∀ a c : ℝ, Tendsto (fun q : ℝ × ℝ => p.ev q.1 q.2)
      (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 (p.ev a c)))
    (hpopp : ∀ c : ℝ, Antitone fun a => (p.ev a c).2)
    (hbusc : UpperSemicontinuous fun q : ℝ × ℝ => (b.ev q.1 q.2).1)
    (hbline : ∀ a : ℝ, Tendsto (fun a' => b.ev a' z) (𝓝[<] a) (𝓝 (b.ev a z)))
    (hgline : ∀ a : ℝ, Tendsto (fun a' => g.ev a' z) (𝓝[<] a) (𝓝 (g.ev a z)))
    (hcut : ∀ a : ℚ, ∃ r : ℝ, IsGLB {s : ℝ | 0 ≤ (p.ev a s).2 + (b.ev s z).1} r ∧
      (p.ev a r).2 + (b.ev r z).1 = 0 ∧ (g.ev a z).2 = (b.ev r z).2)
    (a : ℝ) : ∃ r : ℝ, IsLeast {s : ℝ | 0 ≤ (p.ev a s).2 + (b.ev s z).1} r ∧
      (p.ev a r).2 + (b.ev r z).1 = 0 ∧ (g.ev a z).2 = (b.ev r z).2 := by
  obtain ⟨u, hu, hua, hut⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto
    (fun x y h => by exact_mod_cast h) a
  obtain ⟨a2, ha2⟩ := exists_rat_gt a
  choose r hglb h0 hg using fun n => hcut (u n)
  obtain ⟨r2, _, h02, _⟩ := hcut a2
  set S : ℝ → Set ℝ := fun x => {s : ℝ | 0 ≤ (p.ev x s).2 + (b.ev s z).1} with hS
  have hSanti : ∀ x y : ℝ, x ≤ y → S y ⊆ S x := by
    intro x y hxy s hs
    have h := hpopp s hxy
    simp only [hS, Set.mem_ofPred_eq] at hs h ⊢
    linarith
  have hmono : Monotone r := by
    intro n m hnm
    refine (hglb m).2 fun s hs => (hglb n).1 ?_
    exact hSanti _ _ (by exact_mod_cast hu.monotone hnm) hs
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨r2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hglb n).1 (hSanti _ _ ((hua n).le.trans ha2.le)
      (show r2 ∈ S a2 from le_of_eq h02.symm))
  set R : ℝ := ⨆ n, r n with hR
  have hrt : Tendsto r atTop (𝓝 R) := tendsto_atTop_ciSup hmono hbdd
  have hrR : ∀ n, r n ≤ R := fun n => le_ciSup hbdd n
  have hmem : 0 ≤ (p.ev a R).2 + (b.ev R z).1 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : Tendsto (fun n => ((u n : ℝ), r n)) atTop (𝓝 (a, R)) := hut.prodMk_nhds hrt
    have h2 : Tendsto (fun n => (r n, (z : ℝ))) atTop (𝓝 (R, (z : ℝ))) :=
      hrt.prodMk_nhds tendsto_const_nhds
    have e1 := h1.eventually (hpusc (a, R) ((p.ev a R).2 + ε / 2) (by linarith))
    have e2 := h2.eventually (hbusc (R, (z : ℝ)) ((b.ev R z).1 + ε / 2) (by linarith))
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    have := h0 n
    linarith
  have hleast : IsLeast (S a) R := by
    refine ⟨hmem, fun s hs => ciSup_le fun n => (hglb n).1 ?_⟩
    exact hSanti _ _ (hua n).le hs
  have hsum : (p.ev a R).2 + (b.ev R z).1 = 0 := by
    refine le_antisymm ?_ hmem
    set s : ℕ → ℝ := fun n => r n - 1 / ((n : ℝ) + 1) with hs
    have hsr : ∀ n, s n < r n := fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [hs]
      linarith
    have hsR : ∀ n, s n < R := fun n => (hsr n).trans_le (hrR n)
    have hst : Tendsto s atTop (𝓝 R) := by
      have := hrt.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [sub_zero] at this
    have hneg : ∀ n, (p.ev (u n) (s n)).2 + (b.ev (s n) z).1 ≤ 0 := by
      intro n
      by_contra hc
      have : r n ≤ s n := (hglb n).1 (show s n ∈ S (u n) from (not_le.1 hc).le)
      exact absurd this (not_le.2 (hsr n))
    have h1 : Tendsto (fun n => ((u n : ℝ), s n)) atTop (𝓝[Set.Iio a ×ˢ Set.Iio R] (a, R)) :=
      tendsto_nhdsWithin_iff.2 ⟨hut.prodMk_nhds hst,
        Eventually.of_forall fun n => ⟨hua n, hsR n⟩⟩
    have h2 : Tendsto s atTop (𝓝[<] R) :=
      tendsto_nhdsWithin_iff.2 ⟨hst, Eventually.of_forall hsR⟩
    have h3 := ((hpfb a R).comp h1).snd_nhds.add ((hbline R).comp h2).fst_nhds
    exact le_of_tendsto' h3 hneg
  refine ⟨R, hleast, hsum, ?_⟩
  have h1 : Tendsto (fun n => (u n : ℝ)) atTop (𝓝[<] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall hua⟩
  have h2 : Tendsto r atTop (𝓝[≤] R) :=
    tendsto_nhdsWithin_iff.2 ⟨hrt, Eventually.of_forall hrR⟩
  have h3 : ContinuousWithinAt (fun x => b.ev x z) (Set.Iic R) R :=
    continuousWithinAt_Iio_iff_Iic.1 (hbline R)
  have h4 := ((hgline a).comp h1).snd_nhds
  have h5 := (h3.tendsto.comp h2).snd_nhds
  refine tendsto_nhds_unique h4 (h5.congr fun n => ?_)
  exact (hg n).symm

/-- The facts on a joined map that the two claims use, at one pair of maps. -/
structure Lib_Agree_Glued (p b : MapData) : Prop where
  usc : UpperSemicontinuous fun q : ℝ × ℝ => ((glue p b).ev q.1 q.2).2
  fromBelow : ∀ a c : ℝ, Tendsto (fun q : ℝ × ℝ => (glue p b).ev q.1 q.2)
    (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) (𝓝 ((glue p b).ev a c))
  opposite : ∀ c : ℝ, Antitone fun a => ((glue p b).ev a c).2
  cut : ∀ (a : ℝ) (z : ℚ), ∃ r : ℝ, IsLeast {s : ℝ | 0 ≤ (p.ev a s).2 + (b.ev s z).1} r ∧
    (p.ev a r).2 + (b.ev r z).1 = 0 ∧ ((glue p b).ev a z).2 = (b.ev r z).2

/-- They hold for almost every pair of independent maps. -/
theorem Lib_Agree_cut (hGM : GlueMeasurableStmt) {μ : ℚ → Measure MapData} (hμ : Laws μ)
    {t m : ℚ} (ht : 0 < t) (hm : 0 < m) :
    ∀ᵐ x ∂(μ t).prod (μ m), Lib_Agree_Glued x.1 x.2 := by
  have := hμ.prob t ht
  have := hμ.prob m hm
  have htm : 0 < t + m := add_pos ht hm
  have hgm : AEMeasurable (fun x : MapData × MapData => glue x.1 x.2) ((μ t).prod (μ m)) :=
    (show Measurable fun x : MapData × MapData => glue x.1 x.2 from hGM).aemeasurable
  have hg : ∀ P : MapData → Prop, (∀ᵐ d ∂μ (t + m), P d) →
      ∀ᵐ x ∂(μ t).prod (μ m), P (glue x.1 x.2) := by
    intro P h
    rw [hμ.glued t m ht hm] at h
    exact ae_of_ae_map hgm h
  have hp : ∀ P : MapData → Prop, (∀ᵐ d ∂μ t, P d) → ∀ᵐ x ∂(μ t).prod (μ m), P x.1 :=
    fun P h => Measure.quasiMeasurePreserving_fst.ae h
  have hb : ∀ P : MapData → Prop, (∀ᵐ d ∂μ m, P d) → ∀ᵐ x ∂(μ t).prod (μ m), P x.2 :=
    fun P h => Measure.quasiMeasurePreserving_snd.ae h
  have hbl : ∀ᵐ x ∂(μ t).prod (μ m), ∀ z : ℚ, ∀ a : ℝ,
      Tendsto (fun a' => x.2.ev a' z) (𝓝[<] a) (𝓝 (x.2.ev a z)) :=
    ae_all_iff.2 fun z => hb _ (hμ.lineRight m hm z)
  have hgl : ∀ᵐ x ∂(μ t).prod (μ m), ∀ z : ℚ, ∀ a : ℝ,
      Tendsto (fun a' => (glue x.1 x.2).ev a' z) (𝓝[<] a) (𝓝 ((glue x.1 x.2).ev a z)) :=
    ae_all_iff.2 fun z => hg _ (hμ.lineRight (t + m) htm z)
  have hcut : ∀ᵐ x ∂(μ t).prod (μ m), ∀ a z : ℚ, ∃ r : ℝ,
      IsGLB {s : ℝ | 0 ≤ (x.1.ev a s).2 + (x.2.ev s z).1} r ∧
      (x.1.ev a r).2 + (x.2.ev r z).1 = 0 ∧ ((glue x.1 x.2).ev a z).2 = (x.2.ev r z).2 := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun z => ?_
    filter_upwards [hμ.cut t m ht hm a z] with x hx
    obtain ⟨r, h1, h2, h3⟩ := hx
    refine ⟨r, h1, h2, ?_⟩
    rw [h3]
  filter_upwards [hp _ (hμ.usc t ht), hp _ (hμ.fromBelow t ht), hp _ (hμ.opposite t ht),
    hb _ (hμ.usc m hm), hbl, hg _ (hμ.usc (t + m) htm), hg _ (hμ.fromBelow (t + m) htm),
    hg _ (hμ.opposite (t + m) htm), hgl, hcut] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h6.2, h7, h8.2, fun a z => Lib_Agree_cut_det h1.2 h2 h3.2 h4.1 (h5 z) (h9 z)
    (fun a => h10 a z) a⟩

/-! ### The rational right inputs -/

/-- A function of two variables that is nonincreasing in the first and continuous from strictly
below is, for all but countably many values of the first variable, approached from the left along
rationals at every point of the second. -/
theorem Lib_Agree_countable (H : ℝ → ℝ → ℝ) (hanti : ∀ z, Antitone fun a => H a z)
    (hfb : ∀ a z : ℝ, Tendsto (fun q : ℝ × ℝ => H q.1 q.2)
      (𝓝[Set.Iio a ×ˢ Set.Iio z] (a, z)) (𝓝 (H a z))) :
    {a : ℝ | ∃ z0 c q : ℝ, c < H a z0 ∧ q < z0 ∧
      ∀ z : ℚ, q < (z : ℝ) → (z : ℝ) < z0 → H a z ≤ c}.Countable := by
  set A : ℚ → ℚ → Set ℝ := fun c q => {a : ℝ | ∃ z0 : ℝ, (q : ℝ) < z0 ∧ (c : ℝ) < H a z0 ∧
    ∀ z : ℚ, (q : ℝ) < (z : ℝ) → (z : ℝ) < z0 → H a z < c} with hA
  have hcount : ∀ c q : ℚ, (A c q).Countable := by
    intro c q
    set φ : ℝ → EReal := fun a =>
      ⨅ (z : ℚ) (_ : (q : ℝ) < (z : ℝ) ∧ (c : ℝ) ≤ H a z), ((z : ℝ) : EReal) with hφ
    have hφm : Monotone φ := by
      intro a a' h
      refine le_iInf₂ fun z hz => iInf₂_le_of_le z ⟨hz.1, hz.2.trans (hanti z h)⟩ le_rfl
    refine hφm.countable_not_continuousAt.mono ?_
    rintro a ⟨z0, hqz, hcz, hlt⟩ hcont
    have hz0 : (z0 : EReal) ≤ φ a := by
      refine le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 ?_
      by_contra hc
      exact absurd hz.2 (not_le.2 (hlt z hz.1 (not_le.1 hc)))
    obtain ⟨v, _, hvz, hvt⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictMono_tendsto
      (fun x y h => by exact_mod_cast h) z0
    have hex : ∀ n : ℕ, (q : ℝ) < (v n : ℝ) → ∃ a' : ℝ, a - 1 / ((n : ℝ) + 1) < a' ∧ a' < a ∧
        H a' (v n) < c := by
      intro n hn
      have h1 : ((v n : ℝ) : EReal) < φ a := (EReal.coe_lt_coe_iff.2 (hvz n)).trans_le hz0
      have h2 : ∀ᶠ a' in 𝓝[<] a, ((v n : ℝ) : EReal) < φ a' :=
        (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually (eventually_gt_nhds h1)
      have h3 : a - 1 / ((n : ℝ) + 1) < a := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨a', h4, h5⟩ := (h2.and (Ioo_mem_nhdsLT h3)).exists
      refine ⟨a', h5.1, h5.2, ?_⟩
      by_contra hc
      exact absurd h4 (not_lt.2 (iInf₂_le_of_le (v n) ⟨hn, not_lt.1 hc⟩ le_rfl))
    have hev : ∀ᶠ n : ℕ in atTop, (q : ℝ) < (v n : ℝ) := hvt.eventually (eventually_gt_nhds hqz)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    choose a' h1 h2 h3 using fun n : ℕ => hex (n + N) (hN _ (Nat.le_add_left _ _))
    have ha't : Tendsto a' atTop (𝓝 a) := by
      have hlow : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub a
        rwa [sub_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
        fun n => (h2 n).le
      refine le_trans ?_ (h1 n).le
      have : 1 / (((n + N : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      linarith
    have hvt' : Tendsto (fun n => (v (n + N) : ℝ)) atTop (𝓝 z0) :=
      hvt.comp (tendsto_add_atTop_nat N)
    have h4 : Tendsto (fun n => (a' n, (v (n + N) : ℝ))) atTop
        (𝓝[Set.Iio a ×ˢ Set.Iio z0] (a, z0)) :=
      tendsto_nhdsWithin_iff.2 ⟨ha't.prodMk_nhds hvt',
        Eventually.of_forall fun n => ⟨h2 n, hvz _⟩⟩
    have h5 : H a z0 ≤ c := le_of_tendsto' ((hfb a z0).comp h4) fun n => (h3 n).le
    exact absurd hcz (not_lt.2 h5)
  refine (Set.countable_iUnion fun c => Set.countable_iUnion fun q => hcount c q).mono ?_
  rintro a ⟨z0, c, q, hc, hq, h⟩
  obtain ⟨c', hc1, hc2⟩ := exists_rat_btwn hc
  obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hq
  refine Set.mem_iUnion.2 ⟨c', Set.mem_iUnion.2 ⟨q', z0, hq2, hc2, fun z hz1 hz2 => ?_⟩⟩
  exact (h z (hq1.trans hz1) hz2).trans_lt hc1

/-- Every value of `f` is approached from the left along rationals. -/
def Lib_Agree_Approx (f : ℝ → ℝ) : Prop :=
  ∀ z0 q : ℝ, q < z0 → ∀ ε : ℝ, 0 < ε → ∃ z : ℚ, q < (z : ℝ) ∧ (z : ℝ) < z0 ∧ f z0 - ε < f z

/-- For all but countably many left inputs, `H + J` is approached along rationals. -/
theorem Lib_Agree_left (H : ℝ → ℝ → ℝ) (hanti : ∀ z, Antitone fun a => H a z)
    (hfb : ∀ a z : ℝ, Tendsto (fun q : ℝ × ℝ => H q.1 q.2)
      (𝓝[Set.Iio a ×ˢ Set.Iio z] (a, z)) (𝓝 (H a z))) :
    ∀ᵐ a : ℝ, ∀ J : ℝ → ℝ, (∀ z : ℝ, Tendsto J (𝓝[<] z) (𝓝 (J z))) →
      Lib_Agree_Approx fun z => H a z + J z := by
  filter_upwards [(Lib_Agree_countable H hanti hfb).ae_notMem volume] with a ha
  intro J hJ z0 q hq ε hε
  have h1 : ∀ᶠ z in 𝓝[<] z0, J z0 - ε / 2 < J z :=
    (hJ z0).eventually (eventually_gt_nhds (by linarith))
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
  have hmax : max q l < z0 := max_lt hq hl
  by_contra hcon
  apply ha
  refine ⟨z0, H a z0 - ε / 2, max q l, by linarith, hmax, fun z hz1 hz2 => ?_⟩
  by_contra hz
  have h2 : J z0 - ε / 2 < J z := hsub ⟨(le_max_right _ _).trans_lt hz1, hz2⟩
  refine hcon ⟨z, (le_max_left _ _).trans_lt hz1, hz2, ?_⟩
  have := not_le.1 hz
  linarith

/-! ### The distance of the cut from the right input, lines 1747 to 1755 -/

theorem Lib_Agree_near (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℚ, (Lg k ^ 4)⁻¹ ≤ (t : ℝ) → t ≤ T →
      ∀ p b : MapData, GoodAt K k t p → GoodAt K k (stepLen T k) b →
      ∀ a z r : ℝ, |a| ≤ 1 → |z| ≤ Lg k ^ 20 + 1 →
      (p.ev a r).2 + (b.ev r z).1 = 0 → |r - z| < marg k / 4 := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set D : ℝ := K * Real.sqrt T with hD
  have hD0 : 0 ≤ D := mul_nonneg hK.le (Real.sqrt_nonneg _)
  have hlim : Tendsto (fun k : ℕ => Real.log k ^ 24 / (k : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 24 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using h
  set C : ℝ := (106 * D + 31) * T * 4 ^ 24 with hC
  have hC0 : 0 < C := by positivity
  have hsmall : ∀ᶠ k : ℕ in atTop, Real.log k ^ 24 / (k : ℝ) < 1 / (4 * C) :=
    hlim.eventually (eventually_lt_nhds (by positivity))
  have hbig : ∀ᶠ k : ℕ in atTop, 4 * D * (T : ℝ) ≤ (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hsmall, hbig, eventually_ge_atTop 2] with k hk hkD hk2
  intro t htl htT p b hp hb a z r ha hz h0
  set Λ := Lg k with hΛ
  have hΛ1 : 1 ≤ Λ := goodEvent_one_le_Lg hk2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  set m : ℝ := (stepLen T k : ℝ) with hm
  have hmk : m = (T : ℝ) / (k : ℝ) ^ 4 := by
    simp [hm, stepLen]
  have hm0 : 0 < m := by rw [hmk]; positivity
  have hmT : m ≤ T := by
    rw [hmk]
    exact div_le_self hTr.le (one_le_pow₀ hk1)
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) htl
  have htTr : (t : ℝ) ≤ T := by exact_mod_cast htT
  set X := |r| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  set Z : ℝ := Λ ^ 20 + 1 with hZ
  have hΛ20 : 1 ≤ Λ ^ 20 := one_le_pow₀ hΛ1
  have hΛle : Λ ≤ Λ ^ 20 := le_self_pow₀ hΛ1 (by norm_num)
  have e1 := (goodEvent_resp hp a r).2
  have e2 := (goodEvent_resp hb r z).1
  set r1 : ℝ := (p.ev a r).2 - (r - a) / t with hr1
  set r2 : ℝ := (b.ev r z).1 - (r - z) / m with hr2
  have hlog1 : Real.log (2 + |a| + |r|) ≤ 22 * Λ + Real.log (1 + X) := by
    have h1 : Real.log (2 + |a| + |r|) ≤ Real.log (3 * (1 + X)) :=
      Real.log_le_log (by positivity) (by rw [← hX]; linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have hlog2 : Real.log (2 + |r| + |z|) ≤ 22 * Λ + Real.log (1 + X) := by
    have h1 : 2 + |r| + |z| ≤ (4 * Λ ^ 20) * (1 + X) := by
      rw [← hX]
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have h3 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      have := Real.log_two_lt_d9
      linarith
    have h5 : Real.log Λ ≤ Λ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast at h2
    linarith
  have hres : |r1 + r2| ≤ 2 * D * (23 * Λ + Real.log (1 + X)) := by
    have hL : 0 ≤ Λ + (22 * Λ + Real.log (1 + X)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + X by linarith)
      linarith
    have h1 : |r1| ≤ D * (23 * Λ + Real.log (1 + X)) := by
      refine e1.trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htTr) hK.le) (by linarith)
        ?_ hD0
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + |a| + |r| by
        linarith [abs_nonneg a, abs_nonneg r])
      linarith
    have h2 : |r2| ≤ D * (23 * Λ + Real.log (1 + X)) := by
      refine e2.trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmT) hK.le) (by linarith)
        ?_ hD0
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + |r| + |z| by
        linarith [abs_nonneg r, abs_nonneg z])
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have heq : (r - a) / t + (r - z) / m = -(r1 + r2) := by
    simp only [hr1, hr2]
    linarith
  set s : ℝ := 1 / (t : ℝ) + 1 / m with hs
  have hs0 : 0 < s := by positivity
  have hsD : 4 * D ≤ s := by
    have h1 : 4 * D ≤ 1 / m := by
      rw [hmk, one_div_div, le_div_iff₀ hTr]
      have h2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk1 (by norm_num)
      linarith
    have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
    linarith
  have hXZ : X ≤ 30 * Λ ^ 20 := by
    have h1 : r * s = -(r1 + r2) + a / t + z / m := by
      have : r * s = ((r - a) / t + (r - z) / m) + a / t + z / m := by
        simp only [hs]
        ring
      rw [this, heq]
    have h2 : X * s ≤ |r1 + r2| + Z * s := by
      have h3 : X * s = |r * s| := by rw [abs_mul, abs_of_pos hs0, hX]
      have h4 : |a / (t : ℝ)| ≤ Z * (1 / t) := by
        rw [abs_div, abs_of_pos ht0, mul_one_div]
        gcongr
        linarith
      have h5 : |z / m| ≤ Z * (1 / m) := by
        rw [abs_div, abs_of_pos hm0, mul_one_div]
        gcongr
      rw [h3, h1]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      rw [abs_neg]
      simp only [hs]
      linarith
    have h6 : Real.log (1 + X) ≤ X := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + X by linarith)
      linarith
    have h7 : X * s ≤ 2 * D * (23 * Λ + X) + Z * s := by
      refine h2.trans (add_le_add (hres.trans ?_) le_rfl)
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h8 : X * (4 * D) ≤ X * s := mul_le_mul_of_nonneg_left hsD hX0
    have h9 : (4 * D) * Λ ≤ s * Λ := mul_le_mul_of_nonneg_right hsD (by linarith)
    have h10 : X * s ≤ (2 * Z + 23 * Λ) * s := by nlinarith
    have h11 := le_of_mul_le_mul_right h10 hs0
    simp only [hZ] at h11
    linarith
  have hdist : |r - z| ≤ m * ((106 * D + 31) * Λ ^ 24) := by
    have h1 : r - z = m * (-(r1 + r2) - (r - a) / t) := by
      have : -(r1 + r2) - (r - a) / t = (r - z) / m := by
        rw [← heq]
        ring
      rw [this, mul_div_cancel₀ _ hm0.ne']
    rw [h1, abs_mul, abs_of_pos hm0]
    refine mul_le_mul_of_nonneg_left ?_ hm0.le
    have h2 : |r1 + r2| ≤ 106 * D * Λ ^ 24 := by
      refine hres.trans ?_
      have h6 : Real.log (1 + X) ≤ X := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + X by linarith)
        linarith
      have h7 : 23 * Λ + Real.log (1 + X) ≤ 53 * Λ ^ 24 := by
        have h8 : Λ ^ 20 ≤ Λ ^ 24 := pow_le_pow_right₀ hΛ1 (by norm_num)
        linarith
      calc 2 * D * (23 * Λ + Real.log (1 + X)) ≤ 2 * D * (53 * Λ ^ 24) :=
            mul_le_mul_of_nonneg_left h7 (by linarith)
        _ = 106 * D * Λ ^ 24 := by ring
    have h3 : |(r - a) / (t : ℝ)| ≤ 31 * Λ ^ 24 := by
      have h4 : |r - a| ≤ 31 * Λ ^ 20 := by
        refine (abs_sub _ _).trans ?_
        rw [← hX]
        linarith
      have h5 : 1 / (t : ℝ) ≤ Λ ^ 4 := by
        rw [one_div]
        exact inv_le_of_inv_le₀ (by positivity) htl
      rw [abs_div, abs_of_pos ht0, div_eq_mul_one_div]
      calc |r - a| * (1 / (t : ℝ)) ≤ (31 * Λ ^ 20) * Λ ^ 4 :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
        _ = 31 * Λ ^ 24 := by ring
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  have hΛlog : Λ = 4 * Real.log k := by
    simp [hΛ, Lg, Real.log_pow]
  have hfin : m * ((106 * D + 31) * Λ ^ 24) = C * (Real.log k ^ 24 / k) / (k : ℝ) ^ 3 := by
    rw [hmk, hΛlog, hC]
    field_simp
  have hm4 : marg k / 4 = (1 / 4) / (k : ℝ) ^ 3 := by
    unfold marg
    field_simp
  refine hdist.trans_lt ?_
  rw [hfin, hm4]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have := mul_lt_mul_of_pos_left hk hC0
  refine this.trans_le (le_of_eq ?_)
  field_simp

/-! ### The first crossing computed with a copy, lines 1756 and 1757 -/

theorem Lib_Agree_Hcopy {p b e g : MapData} {k i : ℕ} {n : ℤ} {a : ℝ} {z : ℚ}
    (hz : (z : ℝ) ∈ cellC k i n)
    (hcut : ∃ r : ℝ, IsLeast {s : ℝ | 0 ≤ (p.ev a s).2 + (b.ev s z).1} r ∧
      (p.ev a r).2 + (b.ev r z).1 = 0 ∧ (g.ev a z).2 = (b.ev r z).2)
    (hnear : ∀ r : ℝ, (p.ev a r).2 + (b.ev r z).1 = 0 → |r - z| < marg k / 4)
    (heq : ∀ x ∈ cellI k i n, ∀ y ∈ cellI k i n, b.ev x y = e.ev x y) :
    Hcopy p e (cellI k i n) a z = ((g.ev a z).2 : EReal) := by
  obtain ⟨r, hr, h0, hg⟩ := hcut
  have hm0 : 0 ≤ marg k := by
    unfold marg
    positivity
  have hzI : (z : ℝ) ∈ cellI k i n := by
    obtain ⟨h1, h2⟩ := hz
    exact ⟨by linarith, by linarith⟩
  have hrI : r ∈ cellI k i n := by
    obtain ⟨h1, h2⟩ := hz
    have h3 := abs_lt.1 (hnear r h0)
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hleast : IsLeast {s : ℝ | s ∈ cellI k i n ∧ 0 ≤ (p.ev a s).2 + (e.ev s z).1} r := by
    refine ⟨⟨hrI, ?_⟩, fun s hs => hr.2 ?_⟩
    · rw [← heq r hrI _ hzI]
      exact hr.1
    · rw [Set.mem_ofPred_eq, heq s hs.1 _ hzI]
      exact hs.2
  unfold Hcopy
  rw [ite_eq_left ⟨r, hleast.1⟩, hleast.csInf_eq, ← heq r hrI _ hzI, hg]

/-! ### The window measure -/

theorem Lib_Agree_nu_univ (L : ℝ) (r : MapData) : nu L r Set.univ ≤ ENNReal.ofReal (L ^ 20) := by
  unfold nu
  split_ifs with h
  · rwa [Measure.restrict_apply_univ]
  · simp

/-- The window measure of line 1669 has a measurable version with a bounded mass. -/
theorem Lib_Agree_nu (hev : EvMeasurableStmt) (ρ : Measure MapData)
    (hmono : ∀ᵐ r ∂ρ, Antitone fun z : ℝ => (r.ev z 0).2) (L : ℝ) :
    ∃ κ : Kernel MapData ℝ, (∀ r, κ r Set.univ ≤ ENNReal.ofReal (L ^ 20)) ∧
      ∀ᵐ r ∂ρ, κ r = nu L r := by
  classical
  obtain ⟨t, hsub, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hmono)
  set g : MapData → ℝ → ℝ := fun r z => if r ∈ t then 0 else -(r.ev z 0).2 with hg
  have hgm : ∀ r, Monotone (g r) := by
    intro r x y hxy
    by_cases h : r ∈ t
    · simp [hg, h]
    · have h1 : Antitone fun z : ℝ => (r.ev z 0).2 := by
        by_contra hc
        exact h (hsub hc)
      simp only [hg, ite_eq_right h]
      exact neg_le_neg (h1 hxy)
  have hgr : ∀ z : ℝ, Measurable fun r => g r z := by
    intro z
    have h1 : Measurable fun r : MapData => r.ev z 0 :=
      hev.comp (measurable_id.prodMk (measurable_const (a := (z, (0 : ℝ)))))
    exact Measurable.ite htm measurable_const h1.snd.neg
  set Fs : MapData → StieltjesFunction ℝ := fun r => (hgm r).stieltjesFunction with hFs
  have hFm : ∀ x : ℝ, Measurable fun r => Fs r x := by
    intro x
    refine measurable_of_tendsto_metrizable (f := fun n r => g r (x + 1 / ((n : ℝ) + 1)))
      (fun n => hgr _) (tendsto_pi_nhds.2 fun r => ?_)
    have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h0.const_add x
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact lt_add_of_pos_right x this
    have h2 := ((hgm r).tendsto_rightLim x).comp h1
    have e : Fs r x = Function.rightLim (g r) x := (hgm r).stieltjesFunction_eq x
    rw [e]
    exact h2
  obtain ⟨n0, hn0⟩ := exists_nat_gt (L ^ 10)
  set ρn : MapData → Measure ℝ := fun r => (Fs r).measure.restrict (Set.Ioc (-(n0 : ℝ)) n0) with hρn
  have hfin : ∀ r, IsFiniteMeasure (ρn r) := by
    intro r
    refine ⟨?_⟩
    simp only [hρn, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hρm : Measurable ρn := by
    refine Measurable.measure_of_isPiSystem (S := {s | ∃ l u, id l < id u ∧ Set.Ioc (id l) (id u) = s})
      (borel_eq_generateFrom_Ioc ℝ ▸ BorelSpace.measurable_eq) (isPiSystem_Ioc id id) ?_ ?_
    · rintro s ⟨l, u, -, rfl⟩
      have e : (fun r => ρn r (Set.Ioc (id l) (id u)))
          = fun r => ENNReal.ofReal (Fs r (min u n0) - Fs r (max l (-(n0 : ℝ)))) := by
        funext r
        simp only [hρn, id, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc,
          StieltjesFunction.measure_Ioc]
      rw [e]
      exact ENNReal.measurable_ofReal.comp ((hFm _).sub (hFm _))
    · have e : (fun r => ρn r Set.univ)
          = fun r => ENNReal.ofReal (Fs r n0 - Fs r (-(n0 : ℝ))) := by
        funext r
        simp only [hρn, Measure.restrict_apply_univ, StieltjesFunction.measure_Ioc]
      rw [e]
      exact ENNReal.measurable_ofReal.comp ((hFm _).sub (hFm _))
  set W : Set ℝ := Set.Ico (-(L ^ 10)) (L ^ 10) with hW
  have hWm : MeasurableSet W := measurableSet_Ico
  have hWsub : W ⊆ Set.Ioc (-(n0 : ℝ)) n0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by linarith, by linarith⟩
  set κ0 : MapData → Measure ℝ := fun r =>
    if ρn r W ≤ ENNReal.ofReal (L ^ 20) then (ρn r).restrict W else 0 with hκ0
  have hκm : Measurable κ0 := by
    have hres : Measurable fun r => (ρn r).restrict W := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [Measure.restrict_apply hA]
      exact (Measure.measurable_coe (hA.inter hWm)).comp hρm
    refine Measurable.ite ?_ hres measurable_const
    exact measurableSet_le ((Measure.measurable_coe hWm).comp hρm) measurable_const
  refine ⟨⟨κ0, hκm⟩, fun r => ?_, ?_⟩
  · change κ0 r Set.univ ≤ _
    simp only [hκ0]
    split_ifs with h
    · rwa [Measure.restrict_apply_univ]
    · simp
  · have hae : ∀ᵐ r ∂ρ, r ∉ t := measure_eq_zero_iff_ae_notMem.1 ht0
    filter_upwards [hae] with r hr
    change κ0 r = nu L r
    have h1 : Antitone fun z : ℝ => (r.ev z 0).2 := by
      by_contra hc
      exact hr (hsub hc)
    have h2 : Monotone fun z : ℝ => -(r.ev z 0).2 := fun x y hxy => neg_le_neg (h1 hxy)
    have e1 : g r = fun z => -(r.ev z 0).2 := by
      funext z
      simp only [hg, ite_eq_right hr]
    have e2 : muZ r = (Fs r).measure := by
      unfold muZ
      rw [dite_eq_left h2]
      simp only [hFs, e1]
    have e3 : (ρn r).restrict W = (muZ r).restrict W := by
      simp only [hρn, e2]
      exact Measure.restrict_restrict_of_subset hWsub
    have e4 : ρn r W = muZ r W := by
      have h := congrArg (fun m : Measure ℝ => m Set.univ) e3
      simpa using h
    unfold nu
    rw [← hW]
    simp only [hκ0, e3, e4]

end ArwHyper.Variance
