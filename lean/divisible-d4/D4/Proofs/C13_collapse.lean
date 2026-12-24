-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
eq:collapse (l.968-976, l.999-1009).

The path at `x` is unchanged, so both charges vanish unless `H^d(x) > 0`.  On that
event, outside the sets where a neighbouring path differs from that at `x` by more
than `ε` (C12) or a barrier status changes near the level (eq:strip), the two
payoff vectors differ by at most `ε` at each site of the cube.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

namespace C13

variable {Ω : Type} [MeasurableSpace Ω]

private lemma mem_cubeOf {M : ℕ} (hM : 1 ≤ M) (x : Z4) : x ∈ cubeOf M x := by
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have h1 := Int.mul_ediv_add_emod (x i) (M : ℤ)
  have h2 := Int.emod_nonneg (x i) hM0.ne'
  have h3 := Int.emod_lt_of_pos (x i) hM0
  dsimp only
  constructor <;> omega

private lemma card_cubeOf (M : ℕ) (x : Z4) : (cubeOf M x).card = M ^ 4 := by
  simp [cubeOf, cube, Fintype.card_piFinset, Int.card_Ico]

private lemma measurableSet_below {n b : ℝ} (hn : 0 ≤ n) (g : ℝ → Z4 → Ω → ℝ) (y : Z4)
    (hm : ∀ s, Measurable (g s y)) (hc : ∀ ω, Continuous fun s => g s y ω) :
    MeasurableSet {ω | Below n b g ω y} := by
  have : Nonempty (Set.Icc (0 : ℝ) n) := ⟨⟨0, le_rfl, hn⟩⟩
  set u := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) with hu
  have h1 : {ω | Below n b g ω y} =
      ⋂ k : ℕ, {ω | g (u k) y ω - slope n * (u k : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h k => h _ (u k).2, fun h s hs => ?_⟩
    have h2 : IsClosed {t : Set.Icc (0 : ℝ) n | g t y ω - slope n * (t : ℝ) ≤ b} :=
      isClosed_le (((hc ω).comp continuous_subtype_val).sub
        (continuous_const.mul continuous_subtype_val)) continuous_const
    exact (TopologicalSpace.denseRange_denseSeq (Set.Icc (0 : ℝ) n)).induction_on
      (p := fun t : Set.Icc (0 : ℝ) n => g t y ω - slope n * (t : ℝ) ≤ b) ⟨s, hs⟩ h2 h
  rw [h1]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((hm _).sub measurable_const) measurable_const

private lemma measurable_payoff {n b d : ℝ} (hn : 0 ≤ n) (g : ℝ → Z4 → Ω → ℝ)
    (hm : ∀ s y, Measurable (g s y)) (hc : ∀ y ω, Continuous fun s => g s y ω) :
    Measurable fun ω => payoff n b d g ω := by
  refine Measurable.of_eval fun y => ?_
  unfold payoff
  exact Measurable.ite (measurableSet_below hn g y (hm · y) (hc y))
    ((((hm n y).sub measurable_const).add measurable_const).max measurable_const)
    measurable_const

omit [MeasurableSpace Ω] in
private lemma payoff_nonneg (n b d : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    0 ≤ payoff n b d g ω y := by
  unfold payoff
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

omit [MeasurableSpace Ω] in
private lemma payoff_le {n b d : ℝ} (hn : 0 < n) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    payoff n b d g ω y ≤ max (b + d) 0 := by
  unfold payoff
  split_ifs with h
  · have h1 := h n ⟨hn.le, le_rfl⟩
    have h2 : slope n * n = mlat n := by rw [slope]; field_simp
    exact max_le_max (by linarith) le_rfl
  · exact le_max_right _ _

omit [MeasurableSpace Ω] in
/-- A change of the paths by at most `ε` changes the payoff at `y` by at most `ε`,
unless the barrier status changes near the level. -/
private lemma payoff_close {n b d ε : ℝ} (hn : 0 ≤ n) (hε : 0 ≤ ε) (h g : ℝ → Z4 → Ω → ℝ)
    (ω : Ω) (y : Z4) (hc : Continuous fun s => h s y ω)
    (hclose : ∀ s ∈ Set.Icc 0 n, |g s y ω - h s y ω| ≤ ε)
    (hbad : ¬(|Mx n h ω y - b| ≤ ε ∧ mlat n - max d 0 - 1 ≤ h n y ω)) (_hε1 : ε ≤ 1) :
    |payoff n b d h ω y - payoff n b d g ω y| ≤ ε := by
  set φ : ℝ → ℝ := fun s => h s y ω - slope n * s with hφ
  have hbdd : BddAbove (φ '' Set.Icc 0 n) :=
    (isCompact_Icc.image (hc.sub (continuous_const.mul continuous_id))).bddAbove
  have hne : (φ '' Set.Icc 0 n).Nonempty := (Set.nonempty_Icc.2 hn).image _
  have hMx : Mx n h ω y = sSup (φ '' Set.Icc 0 n) := rfl
  have hn' : n ∈ Set.Icc 0 n := ⟨hn, le_rfl⟩
  have hcn := abs_le.1 (hclose n hn')
  have hd : d ≤ max d 0 := le_max_left _ _
  unfold payoff
  split_ifs with h1 h2 h2
  · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [abs_le]
    constructor <;> linarith [hcn.1, hcn.2]
  · rw [sub_zero, abs_of_nonneg (le_max_right _ _)]
    by_contra hcon
    push Not at hcon
    have h3 : ε < h n y ω - mlat n + d := by
      rcases lt_max_iff.1 hcon with h4 | h4
      · exact h4
      · linarith
    simp only [Below, not_forall, not_le] at h2
    obtain ⟨s, hs, h4⟩ := h2
    have h5 : b - ε ≤ Mx n h ω y := by
      rw [hMx]
      refine le_trans ?_ (le_csSup hbdd ⟨s, hs, rfl⟩)
      have := (abs_le.1 (hclose s hs)).2
      simp only [hφ]
      linarith
    have h6 : Mx n h ω y ≤ b := by
      rw [hMx]
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩
      exact h1 t ht
    exact hbad ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · rw [zero_sub, abs_neg, abs_of_nonneg (le_max_right _ _)]
    by_contra hcon
    push Not at hcon
    have h3 : ε < g n y ω - mlat n + d := by
      rcases lt_max_iff.1 hcon with h4 | h4
      · exact h4
      · linarith
    simp only [Below, not_forall, not_le] at h1
    obtain ⟨s, hs, h4⟩ := h1
    have h5 : b ≤ Mx n h ω y := by
      rw [hMx]
      exact h4.le.trans (le_csSup hbdd ⟨s, hs, rfl⟩)
    have h6 : Mx n h ω y ≤ b + ε := by
      rw [hMx]
      refine csSup_le hne ?_
      rintro _ ⟨t, ht, rfl⟩
      have h7 := h2 t ht
      have := (abs_le.1 (hclose t ht)).1
      simp only [hφ]
      linarith
    exact hbad ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith [hcn.2]⟩
  · simpa using hε

/-- The charge at one site moves by at most `2 √#Q` times the largest change of the
demand. -/
private lemma charge_close (h3 : C02_bounds) (Q : Finset Z4) (H H' : Z4 → ℝ) (x : Z4)
    (hx : x ∈ Q) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hcard : (Q.card : ℝ) = K ^ 2)
    (h : ∀ y ∈ Q, |H y - H' y| ≤ ε) : |charge Q H x - charge Q H' x| ≤ 2 * K * ε := by
  have h1 := (h3 Q).2.1 H H'
  have h2 : (charge Q H x - charge Q H' x) ^ 2 ≤ ∑ y ∈ Q, (charge Q H y - charge Q H' y) ^ 2 :=
    Finset.single_le_sum (fun y _ => sq_nonneg (charge Q H y - charge Q H' y)) hx
  have h4 : ∑ y ∈ Q, (H y - H' y) ^ 2 ≤ K ^ 2 * ε ^ 2 := by
    refine (Finset.sum_le_card_nsmul Q _ (ε ^ 2) fun y hy => ?_).trans (le_of_eq ?_)
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h y hy) 2
    · rw [nsmul_eq_mul, hcard]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith

end C13

open C13 in
/-- C13, from C12, P04, C02 and S08. -/
theorem C13_collapse_holds (h1 : C12_chaining) (h2 : P04_onePoint) (h3 : C02_bounds)
    (h4 : S08_variance) : C13_collapse := by
  intro χ hχ M hM b d η hb hη
  obtain ⟨c, C0, _, hP⟩ := h2 χ hχ b (max d 0) hb (le_max_right _ _)
  set C := max C0 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  set B := max (b + d) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  set m : ℝ := (M : ℝ) ^ 2 with hm
  have hm0 : 0 ≤ m := by positivity
  set D1 : ℝ := 2 * m * C + B * m ^ 2 * C with hD1
  have hD10 : 0 ≤ D1 := by positivity
  set ε : ℝ := min (min (1 / 2) (b / 4)) (η / (2 * (D1 + 1))) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hεh : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ b / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hεη : ε * D1 ≤ η / 2 := by
    have h5 : ε ≤ η / (2 * (D1 + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h5
    linarith
  set η' : ℝ := η / (2 * (B * m ^ 2 + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  have hηη : B * m ^ 2 * η' ≤ η / 2 := by
    have h5 : η' * (2 * (B * m ^ 2 + 1)) = η := by rw [hη']; field_simp
    linarith
  obtain ⟨L1, h12⟩ := h1 χ hχ M hM b d ε η' hb hε0 hη'0
  refine ⟨max L1 0, fun L hL => ?_⟩
  have htop : Tendsto (Vsc χ) atTop atTop := (h4 χ hχ).2.2.2.1
  filter_upwards [h12 L ((le_max_left _ _).trans hL), hP, eventually_ge_atTop (1 : ℝ),
    htop.eventually_ge_atTop (max 1 L)] with N h12N hPN hN hnL
  intro Ω _ P _ h Fl hin x
  dsimp only
  set n := Vsc χ N with hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hnL
  have hnpos : 0 < n := by linarith
  have hL0 : 0 ≤ L := (le_max_right _ _).trans hL
  have hT0 : 0 ≤ n - L := sub_nonneg.2 (le_trans (le_max_right _ _) hnL)
  set Q := cubeOf M x with hQ
  have hxQ : x ∈ Q := mem_cubeOf hM x
  have hQc : (Q.card : ℝ) = m ^ 2 := by
    rw [hQ, card_cubeOf, hm]; push_cast; ring
  set g := colPath n L h x with hg
  have hgm : ∀ s y, Measurable (g s y) := fun s y =>
    ((hin.measurable_h _ _).add (hin.measurable_h _ _)).sub (hin.measurable_h _ _)
  have hgc : ∀ y ω, Continuous fun s => g s y ω := by
    intro y ω
    have h5 : Continuous fun s : ℝ => min s (n - L) := continuous_id.min continuous_const
    exact (((hin.continuous x ω).comp h5).add (hin.continuous y ω)).sub
      ((hin.continuous y ω).comp h5)
  have hgx : ∀ ω, payoff n b d g ω x = payoff n b d h ω x := by
    intro ω
    have h5 : ∀ s, g s x ω = h s x ω := by
      intro s; simp only [hg, colPath, add_sub_cancel_left]
    have h6 : Below n b g ω x = Below n b h ω x := by simp only [Below, h5]
    unfold payoff
    rw [h6, h5]
  have hqm : ∀ f : ℝ → Z4 → Ω → ℝ, (∀ s y, Measurable (f s y)) →
      (∀ y ω, Continuous fun s => f s y ω) →
      Measurable fun ω => charge Q (payoff n b d f ω) x := fun f hfm hfc =>
    (measurable_pi_apply x).comp ((h3 Q).2.2.comp (measurable_payoff hnpos.le f hfm hfc))
  have hrange : ∀ f : ℝ → Z4 → Ω → ℝ, ∀ ω, 0 ≤ charge Q (payoff n b d f ω) x ∧
      charge Q (payoff n b d f ω) x ≤ payoff n b d f ω x := by
    intro f ω
    have h5 := (h3 Q).1 (payoff n b d f ω) x hxQ
    rw [max_eq_left (payoff_nonneg _ _ _ _ _ _)] at h5
    exact h5
  set F : Ω → ℝ := fun ω => charge Q (payoff n b d h ω) x - charge Q (payoff n b d g ω) x with hF
  have hFm : Measurable F :=
    (hqm h (fun s y => hin.measurable_h s y) (fun y ω => hin.continuous y ω)).sub (hqm g hgm hgc)
  have hFB : ∀ ω, |F ω| ≤ B := by
    intro ω
    have a1 := hrange h ω
    have a2 := hrange g ω
    rw [hgx] at a2
    have a3 : payoff n b d h ω x ≤ B := payoff_le hnpos h ω x
    rw [hF, abs_le]
    constructor <;> dsimp only <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hFi : Integrable F P :=
    Integrable.of_bound hFm.aestronglyMeasurable B (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hFB ω)
  refine ⟨hFi, ?_⟩
  change N ^ 2 * ∫ ω, |F ω| ∂P ≤ η
  -- the exceptional sets
  set S0 : Set Ω := {ω | Ev n b (max d 0) h ω x} with hS0
  set S1 : Z4 → Set Ω := fun y => {ω | Below n b h ω x ∧ mlat n - d ≤ h n x ω ∧
    ∃ s ∈ Set.Icc 0 (n - L), ε < |h s y ω - h s x ω|} with hS1
  set S2 : Z4 → Set Ω := fun y =>
    {ω | |Mx n h ω y - b| ≤ ε ∧ mlat n - max d 0 - 1 ≤ h n y ω} with hS2
  set T0 := toMeasurable P S0 with hT0'
  set T1 := fun y => toMeasurable P (S1 y) with hT1
  set T2 := fun y => toMeasurable P (S2 y) with hT2
  set G : Ω → ℝ := fun ω => 2 * m * ε * T0.indicator 1 ω +
    B * ∑ y ∈ Q, ((T1 y).indicator 1 ω + (T2 y).indicator 1 ω) with hG
  have hind : ∀ (T : Set Ω), MeasurableSet T → Integrable (T.indicator (1 : Ω → ℝ)) P :=
    fun T hT => (integrable_const (1 : ℝ)).indicator hT
  have hi1 : ∀ y, Integrable (fun ω => (T1 y).indicator (1 : Ω → ℝ) ω +
      (T2 y).indicator 1 ω) P := fun y =>
    (hind _ (measurableSet_toMeasurable _ _)).add (hind _ (measurableSet_toMeasurable _ _))
  have hi0 : Integrable (fun ω => 2 * m * ε * T0.indicator (1 : Ω → ℝ) ω) P :=
    (hind _ (measurableSet_toMeasurable _ _)).const_mul _
  have hi2 : Integrable (fun ω => B * ∑ y ∈ Q, ((T1 y).indicator (1 : Ω → ℝ) ω +
      (T2 y).indicator 1 ω)) P :=
    (integrable_finsetSum _ fun y _ => hi1 y).const_mul _
  have hind0 : ∀ (T : Set Ω) (ω : Ω), 0 ≤ T.indicator (1 : Ω → ℝ) ω := fun T ω =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hpt : ∀ ω, |F ω| ≤ G ω := by
    intro ω
    have hsum0 : 0 ≤ ∑ y ∈ Q, ((T1 y).indicator (1 : Ω → ℝ) ω + (T2 y).indicator 1 ω) :=
      Finset.sum_nonneg fun y _ => add_nonneg (hind0 _ _) (hind0 _ _)
    have hfirst : 0 ≤ 2 * m * ε * T0.indicator (1 : Ω → ℝ) ω :=
      mul_nonneg (by positivity) (hind0 _ _)
    rcases (payoff_nonneg n b d h ω x).eq_or_lt with hz | hpos
    · have a1 := hrange h ω
      have a2 := hrange g ω
      rw [hgx] at a2
      rw [← hz] at a1 a2
      have : F ω = 0 := by
        simp only [hF]
        linarith [a1.1, a1.2, a2.1, a2.2]
      rw [this, abs_zero]
      exact add_nonneg hfirst (mul_nonneg hB0 hsum0)
    have hGx : Below n b h ω x ∧ mlat n - d < h n x ω := by
      unfold payoff at hpos
      split_ifs at hpos with hbel
      · refine ⟨hbel, ?_⟩
        rcases lt_max_iff.1 hpos with h5 | h5
        · linarith
        · exact absurd h5 (lt_irrefl _)
      · exact absurd hpos (lt_irrefl _)
    have hT0mem : ω ∈ T0 := by
      refine subset_toMeasurable P S0 ⟨hGx.1, ?_⟩
      have := le_max_left d 0
      linarith [hGx.2]
    by_cases hex : ∃ y ∈ Q, ω ∈ T1 y ∨ ω ∈ T2 y
    · obtain ⟨y, hy, hmem⟩ := hex
      have h5 : (1 : ℝ) ≤ ∑ z ∈ Q, ((T1 z).indicator (1 : Ω → ℝ) ω + (T2 z).indicator 1 ω) := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun z => (T1 z).indicator (1 : Ω → ℝ) ω + (T2 z).indicator 1 ω)
          (fun z _ => add_nonneg (hind0 _ _) (hind0 _ _)) hy)
        rcases hmem with h6 | h6
        · rw [Set.indicator_of_mem h6, Pi.one_apply]
          exact le_add_of_nonneg_right (hind0 _ _)
        · rw [Set.indicator_of_mem h6, Pi.one_apply]
          exact le_add_of_nonneg_left (hind0 _ _)
      have h7 := mul_le_mul_of_nonneg_left h5 hB0
      rw [mul_one] at h7
      exact (hFB ω).trans (h7.trans (le_add_of_nonneg_left hfirst))
    · push Not at hex
      have h5 : |F ω| ≤ 2 * m * ε := by
        refine charge_close h3 Q _ _ x hxQ hε0.le hm0 hQc fun y hy => ?_
        refine payoff_close hnpos.le hε0.le h g ω y (hin.continuous y ω) ?_ ?_ (by linarith)
        · intro s hs
          have hmin : min s (n - L) ∈ Set.Icc 0 (n - L) := ⟨le_min hs.1 hT0, min_le_right _ _⟩
          have h6 : |h (min s (n - L)) y ω - h (min s (n - L)) x ω| ≤ ε := by
            by_contra hcon
            push Not at hcon
            exact (hex y hy).1 (subset_toMeasurable P (S1 y)
              ⟨hGx.1, hGx.2.le, _, hmin, hcon⟩)
          have h7 : g s y ω - h s y ω =
              -(h (min s (n - L)) y ω - h (min s (n - L)) x ω) := by
            simp only [hg, colPath]; ring
          rw [h7, abs_neg]
          exact h6
        · exact fun hbad => (hex y hy).2 (subset_toMeasurable P (S2 y) hbad)
      refine h5.trans ?_
      have h8 : 2 * m * ε * T0.indicator (1 : Ω → ℝ) ω = 2 * m * ε := by
        rw [Set.indicator_of_mem hT0mem, Pi.one_apply, mul_one]
      simp only [hG]
      rw [h8]
      exact le_add_of_nonneg_right (mul_nonneg hB0 hsum0)
  have hreal : ∀ S : Set Ω, ∫ ω, (toMeasurable P S).indicator (1 : Ω → ℝ) ω ∂P = (P S).toReal := by
    intro S
    rw [integral_indicator_one (measurableSet_toMeasurable _ _), measureReal_def,
      measure_toMeasurable]
  have hint : ∫ ω, |F ω| ∂P ≤ 2 * m * ε * (P S0).toReal +
      B * ∑ y ∈ Q, ((P (S1 y)).toReal + (P (S2 y)).toReal) := by
    refine (integral_mono hFi.abs (show Integrable G P from hi0.add hi2) hpt).trans (le_of_eq ?_)
    have r0 : ∫ ω, T0.indicator (1 : Ω → ℝ) ω ∂P = (P S0).toReal := hreal S0
    have r1 : ∀ y, ∫ ω, (T1 y).indicator (1 : Ω → ℝ) ω ∂P = (P (S1 y)).toReal :=
      fun y => hreal (S1 y)
    have r2 : ∀ y, ∫ ω, (T2 y).indicator (1 : Ω → ℝ) ω ∂P = (P (S2 y)).toReal :=
      fun y => hreal (S2 y)
    rw [hG, integral_add hi0 hi2, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun y _ => hi1 y, r0]
    congr 2
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_add (hind _ (measurableSet_toMeasurable _ _))
      (hind _ (measurableSet_toMeasurable _ _)), r1, r2]
  -- the probabilities
  have hN0 : 0 < N ^ 2 := by positivity
  have hP0 : N ^ 2 * (P S0).toReal ≤ C := (hPN Ω P h Fl hin x).2.1.trans (le_max_left _ _)
  have hP1 : ∀ y ∈ Q, N ^ 2 * (P (S1 y)).toReal ≤ η' := fun y hy => h12N Ω P h Fl hin x y hy
  have hP2 : ∀ y, N ^ 2 * (P (S2 y)).toReal ≤ C * ε := by
    intro y
    have h5 := (hPN Ω P h Fl hin y).2.2 ε hε0 (lt_min (by linarith) (by linarith))
    rw [le_div_iff₀ hN0, mul_comm] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le)
  have hsum : N ^ 2 * ∑ y ∈ Q, ((P (S1 y)).toReal + (P (S2 y)).toReal) ≤
      m ^ 2 * (η' + C * ε) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul Q _ (η' + C * ε) fun y hy => ?_).trans (le_of_eq ?_)
    · rw [mul_add]
      exact add_le_add (hP1 y hy) (hP2 y)
    · rw [nsmul_eq_mul, hQc]
  calc N ^ 2 * ∫ ω, |F ω| ∂P
      ≤ N ^ 2 * (2 * m * ε * (P S0).toReal +
          B * ∑ y ∈ Q, ((P (S1 y)).toReal + (P (S2 y)).toReal)) :=
        mul_le_mul_of_nonneg_left hint hN0.le
    _ = 2 * m * ε * (N ^ 2 * (P S0).toReal) +
          B * (N ^ 2 * ∑ y ∈ Q, ((P (S1 y)).toReal + (P (S2 y)).toReal)) := by ring
    _ ≤ 2 * m * ε * C + B * (m ^ 2 * (η' + C * ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left hP0 (by positivity))
          (mul_le_mul_of_nonneg_left hsum hB0)
    _ = ε * D1 + B * m ^ 2 * η' := by rw [hD1]; ring
    _ ≤ η / 2 + η / 2 := add_le_add hεη hηη
    _ = η := by ring

end D4
