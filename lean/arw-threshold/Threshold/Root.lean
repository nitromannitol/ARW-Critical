/-
The theorems from the intermediate statements. The upper bound on the survival probability and
extinction below the lower bound on the threshold have their own statements and hypotheses.
-/
import Threshold.Pieces

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal Topology

namespace ArwThreshold

/-! ## The intermediate statements, in groups -/

/-- Used in every part of the proof. -/
structure Basic : Prop where
  measure : MeasurePiece
  leastAction : LeastActionPiece
  boxStable : BoxStablePiece
  good : GoodPiece
  fresh : FreshPiece
  transfer : TransferPiece
  runFacts : RunFactsPiece

/-- The mean range below `s`. -/
structure Below : Prop where
  bridge : BridgePiece
  conservation : ConservationPiece
  sleeperMean : SleeperMeanPiece
  hold : HoldPiece
  firstBoundStep : FirstBoundStep

/-- Changing the density. -/
structure Entropy : Prop where
  adaptive : AdaptivePiece
  exploration : ExplorationPiece
  exploreStep : ExploreStep
  rangeUpperStep : RangeUpperStep

/-- Retention in a neighbourhood. -/
structure Retention : Prop where
  gap : GapPiece
  disable : DisablePiece
  nearVisit : NearVisitPiece
  emptyMean : EmptyMeanPiece
  release : ReleasePiece
  retentionStep : RetentionStep

/-- The retained graph and the second moment. -/
structure Survival : Prop where
  gap : GapPiece
  heat : HeatPiece
  shortGood : ShortGoodPiece
  shortHit : ShortHitPiece
  segmentOps : SegmentOpsPiece
  segmentStep : SegmentStep
  orientedSix : OrientedSixPiece
  orientedReturnStep : OrientedReturnStep
  orientedStep : OrientedStep
  pathBuild : PathBuildPiece
  pathOverlap : PathOverlapPiece
  pathValue : PathValuePiece
  pathsStep : PathsStep
  retainedVisited : RetainedVisitedPiece
  edgeJumps : EdgeJumpsPiece
  edgeLawStep : EdgeLawStep
  weightSite : WeightSitePiece
  weightStep : WeightStep
  superStep : SuperStep

/-- The range and the number of jumps in the critical window. -/
structure Window : Prop where
  rangeMono : RangeMonoPiece
  rangeLowerStep : RangeLowerStep
  rangeJumps : RangeJumpsPiece
  count : CountPiece
  shrink : ShrinkPiece
  weightedJumps : WeightedJumpsPiece
  confinedStep : ConfinedStep

/-! ## Joining the steps -/

lemma firstBound (T : Basic) (F : Below) : FirstBoundPiece :=
  F.firstBoundStep T.measure T.leastAction T.boxStable T.good F.bridge F.conservation
    F.sleeperMean F.hold T.fresh

lemma explore (T : Basic) (E : Entropy) : ExplorePiece :=
  E.exploreStep E.adaptive E.exploration T.measure T.leastAction T.boxStable T.good

lemma rangeUpper (T : Basic) (F : Below) (E : Entropy) : RangeUpperPiece :=
  E.rangeUpperStep T.measure (firstBound T F) (explore T E) T.transfer T.good

lemma retention (T : Basic) (F : Below) (N : Retention) : RetentionPiece :=
  N.retentionStep T.measure T.leastAction T.boxStable T.good F.bridge F.conservation
    F.sleeperMean N.emptyMean N.release N.disable N.nearVisit N.gap T.fresh T.transfer

lemma short (S : Survival) : ShortPiece := fun heat => by
  obtain ⟨ε, hε, hε4, b₁, hg⟩ := S.shortGood heat
  obtain ⟨C0, hC0, h⟩ := S.shortHit heat
  obtain ⟨b₂, hh⟩ := h ε hε hε4
  exact ⟨ε, C0, hε, hε4, hC0, max b₁ b₂, fun b hb ℓ h1 h2 h3 =>
    ⟨hg b (le_trans (le_max_left _ _) hb) ℓ h1 h2 h3,
      hh b (le_trans (le_max_right _ _) hb) ℓ h1 h2 h3⟩⟩

lemma oriented (S : Survival) : OrientedPiece :=
  S.orientedStep (S.orientedReturnStep S.orientedSix)

lemma paths (S : Survival) : PathsPiece :=
  S.pathsStep S.pathBuild S.pathOverlap S.pathValue S.heat (short S)
    (S.segmentStep S.segmentOps) (oriented S)

lemma superPiece (T : Basic) (S : Survival) : SuperPiece :=
  S.superStep T.measure T.good S.retainedVisited (S.edgeLawStep S.edgeJumps)
    (S.weightStep S.weightSite S.edgeJumps) (paths S) S.gap T.fresh

lemma sOf_pos {lam : ℝ} (h : 0 < lam) : 0 < sOf lam := by
  unfold sOf; positivity

lemma sOf_lt_one {lam : ℝ} (h : 0 < lam) : sOf lam < 1 := by
  unfold sOf; rw [div_lt_one (by positivity)]; linarith

/-! ## The upper bound on the survival probability -/

theorem survival_upper (T : Basic) (F : Below) (E : Entropy) :
    ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ ρ ∈ Set.Icc (sOf lam) 1,
      theta d lam ρ ≤ C * (ρ - sOf lam) := by
  intro lam hlam
  obtain ⟨C, hC, h⟩ := rangeUpper T F E lam hlam
  refine ⟨C, hC, fun d hd ρ hρ => ?_⟩
  have hρ01 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨(sOf_pos hlam).le.trans hρ.1, hρ.2⟩
  have := (T.measure d lam ρ hd hlam hρ01).1
  have hle : ∀ n : ℕ, 1 ≤ n →
      theta d lam ρ ≤ C * (ρ - sOf lam + (n : ℝ) ^ (-(1 / 2) : ℝ)) := by
    intro n hn
    refine le_trans ?_ (h d hd ρ hρ n hn)
    refine measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]; exact le_top
  have hlim : Tendsto (fun n : ℕ => C * (ρ - sOf lam + (n : ℝ) ^ (-(1 / 2) : ℝ))) atTop
      (𝓝 (C * (ρ - sOf lam + 0))) :=
    (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_add _).const_mul _
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, hle⟩)

/-! ## Extinction below the lower bound -/

theorem extinction_below (T : Basic) (F : Below) (N : Retention) :
    ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
      ρ < sOf lam + sOf lam * uOf lam / (2 * d)
            - C * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) →
        theta d lam ρ = 0 := by
  intro lam hlam
  obtain ⟨C, hC, d₀, h⟩ := retention T F N lam hlam
  refine ⟨C, hC, max d₀ 1, fun d hd ρ hρ hlt => ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_right _ _) hd
  rcases lt_or_ge ρ (sOf lam) with hs | hs
  · have hmeas := (T.measure d lam ρ hd1 hlam hρ).2.1
    have hfin : ∫⁻ ω, (R ω : ℝ≥0∞) ∂law d lam ρ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (firstBound T F d lam ρ hd1 hlam hρ.1 hs)
    have hae := ae_lt_top ((measurable_of_countable (fun n : ℕ∞ => (n : ℝ≥0∞))).comp hmeas) hfin
    have h0 : law d lam ρ {ω | R ω = ⊤} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
      simp only [Set.mem_ofPred_eq, Function.comp_apply] at hω ⊢
      simp [hω]
    simp [theta, measureReal_def, h0]
  · exact h d (le_trans (le_max_left _ _) hd) ρ hs hlt

/-! ## The bounds on the threshold -/

theorem threshold (T : Basic) (F : Below) (E : Entropy) (N : Retention) (S : Survival) :
    ThresholdStatement := by
  intro lam hlam
  obtain ⟨C₁, hC₁, d₁, hext⟩ := extinction_below T F N lam hlam
  obtain ⟨C₂, hC₂, hup⟩ := survival_upper T F E lam hlam
  obtain ⟨c, K, hc, hK, d₃, hsup⟩ := superPiece T S lam hlam
  have hs0 := sOf_pos hlam
  have hs1 := sOf_lt_one hlam
  have hu : 0 < uOf lam := by unfold uOf; linarith
  refine ⟨c, K, max C₁ C₂, hc, hK, lt_max_of_lt_left hC₁,
    max (max d₁ d₃) (⌊K / uOf lam⌋₊ + 1), fun d hd => ?_⟩
  have hd₁ : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd₃ : d₃ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hdK : ⌊K / uOf lam⌋₊ + 1 ≤ d := le_trans (le_max_right _ _) hd
  have hd1 : 1 ≤ d := le_trans (Nat.le_add_left 1 _) hdK
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hKd : K / d < uOf lam := by
    have h1 : K / uOf lam < d :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hdK)
    rw [div_lt_iff₀ hu] at h1
    rw [div_lt_iff₀ hdpos]; linarith
  have hKd0 : 0 < K / d := div_pos hK hdpos
  have hmem : sOf lam + K / d ∈ {ρ : ℝ | ρ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < theta d lam ρ} := by
    refine ⟨⟨by linarith, by unfold uOf at hKd; linarith⟩, ?_⟩
    exact lt_of_lt_of_le (mul_pos hc hKd0) (hsup d hd₃ _ le_rfl hKd.le)
  refine ⟨⟨?_, csInf_le ⟨0, fun x hx => hx.1.1⟩ hmem, by unfold uOf at hKd; linarith⟩, ?_⟩
  · refine le_csInf ⟨_, hmem⟩ (fun ρ hρ => ?_)
    by_contra hlt
    rw [not_le] at hlt
    have h0 := hext d hd₁ ρ hρ.1 (lt_of_lt_of_le hlt (by
      have : C₁ * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ)
          ≤ max C₁ C₂ * Real.sqrt (Real.log d) / (d : ℝ) ^ (3 / 2 : ℝ) := by
        gcongr; exact le_max_left _ _
      linarith))
    exact (lt_irrefl (0 : ℝ)) (h0 ▸ hρ.2)
  · intro ρ hρ
    have hδ : 0 ≤ ρ - sOf lam := by have := hρ.1; linarith
    constructor
    · have := hsup d hd₃ (ρ - sOf lam) (by have := hρ.1; linarith)
        (by unfold uOf; have := hρ.2; linarith)
      rwa [add_sub_cancel] at this
    · exact (hup d hd1 ρ ⟨by linarith, hρ.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)

/-! ## The critical window -/

lemma rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2) : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

/-- The error of the confinement estimate is below `n^{-1/2}`. -/
lemma confined_small {d n : ℕ} (hd : 65536 ≤ d) (hn : 1 ≤ n) :
    (d : ℝ) ^ (-((n : ℝ) / 16)) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hd' : (65536 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) ^ (-((n : ℝ) / 16)) ≤ (65536 : ℝ) ^ (-((n : ℝ) / 16)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hd' (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have h2 : (65536 : ℝ) ^ (-((n : ℝ) / 16)) = ((2 : ℝ) ^ n)⁻¹ := by
    rw [show (65536 : ℝ) = 2 ^ (16 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (16 : ℝ) * -((n : ℝ) / 16) = -(n : ℝ) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
  have h3 : Real.sqrt n ≤ (2 : ℝ) ^ n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    exact h4.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
  rw [rpow_neg_half (Nat.cast_nonneg n)]
  refine h1.trans (h2 ▸ ?_)
  exact inv_anti₀ (Real.sqrt_pos.2 (by exact_mod_cast hn)) h3

theorem critical (T : Basic) (F : Below) (E : Entropy) (S : Survival) (W : Window) :
    CriticalStatement := by
  intro lam hlam A B hA hB
  have hup := rangeUpper T F E
  obtain ⟨C₂, hC₂, h₂⟩ := hup lam hlam
  obtain ⟨c, hc, d₁, hlow⟩ := W.rangeLowerStep T.measure T.good T.fresh (superPiece T S) hup
    (explore T E) T.transfer lam hlam (A + 1) (by linarith)
  obtain ⟨C₃, hC₃, d₃, hconf⟩ := W.confinedStep T.measure T.good W.count W.shrink
    W.weightedJumps S.heat T.fresh T.leastAction lam hlam A hA
  have hs0 := sOf_pos hlam
  have hs1 := sOf_lt_one hlam
  have hu : 0 < uOf lam := by unfold uOf; linarith
  have hsA : 0 ≤ B * Real.sqrt A := mul_nonneg hB.le (Real.sqrt_nonneg _)
  refine ⟨c / 2, C₂ * (B * Real.sqrt A + 8) + C₃, by linarith,
    add_pos (mul_pos hC₂ (by linarith)) hC₃,
    max (max d₁ d₃) (max 65536 (⌊B / uOf lam⌋₊ + 1)), fun d hd ρ hρ n hn hnA => ?_⟩
  have hd₁ : d₁ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd₃ : d₃ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hdbig : 65536 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hdB : ⌊B / uOf lam⌋₊ + 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hdbig
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hBd : B / d < uOf lam := by
    have h1 : B / uOf lam < d :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hdB)
    rw [div_lt_iff₀ hu] at h1
    rw [div_lt_iff₀ hdpos]; linarith
  have hρ1 : ρ ≤ 1 := by have := hρ.2; unfold uOf at hBd; linarith
  have hρ0 : 0 ≤ ρ := hs0.le.trans hρ.1
  have hρs : ρ ∈ Set.Icc (sOf lam) 1 := ⟨hρ.1, hρ1⟩
  have := (T.measure d lam ρ hd1 hlam ⟨hρ0, hρ1⟩).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set q : ℝ := (n : ℝ) ^ (-(1 / 2) : ℝ) with hq
  have hq' : q = (Real.sqrt n)⁻¹ := rpow_neg_half hn0.le
  have hq0 : 0 < q := hq' ▸ inv_pos.2 hsn
  -- the distance to `s` is at most of order `q`
  have hdist : ρ - sOf lam ≤ B * Real.sqrt A * q := by
    have h1 : Real.sqrt n ≤ Real.sqrt A * d := by
      refine (Real.sqrt_le_sqrt hnA).trans_eq ?_
      rw [Real.sqrt_mul hA.le, Real.sqrt_sq hdpos.le]
    have h2 : B / d ≤ B * Real.sqrt A * q := by
      rw [hq', ← div_eq_mul_inv, div_le_div_iff₀ hdpos hsn, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hB.le
    have := hρ.2; linarith
  have hmono : ∀ m : ℕ, Pr d lam (sOf lam) {ω | (m : ℕ∞) ≤ R ω}
      ≤ Pr d lam ρ {ω | (m : ℕ∞) ≤ R ω} := fun m =>
    W.rangeMono T.measure T.good T.transfer d lam _ ρ hd1 hlam hs0.le hρ.1 hρ1 m
  have hnA' : (n : ℝ) ≤ (A + 1) * (d : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hR : c * q ≤ Pr d lam ρ {ω | (n : ℕ∞) ≤ R ω} :=
    (hlow d hd₁ n hn hnA').trans (hmono n)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_trans ?_ hR
    exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
  · refine (h₂ d hd1 ρ hρs n hn).trans ?_
    have h1 : C₂ * (ρ - sOf lam + q) ≤ C₂ * ((B * Real.sqrt A + 8) * q) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have h2 : 0 ≤ C₃ * q := mul_nonneg hC₃.le hq0.le
    change C₂ * (ρ - sOf lam + q) ≤ (C₂ * (B * Real.sqrt A + 8) + C₃) * q
    linarith
  · -- the lower bound for the jumps, from the range at `n + 1`
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (A + 1) * (d : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hd1)
      push_cast; nlinarith
    have h1 := (hlow d hd₁ (n + 1) (by omega) hn1).trans (hmono (n + 1))
    have h2 : q / 2 ≤ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [rpow_neg_half (Nat.cast_nonneg _), hq', div_eq_mul_inv, ← mul_inv]
      refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hn0.le]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; nlinarith
    have h3 : Pr d lam ρ {ω | ((n + 1 : ℕ) : ℕ∞) ≤ R ω} ≤ Pr d lam ρ {ω | (n : ℕ∞) ≤ J ω} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [W.rangeJumps T.leastAction T.good T.measure d lam ρ hd1 hlam ⟨hρ0, hρ1⟩]
        with ω hω
      intro h
      have h' : (n : ℕ∞) + 1 ≤ J ω + 1 := by
        refine le_trans ?_ hω
        exact_mod_cast h
      exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top 1)).1 h'
    calc c / 2 * q = c * (q / 2) := by ring
      _ ≤ c * ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left h2 hc.le
      _ ≤ _ := h1.trans h3
  · -- the upper bound for the jumps: small range, or range above `n / 64`
    set m : ℕ := n / 64 + 1 with hm
    have hsub : {ω : Env d | (n : ℕ∞) ≤ J ω}
        ⊆ {ω | (n : ℕ∞) ≤ J ω ∧ 64 * R ω ≤ n} ∪ {ω | (m : ℕ∞) ≤ R ω} := by
      intro ω hω
      by_cases h : 64 * R ω ≤ n
      · exact Or.inl ⟨hω, h⟩
      · refine Or.inr ?_
        simp only [Set.mem_ofPred_eq]
        induction hr : R ω using ENat.recTopCoe with
        | top => exact le_top
        | coe k =>
          rw [hr] at h
          have h' : ¬ 64 * k ≤ n := fun h'' => h (by exact_mod_cast h'')
          exact_mod_cast (show m ≤ k by omega)
    have hJ : Pr d lam ρ {ω | (n : ℕ∞) ≤ J ω}
        ≤ Pr d lam ρ {ω | (n : ℕ∞) ≤ J ω ∧ 64 * R ω ≤ n} + Pr d lam ρ {ω | (m : ℕ∞) ≤ R ω} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have h1 := hconf d hd₃ ρ ⟨hρ0, hρ1⟩ n hn hnA
    have h2 := h₂ d hd1 ρ hρs m (by omega)
    have h3 : (m : ℝ) ^ (-(1 / 2) : ℝ) ≤ 8 * q := by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have h4 : Real.sqrt n ≤ 8 * Real.sqrt m := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hm0.le]
        exact_mod_cast (show n ≤ 8 ^ 2 * m by omega)
      rw [rpow_neg_half hm0.le, hq', ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (Real.sqrt_pos.2 hm0) hsn, one_mul]
      exact h4
    have h4 : C₃ * (d : ℝ) ^ (-((n : ℝ) / 16)) ≤ C₃ * q :=
      mul_le_mul_of_nonneg_left (confined_small hdbig hn) hC₃.le
    have h5 : C₂ * (ρ - sOf lam + (m : ℝ) ^ (-(1 / 2) : ℝ))
        ≤ C₂ * ((B * Real.sqrt A + 8) * q) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    change Pr d lam ρ {ω | (n : ℕ∞) ≤ J ω} ≤ (C₂ * (B * Real.sqrt A + 8) + C₃) * q
    linarith

end ArwThreshold
