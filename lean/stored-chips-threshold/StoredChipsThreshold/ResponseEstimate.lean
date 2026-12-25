import StoredChipsThreshold.TestBasics
import StoredChipsThreshold.InputLaw

/-!
`ResponseEstimate`, the estimate (response). The estimate (raw) puts every jump count between `L^2`
and a multiple of `L^2`. So the mean heights over the small cubes are close to `ρ`, and by
`PotentialOfSmallMeans` the potential of the heights is close to `ρ τ_Q`. The law `ν` of one input
is general; only its mean `p` enters.
-/

open MeasureTheory Filter
open scoped NNReal ENNReal Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule Concentration centred)

namespace HeightStacks.Threshold

/-- `ResponseEstimate`. The premise `RestrictionAndTranslation` of the implication in
`ThresholdFromClaims` is not needed: `RawEstimate` and `SmallCubeAverages` are uniform in `x`. -/
theorem responseEstimate_holds : Iid.RawEstimate → PotentialOfSmallMeans → SmallCubeAverages →
    KilledWalkGreenBounds → HarmonicExtension → Iid.ResponseEstimate := by
  intro h3b h41 h11 killedWalkGreenBounds h3a d _ B
  obtain ⟨G, hG0, hG⟩ := gpot_one_le killedWalkGreenBounds d
  refine ⟨B * G + 2, by positivity, ?_⟩
  rintro R rfl ρ hρ ν p hν C₀ δ N hδ
  have hν1 := hν.prob
  have hprob : IsProbabilityMeasure (iidLaw R d ν) := testLaw_prob R d ν
  -- the constants
  obtain ⟨err, herr, herr'⟩ := h41 d (R.B + |ρ|)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    Filter.eventually_prod_iff.1 (herr.eventually_lt_const (half_pos hδ))
  obtain ⟨ε, hε, hε0, hε1⟩ := ((hpa.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).and
    (Ioc_mem_nhdsGT one_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioc (0 : ℝ) 1)).exists
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hpb
  set D : ℝ := |C₀| + p * G + 1 with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨L₂, hL₂⟩ := exists_nat_ge (2 ^ d * D)
  obtain ⟨Ca, hCa⟩ := h3b R d ν p hν C₀ (min 1 (δ / 2)) N (lt_min one_pos (half_pos hδ))
  obtain ⟨Cb, hCb⟩ := h11 R d ρ hρ ε (d + 3) N hε0
  refine ⟨|(|Ca| + |Cb|)| + ((max L₁ L₂ : ℕ) : ℝ) ^ N, fun L hL x bd hbd =>
    negligible_of_large hL (max L₁ L₂) fun hL₀ => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsub : centred x L ⊆ centred x ((d + 3) * L) := fun y hy => by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h1 := Finset.mem_Ioo.1 (Fintype.mem_piFinset.1 hy i)
    have h2 : (L : ℤ) ≤ ((d + 3) * L : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left L (by omega)
    exact Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have : IsProbabilityMeasure (iidInput d ν) := by unfold iidInput; infer_instance
  refine negligible_union (hCa L hL x bd fun y hy => (hbd y hy).2)
    (hCb L hL x (centred x L) hsub (iidInput d ν) bd) ?_
  -- outside the two events
  rintro ω ⟨z, hz, hbad⟩
  by_contra hn
  rw [Set.mem_union, not_or] at hn
  obtain ⟨hna, hnb⟩ := hn
  obtain ⟨hτ, hgreen⟩ := hG x L hL
  set Q := centred x L with hQ
  have hraw : ∀ y ∈ Q, ∃ r : ℕ, testJumps Q ω.1 bd ω.2.1 ω.2.2 y = r ∧
      |(r : ℝ) - (harm Q (fun y => (bd y : ℝ)) y + p * gpot Q 1 y - gpot Q (testEta Q bd ω) y)|
        ≤ min 1 (δ / 2) * (L : ℝ) ^ 2 := fun y hy => by
    by_contra h
    exact hna ⟨y, hy, h⟩
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hmin1 : min 1 (δ / 2) * (L : ℝ) ^ 2 ≤ 1 * (L : ℝ) ^ 2 := by gcongr; exact min_le_left _ _
  have hmin2 : min 1 (δ / 2) * (L : ℝ) ^ 2 ≤ δ / 2 * (L : ℝ) ^ 2 := by
    gcongr; exact min_le_right _ _
  -- every count is between `L^2` and `D L^2`
  have hcount : ∀ y ∈ Q, (L : ℝ) ^ 2 ≤ (madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2 y : ℝ) ∧
      (madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2 y : ℝ) ≤ D * (L : ℝ) ^ 2 := by
    intro y hy
    obtain ⟨r, hr, hb⟩ := hraw y hy
    have hmr : madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2 y = r := by
      change (testJumps Q ω.1 bd ω.2.1 ω.2.2 y).toNat = r
      rw [hr, ENat.toNat_natCast]
    rw [hmr]
    have h1 := (h3a d Q).2.2.1 (fun y => (bd y : ℝ)) _ _ hbd y hy
    have h2 := gpot_testEta hgreen bd ω hy
    have h3 : (R.B : ℝ) * gpot Q 1 y ≤ R.B * (G * (L : ℝ) ^ 2) := by gcongr; exact (hτ y).2
    have h4 : (p : ℝ) * gpot Q 1 y ≤ p * (G * (L : ℝ) ^ 2) := by gcongr; exact (hτ y).2
    have h5 : 0 ≤ (p : ℝ) * gpot Q 1 y := mul_nonneg p.2 (hτ y).1
    have h6 : C₀ * (L : ℝ) ^ 2 ≤ |C₀| * (L : ℝ) ^ 2 := by gcongr; exact le_abs_self _
    have h7 := abs_le.1 hb
    rw [hD]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h7.1, h7.2]
  -- the mean heights over the small cubes
  have hm : 1 ≤ side d L := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_rpow hL1 (by positivity))
  have hm0 : (0 : ℝ) < (side d L : ℝ) ^ d := pow_pos (by exact_mod_cast hm) d
  have hmean : ∀ w, ArwDensity.shift d w (cube d (side d L)) ⊆ Q →
      |∑ y ∈ ArwDensity.shift d w (cube d (side d L)), testEta Q bd ω y - (side d L : ℝ) ^ d * ρ|
        ≤ ε * (side d L : ℝ) ^ d := by
    intro w hw
    have h : ¬ ε < |(∑ y ∈ ArwDensity.shift d w (cube d (side d L)), testEta Q bd ω y)
        / ((ArwDensity.shift d w (cube d (side d L))).card : ℝ) - ρ| := fun h => by
      refine hnb ⟨w, hw, fun y hy => ?_, fun y _ => ?_, h⟩
      · refine le_trans ?_ (hcount y (hw hy)).1
        nlinarith
      · have h1 : ((deliver (Q \ ArwDensity.shift d w (cube d (side d L))) ω.2.1
            (madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2) y : ℕ) : ℝ) ≤ (L : ℝ) ^ (d + 3) :=
          calc _ ≤ ∑ v ∈ Q \ ArwDensity.shift d w (cube d (side d L)),
                (madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2 v : ℝ) := by
                  exact_mod_cast deliver_le _ _ _ _
            _ ≤ ∑ v ∈ Q, (madeJumps Q (testInput Q ω.1 bd ω.2.1) ω.2 v : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                  fun _ _ _ => Nat.cast_nonneg _
            _ ≤ (Q.card : ℝ) * (D * (L : ℝ) ^ 2) := by
                rw [← nsmul_eq_mul]
                exact Finset.sum_le_card_nsmul _ _ _ fun v hv => (hcount v hv).2
            _ ≤ (2 * L) ^ d * (D * (L : ℝ) ^ 2) := by
                gcongr
                rw [hQ, centred_eq_shift x hL, card_shift_cube]
                exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le (2 * L) 1) d
            _ = 2 ^ d * D * (L : ℝ) ^ (d + 2) := by ring
            _ ≤ L * (L : ℝ) ^ (d + 2) := by
                gcongr
                exact hL₂.trans (by exact_mod_cast (le_max_right L₁ L₂).trans hL₀)
            _ = (L : ℝ) ^ (d + 3) := by ring
        exact_mod_cast h1
    rw [card_shift_cube, Nat.cast_pow, not_lt, div_sub' hm0.ne', abs_div, abs_of_pos hm0,
      div_le_iff₀ hm0] at h
    exact h
  -- the potential of the heights
  have hη : ∀ y ∈ Q, |testEta Q bd ω y - ρ| ≤ R.B + |ρ| := fun y _ => by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (testEta_nonneg Q bd ω y)]
    gcongr
    exact testEta_le Q bd ω y
  have hsum : ∀ w, ∑ y ∈ ArwDensity.shift d w (cube d (side d L)), (testEta Q bd ω y - ρ)
      = ∑ y ∈ ArwDensity.shift d w (cube d (side d L)), testEta Q bd ω y
        - (side d L : ℝ) ^ d * ρ := fun w => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_shift_cube, nsmul_eq_mul, Nat.cast_pow]
  have herrL : err ε L * (L : ℝ) ^ 2 ≤ δ / 2 * (L : ℝ) ^ 2 := by
    gcongr
    exact (hab hε (hL₁ L ((le_max_left L₁ L₂).trans hL₀))).le
  have h1 := herr' ε L hε0.le hL x (fun y => testEta Q bd ω y - ρ) hη
    (fun w hw => by rw [hsum]; exact (abs_le.1 (hmean w hw)).2) z hz
  have h2 := herr' ε L hε0.le hL x (fun y => ρ - testEta Q bd ω y)
    (fun y hy => by rw [abs_sub_comm]; exact hη y hy)
    (fun w hw => by
      have h3 := (abs_le.1 (hmean w hw)).1
      have h4 : ∑ y ∈ ArwDensity.shift d w (cube d (side d L)), (ρ - testEta Q bd ω y)
          = -∑ y ∈ ArwDensity.shift d w (cube d (side d L)), (testEta Q bd ω y - ρ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun y _ => (neg_sub _ _).symm
      rw [h4, hsum]
      linarith) z hz
  rw [← hQ, gpot_sub Q _ _ hz, gpot_const Q ρ hz] at h1 h2
  obtain ⟨r, hr, hb⟩ := hraw z hz
  refine hbad ⟨r, hr, ?_⟩
  have h3 := abs_le.1 hb
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

end HeightStacks.Threshold
