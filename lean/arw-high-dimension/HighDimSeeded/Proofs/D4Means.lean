/-
The last display of the proof of `d4:lem:expansion` (l.265): `D4MeansStmt`. Conservation of
particles, the releases and the two estimates of the returns give the identity at full history;
the lemma on the two depths replaces the full history by depth four.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology NNReal

namespace ArwHighDim.Seeded

private lemma tauOf_tendsto : Tendsto tauOf atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (2 * d : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  exact (tendsto_const_nhds.div_atTop h).congr fun d => rfl

private lemma tauOf_nonneg (d : ℕ) : 0 ≤ tauOf d := by unfold tauOf; positivity

/-- The sum over all releases, split into the first one and the later ones. -/
private lemma tsum_split {α : Type} (f : α → ℕ → ℝ)
    (hf : Summable fun z : α × ℕ => f z.1 (z.2 + 1)) :
    ∑' z : α × ℕ, f z.1 (z.2 + 1)
      = (∑' v, f v 1) + ∑' z : α × ℕ, f z.1 (z.2 + 2) := by
  have hg : Summable fun z : α × ℕ => f z.1 (z.2 + 2) := by
    refine hf.comp_injective (i := fun z : α × ℕ => (z.1, z.2 + 1)) fun a b h => ?_
    simp only [Prod.mk.injEq, add_left_inj] at h
    exact Prod.ext h.1 h.2
  have h0 : Summable fun v => f v 1 :=
    hf.comp_injective (i := fun v => (v, 0)) fun a b h => (Prod.mk.inj h).1
  have hfib : ∀ v, ∑' j, f v (j + 1) = f v 1 + ∑' j, f v (j + 2) := fun v =>
    (hf.prod_factor v).tsum_eq_zero_add
  rw [hf.tsum_prod, hg.tsum_prod]
  simp only [hfib]
  exact h0.tsum_add hg.prod

set_option maxHeartbeats 400000 in
-- one proof normalises several long polynomial identities and bounds
theorem D4MeansStmt_holds : D4MeansStmt := by
  intro hCons hRel hFirst hLater hHist lam hlam p hp hp8
  obtain ⟨C1, ρ1, d1, hρ1, h1⟩ := hCons lam hlam p hp hp8
  obtain ⟨C2, ρ2, d2, hρ2, h2⟩ := hRel lam hlam p hp hp8
  obtain ⟨C3, ρ3, d3, hρ3, h3⟩ := hFirst lam hlam p hp hp8
  obtain ⟨C4, ρ4, d4, hρ4, h4⟩ := hLater lam hlam p hp hp8
  obtain ⟨CH, δ, hδ, d5, h5⟩ := hHist lam hlam 2 4 (by norm_num) (by norm_num) p hp hp8
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by unfold sOf; rw [div_lt_one (by linarith)]; linarith
  set s := sOf lam with hs
  set u := uOf lam with hu
  set ρ := min (min (min ρ1 ρ2) (min ρ3 ρ4)) (min δ 1) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min (lt_min hρ1 hρ2) (lt_min hρ3 hρ4)) (lt_min hδ one_pos)
  -- the main term is bounded near `s`
  set F : ℝ × ℝ → ℝ := fun z => s - z.1 + s * u * (p ^ 2 * (u + z.1) * z.2
    + (p ^ 3 * (z.1 * s - z.1 * (u + z.1) + z.1 * (s - z.1) - u * z.1)
      + p ^ 4 * ((u ^ 2 + z.1) * (u + z.1) + (u + z.1) ^ 3 + u * (u + z.1) ^ 2)) * z.2 ^ 2)
    with hF
  obtain ⟨K, hK⟩ : ∃ K, ∀ z ∈ Set.Icc (s - 1) (s + 1) ×ˢ Set.Icc (0 : ℝ) 1, ‖F z‖ ≤ K :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (by rw [hF]; fun_prop)
  set E := |C3| + |C4| with hE
  have hE0 : 0 ≤ E := by positivity
  set M := 2 * (1 + K + E) with hM
  set C := E + (2 * |CH| + 2 * (1 + |M|) * |CH|) with hC
  have hsmall : ∀ᶠ d in atTop, tauOf d ≤ 1 ∧ |CH| * tauOf d ^ 3 ≤ 1 / 2 := by
    refine (tauOf_tendsto.eventually (eventually_le_nhds one_pos)).and ?_
    have : Tendsto (fun d => |CH| * tauOf d ^ 3) atTop (𝓝 0) := by
      simpa using (tauOf_tendsto.pow 3).const_mul |CH|
    exact this.eventually (eventually_le_nhds (by norm_num))
  obtain ⟨d6, h6⟩ := eventually_atTop.1 hsmall
  refine ⟨C, ρ, max (max (max d1 d2) (max d3 d4)) (max d5 d6), hρpos, fun d hd r hr => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨⟨hd1, hd2⟩, hd3, hd4⟩, hd5, hd6⟩ := hd
  have hr1 : |r - s| ≤ ρ1 :=
    hr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hr2 : |r - s| ≤ ρ2 :=
    hr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hr3 : |r - s| ≤ ρ3 :=
    hr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr4 : |r - s| ≤ ρ4 :=
    hr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr5 : |r - s| ≤ δ := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr6 : |r - s| ≤ 1 := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, _, hT1, hcons⟩ := h1 d hd1 r hr1
  obtain ⟨hsum, hX⟩ := h2 d hd2 r hr2
  have hfirst := h3 d hd3 r hr3
  have hlater := h4 d hd4 r hr4
  obtain ⟨hτ1, hτ3⟩ := h6 d hd6
  have hτ0 := tauOf_nonneg d
  obtain ⟨⟨_, _, hTT⟩, ⟨_, _, hJJ⟩⟩ := h5 d hd5 r
    ⟨by linarith [(abs_le.1 hr5).1], by linarith [(abs_le.1 hr5).2]⟩
  dsimp only at hfirst ⊢
  simp only [← hs, ← hu] at hfirst hlater hcons hX ⊢
  have hJ0 : 0 ≤ Jm d lam r p := ENNReal.toReal_nonneg
  set T := Tm d lam r p with hT
  set J := Jm d lam r p with hJ
  set T4 := (newMean d lam (4 : ℕ∞) r p).toReal with hT4
  set J4 := (jumpMean d lam (4 : ℕ∞) r p).toReal with hJ4
  replace hTT : |T - T4| ≤ |CH| * tauOf d ^ 3 :=
    hTT.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ0 _))
  replace hJJ : |J - J4| ≤ |CH| * tauOf d ^ 3 :=
    hJJ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ0 _))
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT1
  have hT40 : 1 / 2 ≤ T4 := by
    have := (abs_le.1 hTT).2
    linarith
  have hT4p : 0 < T4 := lt_of_lt_of_le (by norm_num) hT40
  clear_value T J T4 J4
  -- the identity at full history
  rw [tsum_split (fun v j => pRel d lam r p v j) hsum] at hX
  set A := ∑' v : Site d, pRel d lam r p v 1 with hA
  set B := ∑' z : Site d × ℕ, pRel d lam r p z.1 (z.2 + 2) with hB
  set F0 := F (r, tauOf d) with hF0
  have hmain : |Xm d lam r p / T - (F0 - (s - r))| ≤ E * tauOf d ^ 3 := by
    have e : Xm d lam r p / T - (F0 - (s - r))
        = s * ((A / T - (u * p ^ 2 * (u + r) * tauOf d
            + (u * p ^ 3 * (r * s - r * (u + r) + r * (s - r) - u * r)
              + u * p ^ 4 * ((u ^ 2 + r) * (u + r) + (u + r) ^ 3)) * tauOf d ^ 2))
          + (B / T - u ^ 2 * p ^ 4 * (u + r) ^ 2 * tauOf d ^ 2)) := by
      rw [hX, hF0, hF]
      ring
    rw [e, abs_mul, abs_of_pos hs0]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs1.le).trans ((abs_add_le _ _).trans ?_)
    rw [hE, add_mul |C3|]
    exact add_le_add
      (hfirst.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ0 _)))
      (hlater.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hτ0 _)))
  have hid : 1 / T - (1 - p) * (J / T) - F0 = Xm d lam r p / T - (F0 - (s - r)) := by
    field_simp
    linear_combination hcons
  -- `J / T` is bounded
  have hF0K : |F0| ≤ K := by
    have := hK (r, tauOf d) ⟨⟨by linarith [(abs_le.1 hr6).1], by linarith [(abs_le.1 hr6).2]⟩,
      hτ0, hτ1⟩
    simpa [Real.norm_eq_abs] using this
  have hJT : |J / T| ≤ |M| := by
    have h1T : 1 / T ≤ 1 := by rw [div_le_one hT0]; exact hT1
    have hEτ : E * tauOf d ^ 3 ≤ E := mul_le_of_le_one_right hE0 (pow_le_one₀ hτ0 hτ1)
    have h7 := (abs_le.1 (hmain.trans hEτ)).1
    have h8 := (abs_le.1 hF0K).1
    have h9 : (1 - p) * (J / T) ≤ 1 + K + E := by
      have hrs := (abs_le.1 hr6).2
      linarith
    have h10 : 0 ≤ J / T := div_nonneg hJ0 hT0.le
    have h11 : (1 / 2) * (J / T) ≤ (1 - p) * (J / T) :=
      mul_le_mul_of_nonneg_right (by linarith) h10
    rw [abs_of_nonneg h10]
    exact le_trans (by rw [hM]; linarith) (le_abs_self M)
  -- from full history to depth four
  have hTinv : |1 / T4 - 1 / T| ≤ 2 * |CH| * tauOf d ^ 3 := by
    have e : 1 / T4 - 1 / T = (T - T4) / (T4 * T) := by field_simp
    have hden : 1 / 2 ≤ T4 * T := le_trans hT40 (le_mul_of_one_le_right hT4p.le hT1)
    rw [e, abs_div, abs_of_pos (mul_pos hT4p hT0), div_le_iff₀ (mul_pos hT4p hT0)]
    refine hTT.trans ?_
    have h0 : 0 ≤ |CH| * tauOf d ^ 3 := mul_nonneg (abs_nonneg _) (pow_nonneg hτ0 _)
    linarith [mul_le_mul_of_nonneg_left hden h0]
  have hJT4 : |J4 / T4 - J / T| ≤ 2 * (1 + |M|) * |CH| * tauOf d ^ 3 := by
    have e : J4 / T4 - J / T = ((J4 - J) + J / T * (T - T4)) / T4 := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hT4p, div_le_iff₀ hT4p]
    have h0 : 0 ≤ |CH| * tauOf d ^ 3 := mul_nonneg (abs_nonneg _) (pow_nonneg hτ0 _)
    have hnum : |(J4 - J) + J / T * (T - T4)| ≤ (1 + |M|) * (|CH| * tauOf d ^ 3) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_sub_comm J4 J, abs_mul, add_mul, one_mul]
      exact add_le_add hJJ (mul_le_mul hJT hTT (abs_nonneg _) (abs_nonneg _))
    have h1M : 0 ≤ (1 + |M|) * (|CH| * tauOf d ^ 3) := mul_nonneg (by positivity) h0
    linarith [mul_le_mul_of_nonneg_left hT40 h1M]
  have hfinal : 1 / T4 - (1 - p) * (J4 / T4) - F0
      = (1 / T - (1 - p) * (J / T) - F0) + (1 / T4 - 1 / T)
        - (1 - p) * (J4 / T4 - J / T) := by ring
  have hgoal : |1 / T4 - (1 - p) * (J4 / T4) - F0| ≤ C * tauOf d ^ 3 := by
    rw [hfinal, hid, hC, add_mul E, add_mul (2 * |CH|), ← add_assoc]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmain hTinv)) ?_)
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hJT4
  exact hgoal

end ArwHighDim.Seeded
