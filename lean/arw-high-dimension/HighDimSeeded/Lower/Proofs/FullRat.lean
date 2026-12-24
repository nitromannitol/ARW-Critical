/-
`FullRatStmt` (o.492-495): the means with full history are the rational forms up to `τ^(q+1)`.
The rational forms of `T_h` and `J_h` tend to `1 / (1 - p)`, which keeps the denominators of the
two quotients away from zero; then the comparison with depth `h` carries over to the quotients.
-/
import HighDimSeeded.Lower.Cuts.Calib

set_option autoImplicit false

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Topology

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- The quotients `(1 - a J) / T` of two close pairs are close. -/
private lemma quot_close {a T T' J J' e : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : 1 / 2 ≤ T)
    (hT' : 3 / 4 ≤ T') (hJ' : 0 ≤ J') (hJ'2 : J' ≤ 2) (h1 : |T - T'| ≤ e) (h2 : |J - J'| ≤ e) :
    |(1 - a * J) / T - (1 - a * J') / T'| ≤ 5 * e := by
  have hT0 : 0 < T := by linarith
  have hT'0 : 0 < T' := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans h1
  have eq : (1 - a * J) / T - (1 - a * J') / T'
      = (T' - T) * (1 - a * J') / (T * T') - a * (J - J') / T := by
    field_simp
    ring
  have hb : |1 - a * J'| ≤ 1 := by
    have h3 : a * J' ≤ 2 := (mul_le_of_le_one_left hJ' ha1).trans hJ'2
    have h4 : 0 ≤ a * J' := mul_nonneg ha hJ'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have first : |(T' - T) * (1 - a * J') / (T * T')| ≤ 3 * e := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hT0 hT'0), div_le_iff₀ (mul_pos hT0 hT'0),
      abs_sub_comm]
    have h5 : |T - T'| * |1 - a * J'| ≤ e := (mul_le_of_le_one_right (abs_nonneg _) hb).trans h1
    have h6 : 1 / 3 ≤ T * T' := by nlinarith
    nlinarith
  have second : |a * (J - J') / T| ≤ 2 * e := by
    rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hT0, div_le_iff₀ hT0]
    have h5 : a * |J - J'| ≤ e := (mul_le_of_le_one_left (abs_nonneg _) ha1).trans h2
    nlinarith
  rw [eq]
  exact (abs_sub _ _).trans (by linarith)

theorem FullRatStmt_holds : FullRatStmt := by
  intro full lam hlam q h hq hh Δ NT NJ hform z p hz hp hp8
  obtain ⟨hΔ0, hNT0, hNJ0, δ₁, hδ₁, d₁, hrat⟩ := hform
  obtain ⟨C, δ₂, hδ₂, d₂, hfull⟩ := full lam hlam q h hq hh p hp hp8
  have hus : uOf lam + sOf lam = 1 := by
    have : (1 : ℝ) + lam ≠ 0 := by positivity
    unfold uOf sOf
    field_simp
    ring
  have hr : Tendsto (fun d => sOf lam + z * tauOf d) atTop (𝓝 (sOf lam)) := by
    simpa using (tendsto_tauOf.const_mul z).const_add (sOf lam)
  have hlim : ∀ P : MvPolynomial (Fin 3) ℝ,
      Tendsto (fun d => ev P (sOf lam + z * tauOf d) p (tauOf d)) atTop
        (𝓝 (ev P (sOf lam) p 0)) := by
    intro P
    have h := Tendsto.comp ((continuous_ev P p).tendsto (sOf lam, (0 : ℝ)))
      (hr.prodMk_nhds tendsto_tauOf)
    exact h
  have hΔ : Tendsto (fun d => ev Δ (sOf lam + z * tauOf d) p (tauOf d)) atTop (𝓝 (1 - p)) := by
    have := hlim Δ
    rwa [hΔ0, hus, mul_one] at this
  have hNT : Tendsto (fun d => ev NT (sOf lam + z * tauOf d) p (tauOf d)) atTop (𝓝 1) := by
    have := hlim NT
    rwa [hNT0] at this
  have hNJ : Tendsto (fun d => ev NJ (sOf lam + z * tauOf d) p (tauOf d)) atTop (𝓝 1) := by
    have := hlim NJ
    rwa [hNJ0, hus] at this
  have ha : (0 : ℝ) < 1 - p := by linarith
  have hlow : (3 : ℝ) / 4 < 1 / (1 - p) := by
    rw [lt_div_iff₀ ha]
    linarith
  have hup : 1 / (1 - p) < 2 := by
    rw [div_lt_iff₀ ha]
    linarith
  have he : Tendsto (fun d => C * tauOf d ^ (q + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_tauOf.pow (q + 1)).const_mul C
  have hwin : ∀ δ : ℝ, 0 < δ → ∀ᶠ d in atTop,
      sOf lam + z * tauOf d ∈ Set.Icc (sOf lam - δ) (sOf lam + δ) := fun δ hδ =>
    hr.eventually_mem (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨d₀, hev⟩ := eventually_atTop.1 <| (hwin δ₁ hδ₁).and <| (hwin δ₂ hδ₂).and <|
    (hΔ.eventually_const_lt ha).and <| (hNJ.eventually_const_lt zero_lt_one).and <|
    ((hNT.div hΔ ha.ne').eventually_const_lt hlow).and <|
    ((hNJ.div hΔ ha.ne').eventually_lt_const hup).and <|
    (hNT.eventually_const_lt zero_lt_one).and <|
    he.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨5 * C, max d₀ (max d₁ d₂), fun d hd => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨hw1, hw2, hD, hM, hTh, hJh, hN, hsmall⟩ := hev d hd.1
  intro τ r
  obtain ⟨⟨-, -, hT⟩, -, -, hJ⟩ := hfull d hd.2.2 r hw2
  obtain ⟨hTr, hJr⟩ := ((hrat d hd.2.1).2 r hw1 p ⟨hp.le, by linarith⟩).2 hD
  simp only [Pi.div_apply] at hTh hJh
  change (3 : ℝ) / 4 < ev NT r p τ / ev Δ r p τ at hTh
  change ev NJ r p τ / ev Δ r p τ < 2 at hJh
  change 0 < ev Δ r p τ at hD
  change 0 < ev NJ r p τ at hM
  change 0 < ev NT r p τ at hN
  change C * τ ^ (q + 1) < 1 / 4 at hsmall
  change newMean d lam h r p = ENNReal.ofReal (ev NT r p τ / ev Δ r p τ) at hTr
  change jumpMean d lam h r p = ENNReal.ofReal (ev NJ r p τ / ev Δ r p τ) at hJr
  change |_| ≤ C * τ ^ (q + 1) at hT
  change |_| ≤ C * τ ^ (q + 1) at hJ
  rw [hTr, ENNReal.toReal_ofReal (by linarith)] at hT
  rw [hJr, ENNReal.toReal_ofReal (div_pos hM hD).le] at hJ
  have hT2 : 1 / 2 ≤ (newMean d lam ⊤ r p).toReal := by
    have := (abs_le.1 hT).1
    linarith
  refine ⟨hT2, ?_⟩
  have eq : (ev Δ r p τ - (1 - p) * ev NJ r p τ) / ev NT r p τ
      = (1 - (1 - p) * (ev NJ r p τ / ev Δ r p τ)) / (ev NT r p τ / ev Δ r p τ) := by
    have h1 := hD.ne'
    have h2 := hN.ne'
    field_simp
  rw [eq, mul_assoc]
  exact quot_close ha.le (by linarith) hT2 hTh.le (div_pos hM hD).le hJh.le hT hJ

end ArwHighDim.Seeded.Lower.LowerCut
