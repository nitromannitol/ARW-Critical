/-
A box is open with probability at least `(1 - o(1)) δ / s`: the local trial succeeds, the box trial
processes as many vertices with the same probability, and the jumps of the long-jump component
among the emitted ones are fewer than `m_*` only with probability `o(δ)`.

Text: line 165.
-/
import LongRange.Seed.OpenCount
import LongRange.Seed.OpenLaw
import LongRange.Tree.CritPiece
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity ProbabilityTheory
open scoped ENNReal

namespace ArwLongrange.StageB

open Open

/-- The mean factor of one child is at most `1` at `l = w / 4`. -/
private lemma score_le {d : ℕ} {lam α r w : ℝ} {K : Set (Site d)}
    [IsProbabilityMeasure (stepLaw d α)] [IsProbabilityMeasure (coin r)]
    [IsProbabilityMeasure (coin (sOf lam))] (hw : 0 ≤ w) (hm : (stepLaw d α).real K + w ≤ 1) :
    ∫⁻ m, score (w / 4) m ∂(coin r).prod ((coin (sOf lam)).prod (kindLaw d α K w)) ≤ 1 := by
  have := BoxRead.kindLaw_prob _ _ _ hw hm
  have h : MeasurePreserving (fun m : BoxMark d => m.2.2)
      ((coin r).prod ((coin (sOf lam)).prod (kindLaw d α K w))) (kindLaw d α K w) :=
    measurePreserving_snd.comp measurePreserving_snd
  set G : Fin 3 → ℝ≥0∞ := fun j => if j = 0 then ENNReal.ofReal (Real.exp (w / 4))
    else if j = 1 then ENNReal.ofReal (Real.exp (-1)) else 1 with hG
  have e : ∫⁻ m, score (w / 4) m ∂(coin r).prod ((coin (sOf lam)).prod (kindLaw d α K w))
      = ∫⁻ q, G q.1 ∂kindLaw d α K w :=
    h.lintegral_comp (f := fun q => G q.1) .of_discrete
  have hp0 : 0 ≤ (stepLaw d α).real K := measureReal_nonneg
  have hrest : 0 ≤ 1 - (stepLaw d α).real K - w := by linarith
  have G0 : G 0 = ENNReal.ofReal (Real.exp (w / 4)) := rfl
  have G1 : G 1 = ENNReal.ofReal (Real.exp (-1)) := rfl
  have G2 : G 2 = 1 := rfl
  rw [e, kind_int, G0, G1, G2, mul_one, ← ofReal_measureReal (measure_ne_top (stepLaw d α) K),
    ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul hw,
    ← ENNReal.ofReal_add (mul_nonneg hp0 (Real.exp_pos _).le) (mul_nonneg hw (Real.exp_pos _).le),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
      (mul_nonneg hw (Real.exp_pos _).le)) hrest]
  refine ENNReal.ofReal_le_one.2 ?_
  have h1 : Real.exp (w / 4) - 1 ≤ w / 2 := by
    have := Real.abs_exp_sub_one_le (x := w / 4) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (show 0 ≤ w / 4 by linarith)] at this
    linarith [le_abs_self (Real.exp (w / 4) - 1)]
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
  have h3 : (stepLaw d α).real K * (Real.exp (w / 4) - 1) ≤ 1 * (w / 2) :=
    mul_le_mul (by linarith) h1 (by linarith [Real.one_le_exp (show 0 ≤ w / 4 by linarith)])
      zero_le_one
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-- The jumps counted are too few only with probability at most `ε ^ H`. -/
private lemma tail {E c α w : ℝ} {b H L m : ℕ} (hE : 0 < E) (hE2 : E ≤ 1 / 2) (hc : 0 < c)
    (hEc : E ≤ c / 48) (hH : b + 1 ≤ H) (hL : L = ⌈E⁻¹ ^ (2 * H)⌉₊) (hm : m = ⌈E⁻¹ ^ H⌉₊)
    (hw : c / 2 * E ^ b ≤ w) (hα : α = w / 4) :
    Real.exp (m - α * ((L : ℝ) - 1)) ≤ E ^ H := by
  set F := E⁻¹ with hF
  have hF2 : 2 ≤ F := by
    rw [hF]
    simpa using inv_anti₀ hE hE2
  have hF1 : 1 ≤ F := one_le_two.trans hF2
  have hEF : E = F⁻¹ := (inv_inv E).symm
  have hFH : 1 ≤ F ^ H := one_le_pow₀ hF1
  have hm' : (m : ℝ) ≤ 2 * F ^ H := by
    have := Nat.ceil_lt_add_one (show 0 ≤ F ^ H by positivity)
    rw [hm]
    linarith
  have hL' : F ^ (2 * H) / 2 ≤ (L : ℝ) - 1 := by
    have h1 : F ^ (2 * H) ≤ L := hL ▸ Nat.le_ceil _
    have h2 : (2 : ℝ) ≤ F ^ (2 * H) := hF2.trans (le_self_pow₀ hF1 (by omega))
    linarith
  have hcF : 48 ≤ c * F ^ (H - b) := by
    have h1 : 48 / c ≤ F := by
      have := inv_anti₀ hE hEc
      rwa [inv_div] at this
    have h2 : F ≤ F ^ (H - b) := le_self_pow₀ hF1 (by omega)
    have h3 := (div_le_iff₀ hc).1 (h1.trans h2)
    linarith
  have hw' : c / 2 / F ^ b ≤ w := by
    rwa [div_eq_mul_inv (c / 2), ← inv_pow, ← hEF]
  have key : 3 * F ^ H ≤ α * ((L : ℝ) - 1) := by
    have e : c / 2 / F ^ b / 4 * (F ^ (2 * H) / 2) = c * F ^ (H - b) * F ^ H / 16 := by
      have : F ^ (2 * H) = F ^ b * (F ^ (H - b) * F ^ H) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      rw [this]
      field_simp
      ring
    have h1 : c / 2 / F ^ b / 4 * (F ^ (2 * H) / 2) ≤ α * ((L : ℝ) - 1) := by
      rw [hα]
      exact mul_le_mul (by linarith) hL' (by positivity)
        (by linarith [show 0 ≤ c / 2 / F ^ b by positivity])
    nlinarith [mul_le_mul_of_nonneg_right hcF (show 0 ≤ F ^ H by positivity)]
  calc Real.exp (m - α * ((L : ℝ) - 1)) ≤ Real.exp (-F ^ H) := Real.exp_le_exp.2 (by linarith)
    _ ≤ (F ^ H)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (F ^ H)])
    _ = E ^ H := by rw [← inv_pow, ← hEF]

/-- The mass of the long-jump component is at least `(c / 2) ε ^ b`. -/
private lemma mass_le {E c α : ℝ} {b : ℕ} (hE : 0 < E) (hE1 : E ≤ 1) (hc : 0 ≤ c) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    c / 2 * E ^ b
      ≤ c * ((2 * ⌊E ^ (-((b : ℝ) / α)) / 2⌋₊ + 1 : ℕ) : ℝ) ^ (-α) := by
  set P := E ^ (-((b : ℝ) / α)) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hE hE1
    (neg_nonpos.2 (div_nonneg (Nat.cast_nonneg _) hα0.le))
  have hM : ((2 * ⌊P / 2⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * P := by
    have := Nat.floor_le (show 0 ≤ P / 2 by positivity)
    push_cast
    linarith
  have h1 := Real.rpow_le_rpow_of_nonpos (z := -α) (by positivity) hM (by linarith)
  have h2 : (2 * P) ^ (-α) = 2 ^ (-α) * E ^ b := by
    rw [Real.mul_rpow zero_le_two (by positivity), hP, ← Real.rpow_mul hE.le,
      show -((b : ℝ) / α) * -α = b by field_simp, Real.rpow_natCast]
  have h3 : (1 / 2 : ℝ) ≤ 2 ^ (-α) := by
    have := Real.rpow_le_rpow_of_exponent_le one_le_two (show (-1 : ℝ) ≤ -α by linarith)
    rwa [Real.rpow_neg_one, inv_eq_one_div] at this
  rw [h2] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hc)
  have := mul_le_mul_of_nonneg_right h3 (mul_nonneg hc (pow_nonneg hE.le b))
  linarith

theorem OpenStep_holds : OpenStep := by
  intro hS hL d hd
  obtain ⟨c₀, hc₀, hS⟩ := hS d hd
  refine ⟨c₀, hc₀, fun c hc lam hlam k h hk hh η hη => ?_⟩
  obtain ⟨αS, hαS, hS⟩ := hS c hc lam hlam k hk
  obtain ⟨αL, δL, hαL, hδL, hL⟩ := hL d hd lam hlam k h hk hh (η / 2) (half_pos hη)
  obtain ⟨αC, C, hαC, hC, hCr⟩ := CritPiece_holds d hd lam hlam h (by omega)
  obtain ⟨-, c₁, C₁, hc₁, hcC, hW⟩ := WalkMassPiece_holds d hd
  have hs0 : 0 < sOf lam := div_pos hlam (by linarith)
  have hs1 := Short.MarkLaws.sOf_lt_one hlam
  have hs' : 0 < min (sOf lam) ((1 - sOf lam) / 2) := lt_min hs0 (by linarith)
  set e₀ := min (1 / 2 : ℝ)
    (min (min (sOf lam) ((1 - sOf lam) / 2) / C) (min (η / (2 * sOf lam)) (c / 48))) with he₀
  have he : 0 < e₀ := lt_min one_half_pos (lt_min (div_pos hs' hC)
    (lt_min (div_pos hη (by linarith)) (div_pos hc.1 (by norm_num))))
  have hC₁ : 0 < C₁ := hc₁.trans_le hcC
  refine ⟨min (min αS αL) (min αC (min (1 / 4) (e₀ / C₁))), min δL ((1 - sOf lam) / 2),
    lt_min (lt_min hαS hαL) (lt_min hαC (lt_min (by norm_num) (div_pos he hC₁))),
    lt_min hδL (by linarith), fun α hα δ hδ => ?_⟩
  obtain ⟨hα0, hα⟩ := hα
  simp only [le_min_iff] at hα
  obtain ⟨⟨haS, haL⟩, haC, ha4, hae⟩ := hα
  obtain ⟨hlo, hhi, hstep, hsum⟩ := hW α ⟨hα0, ha4⟩
  have hE : 0 < eps d α := (mul_pos hc₁ hα0).trans_le hlo
  have hEe : eps d α ≤ e₀ := hhi.trans (by rw [mul_comm]; exact (le_div_iff₀ hC₁).1 hae)
  have hE2 : eps d α ≤ 1 / 2 := hEe.trans (min_le_left _ _)
  have hEs : eps d α ≤ min (sOf lam) ((1 - sOf lam) / 2) / C :=
    hEe.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEη : eps d α ≤ η / (2 * sOf lam) :=
    hEe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hEc : eps d α ≤ c / 48 :=
    hEe.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCE := (le_div_iff₀ hC).1 hEs
  rw [mul_comm] at hCE
  have hcr := abs_le.1 (hCr α ⟨hα0, haC⟩).1
  have hδ0 : 0 ≤ δ := (pow_nonneg hE.le k).trans hδ.1
  have hr0 : 0 ≤ rCrit d lam α h + δ := by
    linarith [hcr.1, hCE.trans (min_le_left _ _)]
  have hr1 : rCrit d lam α h + δ ≤ 1 := by
    linarith [hcr.2, hCE.trans (min_le_right _ _), hδ.2.trans (min_le_right _ _)]
  have hm := (hS α ⟨hα0, haS⟩ _ ⟨hr0, hr1⟩ 0 (by simp)).1
  have hloc := hL α ⟨hα0, haL⟩ δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have := Short.StepLawFacts.prob α (fun y => (hstep y).1) hsum
  have := Short.MarkLaws.coin_prob hr0 hr1
  have := Short.MarkLaws.coin_prob hs0.le hs1.le
  have hw : 0 ≤ c * (boxSide d k α : ℝ) ^ (-α) :=
    mul_nonneg hc.1.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have := BoxRead.kindLaw_prob _ _ _ hw hm
  have hfew := few ((coin (rCrit d lam α h + δ)).prod ((coin (sOf lam)).prod
      (kindLaw d α (shortSteps d k α) (c * (boxSide d k α : ℝ) ^ (-α)))))
    (c * (boxSide d k α : ℝ) ^ (-α) / 4) (score_le hw hm) (by linarith) (seedL d k α)
    (seedEmit d k α)
  have h100 : 100 * (5 * k + 20) ≤ seedB d k := by
    unfold seedB
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ d.succ_pos) (by omega)
  have heven : 2 * (seedB d k / 2) = seedB d k := Nat.two_mul_div_two_of_even
    (even_iff_two_dvd.2 (Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _))
  have htail := tail (c := c) (b := 4 * k + 10) (H := seedB d k / 2) (L := seedL d k α)
    (m := seedEmit d k α) hE hE2 hc.1 hEc (by omega) (by rw [heven]; rfl) rfl
    (mass_le hE (hE2.trans (by norm_num)) hc.1.le hα0 (ha4.trans (by norm_num))) rfl
  have hsmall : eps d α ^ (seedB d k / 2) ≤ η / (2 * sOf lam) * δ := by
    refine (pow_le_pow_of_le_one hE.le (hE2.trans (by norm_num))
      (show k + 1 ≤ seedB d k / 2 by omega)).trans ?_
    rw [pow_succ']
    exact mul_le_mul hEη hδ.1 (pow_nonneg hE.le k) (div_nonneg hη.le (by linarith))
  have hbad := (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hfew).trans
    (htail.trans hsmall)
  have hsub := reduce (K := shortSteps d k α) hr0 hr1 hlam hw hm (seedL d k α)
  have hun : (boxLaw d lam α (rCrit d lam α h + δ) (shortSteps d k α)
        (c * (boxSide d k α : ℝ) ^ (-α))).real {ω | seedL d k α ≤ (state ω (seedL d k α)).1.1.length}
      ≤ openProb d k lam α (rCrit d lam α h + δ) c
        + (boxLaw d lam α (rCrit d lam α h + δ) (shortSteps d k α)
            (c * (boxSide d k α : ℝ) ^ (-α))).real
          {ω | seedL d k α ≤ (state ω (seedL d k α)).1.1.length
            ∧ (state ω (seedL d k α)).2 < seedEmit d k α} := by
    have : IsProbabilityMeasure (boxLaw d lam α (rCrit d lam α h + δ) (shortSteps d k α)
        (c * (boxSide d k α : ℝ) ^ (-α))) := by
      unfold boxLaw
      infer_instance
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    rcases lt_or_ge (state ω (seedL d k α)).2 (seedEmit d k α) with h' | h'
    · exact Or.inr ⟨hω, h'⟩
    · exact Or.inl ⟨hω, h'⟩
  have e : (1 - η) * δ / sOf lam
      = (1 - η / 2) * δ / sOf lam - η / (2 * sOf lam) * δ := by
    field_simp
    ring
  rw [e]
  have hloc' := hloc.trans_eq hsub
  exact sub_le_iff_le_add.2 ((hloc'.trans hun).trans (add_le_add le_rfl hbad))

end ArwLongrange.StageB
