import ArwDensity.Tails
/-!
Densities of boxes converge in probability under the wired laws.
-/

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

variable {d : ℕ} {lam : ℝ}

theorem boxFluct_tendsto (hd : 1 ≤ d) (hlam : 0 < lam) (m : ℝ)
    (hm : Tendsto (fun k => meanDens d lam (box d k)) atTop (𝓝 m)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => boxFluct d lam n m ε) atTop (𝓝 0) := by
  intro ε hε
  have hF := family_wired (d := d) hd hlam
  have hcard : ∀ n, (0 : ℝ) < (box d n).card := fun n => by
    exact_mod_cast Finset.card_pos.mpr ⟨_, (origin d n).2⟩
  have hX : ∀ (n : ℕ) (y : box d n → Bool),
      0 ≤ (occ y : ℝ) / (box d n).card ∧ (occ y : ℝ) / (box d n).card ≤ 1 := by
    intro n y
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hcard n).le, (div_le_one (hcard n)).mpr ?_⟩
    have : occ y ≤ (box d n).card :=
      (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, Fintype.card_coe])
    exact_mod_cast this
  have hmean : Tendsto (fun n => ∑ y, wired d lam (box d n) y *
      ((occ y : ℝ) / (box d n).card)) atTop (𝓝 m) := by
    refine hm.congr fun n => ?_
    simp only [meanDens, meanCount, Finset.sum_div, mul_div_assoc]
  have hlow := lower_tail hd hlam m hm
  have hup := upper_of_lower (fun n => wired d lam (box d n))
    (fun n y => (occ y : ℝ) / (box d n).card) m (fun n => hF.nonneg _) (fun n => hF.sum_one _)
    hX hmean hlow ε hε
  have h := (hlow ε hε).add hup
  rw [add_zero] at h
  refine squeeze_zero (fun n => Finset.sum_nonneg fun y _ => hF.nonneg _ y) (fun n => ?_) h
  unfold boxFluct
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h0 := hF.nonneg (box d n) y
  split_ifs with h1 h2 h3 h3 <;> try linarith
  rcases lt_abs.mp h1 with h4 | h4
  · exact absurd (by linarith) h3
  · exact absurd (by linarith) h2

theorem density_exists_prob : DensityExistsProb := by
  intro d lam hd hlam μ hμ
  exact boxFluct_tendsto hd hlam _ (mean_box _ (family_wired hd hlam) μ hμ hd)

#print axioms density_exists_prob

end ArwDensity
