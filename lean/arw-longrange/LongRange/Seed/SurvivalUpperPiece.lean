/-
Survival at `r_h + δ` is at most `(1 + o(1)) δ / s`. Survival is contained in `R ≥ x n` with
`n = ⌊δ^(-2)⌋`; at this scale the density is in the window with `a = 1`, and the limit tail at `x`
tends to `1 / s` as `x → ∞`.

Text: line 159, last sentence.
-/
import LongRange.StageBSeed
import LongRange.WalkMassPiece
import LongRange.Tree.CritPiece
import LongRange.EndPiece

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ArwLongrange
namespace StageB

/-- The limit tail at `a = 1` is at most `1 / s` plus a term of order `x ^ (-1/2)`. -/
private lemma tailLimit_one_le {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    tailLimit lam 1 x ≤ 1 / sOf lam
      + Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi) * (2 * x ^ (-(1 / 2) : ℝ)) := by
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hu0 : 0 < uOf lam := by
    have : sOf lam < 1 := by
      unfold sOf
      exact (div_lt_one (by positivity)).2 (by linarith)
    unfold uOf
    linarith
  unfold tailLimit
  rw [max_eq_left zero_le_one]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hint : ∫ t in Set.Ioi x, t ^ (-(3 / 2) : ℝ) = 2 * x ^ (-(1 / 2) : ℝ) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hx,
      show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num]
    ring
  rw [← hint]
  refine integral_mono_of_nonneg ?_ (integrableOn_Ioi_rpow_of_lt (by norm_num) hx) ?_
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    exact mul_nonneg (Real.rpow_nonneg (hx.trans ht).le _) (Real.exp_pos _).le
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : 0 < t := hx.trans ht
    refine mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (Real.exp_le_one_iff.2 ?_)
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) (by positivity)
    positivity

theorem SurvivalUpperPiece_holds : SurvivalUpperPiece := by
  intro tail d hd lam hlam k h hk hh η hη
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf
    exact (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨α₄, C, hα₄, hC, hcrit⟩ := CritPiece_holds d hd lam hlam h (by omega)
  obtain ⟨-, a₀, a₁, ha₀, ha, hmass⟩ := WalkMassPiece_holds d hd
  have ha₁ : 0 < a₁ := ha₀.trans_le ha
  -- the largest mass is small
  set t : ℝ := min (sOf lam / C) ((1 - sOf lam) / 2 / C) with ht
  have ht0 : 0 < t := by
    have h1 : 0 < 1 - sOf lam := by linarith
    exact lt_min (by positivity) (by positivity)
  set α₀ := min α₄ (min (1 / 4) (t / a₁)) with hα₀
  set δ₀ := (1 - sOf lam) / 2 with hδ₀
  have hα₀0 : 0 < α₀ := lt_min hα₄ (lt_min (by norm_num) (by positivity))
  have hδ₀0 : 0 < δ₀ := by
    rw [hδ₀]
    linarith
  by_contra hcon
  push Not at hcon
  have hm1 : ∀ m : ℕ, (0 : ℝ) < m + 1 := fun m => by positivity
  have hdiv : ∀ (b : ℝ), 0 ≤ b → ∀ m : ℕ, b / (m + 1) ≤ b := fun b hb m =>
    div_le_self hb (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hz : ∀ b : ℝ, Tendsto (fun m : ℕ => b / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    intro b
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b
    simpa only [mul_zero, mul_one_div] using this
  choose α hα δ hδ hθ using fun m : ℕ => hcon (α₀ / (m + 1)) (δ₀ / (m + 1))
    (div_pos hα₀0 (hm1 m)) (div_pos hδ₀0 (hm1 m))
  have hαle : ∀ m, α m ≤ α₀ := fun m => (hα m).2.trans (hdiv _ hα₀0.le m)
  have hαq : ∀ m, α m ∈ Set.Ioc (0 : ℝ) (1 / 4) := fun m =>
    ⟨(hα m).1, (hαle m).trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε0 : ∀ m, 0 < eps d (α m) := fun m =>
    (mul_pos ha₀ (hα m).1).trans_le (hmass _ (hαq m)).1
  have hεt : ∀ m, eps d (α m) ≤ t := by
    intro m
    have h1 := (hαle m).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ ha₁] at h1
    linarith [(hmass _ (hαq m)).2.1]
  have hδ0 : ∀ m, 0 < δ m := fun m => (pow_pos (hε0 m) k).trans_le (hδ m).1
  have hr : ∀ m, rCrit d lam (α m) h + δ m ∈ Set.Icc (0 : ℝ) 1 := by
    intro m
    have h1 := abs_le.1
      (hcrit (α m) ⟨(hα m).1, (hαle m).trans (min_le_left _ _)⟩).1
    have h2 : C * eps d (α m) ≤ sOf lam := by
      have := (hεt m).trans (min_le_left _ _)
      rw [le_div_iff₀ hC] at this
      linarith
    have h3 : C * eps d (α m) ≤ (1 - sOf lam) / 2 := by
      have := (hεt m).trans (min_le_right _ _)
      rw [le_div_iff₀ hC] at this
      linarith
    have h4 := (hδ m).2.trans (hdiv _ hδ₀0.le m)
    rw [hδ₀] at h4
    exact ⟨by linarith [h1.1, hδ0 m], by linarith [h1.2]⟩
  -- the scale
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun m => (hδ0 m).le) (fun m => (hδ m).2) (hz δ₀)
  set n : ℕ → ℕ := fun m => ⌊(δ m ^ 2)⁻¹⌋₊ with hndef
  have hn : Tendsto n atTop atTop := by
    have h1 : Tendsto (fun m => δ m ^ 2) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hδlim.pow 2,
        Eventually.of_forall fun m => pow_pos (hδ0 m) 2⟩
    exact tendsto_nat_floor_atTop.comp h1.inv_tendsto_nhdsGT_zero
  have hnδ : Tendsto (fun m => Real.sqrt (n m) * δ m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m => (n m : ℝ) * δ m ^ 2) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m => 1 - δ m ^ 2)
        (h := fun _ => 1) (by simpa using (hδlim.pow 2).const_sub 1) tendsto_const_nhds
        (fun m => ?_) (fun m => ?_)
      · have hp : 0 < δ m ^ 2 := pow_pos (hδ0 m) 2
        have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (δ m ^ 2)⁻¹) hp
        rw [inv_mul_cancel₀ hp.ne', add_mul, one_mul] at this
        simp only [hndef]
        linarith
      · have hp : 0 < δ m ^ 2 := pow_pos (hδ0 m) 2
        have := mul_le_mul_of_nonneg_right
          (Nat.floor_le (inv_nonneg.2 hp.le)) hp.le
        rwa [inv_mul_cancel₀ hp.ne'] at this
    have h2 := h1.sqrt
    rw [Real.sqrt_one] at h2
    refine h2.congr fun m => ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hδ0 m).le]
  have w : Window d lam k h 1 α n (fun m => rCrit d lam (α m) h + δ m) := by
    refine ⟨?_, hn, fun m => ?_, hr, ?_⟩
    · exact tendsto_nhdsWithin_iff.2
        ⟨squeeze_zero (fun m => (hα m).1.le) (fun m => (hα m).2) (hz α₀),
          Eventually.of_forall fun m => (hα m).1⟩
    · refine (Nat.floor_le (inv_nonneg.2 (sq_nonneg _))).trans ?_
      rw [mul_comm 2 k, pow_mul, inv_pow (eps d (α m)), inv_pow (eps d (α m) ^ k)]
      exact inv_anti₀ (pow_pos (pow_pos (hε0 m) k) 2)
        (pow_le_pow_left₀ (pow_nonneg (hε0 m).le k) (hδ m).1 2)
    · refine hnδ.congr fun m => ?_
      rw [add_sub_cancel_left]
  -- the tail at `x` bounds survival
  have hkey : ∀ x : ℝ, 0 < x → (1 + η) / sOf lam ≤ tailLimit lam 1 x := by
    intro x hx
    have htail := (tail d hd lam hlam k h hk hh 1 α n _ w x hx).2
    have hlow : Tendsto (fun m => (1 + η) / sOf lam * (Real.sqrt (n m) * δ m)) atTop
        (𝓝 ((1 + η) / sOf lam)) := by
      simpa using hnδ.const_mul ((1 + η) / sOf lam)
    refine le_of_tendsto_of_tendsto' hlow htail fun m => ?_
    obtain ⟨-, -, hstep, hsum⟩ := hmass (α m) (hαq m)
    have := Short.EndPiece.law_prob hlam (hr m) (fun y => (hstep y).1) hsum
    have h1 : (1 + η) * δ m / sOf lam
        ≤ (law d lam (α m) (rCrit d lam (α m) h + δ m)).real
          {ω | ENNReal.ofReal (x * n m) ≤ (R ω : ℝ≥0∞)} := by
      refine (hθ m).le.trans (measureReal_mono fun ω hω => ?_)
      have hω' : R ω = ⊤ := hω
      simp [hω']
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (n m))
    refine le_trans (le_of_eq ?_) h2
    ring
  have hlim : Tendsto (fun x : ℝ => 1 / sOf lam
      + Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi) * (2 * x ^ (-(1 / 2) : ℝ)))
      atTop (𝓝 (1 / sOf lam)) := by
    simpa using (((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).const_mul 2).const_mul
      (Real.sqrt (uOf lam / sOf lam) / (2 * Real.sqrt Real.pi))).const_add (1 / sOf lam)
  have hfin : (1 + η) / sOf lam ≤ 1 / sOf lam := by
    refine ge_of_tendsto hlim ?_
    refine (eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_
    exact (hkey x hx).trans (tailLimit_one_le hlam hx)
  rw [div_le_div_iff_of_pos_right hs0] at hfin
  linarith

end StageB
end ArwLongrange
