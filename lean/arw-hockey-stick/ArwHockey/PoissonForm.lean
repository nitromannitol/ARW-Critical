import ArwHockey.Box
import ArwHockey.PoissonSums

/-!
The Poisson formulation: the number of additions is a Poisson number.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory
open scoped Topology NNReal

namespace ArwHockey

theorem poissonPiece : PoissonPiece := by
  intro hMix hM hH d lam hd hlam t
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hV := vbox_nonempty d hL
    have h := hMix d lam hd hlam _ hV t (fun y => |frac y - curve d lam (t : ℝ)|)
    refine ha.trans_le ?_
    have h0 : 0 ≤ ∑ y, |frac y - curve d lam (t : ℝ)| * mu d lam (vbox d L) t y :=
      h.nonneg fun k => mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun y _ =>
        mul_nonneg (abs_nonneg _) ((hM d lam hd hlam _ hV k).1.1 y))
    simpa only [mul_comm] using h0
  · set η : ℝ := a / 4 with hη
    have hη0 : 0 < η := by positivity
    have hsmall : Tendsto (fun L : ℕ => (t : ℝ) / (L : ℝ) ^ d / η) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := (t : ℝ))).div_atTop (tendsto_volume hd)).div_const η
      simpa using this
    filter_upwards [eventually_ge_atTop 1, hH d lam hd hlam η hη0,
      hsmall.eventually_lt_const hη0] with L hL hmean hvar
    have hV := vbox_nonempty d hL
    have hn : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    set n : ℝ := (L : ℝ) ^ d with hndef
    set r : ℝ≥0 := ((vbox d L).card : ℝ≥0) * t with hr
    have hrn : (r : ℝ) = n * t := by
      rw [hr, vbox_card]
      push_cast
      rw [hndef]
    have h := hMix d lam hd hlam _ hV t (fun y => |frac y - curve d lam (t : ℝ)|)
    have hbound : HasSum (fun k : ℕ => (poissonMeasure r).real {k} * (η + η) +
          (poissonMeasure r).real {k} * ((k : ℝ) - r) ^ 2 * (1 / (n ^ 2 * η)))
        (1 * (η + η) + r * (1 / (n ^ 2 * η))) :=
      ((hasSum_poisson r).mul_right _).add ((hasSum_poisson_dev r).mul_right _)
    have hle : ∑ y, |frac y - curve d lam (t : ℝ)| * mu d lam (vbox d L) t y ≤
        1 * (η + η) + r * (1 / (n ^ 2 * η)) := by
      refine hasSum_le (fun k => ?_) h hbound
      rw [mul_assoc, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      obtain ⟨⟨hnn, hsum⟩, _⟩ := hM d lam hd hlam _ hV k
      have h1 : ∑ y, |frac y - curve d lam (t : ℝ)| * chain d lam (vbox d L) k y ≤
          η + |(k : ℝ) / n - t| := by
        have h2 : ∀ y : vbox d L → Bool,
            |frac y - curve d lam (t : ℝ)| * chain d lam (vbox d L) k y ≤
              chain d lam (vbox d L) k y * |frac y - curve d lam ((k : ℝ) / n)| +
                chain d lam (vbox d L) k y * |(k : ℝ) / n - t| := fun y => by
          rw [mul_comm, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hnn y)
          refine (abs_sub_le _ (curve d lam ((k : ℝ) / n)) _).trans ?_
          exact add_le_add le_rfl (curve_sub_curve_le d lam _ _)
        refine (Finset.sum_le_sum fun y _ => h2 y).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
        exact add_le_add (hmean k) le_rfl
      have h3 : |(k : ℝ) / n - t| ≤ η + ((k : ℝ) - r) ^ 2 * (1 / (n ^ 2 * η)) := by
        have e : ((k : ℝ) - r) ^ 2 * (1 / (n ^ 2 * η)) = ((k : ℝ) / n - t) ^ 2 / η := by
          rw [hrn]
          field_simp
        rw [e]
        set x := (k : ℝ) / n - t
        rcases le_total |x| η with hx | hx
        · exact hx.trans (le_add_of_nonneg_right (by positivity))
        · refine le_trans ?_ (le_add_of_nonneg_left hη0.le)
          rw [le_div_iff₀ hη0, ← sq_abs x, sq]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      linarith
    have he : r * (1 / (n ^ 2 * η)) = (t : ℝ) / n / η := by
      rw [hrn]
      field_simp
    rw [he, one_mul] at hle
    have h4 : ∑ y, mu d lam (vbox d L) t y * |frac y - curve d lam (t : ℝ)| ≤
        η + η + (t : ℝ) / n / η := by simpa only [mul_comm] using hle
    refine h4.trans_lt ?_
    rw [hη] at hvar ⊢
    linarith

#print axioms poissonPiece

end ArwHockey
