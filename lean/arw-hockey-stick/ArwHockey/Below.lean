import ArwHockey.Box
import ArwDensity.MuDensity
import ArwDensity.LossBelow

/-!
Below the threshold the mean density after stabilizing Poisson input on the boxes of side `L`
tends to the density of the input.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology NNReal

namespace ArwHockey

/-- The sites at distance more than `R` from the boundary have asymptotically full share. -/
lemma inner_share_vbox (d R : ℕ) :
    Tendsto (fun L => ((inner d R (vbox d L)).card : ℝ) / ((vbox d L).card : ℝ))
      atTop (𝓝 1) := by
  refine inner_share_of_side R (2 * R) (vbox d) (fun L => L) tendsto_id (vbox_card d)
    fun L hL => ?_
  have hsub : Finset.Icc (fun _ : Fin d => (R : ℤ) + 1) (fun _ => (L : ℤ) - R)
      ⊆ inner d R (vbox d L) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    refine Finset.mem_filter.mpr ⟨?_, fun y hy => ?_⟩
    · refine Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩
      · have h1 : (R : ℤ) + 1 ≤ x i := hx.1 i
        show (1 : ℤ) ≤ x i
        omega
      · have h2 : x i ≤ (L : ℤ) - R := hx.2 i
        show x i ≤ (L : ℤ)
        omega
    · have hy' := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
      refine Finset.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩ <;> rw [Pi.add_apply]
      · have h1 : (R : ℤ) + 1 ≤ x i := hx.1 i
        have := hy' i
        show (1 : ℤ) ≤ x i + y i
        omega
      · have h2 : x i ≤ (L : ℤ) - R := hx.2 i
        have := hy' i
        show x i + y i ≤ (L : ℤ)
        omega
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  simp only [Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem belowDensity : BelowDensity := by
  intro d lam hd hlam r hr
  have hp : Family d (fun V => mu d lam V r) := family_mu hd hlam r
  obtain ⟨ρ, _, _, _, hle, ht⟩ := muDensity_holds d lam hd hlam r
  have hρ : ρ = (r : ℝ) := by
    have h := (lossBelow_holds d lam hd hlam r hr).const_sub (r : ℝ)
    rw [sub_zero] at h
    refine tendsto_nhds_unique ht (h.congr fun n => ?_)
    have hc : ((box d n).card : ℝ) ≠ 0 := by
      have : (box d n).Nonempty := ⟨_, (origin d n).2⟩
      exact_mod_cast this.card_pos.ne'
    unfold lossM
    rw [sub_div, mul_div_cancel_right₀ _ hc, sub_sub_cancel]
  rw [hρ] at hle ht
  have hup : ∀ L : ℕ, 1 ≤ L → meanCount (mu d lam (vbox d L) r) / (L : ℝ) ^ d ≤ (r : ℝ) := by
    intro L hL
    have hn : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    rw [div_le_iff₀ hn, meanCount_eq_sum_oneSite (fun V => mu d lam V r)]
    refine (Finset.sum_le_sum fun x _ => hle (vbox d L) x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, vbox_card, mul_comm,
      Nat.cast_pow]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  swap
  · filter_upwards [eventually_ge_atTop 1] with L hL
    exact (hup L hL).trans_lt hb
  obtain ⟨R, hR⟩ : ∃ R : ℕ, b < oneSite d (fun V => mu d lam V r) (box d R) (origin d R) := by
    by_contra hcon
    push Not at hcon
    refine absurd hb (not_lt.mpr (le_of_tendsto' ht fun n => ?_))
    have hc : (0 : ℝ) < ((box d n).card : ℝ) := by
      have : (box d n).Nonempty := ⟨_, (origin d n).2⟩
      exact_mod_cast this.card_pos
    rw [div_le_iff₀ hc, meanCount_eq_sum_oneSite (fun V => mu d lam V r)]
    refine (Finset.sum_le_sum (g := fun _ => b) fun x _ => ?_).trans (le_of_eq ?_)
    · obtain ⟨m, hm⟩ := MuDensityAux.oneSite_le_box hp (box d n) x
      exact hm.trans (hcon m)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm]
  set a := oneSite d (fun V => mu d lam V r) (box d R) (origin d R) with ha
  have hlow : ∀ L : ℕ, a * (((inner d R (vbox d L)).card : ℝ) / ((vbox d L).card : ℝ))
      ≤ meanCount (mu d lam (vbox d L) r) / ((vbox d L).card : ℝ) := by
    intro L
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : inner d R (vbox d L) ⊆ vbox d L := Finset.filter_subset _ _
    have h1 : ∑ x : vbox d L, (if (x : Site d) ∈ inner d R (vbox d L) then a else 0)
        = a * ((inner d R (vbox d L)).card : ℝ) := by
      rw [Finset.sum_coe_sort (vbox d L)
        (fun x => if x ∈ inner d R (vbox d L) then a else 0), Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [meanCount_eq_sum_oneSite (fun V => mu d lam V r), ← h1]
    refine Finset.sum_le_sum fun x _ => ?_
    split
    · next hx => exact MuDensityAux.box_le_oneSite hp R _ x hx
    · exact MuDensityAux.oneSite_nonneg hp _ _
  have h := (inner_share_vbox d R).const_mul a
  rw [mul_one] at h
  filter_upwards [h.eventually_const_lt hR] with L hL
  have h2 := hL.trans_le (hlow L)
  rwa [vbox_card, Nat.cast_pow] at h2

#print axioms belowDensity

end ArwHockey
