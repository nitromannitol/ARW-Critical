import ArwHockey.Box
import ArwHockey.Counts
import ArwHockey.PoissonSums
import ArwDensity.DensityConjectureFinal

/-!
The mean density after `⌊n rhoC⌋` additions tends to the threshold `rhoC`.
-/

open Filter MeasureTheory ArwMonotonicity ArwDensity ProbabilityTheory
open scoped Topology NNReal

namespace ArwHockey

theorem deficitPiece : DeficitPiece := by
  intro hW hM hO hMix hB d lam hd hlam
  set z : ℝ := (rhoC d lam : ℝ) with hz
  have hz0 : 0 < z := by
    have h := (density_conjecture_holds d lam hd hlam).1
    exact_mod_cast h
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  swap
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hV := vbox_nonempty d hL
    have hn : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    refine lt_of_le_of_lt ?_ ha
    rw [div_le_iff₀ hn]
    refine (meanCount_chain_le hW hO hd hlam hV _).trans_eq ?_
    rw [vbox_card, Nat.cast_pow, mul_comm]
  set r : ℝ := (max a 0 + z) / 2 with hr
  have hmax : max a 0 < z := max_lt ha hz0
  have hr0 : 0 < r := by
    have := le_max_right a 0
    positivity
  have har : a < r := by
    have := le_max_left a 0
    rw [hr]
    linarith
  have hrz : r < z := by
    rw [hr]
    linarith
  set s : ℝ≥0 := ⟨r, hr0.le⟩ with hs
  have hsr : (s : ℝ) = r := rfl
  have hsz : s < rhoC d lam := by
    rw [← NNReal.coe_lt_coe]
    exact hrz
  set C : ℝ := z * r / (z - r) ^ 2 with hC
  have herr : Tendsto (fun L : ℕ => meanCount (mu d lam (vbox d L) s) / (L : ℝ) ^ d -
      C / (L : ℝ) ^ d) atTop (𝓝 r) := by
    have h := (hB d lam hd hlam s hsz).sub
      ((tendsto_const_nhds (x := C)).div_atTop (tendsto_volume hd))
    simpa [hsr] using h
  filter_upwards [eventually_ge_atTop 1, herr.eventually_const_lt har] with L hL hlow
  have hV := vbox_nonempty d hL
  have hn : (0 : ℝ) < (L : ℝ) ^ d := by positivity
  set n : ℝ := (L : ℝ) ^ d with hndef
  set m : ℕ := ⌊n * z⌋₊ with hm
  set b : ℕ → ℝ := fun k => meanCount (chain d lam (vbox d L) k) with hb
  set q : ℝ≥0 := ((vbox d L).card : ℝ≥0) * s with hq
  have hqr : (q : ℝ) = n * r := by
    rw [hq, vbox_card]
    push_cast
    rw [hsr, hndef]
  have hbz : ∀ k, b k ≤ n * z := fun k => by
    refine (meanCount_chain_le hW hO hd hlam hV k).trans_eq ?_
    rw [vbox_card, Nat.cast_pow]
  have hb0 : 0 ≤ b m := Finset.sum_nonneg fun y _ =>
    mul_nonneg ((hM d lam hd hlam _ hV m).1.1 y) (Nat.cast_nonneg _)
  have hmix : HasSum (fun k => (poissonMeasure q).real {k} * b k)
      (meanCount (mu d lam (vbox d L) s)) := by
    have h := hMix d lam hd hlam _ hV s (fun y => (occ y : ℝ))
    have hq' : ((vbox d L).card : ℝ≥0) * s = q := hq.symm
    rw [hq'] at h
    simpa only [meanCount, mul_comm, hb] using h
  set e : ℝ := n * z / (n * (z - r)) ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hbound : HasSum (fun k : ℕ => (poissonMeasure q).real {k} * b m +
        (poissonMeasure q).real {k} * ((k : ℝ) - q) ^ 2 * e)
      (1 * b m + q * e) :=
    ((hasSum_poisson q).mul_right _).add ((hasSum_poisson_dev q).mul_right _)
  have hle : meanCount (mu d lam (vbox d L) s) ≤ 1 * b m + q * e := by
    refine hasSum_le (fun k => ?_) hmix hbound
    rw [mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    rcases le_or_gt k m with hk | hk
    · exact (meanCount_chain_mono hM hd hlam hV hk).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he0))
    · have hkz : n * z < (k : ℝ) := (Nat.floor_lt (by positivity)).mp hk
      have hgap : n * (z - r) ≤ (k : ℝ) - q := by
        rw [hqr, mul_sub]
        linarith
      have hgap0 : 0 < n * (z - r) := mul_pos hn (sub_pos.mpr hrz)
      have h1 : n * z ≤ ((k : ℝ) - q) ^ 2 * e := by
        have h2 : (n * (z - r)) ^ 2 ≤ ((k : ℝ) - q) ^ 2 := pow_le_pow_left₀ hgap0.le hgap 2
        have h3 : (n * (z - r)) ^ 2 * e = n * z := by
          rw [he]
          exact mul_div_cancel₀ _ (pow_ne_zero 2 hgap0.ne')
        rw [← h3]
        exact mul_le_mul_of_nonneg_right h2 he0
      exact (hbz k).trans (h1.trans (le_add_of_nonneg_left hb0))
  have hqe : (q : ℝ) * e = C := by
    have h1 : z - r ≠ 0 := (sub_pos.mpr hrz).ne'
    rw [hqr, he, hC]
    field_simp
  rw [hqe, one_mul] at hle
  refine hlow.trans_le ?_
  rw [div_sub_div_same]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

#print axioms deficitPiece

end ArwHockey
