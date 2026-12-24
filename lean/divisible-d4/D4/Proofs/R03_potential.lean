-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Removal

/-!
R03 (l.1364-1372).  The potential of `μ` restricted to `Q` is lower
semicontinuous, so its sublevel set is closed.  At a point of the closure of the
chosen set the bound `L` holds; from any other point take a nearest point of the
closure and use the triangle inequality.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

theorem R03_potential_holds : R03_potential := by
  intro μ Q hQ L A x
  obtain ⟨pot, hpot⟩ : ∃ pot : E4 → ℝ≥0∞,
      pot = fun x => ∫⁻ y in Q, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ := ⟨_, rfl⟩
  have hpotx : ∀ z, pot z = ∫⁻ y in Q, (ENNReal.ofReal (‖z - y‖ ^ 2))⁻¹ ∂μ := fun z => by
    rw [hpot]
  have hcl : IsClosed {z | pot z ≤ L} := by
    refine IsSeqClosed.isClosed fun u z hu huz => ?_
    have hlim : ∀ y : E4, Tendsto (fun n => (ENNReal.ofReal (‖u n - y‖ ^ 2))⁻¹) atTop
        (𝓝 (ENNReal.ofReal (‖z - y‖ ^ 2))⁻¹) := fun y =>
      tendsto_inv_iff.2 (ENNReal.tendsto_ofReal (((huz.sub_const y).norm).pow 2))
    show pot z ≤ L
    calc pot z = ∫⁻ y in Q, liminf (fun n => (ENNReal.ofReal (‖u n - y‖ ^ 2))⁻¹) atTop ∂μ := by
          rw [hpotx]
          exact lintegral_congr fun y => (hlim y).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ y in Q, (ENNReal.ofReal (‖u n - y‖ ^ 2))⁻¹ ∂μ) atTop :=
          lintegral_liminf_le fun n => by fun_prop
      _ ≤ L := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
          rw [← hpotx]; exact hu n)
  have hA : A = Q ∩ {z | pot z ≤ L} := by
    ext z
    show z ∈ Q ∧ _ ↔ z ∈ Q ∧ pot z ≤ L
    rw [hpotx]
  have hAm : MeasurableSet A := by
    rw [hA]; exact hQ.inter hcl.measurableSet
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  obtain ⟨x', hx', hd⟩ := isClosed_closure.exists_infDist_eq_dist hne.closure x
  have hx'L : pot x' ≤ L :=
    closure_minimal (fun a ha => by rw [hA] at ha; exact ha.2) hcl hx'
  have key : ∀ y ∈ A, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
      ≤ 4 * (ENNReal.ofReal (‖x' - y‖ ^ 2))⁻¹ := by
    intro y hy
    have h1 : ‖x' - y‖ ≤ 2 * ‖x - y‖ := by
      have h2 : dist x x' ≤ dist x y := by
        rw [← hd, Metric.infDist_closure]
        exact Metric.infDist_le_dist_of_mem hy
      rw [← dist_eq_norm, ← dist_eq_norm]
      have h3 := dist_triangle x' x y
      rw [dist_comm x' x] at h3
      linarith
    have h3 : ENNReal.ofReal (‖x' - y‖ ^ 2) ≤ 4 * ENNReal.ofReal (‖x - y‖ ^ 2) := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal
        (by nlinarith [norm_nonneg (x' - y), norm_nonneg (x - y)])
    have h4 := ENNReal.inv_le_inv.2 h3
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))] at h4
    calc (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
        = 4 * (4⁻¹ * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 4 * (ENNReal.ofReal (‖x' - y‖ ^ 2))⁻¹ := by gcongr
  calc ∫⁻ y, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ.restrict A
      ≤ ∫⁻ y, 4 * (ENNReal.ofReal (‖x' - y‖ ^ 2))⁻¹ ∂μ.restrict A :=
        lintegral_mono_ae ((ae_restrict_mem hAm).mono key)
    _ = 4 * ∫⁻ y in A, (ENNReal.ofReal (‖x' - y‖ ^ 2))⁻¹ ∂μ :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ 4 * pot x' := by
        rw [hpotx]
        gcongr
        rw [hA]; exact Set.inter_subset_left
    _ ≤ 4 * L := by gcongr

end D4
