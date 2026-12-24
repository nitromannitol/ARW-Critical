/-
The rescaled sums of the odometer against a test function converge to the integral of the limit.
-/
import ArwPoint.KilledEqCells

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks InnerProductSpace
open scoped ENNReal Topology

namespace ArwPoint.KilledEqAux

variable {d : ℕ}

lemma sum_limit [NeZero d] (K : ℕ) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (hR1 : ∀ k, 1 ≤ R k) (u w : ℕ → Site d → ℝ) (U : E d → ℝ) (hu0 : ∀ k x, 0 ≤ u k x)
    (huv : ∀ k, ∀ x ∉ nbox (0 : Site d) (K * R k), u k x = 0)
    (huw : ∀ᶠ k in atTop, ∀ x ∈ nbox (0 : Site d) (K * R k), u k x ≤ w k x)
    (C1 : ℝ) (h1 : ∀ k, ∑ x ∈ nbox (0 : Site d) (K * R k), w k x ≤ C1 * (R k : ℝ) ^ (d + 2))
    (h2 : ∀ b : ℝ, 0 < b → ∃ C : ℝ, ∀ k, ∀ x ∈ nbox (0 : Site d) (K * R k),
      b * R k ≤ supNorm x → w k x ≤ C * (R k : ℝ) ^ 2)
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop,
      ∑ x ∈ (nbox (0 : Site d) (K * R k)).filter (fun x => (supNorm x : ℝ) ≤ b * R k), w k x
        ≤ ε * (R k : ℝ) ^ (d + 2))
    (hlim : ∀ x : E d, x ≠ 0 →
      Tendsto (fun k => u k (cell (R k) x) / (R k : ℝ) ^ 2) atTop (𝓝 (U x))) :
    Integrable U volume ∧ ∀ ψ : E d → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) (K * R k), u k y * ψ (scaled (R k) y))
        / (R k : ℝ) ^ (d + 2)) atTop (𝓝 (∫ x, U x * ψ x)) := by
  have hR0 : ∀ k, (0 : ℝ) < R k := fun k => by exact_mod_cast hR1 k
  have hRr : Tendsto (fun k => (R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  set F : ℕ → E d → ℝ := fun k x => u k (cell (R k) x) / (R k : ℝ) ^ 2 with hFdef
  have hF0 : ∀ k x, 0 ≤ F k x := fun k x => div_nonneg (hu0 _ _) (by positivity)
  have hV : ∀ k (f : Site d → ℝ), Integrable (fun x => F k x * f (cell (R k) x)) volume ∧
      ∫ x, F k x * f (cell (R k) x)
        = (∑ y ∈ nbox (0 : Site d) (K * R k), u k y * f y) / (R k : ℝ) ^ (d + 2) := by
    intro k f
    have h := cell_integral (hR1 k) (nbox (0 : Site d) (K * R k))
      (fun y => u k y / (R k : ℝ) ^ 2 * f y) fun y hy => by
        rw [huv k y hy, zero_div, zero_mul]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [Finset.sum_congr rfl fun y _ => show u k y / (R k : ℝ) ^ 2 * f y
        = u k y * f y / (R k : ℝ) ^ 2 by ring, ← Finset.sum_div, div_div, ← pow_add, add_comm]
  have hFi : ∀ k, Integrable (F k) volume := fun k => by
    simpa using (hV k fun _ => 1).1
  have hae : ∀ᵐ x : E d, Tendsto (fun k => F k x) atTop (𝓝 (U x)) :=
    (Measure.ae_ne volume (0 : E d)).mono hlim
  have hC1 : ∀ᶠ k in atTop, ∫ x, F k x ≤ C1 := huw.mono fun k hk => by
    have h := (hV k fun _ => 1).2
    simp only [mul_one] at h
    rw [h, div_le_iff₀ (pow_pos (hR0 k) _)]
    exact (Finset.sum_le_sum hk).trans (h1 k)
  have hU := integral_le_of_tendsto hFi hF0 hae hC1
  refine ⟨hU.1, fun ψ hψ hψc => ?_⟩
  obtain ⟨Mψ, hM⟩ := hψc.exists_bound_of_continuous hψ
  have hM0 : 0 ≤ Mψ := (norm_nonneg _).trans (hM 0)
  refine Tendsto.congr (fun k => (hV k fun y => ψ (scaled (R k) y)).2) ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set e := ε / (4 * (Mψ + 1)) with he
  have he0 : 0 < e := by positivity
  have hMe : Mψ * e ≤ ε / 4 := by
    have h : (Mψ + 1) * e = ε / 4 := by
      rw [he]
      field_simp
    linarith
  obtain ⟨b, hb, hb3⟩ := h3 e he0
  set B : Set (E d) := {x | ∀ i, |x i| ≤ b / 2} with hB
  have hco : ∀ i : Fin d, Measurable fun x : E d => x i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  have hBm : MeasurableSet B := by
    have h : B = ⋂ i, {x : E d | |x i| ≤ b / 2} := by
      ext x
      simp [hB]
    rw [h]
    exact MeasurableSet.iInter fun i => measurableSet_le (hco i).abs measurable_const
  have hnear : ∀ᶠ k in atTop, ∫ x in B, F k x ≤ e := by
    filter_upwards [huw, hb3, hRr.eventually_ge_atTop (2 / b)] with k hw h3k hRk
    rw [div_le_iff₀ hb] at hRk
    set f : Site d → ℝ := fun y => if (supNorm y : ℝ) ≤ b * R k then 1 else 0 with hf
    have hf1 : ∀ x ∈ B, f (cell (R k) x) = 1 := by
      intro x hx
      refine ite_eq_left ?_
      have h : supNorm (cell (R k) x) ≤ ⌊b * R k⌋₊ := by
        refine Finset.sup_le fun i _ => Nat.le_floor ?_
        rw [Nat.cast_natAbs, Int.cast_abs]
        have h1' := abs_sub_abs_le_abs_sub (cell (R k) x i : ℝ) (R k * x i)
        rw [abs_mul, abs_of_pos (hR0 k)] at h1'
        have h2' := cell_near (R k) x i
        have h3' := mul_le_mul_of_nonneg_left (hx i) (hR0 k).le
        linarith
      exact (Nat.cast_le.2 h).trans (Nat.floor_le (by positivity))
    have hf0 : ∀ y, 0 ≤ f y := fun y => by
      simp only [hf]
      split_ifs <;> norm_num
    calc ∫ x in B, F k x = ∫ x in B, F k x * f (cell (R k) x) :=
          setIntegral_congr_fun hBm fun x hx => by
            show F k x = F k x * f (cell (R k) x)
            rw [hf1 x hx, mul_one]
      _ ≤ ∫ x, F k x * f (cell (R k) x) :=
          setIntegral_le_integral (hV k f).1
            (Eventually.of_forall fun x => mul_nonneg (hF0 _ _) (hf0 _))
      _ ≤ e := by
          rw [(hV k f).2, div_le_iff₀ (pow_pos (hR0 k) _)]
          refine le_trans ?_ h3k
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun y hy => ?_
          simp only [hf]
          split_ifs
          · rw [mul_one]
            exact hw y hy
          · rw [mul_zero]
  have hfar : Tendsto (fun k => ∫ x in Bᶜ, F k x * ψ (scaled (R k) (cell (R k) x))) atTop
      (𝓝 (∫ x in Bᶜ, U x * ψ x)) := by
    obtain ⟨C, hC⟩ := h2 (b / 4) (by positivity)
    set D : Set (E d) := WithLp.ofLp ⁻¹' Set.univ.pi fun _ => Set.Icc (-((K : ℝ) + 1)) (K + 1)
      with hD
    have hDb : MeasurableSet
        (Set.univ.pi fun _ : Fin d => Set.Icc (-((K : ℝ) + 1)) (K + 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hDm : MeasurableSet D :=
      hDb.preimage (PiLp.volume_preserving_ofLp (Fin d)).measurable
    have hDv : volume D ≠ ∞ := by
      rw [hD, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hDb.nullMeasurableSet]
      exact (isCompact_univ_pi fun _ => isCompact_Icc).measure_ne_top
    refine tendsto_integral_filter_of_dominated_convergence (D.indicator fun _ => max C 0 * Mψ)
      (Eventually.of_forall fun k => (hV k fun y => ψ (scaled (R k) y)).1.1.restrict) ?_
      ((integrableOn_const hDv).integrable_indicator hDm).restrict ?_
    · filter_upwards [huw, hRr.eventually_ge_atTop (4 / b)] with k hw hRk
      rw [div_le_iff₀ hb] at hRk
      filter_upwards [ae_restrict_mem hBm.compl] with x hx
      have hbd : 0 ≤ D.indicator (fun _ => max C 0 * Mψ) x :=
        Set.indicator_nonneg (fun _ _ => mul_nonneg (le_max_right _ _) hM0) _
      by_cases hy : cell (R k) x ∈ nbox (0 : Site d) (K * R k)
      swap
      · have h0 : F k x = 0 := by simp only [hFdef, huv k _ hy, zero_div]
        rwa [h0, zero_mul, norm_zero]
      have hxD : x ∈ D := by
        rw [hD, Set.mem_preimage, Set.mem_univ_pi]
        intro i
        rw [Set.mem_Icc, ← abs_le]
        have hyi := (mem_nbox_zero _ _).1 hy i
        have h1' : |(cell (R k) x i : ℝ)| ≤ (K : ℝ) * R k := by
          rw [abs_le]
          exact ⟨by exact_mod_cast hyi.1, by exact_mod_cast hyi.2⟩
        have h2' := abs_sub_abs_le_abs_sub ((R k : ℝ) * x i) (cell (R k) x i : ℝ)
        rw [abs_mul, abs_of_pos (hR0 k), abs_sub_comm] at h2'
        have h3' := cell_near (R k) x i
        have h4' : (1 : ℝ) ≤ R k := by exact_mod_cast hR1 k
        refine le_of_mul_le_mul_left ?_ (hR0 k)
        linarith
      rw [Set.indicator_of_mem hxD, norm_mul]
      refine mul_le_mul ?_ (hM _) (norm_nonneg _) (le_max_right _ _)
      rw [Real.norm_of_nonneg (hF0 _ _)]
      have hfar' : b / 4 * R k ≤ supNorm (cell (R k) x) := by
        obtain ⟨i, hi⟩ : ∃ i, b / 2 < |x i| := by
          simpa [hB] using hx
        have h1' : (cell (R k) x i).natAbs ≤ supNorm (cell (R k) x) :=
          Finset.le_sup (f := fun j => (cell (R k) x j).natAbs) (Finset.mem_univ i)
        have h2' : |(cell (R k) x i : ℝ)| ≤ supNorm (cell (R k) x) := by
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast h1'
        have h3' := abs_sub_abs_le_abs_sub ((R k : ℝ) * x i) (cell (R k) x i : ℝ)
        rw [abs_mul, abs_of_pos (hR0 k), abs_sub_comm] at h3'
        have h4' := cell_near (R k) x i
        have h5' := mul_le_mul_of_nonneg_left hi.le (hR0 k).le
        linarith
      refine le_trans ?_ (le_max_left _ _)
      rw [hFdef]
      exact (div_le_iff₀ (pow_pos (hR0 k) _)).2 ((hw _ hy).trans (hC k _ hy hfar'))
    · filter_upwards [ae_restrict_mem hBm.compl] with x hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        refine hx fun i => ?_
        simp only [PiLp.zero_apply, abs_zero]
        positivity
      exact (hlim x hx0).mul ((hψ.tendsto x).comp (tendsto_cell R hR hR1 x))
  have hUB : ∫ x in B, U x ≤ e :=
    (integral_le_of_tendsto (fun k => (hFi k).restrict) hF0 (ae_restrict_of_ae hae) hnear).2
  have hU0 : ∀ᵐ x : E d, 0 ≤ U x := hae.mono fun x hx => ge_of_tendsto' hx fun k => hF0 k x
  have hsmall : ∀ g h : E d → ℝ, Integrable g volume → (∀ᵐ x, 0 ≤ g x) → ∫ x in B, g x ≤ e →
      (∀ x, ‖h x‖ ≤ Mψ) → |∫ x in B, g x * h x| ≤ Mψ * e := by
    intro g h hg hg0 hge hh
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hg.restrict.const_mul Mψ) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hg0] with x hx
      rw [norm_mul, Real.norm_of_nonneg hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hh x) hx
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hge hM0
  have hUψ : Integrable (fun x => U x * ψ x) volume :=
    hU.1.mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hM)
  filter_upwards [hnear, Metric.tendsto_nhds.1 hfar (ε / 4) (by positivity)] with k hk hk2
  have ha := hsmall (F k) (fun x => ψ (scaled (R k) (cell (R k) x))) (hFi k)
    (Eventually.of_forall (hF0 k)) hk fun x => hM _
  have hb' := hsmall U ψ hU.1 hU0 hUB hM
  rw [Real.dist_eq] at hk2 ⊢
  rw [← integral_add_compl hBm (hV k fun y => ψ (scaled (R k) y)).1,
    ← integral_add_compl hBm hUψ]
  rw [abs_le] at ha hb'
  rw [abs_lt] at hk2 ⊢
  constructor <;> linarith [ha.1, ha.2, hb'.1, hb'.2, hk2.1, hk2.2]

/-! ### Test functions -/

end ArwPoint.KilledEqAux
