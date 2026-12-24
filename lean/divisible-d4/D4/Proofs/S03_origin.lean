-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
S03 (l.216, l.427-431): `0 < K_t(0)`, `|K_t(x)| ≤ K_t(0)` and `K_t(0) = O(t)` at zero.
-/
import D4.Proofs.Shared.KernelBasic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A point of the diagonal of the torus has the angle of its coordinate. -/
private lemma S03_diag (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    theta (WithLp.toLp 2 fun _ : Fin 4 => θ) = θ := by
  unfold theta lam
  have : (∑ i : Fin 4, Real.cos ((WithLp.toLp 2 fun _ : Fin 4 => θ : E4) i)) / 4 =
      Real.cos θ := by
    simp
  rw [this, Real.arccos_cos h0 h1]

/-- Positivity of `K_t(0)`. -/
private lemma S03_pos (χ : 𝓢(ℝ, ℝ)) (h : Admissible χ) (t : ℝ) (ht : 0 < t) :
    0 < Klat χ t 0 := by
  rw [kb_Klat_zero]
  refine mul_pos (by positivity) ?_
  have hint : IntegrableOn (fun ξ => Khat χ t ξ) torusBox :=
    (kb_Khat_continuous χ h t ht).continuousOn.integrableOn_compact kb_torus_compact
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun ξ => kb_Khat_nonneg χ h t ht ξ) hint]
  -- a point of the diagonal where the transform is positive
  obtain ⟨u, hu, hχu⟩ := kb_point χ h
  have hp := Real.pi_pos
  have hcover : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ ∃ j : ℤ, χ (t * (θ + 2 * Real.pi * j)) = χ u := by
    set s : ℝ := u / t with hs
    have hs0 : 0 < s := div_pos hu ht
    have hts : t * s = u := by rw [hs]; field_simp
    set k : ℤ := ⌊s / (2 * Real.pi)⌋ with hk
    set r : ℝ := s - 2 * Real.pi * k with hr
    have h2p : (0 : ℝ) < 2 * Real.pi := by positivity
    have hr0 : 0 ≤ r := by
      have := Int.floor_le (s / (2 * Real.pi))
      rw [← hk, le_div_iff₀ h2p] at this
      rw [hr]; linarith
    have hr1 : r < 2 * Real.pi := by
      have := Int.lt_floor_add_one (s / (2 * Real.pi))
      rw [← hk, div_lt_iff₀ h2p] at this
      rw [hr]; linarith
    rcases le_total r Real.pi with hc | hc
    · refine ⟨r, hr0, hc, k, ?_⟩
      rw [show r + 2 * Real.pi * k = s by rw [hr]; ring, hts]
    · refine ⟨2 * Real.pi - r, by linarith, by linarith, -(k + 1), ?_⟩
      have e : 2 * Real.pi - r + 2 * Real.pi * ((-(k + 1) : ℤ) : ℝ) = -s := by
        rw [hr]; push_cast; ring
      rw [e, mul_neg, hts, h.even]
  obtain ⟨θ0, h0, h1, j, hj⟩ := hcover
  set v : ℝ → E4 := fun θ => WithLp.toLp 2 fun _ : Fin 4 => θ with hv
  have hvc : Continuous v :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hθ0 : 0 < Khat χ t (v θ0) := by
    rw [kb_Khat]
    refine mul_pos (kb_factor_pos χ h t ht) ?_
    have hterm : 0 < χ (t * (theta (v θ0) + 2 * Real.pi * j)) := by
      rw [hv]
      simp only
      rw [S03_diag θ0 h0 h1, hj]
      exact hχu
    exact hterm.trans_le ((kb_S_summable χ h.nonneg t ht (v θ0)).le_tsum j
      fun i _ => h.nonneg _)
  -- move to the interior of the box
  have hopen : IsOpen {θ : ℝ | 0 < Khat χ t (v θ)} :=
    isOpen_lt continuous_const ((kb_Khat_continuous χ h t ht).comp hvc)
  obtain ⟨θ1, hθ1, hθ1I⟩ : ∃ θ1, 0 < Khat χ t (v θ1) ∧ θ1 ∈ Set.Ioo 0 Real.pi := by
    have hcl : θ0 ∈ closure (Set.Ioo 0 Real.pi) := by
      rw [closure_Ioo hp.ne]; exact ⟨h0, h1⟩
    obtain ⟨θ1, h2, h3⟩ := mem_closure_iff.1 hcl _ hopen hθ0
    exact ⟨θ1, h2, h3⟩
  set U : Set E4 := {ξ | 0 < Khat χ t ξ} ∩ ⋂ i : Fin 4, (fun ξ : E4 => ξ i) ⁻¹'
    Set.Ioo (-Real.pi) Real.pi with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (kb_Khat_continuous χ h t ht)).inter
      (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i))
  have hUne : U.Nonempty := by
    refine ⟨v θ1, hθ1, Set.mem_iInter.2 fun i => ?_⟩
    show θ1 ∈ Set.Ioo (-Real.pi) Real.pi
    exact ⟨by linarith [hθ1I.1], hθ1I.2⟩
  refine (hUo.measure_pos volume hUne).trans_le (measure_mono fun ξ hξ => ?_)
  refine ⟨hξ.1.ne', fun i => ?_⟩
  have := Set.mem_iInter.1 hξ.2 i
  exact ⟨this.1.le, this.2.le⟩

theorem S03_origin_holds : S03_origin := by
  intro χ h
  refine ⟨fun t ht => ⟨S03_pos χ h t ht, fun x => ?_⟩, ?_⟩
  · have hint : IntegrableOn (fun ξ => Khat χ t ξ) torusBox :=
      (kb_Khat_continuous χ h t ht).continuousOn.integrableOn_compact kb_torus_compact
    rw [kb_Klat_zero]
    unfold Klat
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ 4)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (kb_Khat_nonneg χ h t ht ξ), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (kb_Khat_nonneg χ h t ht ξ) (Real.abs_cos_le_one _)
  · obtain ⟨M, hM0, hM⟩ := kb_S_le χ h.nonneg
    have h4 := kb_moment χ h 4
    have h2 := kb_moment χ h 2
    set A : ℝ := 4 * nuStar ^ 2 * (1 / moment χ 4 + 1 / (6 * moment χ 2)) with hA
    have hA0 : 0 ≤ A := by rw [hA]; positivity
    set V : ℝ := volume.real torusBox with hV
    refine ⟨((2 * Real.pi) ^ 4)⁻¹ * (A * (2 * M) * V), fun t ht => ?_⟩
    obtain ⟨ht0, ht1⟩ := ht
    have hpt : ∀ ξ : E4, Khat χ t ξ ≤ A * (2 * M) * t := by
      intro ξ
      rw [kb_Khat]
      have hfac : 4 * nuStar ^ 2 * (t ^ 4 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) ≤
          A * t ^ 2 := by
        have h5 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
        have h6 : t ^ 4 / moment χ 4 ≤ t ^ 2 / moment χ 4 := div_le_div_of_nonneg_right h5 h4.le
        have h7 : A * t ^ 2 = 4 * nuStar ^ 2 *
            (t ^ 2 / moment χ 4 + t ^ 2 / (6 * moment χ 2)) := by rw [hA]; ring
        rw [h7]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hS : kbS χ t ξ ≤ 2 * M / t := by
        refine (hM t ht0 ξ).trans ?_
        have h8 : (1 : ℝ) + 1 / t ≤ 2 / t := by
          have : (1 : ℝ) ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
          have e : (2 : ℝ) / t = 1 / t + 1 / t := by ring
          linarith
        have := mul_le_mul_of_nonneg_left h8 hM0
        have e : M * (2 / t) = 2 * M / t := by ring
        linarith
      have hS0 : 0 ≤ kbS χ t ξ := tsum_nonneg fun j => h.nonneg _
      refine (mul_le_mul hfac hS hS0 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have hint : IntegrableOn (fun ξ => Khat χ t ξ) torusBox :=
      (kb_Khat_continuous χ h t ht0).continuousOn.integrableOn_compact kb_torus_compact
    have hI : ∫ ξ in torusBox, Khat χ t ξ ≤ A * (2 * M) * t * V := by
      refine (setIntegral_mono_on hint (integrableOn_const kb_torus_compact.measure_lt_top.ne)
        kb_torus_compact.measurableSet fun ξ _ => hpt ξ).trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, ← hV, mul_comm]
    rw [kb_Klat_zero]
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans (le_of_eq ?_)
    ring

end D4
