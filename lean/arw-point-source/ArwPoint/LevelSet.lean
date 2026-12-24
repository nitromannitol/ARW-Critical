/-
A weak derivative in one direction vanishes almost everywhere where the function vanishes. The
chain rule for `t ↦ ε arctan (t / ε)`, whose derivative tends to the indicator of `{0}`.
-/
import ArwPoint.MollDeriv

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace ArwPoint

open Moll

variable {d : ℕ}

private noncomputable def F (ε t : ℝ) : ℝ := ε * Real.arctan (t / ε)

private noncomputable def F' (ε t : ℝ) : ℝ := (1 + (t / ε) ^ 2)⁻¹

private lemma hasDerivAt_F {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) : HasDerivAt (F ε) (F' ε t) t := by
  have h := (((hasDerivAt_id t).div_const ε).arctan).const_mul ε
  refine h.congr_deriv ?_
  simp only [F', id]
  field_simp

private lemma abs_F' (ε t : ℝ) : |F' ε t| ≤ 1 := by
  unfold F'
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))

private lemma continuous_F' (ε : ℝ) : Continuous (F' ε) :=
  (continuous_const.add ((continuous_id.div_const ε).pow 2)).inv₀ fun t =>
    (show (0 : ℝ) < 1 + (t / ε) ^ 2 by positivity).ne'

private lemma contDiff_F (ε : ℝ) : ContDiff ℝ ∞ (F ε) :=
  contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const ε))

private lemma lipschitz_F {ε : ℝ} (hε : ε ≠ 0) (s t : ℝ) : |F ε s - F ε t| ≤ |s - t| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F ε) (C := 1)
    (fun x _ => (hasDerivAt_F hε x).hasDerivWithinAt) (fun x _ => abs_F' ε x)
    (Set.mem_univ t) (Set.mem_univ s)
  simpa using this

private lemma abs_F {ε : ℝ} (hε : 0 < ε) (t : ℝ) : |F ε t| ≤ ε * (Real.pi / 2) := by
  unfold F
  rw [abs_mul, abs_of_pos hε]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

/-- The chain rule in the direction of the weak derivative. -/
private lemma chain {g h : E d → ℝ} {e : E d} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hw : WeakDeriv g h e) {ε : ℝ} (hε : 0 < ε) {φ : E d → ℝ} (hφ : Test φ) :
    ∫ x, F ε (g x) * pd e φ x = -∫ x, F' ε (g x) * (h x * φ x) := by
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable one_le_two
  have hhl : LocallyIntegrable h volume := hh.locallyIntegrable one_le_two
  -- a subsequence along which the mollifications converge almost everywhere
  have hmeas : TendstoInMeasure volume (fun n => mol n g) atTop g := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
    have e1 : ∀ n, eLpNorm (mol n g - g) 2 volume
        = ENNReal.ofReal ((∫ x, (mol n g x - g x) ^ 2) ^ (2⁻¹ : ℝ)) := by
      intro n
      rw [MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
        (f := mol n g - g) ((mol_L2 hg n).1.sub hg)]
      simp
    simp only [e1]
    have := ((tendsto_mol_L2 hg).rpow_const (p := (2⁻¹ : ℝ)) (Or.inr (by norm_num)))
    rw [Real.zero_rpow (by norm_num)] at this
    simpa using ENNReal.tendsto_ofReal this
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hdφ := (hφ.pd e)
  have hdφi : Integrable (pd e φ) volume := hdφ.continuous.integrable_of_hasCompactSupport hdφ.2
  have hhφ : Integrable (fun x => h x * φ x) volume := hh.integrable_mul hφ.memLp
  have hFi : ∀ u : E d → ℝ, AEStronglyMeasurable u volume →
      Integrable (fun x => F ε (u x) * pd e φ x) volume := by
    intro u hu
    refine hdφi.bdd_mul (c := ε * (Real.pi / 2))
      ((contDiff_F ε).continuous.comp_aestronglyMeasurable hu) ?_
    exact Eventually.of_forall fun x => abs_F hε _
  have hF'm : ∀ u : E d → ℝ, AEStronglyMeasurable u volume →
      AEStronglyMeasurable (fun x => F' ε (u x)) volume := fun u hu =>
    (continuous_F' ε).comp_aestronglyMeasurable hu
  have hsm : ∀ n, AEStronglyMeasurable (mol n g) volume := fun n =>
    (mol_L2 hg n).1.aestronglyMeasurable
  -- the identity for the mollification
  have hn : ∀ n, ∫ x, F ε (mol n g x) * pd e φ x
      = -((∫ x, F' ε (mol n g x) * ((mol n h x - h x) * φ x))
        + ∫ x, F' ε (mol n g x) * (h x * φ x)) := by
    intro n
    have hc : ContDiff ℝ ∞ (mol n g) := contDiff_conv (test_rho n) hgl
    have hFc : ContDiff ℝ ∞ (fun x => F ε (mol n g x)) := (contDiff_F ε).comp hc
    have h1 := integral_pd_mul hφ hFc e
    have e2 : ∀ x, pd e (fun x => F ε (mol n g x)) x = F' ε (mol n g x) * mol n h x := by
      intro x
      have d1 := (hasDerivAt_F hε.ne' (mol n g x)).comp_hasFDerivAt x
        (hc.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (F ε ∘ mol n g) x e = _
      rw [d1.fderiv, ← pd_mol_of_weak hgl hw n]
      rfl
    have i1 : Integrable (fun x => F' ε (mol n g x) * ((mol n h x - h x) * φ x)) volume :=
      (((mol_L2 hh n).1.sub hh).integrable_mul hφ.memLp).bdd_mul (c := 1) (hF'm _ (hsm n))
        (Eventually.of_forall fun x => abs_F' _ _)
    have i2 : Integrable (fun x => F' ε (mol n g x) * (h x * φ x)) volume :=
      hhφ.bdd_mul (c := 1) (hF'm _ (hsm n)) (Eventually.of_forall fun x => abs_F' _ _)
    rw [← integral_add i1 i2]
    simp only [mul_comm (F ε _)]
    rw [h1]
    refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only [e2]
    ring
  have L : Tendsto (fun n => ∫ x, F ε (mol n g x) * pd e φ x) atTop
      (𝓝 (∫ x, F ε (g x) * pd e φ x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := ((tendsto_mol_L2 hg).sqrt).mul_const (Real.sqrt (∫ x, |pd e φ x| ^ 2))
    rw [Real.sqrt_zero, zero_mul] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have hsub : MemLp (fun x => |mol n g x - g x|) 2 volume := ((mol_L2 hg n).1.sub hg).abs
    have hab : MemLp (fun x => |pd e φ x|) 2 volume := hdφ.memLp.abs
    have := abs_integral_mul_le hsub hab
    simp only [sq_abs] at this ⊢
    rw [← integral_sub (hFi _ (hsm n)) (hFi _ hg.aestronglyMeasurable)]
    refine le_trans ?_ ((le_abs_self _).trans this)
    refine norm_integral_le_of_norm_le (hsub.integrable_mul hab) (Eventually.of_forall fun x => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (lipschitz_F hε.ne' _ _) (abs_nonneg _)
  have R1 : Tendsto (fun n => ∫ x, F' ε (mol n g x) * ((mol n h x - h x) * φ x)) atTop (𝓝 0) := by
    have hlim := ((tendsto_mol_L2 hh).sqrt).mul_const (Real.sqrt (∫ x, |φ x| ^ 2))
    rw [Real.sqrt_zero, zero_mul] at hlim
    refine squeeze_zero_norm (fun n => ?_) hlim
    have hsub : MemLp (fun x => |mol n h x - h x|) 2 volume := ((mol_L2 hh n).1.sub hh).abs
    have hab : MemLp (fun x => |φ x|) 2 volume := hφ.memLp.abs
    have := abs_integral_mul_le hsub hab
    simp only [sq_abs] at this ⊢
    refine le_trans ?_ ((le_abs_self _).trans this)
    refine norm_integral_le_of_norm_le (hsub.integrable_mul hab) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (abs_F' _ _)
  have R2 : Tendsto (fun k => ∫ x, F' ε (mol (ns k) g x) * (h x * φ x)) atTop
      (𝓝 (∫ x, F' ε (g x) * (h x * φ x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖h x * φ x‖)
      (fun k => (hF'm _ (hsm _)).mul hhφ.aestronglyMeasurable) hhφ.norm
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_F' _ _)
    · filter_upwards [hae] with x hx
      exact (((continuous_F' ε).tendsto _).comp hx).mul_const _
  have hboth := ((R1.comp hns.tendsto_atTop).add R2).neg
  rw [zero_add] at hboth
  exact tendsto_nhds_unique (L.comp hns.tendsto_atTop)
    (hboth.congr fun k => (hn (ns k)).symm)

theorem LevelSet_holds : LevelSet := by
  intro d g h e hg hh hw
  set k : E d → ℝ := fun x => if g x = 0 then h x else 0 with hk
  have hkm : AEStronglyMeasurable k volume := by
    obtain ⟨g1, hg1, eg⟩ := hg.aestronglyMeasurable.aemeasurable
    obtain ⟨h1, hh1, eh⟩ := hh.aestronglyMeasurable.aemeasurable
    have hm : Measurable fun x => if g1 x = 0 then h1 x else 0 :=
      Measurable.ite (p := fun x => g1 x = 0) (hg1 (measurableSet_singleton 0)) hh1
        measurable_const
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [eg, eh] with x a b
    simp [hk, a, b]
  have hkl : LocallyIntegrable k volume :=
    (hh.locallyIntegrable one_le_two).mono hkm (Eventually.of_forall fun x => by
      simp only [hk]
      split_ifs <;> simp)
  have key : ∀ᵐ x, k x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hkl fun φ h1 h2 => ?_
    have hφ : Test φ := ⟨h1, h2⟩
    have hdφ := hφ.pd e
    have hdφi : Integrable (pd e φ) volume := hdφ.continuous.integrable_of_hasCompactSupport hdφ.2
    have hhφ : Integrable (fun x => h x * φ x) volume := hh.integrable_mul hφ.memLp
    set ε : ℕ → ℝ := fun n => 1 / (n + 1) with hε
    have hε0 : ∀ n, 0 < ε n := fun n => by positivity
    have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have L : Tendsto (fun n => ∫ x, F (ε n) (g x) * pd e φ x) atTop (𝓝 0) := by
      have hlim := (hεt.mul_const (Real.pi / 2)).mul_const (∫ x, ‖pd e φ x‖)
      rw [zero_mul, zero_mul] at hlim
      refine squeeze_zero_norm (fun n => ?_) hlim
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hdφi.norm.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (abs_F (hε0 n) _) (norm_nonneg _)
    have R : Tendsto (fun n => ∫ x, F' (ε n) (g x) * (h x * φ x)) atTop
        (𝓝 (∫ x, k x * φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖h x * φ x‖)
        (fun n => ((continuous_F' _).comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
          hhφ.aestronglyMeasurable) hhφ.norm
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_F' _ _)
      · by_cases h0 : g x = 0
        · simp [F', hk, h0]
        · have : Tendsto (fun n => F' (ε n) (g x)) atTop (𝓝 0) := by
            have e2 : ∀ n : ℕ, F' (ε n) (g x) = (1 + (g x * ((n : ℝ) + 1)) ^ 2)⁻¹ := by
              intro n
              simp only [F', hε, div_div_eq_mul_div, div_one]
            simp only [e2]
            refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 ?_)
            have h1 : Tendsto (fun n : ℕ => |g x| * ((n : ℝ) + 1)) atTop atTop :=
              (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop
                (abs_pos.2 h0)
            refine ((tendsto_pow_atTop two_ne_zero).comp h1).congr fun n => ?_
            simp only [Function.comp, mul_pow, sq_abs]
          simpa [hk, h0] using this.mul_const (h x * φ x)
    have e3 : ∀ n, ∫ x, F (ε n) (g x) * pd e φ x = -∫ x, F' (ε n) (g x) * (h x * φ x) :=
      fun n => chain hg hh hw (hε0 n) hφ
    have := tendsto_nhds_unique L (R.neg.congr fun n => (e3 n).symm)
    simp only [smul_eq_mul, mul_comm (φ _)]
    linarith
  filter_upwards [key] with x hx h0
  simpa [hk, h0] using hx

end ArwPoint
