-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The two continuum fields exist (text l.101-115): each is an isonormal Gaussian process on a
Gram representation of its covariance, followed by Kolmogorov's continuity theorem; the two
are independent because they live on the two factors of a product space.
-/
import D4.Proofs.S07_kappa
import LatticeProb.LQG.HigherDim.LFPP.Field.WhiteNoise
import LatticeProb.Prob.KolmogorovChentsovContinuity.ChentsovPiModification

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap RealInnerProductSpace

namespace D4

/-- A Gaussian process with a given Gram representation. -/
theorem S10_gauss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {T : Type} (v : T → H) :
    ∃ W : T → (ℕ → ℝ) → ℝ, (∀ t, Measurable (W t)) ∧
      IsGaussianProcess W LQGDimension.ExistAsm.stdP ∧
      (∀ t, ∫ ω, W t ω ∂LQGDimension.ExistAsm.stdP = 0) ∧
      (∀ s t, ∫ ω, W s ω * W t ω ∂LQGDimension.ExistAsm.stdP = ⟪v s, v t⟫) ∧
      (∀ s t, Integrable (fun ω => W s ω * W t ω) LQGDimension.ExistAsm.stdP) ∧
      (∀ s t, HasLaw (fun ω => W s ω - W t ω)
        (gaussianReal 0 (‖v s - v t‖ ^ 2).toNNReal) LQGDimension.ExistAsm.stdP) := by
  obtain ⟨W, hm, hW⟩ := QuantumZipper.GFFExist.gs_process_hilbert T v
  have h1 : ∀ t, HasLaw (W t) (gaussianReal 0 (‖v t‖ ^ 2).toNNReal)
      LQGDimension.ExistAsm.stdP := by
    intro t
    simpa using hW (ι := Unit) (fun _ => t) (fun _ => 1)
  have h2 : ∀ s t, HasLaw (fun ω => W s ω + W t ω)
      (gaussianReal 0 (‖v s + v t‖ ^ 2).toNNReal) LQGDimension.ExistAsm.stdP := by
    intro s t
    simpa [Fin.sum_univ_two] using hW (ι := Fin 2) ![s, t] (fun _ => 1)
  have h3 : ∀ t, MemLp (W t) 2 LQGDimension.ExistAsm.stdP := fun t =>
    (h1 t).hasGaussianLaw.memLp_two
  have h4 : ∀ t, ∫ ω, W t ω ∂LQGDimension.ExistAsm.stdP = 0 := fun t => by
    rw [(h1 t).integral_eq, integral_id_gaussianReal]
  refine ⟨W, hm, ?_, h4, ?_, fun s t => (h3 s).integrable_mul (h3 t), ?_⟩
  · exact QuantumZipper.GFFExist.gs_isGaussianProcess (fun t => (hm t).aemeasurable)
      fun I c => ⟨_, hW (fun i : I => i.1) c⟩
  · intro s t
    have h := QuantumZipper.GFFExist.gs_cov_eq (h1 s) (h1 t) (h2 s t)
    rw [covariance_eq_sub (h3 s) (h3 t), h4 s, h4 t, mul_zero, sub_zero] at h
    exact h
  · intro s t
    have h := hW (ι := Fin 2) ![s, t] ![1, -1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, one_smul,
      neg_mul, neg_smul, ← sub_eq_add_neg] at h
    exact h

/-- The twelfth moment of a centred Gaussian. -/
theorem S10_moment (v : ℝ≥0) :
    Integrable (fun x : ℝ => |x| ^ 12) (gaussianReal 0 v) ∧
    ∫ x, |x| ^ 12 ∂(gaussianReal 0 v) = (v : ℝ) ^ 6 * ∫ x, |x| ^ 12 ∂(gaussianReal 0 1) := by
  constructor
  · have hmem : MemLp (fun x : ℝ => x) ((12 : ℕ) : ℝ≥0) (gaussianReal 0 v) :=
      memLp_id_gaussianReal 12
    simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow'
  · have hmap : (gaussianReal (0 : ℝ) 1).map (fun x => Real.sqrt v * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · exact mul_zero _
      · rw [mul_one]
        exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
    rw [← hmap, integral_map (measurable_const_mul _).aemeasurable
      (by fun_prop : Continuous fun x : ℝ => |x| ^ 12).aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h : Real.sqrt v ^ 12 = (v : ℝ) ^ 6 := by
      rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg]
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, h]

/-- Coordinates cut off at `±n`. -/
noncomputable def S10_cut {k : ℕ} (n : ℕ) (z : Fin k → ℝ) : Fin k → ℝ :=
  fun i => max (-(n : ℝ)) (min (z i) n)

theorem S10_cut_norm {k : ℕ} (n : ℕ) (z : Fin k → ℝ) : ‖S10_cut n z‖ ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun i => ?_
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem S10_cut_of_le {k : ℕ} {n : ℕ} {z : Fin k → ℝ} (h : ‖z‖ ≤ n) : S10_cut n z = z := by
  funext i
  have h1 : |z i| ≤ n := (norm_le_pi_norm z i).trans h
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  unfold S10_cut
  rw [min_eq_left h3, max_eq_right h2]

theorem S10_cut_lip {k : ℕ} (n : ℕ) (z z' : Fin k → ℝ) :
    ‖S10_cut n z - S10_cut n z'‖ ≤ ‖z - z'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h := ((LipschitzWith.id.min_const (n : ℝ)).const_max (-(n : ℝ))).dist_le_mul (z i) (z' i)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
  exact h.trans (norm_le_pi_norm (z - z') i)

theorem S10_cut_continuous {k : ℕ} (n : ℕ) : Continuous (S10_cut (k := k) n) := by
  unfold S10_cut
  fun_prop

/-- Kolmogorov's theorem for a Gaussian field whose increments have, on every box, a
variance at most linear in the distance. -/
theorem S10_modification {H : Type*} [SeminormedAddCommGroup H] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : k < 6) (u : (Fin k → ℝ) → H)
    (W : (Fin k → ℝ) → Ω → ℝ) (hm : ∀ z, Measurable (W z))
    (hlaw : ∀ z z', HasLaw (fun ω => W z ω - W z' ω)
      (gaussianReal 0 (‖u z - u z'‖ ^ 2).toNNReal) P)
    (hlip : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Fin k → ℝ, ‖z‖ ≤ n → ‖z'‖ ≤ n →
      ‖u z - u z'‖ ^ 2 ≤ C * ‖z - z'‖) :
    ∃ Y : (Fin k → ℝ) → Ω → ℝ, (∀ z, Measurable (Y z)) ∧ (∀ ω, Continuous fun z => Y z ω) ∧
      ∀ z, Y z =ᵐ[P] W z := by
  classical
  have hY : ∀ n : ℕ, ∃ Y : (Fin k → ℝ) → Ω → ℝ, (∀ z, Measurable (Y z)) ∧
      (∀ z, W (S10_cut n z) =ᵐ[P] Y z) ∧ ∀ ω, Continuous fun z => Y z ω := by
    intro n
    obtain ⟨C, hC, hb⟩ := hlip n
    set m12 : ℝ := ∫ x, |x| ^ 12 ∂(gaussianReal 0 1) with hm12
    have hm0 : 0 ≤ m12 := integral_nonneg fun x => pow_nonneg (abs_nonneg x) _
    have hK : IsKolmogorovProcess (fun z => W (S10_cut n z)) P 12 6
        (Real.toNNReal (C ^ 6 * m12)) := by
      refine IsKolmogorovProcess.mk_of_secondCountableTopology (fun z => hm _)
        (fun z z' => ?_) (by norm_num) (by norm_num)
      set a := S10_cut n z
      set b := S10_cut n z'
      have hL := hlaw a b
      set v : ℝ≥0 := (‖u a - u b‖ ^ 2).toNNReal with hv
      have hint : Integrable (fun ω => |W a ω - W b ω| ^ 12) P := by
        have h := (S10_moment v).1
        rw [← hL.map_eq] at h
        exact (integrable_map_measure
          (by fun_prop : Continuous fun x : ℝ => |x| ^ 12).aestronglyMeasurable
          hL.aemeasurable).1 h
      have hval : ∫ ω, |W a ω - W b ω| ^ 12 ∂P = (v : ℝ) ^ 6 * m12 := by
        rw [hm12, ← (S10_moment v).2, ← hL.map_eq]
        exact (integral_map hL.aemeasurable
          (by fun_prop : Continuous fun x : ℝ => |x| ^ 12).aestronglyMeasurable).symm
      have hpt : ∀ ω, edist (W a ω) (W b ω) ^ (12 : ℝ) =
          ENNReal.ofReal (|W a ω - W b ω| ^ 12) := by
        intro ω
        rw [edist_dist, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω => pow_nonneg (abs_nonneg _) _), hval, edist_dist,
        dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (mul_nonneg (pow_nonneg hC 6) hm0),
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hC 6) hm0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (v : ℝ) ≤ C * ‖z - z'‖ := by
        rw [hv, Real.coe_toNNReal _ (sq_nonneg _)]
        exact (hb a b (S10_cut_norm n z) (S10_cut_norm n z')).trans
          (mul_le_mul_of_nonneg_left (S10_cut_lip n z z') hC)
      calc (v : ℝ) ^ 6 * m12 ≤ (C * ‖z - z'‖) ^ 6 * m12 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.coe_nonneg h1 6) hm0
        _ = C ^ 6 * m12 * ‖z - z'‖ ^ 6 := by ring
    have hk' : (k : ℝ) < 6 := by exact_mod_cast hk
    exact LatticeProb.exists_continuous_modification_pi_all hK hk'
  choose Y hYm hYae hYc using hY
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense (Fin k → ℝ)
  set G : Set Ω := {ω | ∀ n m : ℕ, n ≤ m → ∀ d ∈ S, Y n d ω = Y m (S10_cut n d) ω} with hG
  have hGm : MeasurableSet G := by
    have h : G = ⋂ n : ℕ, ⋂ m : ℕ, ⋂ _ : n ≤ m, ⋂ d ∈ S,
        {ω | Y n d ω = Y m (S10_cut n d) ω} := by
      ext ω
      simp [hG]
    rw [h]
    exact .iInter fun n => .iInter fun m => .iInter fun _ => .biInter hS fun d _ =>
      measurableSet_eq_fun (hYm n d) (hYm m _)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : n ≤ m
    · have h : ∀ᵐ ω ∂P, ∀ d ∈ S, Y n d ω = Y m (S10_cut n d) ω := by
        refine (ae_ball_iff hS).2 fun d _ => ?_
        have h1 : S10_cut m (S10_cut n d) = S10_cut n d :=
          S10_cut_of_le ((S10_cut_norm n d).trans (by exact_mod_cast hnm))
        have h2 := hYae m (S10_cut n d)
        rw [h1] at h2
        filter_upwards [hYae n d, h2] with ω ha hb
        rw [← ha, hb]
      filter_upwards [h] with ω hω _
      exact hω
    · exact Eventually.of_forall fun ω h => absurd h hnm
  have hall : ∀ ω ∈ G, ∀ n m : ℕ, n ≤ m → ∀ z, Y n z ω = Y m (S10_cut n z) ω := by
    intro ω hω n m hnm z
    exact congrFun (Continuous.ext_on hSd (hYc n ω) ((hYc m ω).comp (S10_cut_continuous n))
      fun d hd => hω n m hnm d hd) z
  refine ⟨fun z => G.indicator fun ω => Y ⌈‖z‖⌉₊ z ω,
    fun z => (hYm _ z).indicator hGm, fun ω => ?_, fun z => ?_⟩
  · by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      refine continuous_iff_continuousAt.2 fun z => ?_
      set N : ℕ := ⌈‖z‖⌉₊ + 1 with hN
      have hev : (fun w => Y ⌈‖w‖⌉₊ w ω) =ᶠ[𝓝 z] fun w => Y N w ω := by
        have hopen : IsOpen {w : Fin k → ℝ | ‖w‖ < ‖z‖ + 1} :=
          isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds (show ‖z‖ < ‖z‖ + 1 by linarith)] with w hw
        have hw' : ‖w‖ < ‖z‖ + 1 := hw
        have h1 : ⌈‖w‖⌉₊ ≤ N := by
          refine Nat.ceil_le.2 (hw'.le.trans ?_)
          have := Nat.le_ceil ‖z‖
          rw [hN]
          push_cast
          linarith
        rw [hall ω hω _ N h1 w, S10_cut_of_le (Nat.le_ceil _)]
      exact ((hYc N ω).continuousAt).congr hev.symm
    · simp only [Set.indicator_of_notMem hω]
      exact continuous_const
  · have h := hYae ⌈‖z‖⌉₊ z
    rw [S10_cut_of_le (Nat.le_ceil _)] at h
    filter_upwards [hGae, h] with ω hω h1
    rw [Set.indicator_of_mem hω, h1]

/-! ### The Gram representations -/

/-- `cos + sin`. -/
noncomputable def S10_trig (a : ℝ) : ℝ := Real.cos a + Real.sin a

theorem S10_trig_continuous : Continuous S10_trig := Real.continuous_cos.add Real.continuous_sin

theorem S10_trig_sub (a b : ℝ) : |S10_trig a - S10_trig b| ≤ 2 * |a - b| := by
  have h1 := Real.lipschitzWith_cos.dist_le_mul a b
  have h2 := Real.lipschitzWith_sin.dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1 h2
  have h3 := abs_add_le (Real.cos a - Real.cos b) (Real.sin a - Real.sin b)
  have h4 : S10_trig a - S10_trig b =
      (Real.cos a - Real.cos b) + (Real.sin a - Real.sin b) := by
    unfold S10_trig
    ring
  rw [h4]
  linarith

theorem S10_trig_sq (a : ℝ) : S10_trig a ^ 2 ≤ 2 := by
  have h := Real.sin_sq_add_cos_sq a
  unfold S10_trig
  nlinarith [sq_nonneg (Real.cos a - Real.sin a)]

theorem S10_sin_zero (χ : ℝ → ℝ) (z : E4) :
    ∫ ξ : E4, Real.sin (inner ℝ z ξ) * S07_weight χ ξ = 0 := by
  have h := integral_neg_eq_self (fun ξ : E4 => Real.sin (inner ℝ z ξ) * S07_weight χ ξ) volume
  simp only [inner_neg_right, Real.sin_neg, S07_weight_neg, neg_mul, integral_neg] at h
  linarith

theorem S10_sin_integrable (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (z : E4) :
    Integrable (fun ξ : E4 => Real.sin (inner ℝ z ξ) * S07_weight χ ξ) :=
  S07_trig_integrable χ hχ (Real.continuous_sin.comp (continuous_const.inner continuous_id))
    fun _ => Real.abs_sin_le_one _

theorem S10_cos_integrable (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (z : E4) :
    Integrable (fun ξ : E4 => Real.cos (inner ℝ z ξ) * S07_weight χ ξ) :=
  S07_trig_integrable χ hχ (Real.continuous_cos.comp (continuous_const.inner continuous_id))
    fun _ => Real.abs_cos_le_one _

theorem S10_trig_integral (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (z : E4) :
    Integrable (fun ξ : E4 => S10_trig (inner ℝ z ξ) * S07_weight χ ξ) ∧
    ∫ ξ : E4, S10_trig (inner ℝ z ξ) * S07_weight χ ξ = kappa χ z := by
  have hc := S10_cos_integrable χ hχ z
  have hs := S10_sin_integrable χ hχ z
  simp only [S10_trig, add_mul]
  refine ⟨hc.add hs, ?_⟩
  rw [integral_add hc hs, S10_sin_zero, add_zero, S07_kappa_eq]

theorem S10_trig_mul (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (s : ℝ) (x y : E4) :
    Integrable (fun ξ : E4 =>
      S10_trig (s * inner ℝ x ξ) * S10_trig (s * inner ℝ y ξ) * S07_weight χ ξ) ∧
    ∫ ξ : E4, S10_trig (s * inner ℝ x ξ) * S10_trig (s * inner ℝ y ξ) * S07_weight χ ξ =
      kappa χ (s • (x - y)) := by
  have hpt : ∀ ξ : E4,
      S10_trig (s * inner ℝ x ξ) * S10_trig (s * inner ℝ y ξ) * S07_weight χ ξ =
      Real.cos (inner ℝ (s • (x - y)) ξ) * S07_weight χ ξ +
        Real.sin (inner ℝ (s • (x + y)) ξ) * S07_weight χ ξ := by
    intro ξ
    have h1 : inner ℝ (s • (x - y)) ξ = s * inner ℝ x ξ - s * inner ℝ y ξ := by
      rw [real_inner_smul_left, inner_sub_left, mul_sub]
    have h2 : inner ℝ (s • (x + y)) ξ = s * inner ℝ x ξ + s * inner ℝ y ξ := by
      rw [real_inner_smul_left, inner_add_left, mul_add]
    rw [h1, h2, ← add_mul, Real.cos_sub, Real.sin_add]
    unfold S10_trig
    ring
  have hc := S10_cos_integrable χ hχ (s • (x - y))
  have hs := S10_sin_integrable χ hχ (s • (x + y))
  simp only [hpt]
  refine ⟨hc.add hs, ?_⟩
  rw [integral_add hc hs, S10_sin_zero, add_zero, S07_kappa_eq]

theorem S10_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ a, f a * g a ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The representing function of `X_l(x)`. -/
noncomputable def S10_fX (χ : ℝ → ℝ) (l : ℝ) (x : E4) (p : ℝ × E4) : ℝ :=
  (Set.Ioc 0 l).indicator (fun _ => (1 : ℝ)) p.1 *
    (Real.sqrt (S07_weight χ p.2) * S10_trig (Real.exp p.1 * inner ℝ x p.2))

/-- The representing function of `F(x)`. -/
noncomputable def S10_fF (χ : ℝ → ℝ) (x : E4) (p : ℝ × E4) : ℝ :=
  (Set.Ioi 1).indicator (fun t => Real.sqrt t⁻¹) p.1 *
    (Real.sqrt (S07_weight χ p.2) * (S10_trig (p.1⁻¹ * inner ℝ x p.2) - 1))

theorem S10_fX_meas (χ : 𝓢(ℝ, ℝ)) (l : ℝ) (x : E4) : Measurable (S10_fX χ l x) := by
  unfold S10_fX
  refine ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
    (((S07_weight_continuous χ).measurable.comp measurable_snd).sqrt.mul
      (S10_trig_continuous.measurable.comp ?_))
  exact (Real.measurable_exp.comp measurable_fst).mul
    ((continuous_const.inner continuous_id).measurable.comp measurable_snd)

theorem S10_fF_meas (χ : 𝓢(ℝ, ℝ)) (x : E4) : Measurable (S10_fF χ x) := by
  unfold S10_fF
  refine ((measurable_inv.sqrt.indicator measurableSet_Ioi).comp measurable_fst).mul
    (((S07_weight_continuous χ).measurable.comp measurable_snd).sqrt.mul
      ((S10_trig_continuous.measurable.comp ?_).sub_const 1))
  exact measurable_fst.inv.mul
    ((continuous_const.inner continuous_id).measurable.comp measurable_snd)

theorem S10_fX_memLp (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (l : ℝ) (x : E4) :
    MemLp (S10_fX χ l x) 2 (volume : Measure (ℝ × E4)) := by
  refine (memLp_two_iff_integrable_sq (S10_fX_meas χ l x).aestronglyMeasurable).2 ?_
  have h1 : Integrable ((Set.Ioc 0 l).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have h2 := h1.mul_prod ((S07_weight_integrable χ hχ).const_mul 2)
  refine h2.mono' ((S10_fX_meas χ l x).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hw := S07_weight_nonneg χ hχ p.2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold S10_fX
  by_cases hp : p.1 ∈ Set.Ioc 0 l
  · simp only [Set.indicator_of_mem hp, one_mul, mul_pow, Real.sq_sqrt hw]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (S10_trig_sq _) hw
  · simp [Set.indicator_of_notMem hp]

theorem S10_fF_sub_sq (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (x y : E4) (p : ℝ × E4) :
    (S10_fF χ x p - S10_fF χ y p) ^ 2 ≤
      (Set.Ioi 1).indicator (fun t : ℝ => (t ^ 3)⁻¹) p.1 *
        (4 * ‖x - y‖ ^ 2 * (‖p.2‖ ^ 2 * S07_weight χ p.2)) := by
  obtain ⟨t, ξ⟩ := p
  have hw := S07_weight_nonneg χ hχ ξ
  unfold S10_fF
  dsimp only
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := by linarith
    simp only [Set.indicator_of_mem ht]
    set a := t⁻¹ * inner ℝ x ξ with ha
    set b := t⁻¹ * inner ℝ y ξ with hb
    have h1 : |a - b| ≤ t⁻¹ * (‖x - y‖ * ‖ξ‖) := by
      rw [ha, hb, ← mul_sub, ← inner_sub_left, abs_mul, abs_of_pos (inv_pos.2 ht0)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_pos.2 ht0).le
    have h2 : (S10_trig a - S10_trig b) ^ 2 ≤ (2 * (t⁻¹ * (‖x - y‖ * ‖ξ‖))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((S10_trig_sub a b).trans (mul_le_mul_of_nonneg_left h1 zero_le_two)) 2
    have h3 : (Real.sqrt t⁻¹ * (Real.sqrt (S07_weight χ ξ) * (S10_trig a - 1)) -
        Real.sqrt t⁻¹ * (Real.sqrt (S07_weight χ ξ) * (S10_trig b - 1))) ^ 2 =
        t⁻¹ * S07_weight χ ξ * (S10_trig a - S10_trig b) ^ 2 := by
      have e : Real.sqrt t⁻¹ * (Real.sqrt (S07_weight χ ξ) * (S10_trig a - 1)) -
          Real.sqrt t⁻¹ * (Real.sqrt (S07_weight χ ξ) * (S10_trig b - 1)) =
          Real.sqrt t⁻¹ * Real.sqrt (S07_weight χ ξ) * (S10_trig a - S10_trig b) := by ring
      rw [e, mul_pow, mul_pow, Real.sq_sqrt (inv_pos.2 ht0).le, Real.sq_sqrt hw]
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_pos.2 ht0).le hw)).trans
      (le_of_eq ?_)
    have h4 : (t ^ 3)⁻¹ = t⁻¹ ^ 3 := (inv_pow t 3).symm
    rw [h4]
    ring
  · simp [Set.indicator_of_notMem ht]

theorem S10_cube_integrable :
    Integrable ((Set.Ioi 1).indicator fun t : ℝ => (t ^ 3)⁻¹) := by
  have h : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  refine (h.congr_fun (fun t ht => ?_) measurableSet_Ioi).integrable_indicator measurableSet_Ioi
  have ht0 : (0 : ℝ) ≤ t := le_of_lt (lt_trans zero_lt_one ht)
  rw [Real.rpow_neg ht0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem S10_fF_zero (χ : ℝ → ℝ) : S10_fF χ 0 = 0 := by
  funext p
  simp [S10_fF, S10_trig]

theorem S10_fF_memLp (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (x : E4) :
    MemLp (S10_fF χ x) 2 (volume : Measure (ℝ × E4)) := by
  refine (memLp_two_iff_integrable_sq (S10_fF_meas χ x).aestronglyMeasurable).2 ?_
  have h2 := S10_cube_integrable.mul_prod
    ((S07_norm_pow_weight_integrable χ hχ 2).const_mul (4 * ‖x‖ ^ 2))
  refine h2.mono' ((S10_fF_meas χ x).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := S10_fF_sub_sq χ hχ x 0 p
  simpa only [S10_fF_zero, Pi.zero_apply, sub_zero] using h

theorem S10_fX_inner (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (l k : ℝ≥0) (x y : E4) :
    ⟪(S10_fX_memLp χ hχ l x).toLp _, (S10_fX_memLp χ hχ k y).toLp _⟫ =
      ∫ r in (0 : ℝ)..(min l k : ℝ≥0), kappa χ (Real.exp r • (x - y)) := by
  rw [S10_inner, intervalIntegral.integral_of_le (NNReal.coe_nonneg _),
    ← integral_indicator measurableSet_Ioc, Measure.volume_eq_prod,
    integral_prod (fun p => S10_fX χ l x p * S10_fX χ k y p)
      (by
        rw [← Measure.volume_eq_prod]
        exact (S10_fX_memLp χ hχ l x).integrable_mul (S10_fX_memLp χ hχ k y))]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  dsimp only
  have hmem : r ∈ Set.Ioc (0 : ℝ) (min l k : ℝ≥0) ↔
      r ∈ Set.Ioc (0 : ℝ) l ∧ r ∈ Set.Ioc (0 : ℝ) k := by
    simp only [Set.mem_Ioc, NNReal.coe_min, le_min_iff]
    tauto
  by_cases h : r ∈ Set.Ioc (0 : ℝ) (min l k : ℝ≥0)
  · obtain ⟨h1, h2⟩ := hmem.1 h
    rw [Set.indicator_of_mem h, ← (S10_trig_mul χ hχ (Real.exp r) x y).2]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    have hw := Real.mul_self_sqrt (S07_weight_nonneg χ hχ ξ)
    simp only [S10_fX, Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul]
    linear_combination
      (S10_trig (Real.exp r * inner ℝ x ξ) * S10_trig (Real.exp r * inner ℝ y ξ)) * hw
  · rw [Set.indicator_of_notMem h]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
    rw [hmem, not_and_or] at h
    rcases h with h | h <;> simp [S10_fX, Set.indicator_of_notMem h]

theorem S10_fF_inner (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (x y : E4) :
    ⟪(S10_fF_memLp χ hχ x).toLp _, (S10_fF_memLp χ hχ y).toLp _⟫ = pinnedCov χ x y := by
  unfold pinnedCov
  rw [S10_inner, ← integral_indicator measurableSet_Ioi, Measure.volume_eq_prod,
    integral_prod (fun p => S10_fF χ x p * S10_fF χ y p)
      (by
        rw [← Measure.volume_eq_prod]
        exact (S10_fF_memLp χ hχ x).integrable_mul (S10_fF_memLp χ hχ y))]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases ht : t ∈ Set.Ioi (1 : ℝ)
  · have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [Set.indicator_of_mem ht]
    have hxy := S10_trig_mul χ hχ t⁻¹ x y
    have hx := S10_trig_integral χ hχ (t⁻¹ • x)
    have hy := S10_trig_integral χ hχ (t⁻¹ • y)
    simp only [real_inner_smul_left] at hx hy
    have hpt : ∀ ξ : E4, S10_fF χ x (t, ξ) * S10_fF χ y (t, ξ) = t⁻¹ *
        (S10_trig (t⁻¹ * inner ℝ x ξ) * S10_trig (t⁻¹ * inner ℝ y ξ) * S07_weight χ ξ -
          S10_trig (t⁻¹ * inner ℝ x ξ) * S07_weight χ ξ -
          S10_trig (t⁻¹ * inner ℝ y ξ) * S07_weight χ ξ + S07_weight χ ξ) := by
      intro ξ
      have hw := Real.mul_self_sqrt (S07_weight_nonneg χ hχ ξ)
      have hi := Real.mul_self_sqrt (inv_pos.2 ht0).le
      simp only [S10_fF, Set.indicator_of_mem ht]
      linear_combination
        ((S10_trig (t⁻¹ * inner ℝ x ξ) - 1) * (S10_trig (t⁻¹ * inner ℝ y ξ) - 1) *
          (Real.sqrt (S07_weight χ ξ) * Real.sqrt (S07_weight χ ξ))) * hi +
        (t⁻¹ * ((S10_trig (t⁻¹ * inner ℝ x ξ) - 1) *
          (S10_trig (t⁻¹ * inner ℝ y ξ) - 1))) * hw
    have hw1 : ∫ ξ : E4, S07_weight χ ξ = 1 := by
      rw [← S07_kappa_zero χ hχ, S07_kappa_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp
    have i1 : Integrable (fun ξ : E4 =>
        S10_trig (t⁻¹ * inner ℝ x ξ) * S10_trig (t⁻¹ * inner ℝ y ξ) * S07_weight χ ξ -
          S10_trig (t⁻¹ * inner ℝ x ξ) * S07_weight χ ξ) := hxy.1.sub hx.1
    have i2 : Integrable (fun ξ : E4 =>
        S10_trig (t⁻¹ * inner ℝ x ξ) * S10_trig (t⁻¹ * inner ℝ y ξ) * S07_weight χ ξ -
          S10_trig (t⁻¹ * inner ℝ x ξ) * S07_weight χ ξ -
          S10_trig (t⁻¹ * inner ℝ y ξ) * S07_weight χ ξ) := i1.sub hy.1
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
      integral_add i2 (S07_weight_integrable χ hχ), integral_sub i1 hy.1,
      integral_sub hxy.1 hx.1, hxy.2, hx.2, hy.2, hw1, inv_mul_eq_div]
  · rw [Set.indicator_of_notMem ht]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ => ?_)
    simp [S10_fF, Set.indicator_of_notMem ht]

/-! ### The two fields -/

theorem S10_toLp_sub (z z' : Fin 4 → ℝ) :
    ‖(WithLp.toLp 2 z : E4) - WithLp.toLp 2 z'‖ ≤ 2 * ‖z - z'‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i : Fin 4, ‖((WithLp.toLp 2 z : E4) - WithLp.toLp 2 z') i‖ ^ 2 ≤ ‖z - z'‖ ^ 2 :=
    fun i => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (z - z') i) 2
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem S10_one_sub_le (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (z : E4) :
    1 - kappa χ z ≤ (∫ ξ : E4, ‖ξ‖ * S07_weight χ ξ) * ‖z‖ := by
  rw [S07_one_sub_eq χ hχ z, ← integral_mul_const]
  have h1 : Integrable (fun ξ : E4 => ‖ξ‖ * S07_weight χ ξ) := by
    simpa using S07_norm_pow_weight_integrable χ hχ 1
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun ξ => mul_nonneg (sub_nonneg.2 (Real.cos_le_one _))
      (S07_weight_nonneg χ hχ ξ)) (h1.mul_const _) (Eventually.of_forall fun ξ => ?_)
  have h2 : 1 - Real.cos (inner ℝ z ξ) ≤ ‖z‖ * ‖ξ‖ := by
    have h := Real.lipschitzWith_cos.dist_le_mul 0 (inner ℝ z ξ)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, Real.cos_zero, zero_sub,
      abs_neg] at h
    exact (le_abs_self _).trans (h.trans (abs_real_inner_le_norm _ _))
  calc (1 - Real.cos (inner ℝ z ξ)) * S07_weight χ ξ
      ≤ (‖z‖ * ‖ξ‖) * S07_weight χ ξ :=
        mul_le_mul_of_nonneg_right h2 (S07_weight_nonneg χ hχ ξ)
    _ = ‖ξ‖ * S07_weight χ ξ * ‖z‖ := by ring

/-- The scale field. -/
theorem S10_scale (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    ∃ X : ℝ≥0 → E4 → (ℕ → ℝ) → ℝ, IsScaleField χ LQGDimension.ExistAsm.stdP X := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (ℝ × E4))) :=
    Lp.SecondCountableTopology
  set v : ℝ≥0 × E4 → Lp ℝ 2 (volume : Measure (ℝ × E4)) :=
    fun q => (S10_fX_memLp χ hχ q.1 q.2).toLp _ with hv
  obtain ⟨W, hWm, hWg, hW0, hWc, _, hWlaw⟩ := S10_gauss v
  set g : (Fin 5 → ℝ) → ℝ≥0 × E4 :=
    fun z => ((z 0).toNNReal, WithLp.toLp 2 (Fin.tail z)) with hg
  have hlip : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Fin 5 → ℝ, ‖z‖ ≤ n → ‖z'‖ ≤ n →
      ‖v (g z) - v (g z')‖ ^ 2 ≤ C * ‖z - z'‖ := by
    intro n
    set B := ∫ ξ : E4, ‖ξ‖ * S07_weight χ ξ with hB
    have hB0 : 0 ≤ B :=
      integral_nonneg fun ξ => mul_nonneg (norm_nonneg ξ) (S07_weight_nonneg χ hχ ξ)
    refine ⟨1 + 4 * (n * (B * Real.exp n)), by positivity, fun z z' hz hz' => ?_⟩
    set l : ℝ≥0 := (z 0).toNNReal with hl
    set k : ℝ≥0 := (z' 0).toNNReal with hk
    set x : E4 := WithLp.toLp 2 (Fin.tail z) with hx
    set y : E4 := WithLp.toLp 2 (Fin.tail z') with hy
    have hbound : ∀ (w : Fin 5 → ℝ), ‖w‖ ≤ n → ((w 0).toNNReal : ℝ) ≤ n := by
      intro w hw
      rw [Real.coe_toNNReal']
      exact max_le (((le_abs_self _).trans (norm_le_pi_norm w 0)).trans hw) (Nat.cast_nonneg n)
    have hself : ∀ (m : ℝ≥0) (a : E4), ‖v (m, a)‖ ^ 2 = (m : ℝ) := by
      intro m a
      rw [← real_inner_self_eq_norm_sq, hv]
      dsimp only
      rw [S10_fX_inner χ hχ, min_self, sub_self]
      simp [S07_kappa_zero χ hχ]
    have hcross : ⟪v (l, x), v (k, y)⟫ =
        ∫ r in (0 : ℝ)..(min l k : ℝ≥0), kappa χ (Real.exp r • (x - y)) :=
      S10_fX_inner χ hχ l k x y
    have hsq : ‖v (g z) - v (g z')‖ ^ 2 = (l : ℝ) + k -
        2 * ∫ r in (0 : ℝ)..(min l k : ℝ≥0), kappa χ (Real.exp r • (x - y)) := by
      change ‖v (l, x) - v (k, y)‖ ^ 2 = _
      rw [norm_sub_sq_real, hself, hself, hcross]
      ring
    set m : ℝ := ((min l k : ℝ≥0) : ℝ) with hm
    have hm0 : 0 ≤ m := NNReal.coe_nonneg _
    have hmn : m ≤ n := (NNReal.coe_le_coe.2 (min_le_left l k)).trans (hbound z hz)
    have hcont : Continuous fun r : ℝ => kappa χ (Real.exp r • (x - y)) :=
      (S07_kappa_continuous χ hχ).comp (Real.continuous_exp.smul continuous_const)
    have hint : ∫ r in (0 : ℝ)..m, (1 - kappa χ (Real.exp r • (x - y))) ≤
        m * (B * (Real.exp n * ‖x - y‖)) := by
      have h := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun r => 1 - kappa χ (Real.exp r • (x - y)))
        (g := fun _ => B * (Real.exp n * ‖x - y‖)) hm0
        ((continuous_const.sub hcont).intervalIntegrable _ _)
        intervalIntegrable_const (fun r hr => by
          refine (S10_one_sub_le χ hχ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (hr.2.trans hmn)) (norm_nonneg _)) hB0)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
      exact h
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
    have habs : (l : ℝ) + k - 2 * m = |(l : ℝ) - k| := by
      rw [hm, NNReal.coe_min, ← max_sub_min_eq_abs']
      have := min_add_max (l : ℝ) k
      linarith
    have hlk : |(l : ℝ) - k| ≤ ‖z - z'‖ := by
      rw [hl, hk, Real.coe_toNNReal', Real.coe_toNNReal']
      exact (abs_max_sub_max_le_abs _ _ _).trans (norm_le_pi_norm (z - z') 0)
    have hxy : ‖x - y‖ ≤ 2 * ‖z - z'‖ := by
      refine (S10_toLp_sub _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        norm_le_pi_norm (z - z') i.succ
    have h2 : m * (B * (Real.exp n * ‖x - y‖)) ≤
        n * (B * (Real.exp n * (2 * ‖z - z'‖))) := by
      refine mul_le_mul hmn ?_ (by positivity) (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le) hB0
    rw [hsq]
    linear_combination hint * 2 + h2 * 2 + hlk + habs.le
  obtain ⟨Y, hYm, hYc, hYae⟩ := S10_modification (P := LQGDimension.ExistAsm.stdP)
    (by norm_num : 5 < 6) (fun z => v (g z)) (fun z => W (g z)) (fun z => hWm _)
    (fun z z' => hWlaw _ _) hlip
  have hgc : ∀ (l : ℝ≥0) (x : E4), g (Fin.cons (l : ℝ) (WithLp.ofLp x)) = (l, x) := by
    intro l x
    simp [hg, Real.toNNReal_coe]
  set X : ℝ≥0 → E4 → (ℕ → ℝ) → ℝ :=
    fun l x => Y (Fin.cons (l : ℝ) (WithLp.ofLp x)) with hX
  have hae : ∀ (l : ℝ≥0) (x : E4), W (l, x) =ᵐ[LQGDimension.ExistAsm.stdP] X l x := by
    intro l x
    have h := hYae (Fin.cons (l : ℝ) (WithLp.ofLp x))
    rw [hgc] at h
    exact h.symm
  refine ⟨X, ⟨fun l x => hYm _, fun ω => ?_, ?_, fun l x => ?_, fun l x k y => ?_⟩⟩
  · exact (hYc ω).comp (Continuous.finCons (NNReal.continuous_coe.comp continuous_fst)
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  · exact hWg.congr fun q => hae q.1 q.2
  · rw [← integral_congr_ae (hae l x)]
    exact hW0 _
  · rw [← S10_fX_inner χ hχ, ← hWc (l, x) (k, y)]
    refine integral_congr_ae ?_
    filter_upwards [hae l x, hae k y] with ω h1 h2
    rw [h1, h2]

/-- The pinned field. -/
theorem S10_pinned (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    ∃ F : E4 → (ℕ → ℝ) → ℝ, IsPinnedField χ LQGDimension.ExistAsm.stdP F := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (ℝ × E4))) :=
    Lp.SecondCountableTopology
  set v : E4 → Lp ℝ 2 (volume : Measure (ℝ × E4)) :=
    fun x => (S10_fF_memLp χ hχ x).toLp _ with hv
  obtain ⟨W, hWm, hWg, hW0, hWc, hWi, hWlaw⟩ := S10_gauss v
  have hlip : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Fin 4 → ℝ, ‖z‖ ≤ n → ‖z'‖ ≤ n →
      ‖v (WithLp.toLp 2 z) - v (WithLp.toLp 2 z')‖ ^ 2 ≤ C * ‖z - z'‖ := by
    intro n
    set K : ℝ := ∫ t, (Set.Ioi 1).indicator (fun t : ℝ => (t ^ 3)⁻¹) t with hK
    set M : ℝ := ∫ ξ : E4, ‖ξ‖ ^ 2 * S07_weight χ ξ with hM
    have hK0 : 0 ≤ K := integral_nonneg fun t =>
      Set.indicator_nonneg (fun s (hs : (1 : ℝ) < s) =>
        inv_nonneg.2 (pow_nonneg (zero_le_one.trans hs.le) 3)) t
    have hM0 : 0 ≤ M :=
      integral_nonneg fun ξ => mul_nonneg (sq_nonneg _) (S07_weight_nonneg χ hχ ξ)
    refine ⟨16 * K * M * (2 * n), by positivity, fun z z' hz hz' => ?_⟩
    set x : E4 := WithLp.toLp 2 z with hx
    set y : E4 := WithLp.toLp 2 z' with hy
    have hsub := (S10_fF_memLp χ hχ x).sub (S10_fF_memLp χ hχ y)
    have hsq : ‖v x - v y‖ ^ 2 =
        ∫ p : ℝ × E4, (S10_fF χ x p - S10_fF χ y p) ^ 2 := by
      have h : v x - v y = hsub.toLp _ := (MemLp.toLp_sub _ _).symm
      rw [h, ← real_inner_self_eq_norm_sq, S10_inner]
      exact integral_congr_ae (Eventually.of_forall fun p => by
        simp only [Pi.sub_apply]
        ring)
    have hb : ‖v x - v y‖ ^ 2 ≤ K * (4 * ‖x - y‖ ^ 2 * M) := by
      rw [hsq, hK, hM, ← integral_const_mul (4 * ‖x - y‖ ^ 2), ← integral_prod_mul,
        ← Measure.volume_eq_prod]
      refine integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) ?_
        (Eventually.of_forall fun p => S10_fF_sub_sq χ hχ x y p)
      rw [Measure.volume_eq_prod]
      exact S10_cube_integrable.mul_prod
        ((S07_norm_pow_weight_integrable χ hχ 2).const_mul _)
    have hxy : ‖x - y‖ ≤ 2 * ‖z - z'‖ := S10_toLp_sub z z'
    have hzz : ‖z - z'‖ ≤ 2 * n := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖x - y‖ ^ 2 ≤ 4 * ((2 * n) * ‖z - z'‖) := by
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
      have h4 := mul_le_mul_of_nonneg_right hzz (norm_nonneg (z - z'))
      nlinarith
    refine hb.trans ?_
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num :
      (0 : ℝ) ≤ 4) hK0) hM0)
    linear_combination h5
  obtain ⟨Y, hYm, hYc, hYae⟩ := S10_modification (P := LQGDimension.ExistAsm.stdP)
    (by norm_num : 4 < 6) (fun z => v (WithLp.toLp 2 z)) (fun z => W (WithLp.toLp 2 z))
    (fun z => hWm _) (fun z z' => hWlaw _ _) hlip
  set F : E4 → (ℕ → ℝ) → ℝ := fun x ω => Y (WithLp.ofLp x) ω - Y 0 ω with hF
  have hv0 : v 0 = 0 := by
    have h : ‖v 0‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hv]
      dsimp only
      rw [S10_inner, S10_fF_zero]
      simp
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  have hW00 : W 0 =ᵐ[LQGDimension.ExistAsm.stdP] 0 := by
    have h : ∫ ω, W 0 ω * W 0 ω ∂LQGDimension.ExistAsm.stdP = 0 := by
      rw [hWc, hv0, inner_zero_left]
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (W 0 ω))
      (hWi 0 0)).1 h
    filter_upwards [h1] with ω hω
    exact mul_self_eq_zero.1 hω
  have hae : ∀ x : E4, W x =ᵐ[LQGDimension.ExistAsm.stdP] F x := by
    intro x
    have h0 := hYae 0
    rw [WithLp.toLp_zero] at h0
    filter_upwards [hYae (WithLp.ofLp x), h0, hW00] with ω h1 h2 h3
    rw [WithLp.toLp_ofLp] at h1
    simp only [hF, h1, h2, h3, Pi.zero_apply, sub_zero]
  refine ⟨F, ⟨fun x => (hYm _).sub (hYm _), fun ω => ?_, hWg.congr hae,
    fun x => ?_, fun ω => ?_, fun x y => ?_⟩⟩
  · exact ((hYc ω).comp (PiLp.continuous_ofLp 2 _)).sub continuous_const
  · rw [← integral_congr_ae (hae x)]
    exact hW0 _
  · simp [hF]
  · rw [← S10_fF_inner χ hχ, ← hWc x y]
    refine integral_congr_ae ?_
    filter_upwards [hae x, hae y] with ω h1 h2
    rw [h1, h2]

/-- A Gaussian process read on the first factor of a product stays Gaussian. -/
theorem S10_comp_law {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) (hm : ∀ t, Measurable (Z t))
    (π : Ω' → Ω) (hπ : MeasurePreserving π P' P) :
    IsGaussianProcess (fun t ω => Z t (π ω)) P' := by
  refine ⟨fun I => ⟨(Measurable.of_eval fun i : I => (hm i.1).comp hπ.measurable).aemeasurable,
    ?_⟩⟩
  have hR : Measurable fun ω => I.restrict (Z · ω) :=
    Measurable.of_eval fun i => hm i.1
  have h : P'.map (fun ω => I.restrict (Z · (π ω))) = P.map (fun ω => I.restrict (Z · ω)) := by
    conv_rhs => rw [← hπ.map_eq]
    rw [Measure.map_map hR hπ.measurable]
    rfl
  rw [h]
  exact (hZ.hasGaussianLaw I).isGaussian_map

theorem S10_input_holds (_h1 : S07_kappa) : S10_input := by
  intro χ hχ
  obtain ⟨X, hX⟩ := S10_scale χ hχ
  obtain ⟨F, hF⟩ := S10_pinned χ hχ
  set P := LQGDimension.ExistAsm.stdP with hP
  have : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have h1 : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hint : ∀ (π : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ)), MeasurePreserving π (P.prod P) P →
      ∀ f : (ℕ → ℝ) → ℝ, Measurable f → ∫ ω, f (π ω) ∂(P.prod P) = ∫ ω, f ω ∂P := by
    intro π hπ f hf
    conv_rhs => rw [← hπ.map_eq]
    exact (integral_map hπ.measurable.aemeasurable hf.aestronglyMeasurable).symm
  refine ⟨(ℕ → ℝ) × (ℕ → ℝ), inferInstance, P.prod P, inferInstance,
    fun l x ω => X l x ω.1, fun x ω => F x ω.2, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨fun l x => (hX.measurable l x).comp measurable_fst,
      fun ω => hX.continuous ω.1,
      S10_comp_law hX.gaussian (fun p => hX.measurable p.1 p.2) Prod.fst h1,
      fun l x => ?_, fun l x k y => ?_⟩
    · rw [hint Prod.fst h1 (X l x) (hX.measurable l x)]
      exact hX.centred l x
    · rw [hint Prod.fst h1 (fun ω => X l x ω * X k y ω)
        ((hX.measurable l x).mul (hX.measurable k y))]
      exact hX.covariance l x k y
  · refine ⟨fun x => (hF.measurable x).comp measurable_snd, fun ω => hF.continuous ω.2,
      S10_comp_law hF.gaussian hF.measurable Prod.snd h2, fun x => ?_,
      fun ω => hF.at_zero ω.2, fun x y => ?_⟩
    · rw [hint Prod.snd h2 (F x) (hF.measurable x)]
      exact hF.centred x
    · rw [hint Prod.snd h2 (fun ω => F x ω * F y ω) ((hF.measurable x).mul (hF.measurable y))]
      exact hF.covariance x y
  · exact indepFun_prod (Measurable.of_eval fun p : ℝ≥0 × E4 => hX.measurable p.1 p.2)
      (Measurable.of_eval fun x : E4 => hF.measurable x)

end D4
