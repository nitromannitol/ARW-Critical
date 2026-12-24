-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
L02, the stopping rule for the walk (l.713-752).  The stages, the segments inside a
stage, the separation of the segments, the split of `h_n` into its fine and coarse
parts and the rule itself follow the text.
Uses: L01, S02, S03, S08, S09 (hypotheses).
-/
import D4.Pieces.Walk
import D4.Pieces.Scales
import Sandpile.External.GaussianUpperProved
import Sandpile.External.MaxDisplacementProved
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The increments of the walk -/

/-- The law of the increments. -/
private noncomputable def L02_rule_mu : Measure (ℕ → Z4) := LatticeProb.incPathLaw 4

private instance L02_rule_mu_prob : IsProbabilityMeasure L02_rule_mu :=
  inferInstanceAs (IsProbabilityMeasure (LatticeProb.incPathLaw 4))

/-- The displacement after `m` steps. -/
private def L02_rule_S (ξ : ℕ → Z4) (m : ℕ) : Z4 := ∑ i ∈ Finset.range m, ξ i

private theorem L02_rule_path (x : Z4) (ξ : ℕ → Z4) (m : ℕ) :
    LatticeProb.sitePath x ξ m = x + L02_rule_S ξ m := rfl

private theorem L02_rule_walk (x : Z4) :
    Sandpile.walkLaw 4 x = L02_rule_mu.map (LatticeProb.sitePath x) := rfl

private theorem L02_rule_measurable_path (x : Z4) :
    Measurable (LatticeProb.sitePath x : (ℕ → Z4) → ℕ → Z4) :=
  LatticeProb.measurable_sitePath x

private instance L02_rule_walk_prob (x : Z4) :
    IsProbabilityMeasure (Sandpile.walkLaw 4 x) := by
  rw [L02_rule_walk]
  exact (Measure.isProbabilityMeasure_map_iff
    (L02_rule_measurable_path x).aemeasurable).2 inferInstance

private instance L02_rule_joint_prob {Ω : Type} [MeasurableSpace Ω] (x : Z4) (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (jointLaw x P) := by
  unfold jointLaw
  infer_instance

private theorem L02_rule_measurable_S (m : ℕ) :
    Measurable fun ξ : ℕ → Z4 => L02_rule_S ξ m :=
  Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private theorem L02_rule_S_add (ξ : ℕ → Z4) (s i : ℕ) :
    L02_rule_S ξ (s + i) = L02_rule_S ξ s + L02_rule_S (LatticeProb.shiftInc s ξ) i :=
  Finset.sum_range_add _ _ _

private theorem L02_rule_shift_le (s : ℕ) (A : Set (ℕ → Z4)) :
    L02_rule_mu (LatticeProb.shiftInc s ⁻¹' A) ≤ L02_rule_mu A := by
  have h : MeasurePreserving (LatticeProb.shiftInc s) L02_rule_mu L02_rule_mu :=
    LatticeProb.measurePreserving_shiftInc 4 s
  calc L02_rule_mu (LatticeProb.shiftInc s ⁻¹' A)
      ≤ (L02_rule_mu.map (LatticeProb.shiftInc s)) A :=
        Measure.le_map_apply h.measurable.aemeasurable A
    _ = L02_rule_mu A := by rw [h.map_eq]

private theorem L02_rule_toE_add (a b : Z4) : toE (a + b) = toE a + toE b := by
  ext i
  simp [toE]

private theorem L02_rule_toE_sub (a b : Z4) : toE (a - b) = toE a - toE b := by
  ext i
  simp [toE]

/-- The walk does not go far. -/
private theorem L02_rule_maxdisp : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 1 ≤ L → ∀ R : ℝ, 1 ≤ R →
    L02_rule_mu {ξ | ∃ i ≤ L, R ≤ ‖toE (L02_rule_S ξ i)‖} ≤
      ENNReal.ofReal (C * Real.exp (-c * R ^ 2 / (L : ℝ))) := by
  obtain ⟨C, c, hC, hc, H⟩ := Sandpile.External.maxDisplacement 4 (by norm_num)
  refine ⟨C, c, hC, hc, fun L hL R hR => ?_⟩
  refine le_trans ?_ (H L R hL hR 0)
  rw [L02_rule_walk]
  refine le_trans (measure_mono fun ξ hξ => ?_)
    (Measure.le_map_apply (L02_rule_measurable_path 0).aemeasurable _)
  obtain ⟨i, hi, h⟩ := hξ
  refine ⟨i, hi, le_of_le_of_eq h ?_⟩
  rw [EuclideanSpace.norm_eq]
  unfold Sandpile.External.latticeDist
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [L02_rule_path, toE, sq_abs]

private theorem L02_rule_iter (m : ℕ) (y x : Z4) :
    LatticeProb.walkOp^[m] (fun z : Z4 => if z = y then (1 : ℝ) else 0) x
      = LatticeProb.srwHeat 4 m (x - y) := by
  induction m generalizing x with
  | zero => simp [LatticeProb.srwHeat_zero, sub_eq_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', funext ih]
    show _ = LatticeProb.walkOp (LatticeProb.srwHeat 4 m) (x - y)
    unfold LatticeProb.walkOp LatticeProb.nbrSum
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [add_sub_right_comm, sub_right_comm]

private theorem L02_rule_point : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ y : Z4,
    L02_rule_mu {ξ | L02_rule_S ξ m = y} ≤ ENNReal.ofReal (C / (m : ℝ) ^ 2) := by
  obtain ⟨C, c, hC, hc, H⟩ := Sandpile.External.gaussianUpper 4 (by norm_num)
  refine ⟨C, hC, fun m hm y => ?_⟩
  set f : Z4 → ℝ := fun z => if z = y then (1 : ℝ) else 0 with hf
  have hfb : ∀ z, ‖f z‖ ≤ 1 := fun z => by
    simp only [hf]
    split <;> simp
  have h1 : ∫ X, f (X m) ∂(Sandpile.walkLaw 4 0) = LatticeProb.walkOp^[m] f 0 :=
    LatticeProb.integral_apply_eq_walkOp_iterate 4 m f hfb 0
  have hset : MeasurableSet {ξ : ℕ → Z4 | L02_rule_S ξ m = y} :=
    L02_rule_measurable_S m (measurableSet_singleton y)
  have h2 : ∫ X, f (X m) ∂(Sandpile.walkLaw 4 0)
      = (L02_rule_mu {ξ | L02_rule_S ξ m = y}).toReal := by
    have hfm : Measurable fun X : ℕ → Z4 => f (X m) :=
      (measurable_of_countable f).comp (measurable_pi_apply m)
    rw [L02_rule_walk, integral_map (L02_rule_measurable_path 0).aemeasurable
      hfm.aestronglyMeasurable]
    rw [show (fun ξ => f (LatticeProb.sitePath 0 ξ m))
        = Set.indicator {ξ | L02_rule_S ξ m = y} 1 from ?_]
    · exact integral_indicator_one hset
    · funext ξ
      simp [hf, L02_rule_path, Set.indicator_apply]
  have h3 : LatticeProb.walkOp^[m] f 0 = Sandpile.heatKernel 4 m 0 y := by
    rw [hf, L02_rule_iter, Sandpile.External.heatKernel_eq_srwHeat]
  have h4 : Sandpile.heatKernel 4 m 0 y ≤ C / (m : ℝ) ^ 2 := by
    refine (H m hm 0 y).trans ?_
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have e1 : (m : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [show -((4 : ℕ) : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm'.le,
        Real.rpow_natCast]
    rw [e1, div_eq_mul_inv]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    refine div_nonpos_of_nonpos_of_nonneg ?_ hm'.le
    rw [neg_mul]
    exact neg_nonpos.2 (mul_nonneg hc.le (sq_nonneg _))
  rw [← ENNReal.ofReal_toReal (measure_ne_top L02_rule_mu {ξ | L02_rule_S ξ m = y})]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← h2, h1, h3]
  exact h4

/-- Two positions of the walk at distant times are rarely close. -/
private theorem L02_rule_close : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ D : ℝ, 0 ≤ D →
    L02_rule_mu {ξ | ‖toE (L02_rule_S ξ m)‖ ≤ D} ≤
      ENNReal.ofReal (C * (2 * D + 1) ^ 4 / (m : ℝ) ^ 2) := by
  obtain ⟨C, hC, H⟩ := L02_rule_point
  refine ⟨C, hC, fun m hm D hD => ?_⟩
  set box : Finset Z4 := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-⌊D⌋) ⌊D⌋ with hbox
  have hsub : {ξ : ℕ → Z4 | ‖toE (L02_rule_S ξ m)‖ ≤ D}
      ⊆ ⋃ y ∈ box, {ξ | L02_rule_S ξ m = y} := by
    intro ξ hξ
    refine Set.mem_iUnion₂.2 ⟨L02_rule_S ξ m, ?_, rfl⟩
    rw [hbox, Fintype.mem_piFinset]
    intro i
    have h1 : ‖(toE (L02_rule_S ξ m)) i‖ ≤ D := (PiLp.norm_apply_le _ i).trans hξ
    have h2 : |((L02_rule_S ξ m i : ℤ) : ℝ)| ≤ D := h1
    rw [abs_le] at h2
    rw [Finset.mem_Icc]
    constructor
    · have : -(L02_rule_S ξ m i) ≤ ⌊D⌋ := by
        rw [Int.le_floor]
        push_cast
        linarith [h2.1]
      omega
    · rw [Int.le_floor]
      exact h2.2
  have hfl : (0 : ℤ) ≤ ⌊D⌋ := Int.floor_nonneg.2 hD
  have hcard : (box.card : ℝ) ≤ (2 * D + 1) ^ 4 := by
    have h1 : box.card = (2 * ⌊D⌋ + 1).toNat ^ 4 := by
      rw [hbox, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 2
      omega
    have h2 : (((2 * ⌊D⌋ + 1).toNat : ℕ) : ℝ) = 2 * (⌊D⌋ : ℝ) + 1 := by
      have h3 : (((2 * ⌊D⌋ + 1).toNat : ℕ) : ℤ) = 2 * ⌊D⌋ + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h3
    rw [h1, Nat.cast_pow, h2]
    have h4 : (0 : ℝ) ≤ (⌊D⌋ : ℝ) := by exact_mod_cast hfl
    exact pow_le_pow_left₀ (by positivity) (by linarith [Int.floor_le D]) 4
  calc L02_rule_mu {ξ | ‖toE (L02_rule_S ξ m)‖ ≤ D}
      ≤ ∑ y ∈ box, L02_rule_mu {ξ | L02_rule_S ξ m = y} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _y ∈ box, ENNReal.ofReal (C / (m : ℝ) ^ 2) := Finset.sum_le_sum fun y _ => H m hm y
    _ = ENNReal.ofReal ((box.card : ℝ) * (C / (m : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * (2 * D + 1) ^ 4 / (m : ℝ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', mul_comm C]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC.le) (sq_nonneg _)

/-- Functions of disjoint blocks of increments are independent. -/
private theorem L02_rule_blocks {L q : ℕ} (hLq : L ≤ q) (f : (ℕ → Z4) → ℝ≥0∞)
    (hf : Measurable f) (hdep : ∀ ξ η : ℕ → Z4, (∀ i < L, ξ i = η i) → f ξ = f η)
    (a J : ℕ) :
    ∫⁻ ξ, ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (a + j * q) ξ) ∂L02_rule_mu
      = (∫⁻ ξ, f ξ ∂L02_rule_mu) ^ J := by
  have hmp : ∀ s, MeasurePreserving (LatticeProb.shiftInc s) L02_rule_mu L02_rule_mu :=
    fun s => LatticeProb.measurePreserving_shiftInc 4 s
  have hG : ∀ J : ℕ, Measurable fun ξ : ℕ → Z4 =>
      ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (j * q) ξ) := fun J =>
    Finset.measurable_prod _ fun j _ => hf.comp (hmp _).measurable
  have h0 : ∀ J : ℕ, ∫⁻ ξ, ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (j * q) ξ)
      ∂L02_rule_mu = (∫⁻ ξ, f ξ ∂L02_rule_mu) ^ J := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have hsplit : ∀ ξ : ℕ → Z4,
          ∏ j ∈ Finset.range (J + 1), f (LatticeProb.shiftInc (j * q) ξ)
            = ((f ∘ LatticeProb.truncInc q) *
              ((fun η => ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (j * q) η)) ∘
                LatticeProb.shiftInc q)) ξ := by
        intro ξ
        rw [Finset.prod_range_succ', mul_comm, Pi.mul_apply, Function.comp_apply,
          Function.comp_apply]
        congr 1
        · refine hdep _ _ fun i hi => ?_
          have hiq : i < q := lt_of_lt_of_le hi hLq
          simp [LatticeProb.shiftInc, LatticeProb.truncInc, hiq]
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1
          funext k
          simp only [LatticeProb.shiftInc]
          congr 1
          ring
      have hind : IndepFun (f ∘ LatticeProb.truncInc q)
          ((fun η => ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (j * q) η)) ∘
            LatticeProb.shiftInc q) L02_rule_mu :=
        (LatticeProb.indepFun_truncInc_shiftInc 4 q).comp hf (hG J)
      simp only [hsplit]
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hf.comp (LatticeProb.measurable_truncInc q)) ((hG J).comp (hmp q).measurable) hind]
      have e1 : ∫⁻ ξ, (f ∘ LatticeProb.truncInc q) ξ ∂L02_rule_mu
          = ∫⁻ ξ, f ξ ∂L02_rule_mu := by
        refine lintegral_congr fun ξ => hdep _ _ fun i hi => ?_
        have hiq : i < q := lt_of_lt_of_le hi hLq
        simp [LatticeProb.truncInc, hiq]
      have e2 := (hmp q).lintegral_comp (hG J)
      rw [e1, pow_succ', ← ih, ← e2]
      rfl
  have h1 : ∀ ξ : ℕ → Z4, ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (a + j * q) ξ)
      = ∏ j ∈ Finset.range J, f (LatticeProb.shiftInc (j * q) (LatticeProb.shiftInc a ξ)) := by
    intro ξ
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    funext k
    simp only [LatticeProb.shiftInc]
    congr 1
    ring
  simp only [h1]
  rw [(hmp a).lintegral_comp (hG J), h0]

/-! ### The field -/

variable {Ω : Type} [MeasurableSpace Ω]

private theorem L02_rule_meas_Klat (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (x : Z4) :
    Measurable fun t : ℝ => Klat χ t x := by
  have hth : Measurable fun p : ℝ × E4 => theta p.2 := by
    have hc : Continuous fun ξ : E4 => theta ξ := by
      unfold theta lam
      refine Real.continuous_arccos.comp (Continuous.div_const ?_ _)
      exact continuous_finsetSum _ fun i _ =>
        Real.continuous_cos.comp (PiLp.continuous_apply 2 _ i)
    exact hc.measurable.comp measurable_snd
  have hsum : Measurable fun p : ℝ × E4 =>
      ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) := by
    have e : (fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)))
        = fun p => (∑' j : ℤ, ENNReal.ofReal
          (χ (p.1 * (theta p.2 + 2 * Real.pi * j)))).toReal := by
      funext p
      rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
      exact tsum_congr fun j => (ENNReal.toReal_ofReal (hχ.nonneg _)).symm
    rw [e]
    refine (Measurable.tsum fun j => ?_).ennreal_toReal
    exact ENNReal.measurable_ofReal.comp
      (χ.continuous.measurable.comp (measurable_fst.mul (hth.add_const _)))
  have hK : Measurable fun p : ℝ × E4 => Khat χ p.1 p.2 := by
    unfold Khat
    refine Measurable.mul (Measurable.const_mul ?_ _) hsum
    exact (((measurable_fst.pow_const 4).div_const _).add
      ((measurable_fst.pow_const 2).div_const _))
  have hcos : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) :=
    (Real.continuous_cos.comp
      (Continuous.inner continuous_const continuous_snd)).measurable
  have h := (hcos.mul hK).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict torusBox)
  unfold Klat
  exact h.measurable.const_mul _

/-- `K_t(x)/t` is integrable near zero. -/
private theorem L02_rule_integrable (h3 : S08_variance) (h5 : S03_origin) (χ : 𝓢(ℝ, ℝ))
    (hχ : Admissible χ) (x : Z4) (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun q => Klat χ q x / q) (Set.Ioc 0 c) := by
  obtain ⟨_, _, _, _, hint, _⟩ := h3 χ hχ
  refine Integrable.mono' (hint c hc)
    (((L02_rule_meas_Klat χ hχ x).div measurable_id).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun q hq => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hq.1]
  exact div_le_div_of_nonneg_right (((h5 χ hχ).1 q hq.1).2 x) hq.1.le

/-- The fine part of the field: the scales up to `r`, where `n' = V(r)`. -/
private def L02_rule_fine (h : ℝ → Z4 → Ω → ℝ) (n n' : ℝ) (p : ℝ × Z4) (ω : Ω) : ℝ :=
  h (n - n' + max 0 (min p.1 n')) p.2 ω - h (n - n') p.2 ω

private theorem L02_rule_gauss_sub {T S : Type*} {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (f g : S → T) :
    IsGaussianProcess (fun s ω => X (f s) ω - X (g s) ω) P := by
  classical
  refine hX.of_isGaussianProcess fun s => ⟨{f s, g s},
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({f s, g s} : Finset T) => ℝ)
        ⟨f s, by simp⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({f s, g s} : Finset T) => ℝ)
        ⟨g s, by simp⟩, fun ω => ?_⟩
  simp

/-- Centred Gaussian processes with the same covariance have the same law. -/
private theorem L02_rule_law {ι : Type*} {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {X : ι → Ω₁ → ℝ} {Y : ι → Ω₂ → ℝ}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i))
    (cX : ∀ i, ∫ ω, X i ω ∂P₁ = 0) (cY : ∀ i, ∫ ω, Y i ω ∂P₂ = 0)
    (cov : ∀ i j, ∫ ω, X i ω * X j ω ∂P₁ = ∫ ω, Y i ω * Y j ω ∂P₂) :
    P₁.map (fun ω i => X i ω) = P₂.map (fun ω i => Y i ω) := by
  classical
  have hmX : Measurable fun ω i => X i ω := Measurable.of_eval mX
  have hmY : Measurable fun ω i => Y i ω := Measurable.of_eval mY
  have : IsProbabilityMeasure (P₂.map fun ω i => Y i ω) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).2 inferInstance
  refine IsProjectiveLimit.unique (P := fun I : Finset ι =>
    (P₂.map fun ω i => Y i ω).map I.restrict) ?_ (fun I => rfl)
  intro I
  have hrX : Measurable fun ω => I.restrict (fun i => X i ω) :=
    (Finset.measurable_restrict _).comp hmX
  have hrY : Measurable fun ω => I.restrict (fun i => Y i ω) :=
    (Finset.measurable_restrict _).comp hmY
  show (P₁.map fun ω i => X i ω).map I.restrict = (P₂.map fun ω i => Y i ω).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict _) hmX,
    Measure.map_map (Finset.measurable_restrict _) hmY]
  show P₁.map (fun ω => I.restrict (fun i => X i ω))
    = P₂.map (fun ω => I.restrict (fun i => Y i ω))
  have gX : IsGaussian (P₁.map fun ω => I.restrict (fun i => X i ω)) :=
    (hX.hasGaussianLaw I).isGaussian_map
  have gY : IsGaussian (P₂.map fun ω => I.restrict (fun i => Y i ω)) :=
    (hY.hasGaussianLaw I).isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : I → ℝ := fun k => L (Pi.single k 1) with hc
  have hLc : ∀ y : I → ℝ, L y = ∑ k, y k * c k := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Pi.single k (y k) : I → ℝ) = y k • Pi.single k 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have key : ∀ {Ω' : Type} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
      (Z : ι → Ω' → ℝ), IsGaussianProcess Z P → (∀ i, ∫ ω, Z i ω ∂P = 0) →
      (∫ ω, L (I.restrict (fun i => Z i ω)) ∂P = 0) ∧
      (∫ ω, (L (I.restrict (fun i => Z i ω))) ^ 2 ∂P
        = ∑ k : I, ∑ l : I, c k * c l * ∫ ω, Z k ω * Z l ω ∂P) := by
    intro Ω' _ P _ Z hZ cZ
    have hmem : ∀ i, MemLp (Z i) 2 P := fun i => (hZ.hasGaussianLaw_eval i).memLp_two
    have hval : ∀ ω, L (I.restrict (fun i => Z i ω)) = ∑ k : I, Z k ω * c k := fun ω => hLc _
    constructor
    · simp only [hval]
      rw [integral_finsetSum _ fun k _ => ((hmem _).integrable one_le_two).mul_const _]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_mul_const, cZ, zero_mul]
    · have hsq : ∀ ω, (L (I.restrict (fun i => Z i ω))) ^ 2
          = ∑ k : I, ∑ l : I, c k * c l * (Z k ω * Z l ω) := by
        intro ω
        rw [hval, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hint : ∀ k l : I, Integrable (fun ω => c k * c l * (Z k ω * Z l ω)) P :=
        fun k l => ((hmem _).integrable_mul (hmem _)).const_mul _
      simp only [hsq]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint k l]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  have kX := key P₁ X hX cX
  have kY := key P₂ Y hY cY
  have hmean : ∫ z, L z ∂(P₁.map fun ω => I.restrict (fun i => X i ω))
      = ∫ z, L z ∂(P₂.map fun ω => I.restrict (fun i => Y i ω)) := by
    rw [integral_map hrX.aemeasurable L.continuous.aestronglyMeasurable,
      integral_map hrY.aemeasurable L.continuous.aestronglyMeasurable, kX.1, kY.1]
  have hvar : variance L (P₁.map fun ω => I.restrict (fun i => X i ω))
      = variance L (P₂.map fun ω => I.restrict (fun i => Y i ω)) := by
    rw [variance_map L.continuous.aemeasurable hrX.aemeasurable,
      variance_map L.continuous.aemeasurable hrY.aemeasurable,
      variance_of_integral_eq_zero (L.continuous.measurable.comp hrX).aemeasurable kX.1,
      variance_of_integral_eq_zero (L.continuous.measurable.comp hrY).aemeasurable kY.1]
    show ∫ ω, (L (I.restrict (fun i => X i ω))) ^ 2 ∂P₁
      = ∫ ω, (L (I.restrict (fun i => Y i ω))) ^ 2 ∂P₂
    rw [kX.2, kY.2]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [cov]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    IsGaussian.map_eq_gaussianReal L, IsGaussian.map_eq_gaussianReal L, hmean, hvar]

/-- A time profile which crosses at level `m(n') + 1/2` below the barrier `1`. -/
private def L02_rule_Gset (n' : ℝ) : Set (ℝ → ℝ) :=
  {g | (∀ q : ℚ, g (max 0 (min (q : ℝ) n')) - slope n' * max 0 (min (q : ℝ) n') ≤ 1) ∧
    mlat n' + 1 / 2 ≤ g n'}

private theorem L02_rule_measurableSet_Gset (n' : ℝ) : MeasurableSet (L02_rule_Gset n') := by
  have e : L02_rule_Gset n'
      = (⋂ q : ℚ, {g : ℝ → ℝ |
          g (max 0 (min (q : ℝ) n')) - slope n' * max 0 (min (q : ℝ) n') ≤ 1})
        ∩ {g | mlat n' + 1 / 2 ≤ g n'} := by
    ext g
    simp only [L02_rule_Gset, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  exact (MeasurableSet.iInter fun q =>
      measurableSet_le ((measurable_pi_apply _).sub measurable_const) measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply _))

omit [MeasurableSpace Ω] in
private theorem L02_rule_below_iff {n' : ℝ} (hn : 0 ≤ n') (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4)
    (hc : Continuous fun s => h s x ω) :
    (Below n' 1 h ω x ∧ mlat n' + 1 / 2 ≤ h n' x ω) ↔
      (fun u => h u x ω) ∈ L02_rule_Gset n' := by
  refine and_congr ⟨fun H q => ?_, fun H s hs => ?_⟩ Iff.rfl
  · exact H _ ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  · have hcl : Continuous fun t : ℝ => max 0 (min t n') := by fun_prop
    have hset : IsClosed
        {t : ℝ | h (max 0 (min t n')) x ω - slope n' * max 0 (min t n') ≤ 1} :=
      isClosed_le ((hc.comp hcl).sub (continuous_const.mul hcl)) continuous_const
    have := Rat.denseRange_cast.induction_on
      (p := fun t : ℝ => h (max 0 (min t n')) x ω - slope n' * max 0 (min t n') ≤ 1) s hset H
    rwa [min_eq_left hs.2, max_eq_right hs.1] at this

/-- Some site of the first `L + 1` positions of the segment `η` crosses. -/
private def L02_rule_succ (n' : ℝ) (L : ℕ) (η : ℕ → Z4) : Set (ℝ × Z4 → ℝ) :=
  {z | ∃ i ≤ L, (fun u => z (u, L02_rule_S η i)) ∈ L02_rule_Gset n'}

private theorem L02_rule_measurable_slice (x : Z4) :
    Measurable fun (z : ℝ × Z4 → ℝ) (u : ℝ) => z (u, x) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem L02_rule_measurableSet_joint (n' : ℝ) (L : ℕ) :
    MeasurableSet {p : (ℕ → Z4) × (ℝ × Z4 → ℝ) | p.2 ∈ L02_rule_succ n' L p.1} := by
  have e : {p : (ℕ → Z4) × (ℝ × Z4 → ℝ) | p.2 ∈ L02_rule_succ n' L p.1}
      = ⋃ i ∈ Set.Iic L, ⋃ x : Z4,
        {ξ : ℕ → Z4 | L02_rule_S ξ i = x} ×ˢ
          {z : ℝ × Z4 → ℝ | (fun u => z (u, x)) ∈ L02_rule_Gset n'} := by
    ext p
    constructor
    · rintro ⟨i, hi, h⟩
      exact Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_iUnion.2 ⟨_, rfl, h⟩⟩
    · intro hp
      obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 hp
      obtain ⟨x, hx, h⟩ := Set.mem_iUnion.1 hp
      have hx' : L02_rule_S p.1 i = x := hx
      refine ⟨i, hi, ?_⟩
      rw [hx']
      exact h
  rw [e]
  refine MeasurableSet.biUnion (Set.to_countable _) fun i _ => MeasurableSet.iUnion fun x => ?_
  exact (L02_rule_measurable_S i (measurableSet_singleton x)).prod
    (L02_rule_measurable_slice x (L02_rule_measurableSet_Gset n'))

private theorem L02_rule_measurableSet_succ (n' : ℝ) (L : ℕ) (η : ℕ → Z4) :
    MeasurableSet (L02_rule_succ n' L η) :=
  measurable_prodMk_left (x := η) (L02_rule_measurableSet_joint n' L)

private theorem L02_rule_succ_dep (n' : ℝ) (L : ℕ) (ξ η : ℕ → Z4)
    (h : ∀ i < L, ξ i = η i) : L02_rule_succ n' L ξ = L02_rule_succ n' L η := by
  have e : ∀ i ≤ L, L02_rule_S ξ i = L02_rule_S η i := fun i hi =>
    Finset.sum_congr rfl fun j hj => h j (lt_of_lt_of_le (Finset.mem_range.1 hj) hi)
  ext z
  constructor
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hi, by rwa [e i hi] at hz⟩
  · rintro ⟨i, hi, hz⟩
    exact ⟨i, hi, by rwa [e i hi]⟩

/-- The facts on the fine part used in one stage. -/
private structure L02_rule_Split (χ : 𝓢(ℝ, ℝ)) (N r n n' : ℝ) (P : Measure Ω)
    (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ) : Prop where
  input : IsLatticeInput χ N P h Fl
  n_def : Vsc χ N = n
  n'_def : Vsc χ r = n'
  r_pos : 0 < r
  r_le : r ≤ N
  n'_pos : 0 < n'
  n'_lt : n' < n

section Stage

variable {χ : 𝓢(ℝ, ℝ)} {N r n n' : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private theorem L02_rule_memLp (hL : IsLatticeInput χ N P h Fl) (s : ℝ) (x : Z4) :
    MemLp (h s x) 2 P :=
  (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two

omit [IsProbabilityMeasure P] in
private theorem L02_rule_measurable_fine (hL : IsLatticeInput χ N P h Fl) (p : ℝ × Z4) :
    Measurable (L02_rule_fine h n n' p) :=
  (hL.measurable_h _ _).sub (hL.measurable_h _ _)

private theorem L02_rule_centred_fine (hL : IsLatticeInput χ N P h Fl) (p : ℝ × Z4) :
    ∫ ω, L02_rule_fine h n n' p ω ∂P = 0 := by
  unfold L02_rule_fine
  rw [integral_sub ((L02_rule_memLp hL _ _).integrable one_le_two)
    ((L02_rule_memLp hL _ _).integrable one_le_two), hL.centred_h, hL.centred_h, sub_zero]

omit [IsProbabilityMeasure P] in
private theorem L02_rule_gauss_fine (hL : IsLatticeInput χ N P h Fl) :
    IsGaussianProcess (L02_rule_fine h n n') P :=
  L02_rule_gauss_sub hL.gaussian
    (fun p : ℝ × Z4 => Sum.inl (n - n' + max 0 (min p.1 n'), p.2))
    (fun p : ℝ × Z4 => Sum.inl (n - n', p.2))

variable (h3 : S08_variance) (h5 : S03_origin) (hχ : Admissible χ)
include h3 hχ

private theorem L02_rule_tau (s : ℝ) (hs : 0 ≤ s) : 0 ≤ tau χ s ∧ Vsc χ (tau χ s) = s := by
  obtain ⟨_, _, _, _, _, htau, _⟩ := h3 χ hχ
  exact htau s hs

private theorem L02_rule_tau_V (t : ℝ) (ht : 0 ≤ t) (hV : 0 ≤ Vsc χ t) :
    tau χ (Vsc χ t) = t := by
  obtain ⟨_, hmono, _⟩ := h3 χ hχ
  have h1 := L02_rule_tau h3 hχ _ hV
  exact hmono.injOn h1.1 ht h1.2

private theorem L02_rule_tau_mono (s s' : ℝ) (hs : 0 ≤ s) (hss : s ≤ s') :
    tau χ s ≤ tau χ s' := by
  obtain ⟨_, hmono, _⟩ := h3 χ hχ
  have h1 := L02_rule_tau h3 hχ s hs
  have h2 := L02_rule_tau h3 hχ s' (hs.trans hss)
  refine (hmono.le_iff_le h1.1 h2.1).1 ?_
  rw [h1.2, h2.2]
  exact hss

include h5

omit [IsProbabilityMeasure P] in
private theorem L02_rule_cov_fine (H : L02_rule_Split χ N r n n' P h Fl) (p p' : ℝ × Z4) :
    ∫ ω, L02_rule_fine h n n' p ω * L02_rule_fine h n n' p' ω ∂P
      = covH χ r (max 0 (min p.1 n')) (max 0 (min p'.1 n')) p.2 p'.2 := by
  have hL := H.input
  set u := max 0 (min p.1 n') with hu
  set v := max 0 (min p'.1 n') with hv
  have hu0 : 0 ≤ u := le_max_left _ _
  have hv0 : 0 ≤ v := le_max_left _ _
  have hun : u ≤ n' := max_le H.n'_pos.le (min_le_right _ _)
  have hvn : v ≤ n' := max_le H.n'_pos.le (min_le_right _ _)
  have hn'n := H.n'_lt.le
  have hN : 0 < N := H.r_pos.trans_le H.r_le
  have hmem : ∀ s s' : ℝ, ∀ x y : Z4, Integrable (fun ω => h s x ω * h s' y ω) P :=
    fun s s' x y => (L02_rule_memLp hL s x).integrable_mul (L02_rule_memLp hL s' y)
  have hcov : ∀ s s' : ℝ, 0 ≤ s → s ≤ n → 0 ≤ s' → s' ≤ n →
      ∫ ω, h s p.2 ω * h s' p'.2 ω ∂P = covH χ N s s' p.2 p'.2 := by
    intro s s' a b c d
    exact hL.cov_h s (by rw [H.n_def]; exact ⟨a, b⟩) s' (by rw [H.n_def]; exact ⟨c, d⟩) _ _
  have hexp : ∫ ω, L02_rule_fine h n n' p ω * L02_rule_fine h n n' p' ω ∂P
      = covH χ N (n - n' + u) (n - n' + v) p.2 p'.2 - covH χ N (n - n' + u) (n - n') p.2 p'.2
        - (covH χ N (n - n') (n - n' + v) p.2 p'.2 - covH χ N (n - n') (n - n') p.2 p'.2) := by
    have e : (fun ω => L02_rule_fine h n n' p ω * L02_rule_fine h n n' p' ω)
        = fun ω => (h (n - n' + u) p.2 ω * h (n - n' + v) p'.2 ω
            - h (n - n' + u) p.2 ω * h (n - n') p'.2 ω)
          - (h (n - n') p.2 ω * h (n - n' + v) p'.2 ω
            - h (n - n') p.2 ω * h (n - n') p'.2 ω) := by
      funext ω
      simp only [L02_rule_fine, ← hu, ← hv]
      ring
    have i1 : Integrable (fun ω => h (n - n' + u) p.2 ω * h (n - n' + v) p'.2 ω
        - h (n - n' + u) p.2 ω * h (n - n') p'.2 ω) P := (hmem _ _ _ _).sub (hmem _ _ _ _)
    have i2 : Integrable (fun ω => h (n - n') p.2 ω * h (n - n' + v) p'.2 ω
        - h (n - n') p.2 ω * h (n - n') p'.2 ω) P := (hmem _ _ _ _).sub (hmem _ _ _ _)
    rw [e, integral_sub i1 i2, integral_sub (hmem _ _ _ _) (hmem _ _ _ _),
      integral_sub (hmem _ _ _ _) (hmem _ _ _ _),
      hcov _ _ (by linarith) (by linarith) (by linarith) (by linarith),
      hcov _ _ (by linarith) (by linarith) (by linarith) (by linarith),
      hcov _ _ (by linarith) (by linarith) (by linarith) (by linarith),
      hcov _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
  have hr : tau χ n' = r := by
    rw [← H.n'_def]
    exact L02_rule_tau_V h3 hχ r H.r_pos.le (H.n'_def ▸ H.n'_pos.le)
  have m1 : min (n - n' + u) (n - n' + v) = n - n' + min u v := min_add_add_left _ _ _
  have m2 : min (n - n' + u) (n - n') = n - n' := min_eq_right (by linarith)
  have m3 : min (n - n') (n - n' + v) = n - n' := min_eq_left (by linarith)
  have hmin0 : 0 ≤ min u v := le_min hu0 hv0
  have hminn : min u v ≤ n' := (min_le_left _ _).trans hun
  have htle : tau χ (n' - min u v) ≤ r := by
    rw [← hr]
    exact L02_rule_tau_mono h3 hχ _ _ (by linarith) (by linarith)
  have ht0 : 0 ≤ tau χ (n' - min u v) := (L02_rule_tau h3 hχ _ (by linarith)).1
  have hint : ∀ a b : ℝ, 0 ≤ a → b ≤ N →
      IntegrableOn (fun q => Klat χ q (p.2 - p'.2) / q) (Set.Ioc a b) := fun a b ha hb =>
    (L02_rule_integrable h3 h5 χ hχ _ N hN).mono_set (Set.Ioc_subset_Ioc ha hb)
  have hsplit : ∫ q in Set.Ioc (tau χ (n' - min u v)) N, Klat χ q (p.2 - p'.2) / q
      = (∫ q in Set.Ioc (tau χ (n' - min u v)) r, Klat χ q (p.2 - p'.2) / q)
        + ∫ q in Set.Ioc r N, Klat χ q (p.2 - p'.2) / q := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint _ _ ht0 H.r_le) (hint _ _ H.r_pos.le le_rfl),
      Set.Ioc_union_Ioc_eq_Ioc htle H.r_le]
  rw [hexp]
  unfold covH
  rw [m1, m2, m3, min_self, H.n_def, H.n'_def,
    show n - (n - n' + min u v) = n' - min u v by ring,
    show n - (n - n') = n' by ring, hr, hsplit]
  ring

/-- The fine part, shifted by `y`, has the law of the field built at scale `r`. -/
private theorem L02_rule_law_fine (H : L02_rule_Split χ N r n n' P h Fl) (y : Z4)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h' : ℝ → Z4 → Ω' → ℝ} {Fl' : Z4 → Ω' → ℝ} (hL' : IsLatticeInput χ r P' h' Fl') :
    P.map (fun ω (p : ℝ × Z4) => L02_rule_fine h n n' (p.1, p.2 + y) ω)
      = P'.map (fun ω (p : ℝ × Z4) => h' p.1 p.2 ω) := by
  refine L02_rule_law (X := fun p : ℝ × Z4 => L02_rule_fine h n n' (p.1, p.2 + y))
    (Y := fun p : ℝ × Z4 => h' p.1 p.2)
    ((L02_rule_gauss_fine H.input).comp_right fun p : ℝ × Z4 => (p.1, p.2 + y))
    (hL'.gaussian.comp_right fun p : ℝ × Z4 => (Sum.inl p : (ℝ × Z4) ⊕ Z4))
    (fun p => L02_rule_measurable_fine H.input _) (fun p => hL'.measurable_h _ _)
    (fun p => L02_rule_centred_fine H.input _) (fun p => hL'.centred_h _ _) (fun p p' => ?_)
  have hmemI : ∀ s : ℝ, max 0 (min s n') ∈ Set.Icc 0 (Vsc χ r) := fun s => by
    rw [H.n'_def]
    exact ⟨le_max_left _ _, max_le H.n'_pos.le (min_le_right _ _)⟩
  have e : ∫ ω, h' p.1 p.2 ω * h' p'.1 p'.2 ω ∂P'
      = covH χ r (max 0 (min p.1 n')) (max 0 (min p'.1 n')) p.2 p'.2 := by
    rw [← hL'.cov_h _ (hmemI p.1) _ (hmemI p'.1)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show h' p.1 p.2 ω * h' p'.1 p'.2 ω
      = h' (max 0 (min p.1 n')) p.2 ω * h' (max 0 (min p'.1 n')) p'.2 ω
    rw [← H.n'_def, ← hL'.clamp p.1, ← hL'.clamp p'.1]
  rw [L02_rule_cov_fine h3 h5 hχ H, e]
  unfold covH
  rw [add_sub_add_right_eq_sub]

omit [IsProbabilityMeasure P] h3 hχ h5 in
/-- The law of one value of the field. -/
private theorem L02_rule_marginal (H : L02_rule_Split χ N r n n' P h Fl) (s : ℝ) (x : Z4)
    (hs : s ∈ Set.Icc 0 n) :
    P.map (h s x) = gaussianReal 0 (covH χ N s s x x).toNNReal := by
  have hL := H.input
  have : IsGaussian (P.map (h s x)) :=
    (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).isGaussian_map
  rw [IsGaussian.eq_gaussianReal (P.map (h s x)) this]
  have hm := (hL.measurable_h s x).aemeasurable (μ := P)
  have h1 : ∫ z, id z ∂(P.map (h s x)) = 0 := by
    rw [integral_map hm aestronglyMeasurable_id]
    exact hL.centred_h s x
  have h2 : variance id (P.map (h s x)) = covH χ N s s x x := by
    rw [variance_id_map hm, variance_of_integral_eq_zero hm (hL.centred_h s x)]
    have hs' : s ∈ Set.Icc 0 (Vsc χ N) := by rw [H.n_def]; exact hs
    rw [← hL.cov_h s hs' s hs']
    exact integral_congr_ae (Eventually.of_forall fun ω => sq _)
  rw [h1, h2]

/-- The coarse part is rarely very low. -/
private theorem L02_rule_coarse (H : L02_rule_Split χ N r n n' P h Fl) (x : Z4) (t B : ℝ)
    (ht : 0 ≤ t) (hB : n - n' ≤ B) :
    P {ω | h (n - n') x ω < -t} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * B))) := by
  have hr : tau χ n' = r := by
    rw [← H.n'_def]
    exact L02_rule_tau_V h3 hχ r H.r_pos.le (H.n'_def ▸ H.n'_pos.le)
  have hN : 0 < N := H.r_pos.trans_le H.r_le
  have hv : covH χ N (n - n') (n - n') x x = n - n' := by
    unfold covH
    rw [min_self, H.n_def, show n - (n - n') = n' by ring, hr, sub_self]
    have hint := L02_rule_integrable h3 h5 χ hχ 0 N hN
    have hu : ∫ q in Set.Ioc 0 N, Klat χ q 0 / q
        = (∫ q in Set.Ioc 0 r, Klat χ q 0 / q) + ∫ q in Set.Ioc r N, Klat χ q 0 / q := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Set.Ioc_subset_Ioc le_rfl H.r_le))
        (hint.mono_set (Set.Ioc_subset_Ioc H.r_pos.le le_rfl)),
        Set.Ioc_union_Ioc_eq_Ioc H.r_pos.le H.r_le]
    have e1 : Vsc χ N = Vsc χ r + ∫ q in Set.Ioc r N, Klat χ q 0 / q := hu
    rw [H.n_def, H.n'_def] at e1
    linarith
  have hpos : 0 < n - n' := by linarith [H.n'_lt]
  have hlaw := L02_rule_marginal H (n - n') x ⟨hpos.le, by linarith [H.n'_pos]⟩
  rw [hv] at hlaw
  have hm := (H.input.measurable_h (n - n') x).aemeasurable (μ := P)
  set v := (n - n').toNNReal with hvdef
  have hvc : (v : ℝ) = n - n' := Real.coe_toNNReal _ hpos.le
  set s : ℝ := -t / (n - n') with hs
  have hs0 : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ht) hpos.le
  have hint : Integrable (fun ω => Real.exp (s * h (n - n') x ω)) P := by
    have h1 : Integrable (fun z => Real.exp (s * z)) (P.map (h (n - n') x)) := by
      rw [hlaw]
      exact integrable_exp_mul_gaussianReal s
    exact h1.comp_aemeasurable hm
  have hc := measure_le_le_exp_mul_mgf (μ := P) (X := h (n - n') x) (-t) hs0 hint
  rw [mgf_gaussianReal (X := h (n - n') x) ⟨hm, hlaw⟩, ← Real.exp_add] at hc
  have hexp : -s * -t + (0 * s + (v : ℝ) * s ^ 2 / 2) = -t ^ 2 / (2 * (n - n')) := by
    have hne : n - n' ≠ 0 := hpos.ne'
    rw [hvc, hs]
    field_simp
    ring
  rw [hexp] at hc
  have hle : -t ^ 2 / (2 * (n - n')) ≤ -t ^ 2 / (2 * B) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
  have hsub : {ω | h (n - n') x ω < -t} ⊆ {ω | h (n - n') x ω ≤ -t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | h (n - n') x ω ≤ -t})]
  exact ENNReal.ofReal_le_ofReal (hc.trans (Real.exp_le_exp.2 hle))

omit h3 h5 hχ in
/-- The fine part is independent of the coarse part at any site. -/
private theorem L02_rule_indep_coarse (H : L02_rule_Split χ N r n n' P h Fl) (x : Z4) :
    IndepFun (fun ω (p : ℝ × Z4) => L02_rule_fine h n n' p ω)
      (fun ω (_ : Unit) => h (n - n') x ω) P := by
  have hL := H.input
  have hn'n := H.n'_lt.le
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero
    (X := fun p : ℝ × Z4 => L02_rule_fine h n n' p)
    (Y := fun (_ : Unit) => h (n - n') x) ?_
    (fun p => (L02_rule_measurable_fine hL p).aemeasurable)
    (fun _ => (hL.measurable_h _ _).aemeasurable) (fun p _ => ?_)
  · have hg := L02_rule_gauss_sub hL.gaussian
      (Sum.elim (fun p : ℝ × Z4 => (Sum.inl (n - n' + max 0 (min p.1 n'), p.2) :
        (ℝ × Z4) ⊕ Z4)) (fun _ : Unit => Sum.inl (n - n', x)))
      (Sum.elim (fun p : ℝ × Z4 => (Sum.inl (n - n', p.2) : (ℝ × Z4) ⊕ Z4))
        (fun _ : Unit => Sum.inr 0))
    refine hg.congr fun s => Eventually.of_forall fun ω => ?_
    cases s with
    | inl p => rfl
    | inr u => simp [hL.F_zero]
  · have hmf : MemLp (L02_rule_fine h n n' p) 2 P :=
      (L02_rule_memLp hL _ _).sub (L02_rule_memLp hL _ _)
    rw [covariance_eq_sub hmf (L02_rule_memLp hL _ _), L02_rule_centred_fine hL, zero_mul,
      sub_zero]
    set u := max 0 (min p.1 n') with hu
    have hu0 : 0 ≤ u := le_max_left _ _
    have hun : u ≤ n' := max_le H.n'_pos.le (min_le_right _ _)
    have hmem : ∀ s s' : ℝ, ∀ a b : Z4, Integrable (fun ω => h s a ω * h s' b ω) P :=
      fun s s' a b => (L02_rule_memLp hL s a).integrable_mul (L02_rule_memLp hL s' b)
    have e : (L02_rule_fine h n n' p * h (n - n') x)
        = fun ω => h (n - n' + u) p.2 ω * h (n - n') x ω - h (n - n') p.2 ω * h (n - n') x ω := by
      funext ω
      simp only [Pi.mul_apply, L02_rule_fine, ← hu]
      ring
    have hn'0 := H.n'_pos.le
    rw [e, integral_sub (hmem _ _ _ _) (hmem _ _ _ _),
      hL.cov_h _ (by rw [H.n_def]; exact ⟨by linarith, by linarith⟩) _
        (by rw [H.n_def]; exact ⟨by linarith, by linarith⟩),
      hL.cov_h _ (by rw [H.n_def]; exact ⟨by linarith, by linarith⟩) _
        (by rw [H.n_def]; exact ⟨by linarith, by linarith⟩)]
    unfold covH
    rw [min_eq_right (by linarith : n - n' ≤ n - n' + u), min_self, sub_self]

/-- One stage along a fixed path whose segments stay small and are well separated. -/
private theorem L02_rule_stage (H : L02_rule_Split χ N r n n' P h Fl)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h' : ℝ → Z4 → Ω' → ℝ} {Fl' : Z4 → Ω' → ℝ} (hL' : IsLatticeInput χ r P' h' Fl')
    {R : ℝ} (hR : 1 ≤ R)
    (hrange : ∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0)
    (x0 : Z4) (ξ : ℕ → Z4) {J L q len a : ℕ} {κ thr B : ℝ} (hκ : 0 ≤ κ)
    (hLq : L < q) (hJq : J * q ≤ len)
    (hstay : ∀ j < J, ∀ i ≤ L,
      ‖toE (L02_rule_S (LatticeProb.shiftInc (a + j * q) ξ) i)‖ < κ * r)
    (hsep : ∀ j < J, ∀ j' < J, j < j' → (2 * κ + R + 1) * r <
      ‖toE (L02_rule_S ξ (a + j' * q) - L02_rule_S ξ (a + j * q))‖)
    (hB : n - n' ≤ B) (hthr : thr + κ ≤ mlat n' + 1 / 2) :
    P {ω | ∀ m < len, h n (x0 + L02_rule_S ξ (a + m)) ω < thr} ≤
      (∏ j ∈ Finset.range J, (1 - (P'.map fun ω (p : ℝ × Z4) => h' p.1 p.2 ω)
        (L02_rule_succ n' L (LatticeProb.shiftInc (a + j * q) ξ))))
      + ENNReal.ofReal (Real.exp (-κ ^ 2 / (2 * B))) := by
  have hL := H.input
  have hn'0 := H.n'_pos.le
  set ν := P'.map fun ω (p : ℝ × Z4) => h' p.1 p.2 ω with hν
  set W : Ω → ℝ × Z4 → ℝ := fun ω p => L02_rule_fine h n n' p ω with hW
  have hWm : Measurable W := Measurable.of_eval fun p => L02_rule_measurable_fine hL p
  set x : ℕ → Z4 := fun m => x0 + L02_rule_S ξ (a + m) with hx
  set site : ℕ → ℕ → Z4 := fun j i => x0 + L02_rule_S ξ (a + j * q + i) with hsite
  set good : ℕ → Set (ℝ × Z4 → ℝ) := fun m =>
    {z | (fun u => z (u, x m)) ∈ L02_rule_Gset n'} with hgood
  have hgm : ∀ m, MeasurableSet (good m) := fun m =>
    L02_rule_measurable_slice (x m) (L02_rule_measurableSet_Gset n')
  set Z : (j : Fin J) → Fin (L + 1) × ℝ → Ω → ℝ := fun j s ω =>
    L02_rule_fine h n n' (s.2, site j s.1) ω with hZ
  set Bset : Set (Fin (L + 1) × ℝ → ℝ) :=
    {w | ∀ i : Fin (L + 1), (fun u => w (i, u)) ∉ L02_rule_Gset n'} with hBset
  have hBm : MeasurableSet Bset := by
    have e : Bset = ⋂ i : Fin (L + 1),
        ((fun (w : Fin (L + 1) × ℝ → ℝ) (u : ℝ) => w (i, u)) ⁻¹' L02_rule_Gset n')ᶜ := by
      ext w
      simp only [hBset, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage]
    rw [e]
    exact MeasurableSet.iInter fun i =>
      ((Measurable.of_eval fun u => measurable_pi_apply _)
        (L02_rule_measurableSet_Gset n')).compl
  -- the segments are independent
  have hindep : iIndepFun (fun (j : Fin J) ω s => Z j s ω) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := Z) ?_
      (fun j s => (L02_rule_measurable_fine hL _).aemeasurable) (fun j j' hjj s s' => ?_)
    · exact (L02_rule_gauss_fine hL).comp_right
        fun p : (j : Fin J) × (Fin (L + 1) × ℝ) => (p.2.2, site p.1 p.2.1)
    · have hmf : ∀ p : ℝ × Z4, MemLp (L02_rule_fine h n n' p) 2 P := fun p =>
        (L02_rule_memLp hL _ _).sub (L02_rule_memLp hL _ _)
      simp only [hZ]
      rw [covariance_eq_sub (hmf _) (hmf _), L02_rule_centred_fine hL, zero_mul, sub_zero]
      simp only [Pi.mul_apply]
      rw [L02_rule_cov_fine h3 h5 hχ H]
      unfold covH
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have ht0 : 0 < t := by
        refine lt_of_le_of_lt ?_ ht.1
        refine (L02_rule_tau h3 hχ _ ?_).1
        rw [H.n'_def, sub_nonneg]
        exact (min_le_left _ _).trans (max_le hn'0 (min_le_right _ _))
      rw [hrange t ht0, zero_div]
      have hfar : (R + 1) * r < ‖toE (site j s.1 - site j' s'.1)‖ := by
        have hsj : ∀ (k : Fin J) (i : Fin (L + 1)), site k i = x0 + L02_rule_S ξ (a + k * q)
            + L02_rule_S (LatticeProb.shiftInc (a + k * q) ξ) i := fun k i => by
          simp only [hsite]
          rw [L02_rule_S_add, add_assoc]
        have hsmall : ∀ (k : Fin J) (i : Fin (L + 1)),
            ‖toE (L02_rule_S (LatticeProb.shiftInc (a + k * q) ξ) i)‖ < κ * r := fun k i =>
          hstay k k.2 i (Nat.lt_succ_iff.1 i.2)
        have hdist : (2 * κ + R + 1) * r <
            ‖toE (L02_rule_S ξ (a + j * q) - L02_rule_S ξ (a + j' * q))‖ := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hlt
          · rw [L02_rule_toE_sub, norm_sub_rev, ← L02_rule_toE_sub]
            exact hsep j j.2 j' j'.2 hlt
          · exact hsep j' j'.2 j j.2 hlt
        have e : toE (site j s.1 - site j' s'.1)
            = toE (L02_rule_S ξ (a + j * q) - L02_rule_S ξ (a + j' * q))
              + (toE (L02_rule_S (LatticeProb.shiftInc (a + j * q) ξ) s.1)
                - toE (L02_rule_S (LatticeProb.shiftInc (a + j' * q) ξ) s'.1)) := by
          rw [hsj, hsj]
          simp only [L02_rule_toE_sub, L02_rule_toE_add]
          abel
        rw [e]
        have t1 := norm_sub_le_norm_add
          (toE (L02_rule_S ξ (a + j * q) - L02_rule_S ξ (a + j' * q)))
          (toE (L02_rule_S (LatticeProb.shiftInc (a + j * q) ξ) s.1)
            - toE (L02_rule_S (LatticeProb.shiftInc (a + j' * q) ξ) s'.1))
        have t2 := norm_sub_le
          (toE (L02_rule_S (LatticeProb.shiftInc (a + j * q) ξ) s.1))
          (toE (L02_rule_S (LatticeProb.shiftInc (a + j' * q) ξ) s'.1))
        nlinarith [hsmall j s.1, hsmall j' s'.1]
      have htr : R * t ≤ R * r := mul_le_mul_of_nonneg_left ht.2 (by linarith)
      nlinarith [H.r_pos]
  have hfail : P (⋂ j : Fin J, (fun ω s => Z j s ω) ⁻¹' Bset)
      = ∏ j ∈ Finset.range J,
        (1 - ν (L02_rule_succ n' L (LatticeProb.shiftInc (a + j * q) ξ))) := by
    rw [hindep.meas_iInter (fun j => ⟨Bset, hBm, rfl⟩), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    set y : Z4 := x0 + L02_rule_S ξ (a + j * q) with hy
    set η := LatticeProb.shiftInc (a + j * q) ξ with hη
    set Wy : Ω → ℝ × Z4 → ℝ := fun ω p => L02_rule_fine h n n' (p.1, p.2 + y) ω with hWy
    have hWym : Measurable Wy := Measurable.of_eval fun p => L02_rule_measurable_fine hL _
    have hsj : ∀ i : ℕ, site j i = L02_rule_S η i + y := fun i => by
      simp only [hsite, hy, hη]
      rw [L02_rule_S_add]
      abel
    have hset : (fun ω s => Z j s ω) ⁻¹' Bset = (Wy ⁻¹' L02_rule_succ n' L η)ᶜ := by
      ext ω
      constructor
      · intro H1 ⟨i, hi, H2⟩
        refine H1 ⟨i, Nat.lt_succ_of_le hi⟩ ?_
        simp only [hZ, hsj]
        exact H2
      · intro H1 i H2
        refine H1 ⟨i, Nat.lt_succ_iff.1 i.2, ?_⟩
        simp only [hZ, hsj] at H2
        exact H2
    have hlaw : P.map Wy = ν := L02_rule_law_fine h3 h5 hχ H y hL'
    rw [hset, prob_compl_eq_one_sub (hWym (L02_rule_measurableSet_succ n' L η)), ← hlaw,
      Measure.map_apply hWym (L02_rule_measurableSet_succ n' L η)]
  -- the coarse part at the first site found
  set first : ℕ → Set (ℝ × Z4 → ℝ) := disjointed good with hfirst
  have hfm : ∀ m, MeasurableSet (first m) := fun m => MeasurableSet.disjointed hgm m
  have hcoarse : ∀ m, P (W ⁻¹' first m ∩ {ω | h (n - n') (x m) ω < -κ})
      ≤ P (W ⁻¹' first m) * ENNReal.ofReal (Real.exp (-κ ^ 2 / (2 * B))) := by
    intro m
    have hi := L02_rule_indep_coarse H (x m)
    have hs : MeasurableSet {w : Unit → ℝ | w () < -κ} :=
      measurableSet_lt (measurable_pi_apply _) measurable_const
    have e := hi.measure_inter_preimage_eq_mul (first m) {w : Unit → ℝ | w () < -κ} (hfm m) hs
    refine le_trans (le_of_eq e) (mul_le_mul_right ?_ _)
    exact L02_rule_coarse h3 h5 hχ H (x m) κ B hκ hB
  have hsum : ∑ m ∈ Finset.range len, P (W ⁻¹' first m) ≤ 1 := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => (disjoint_disjointed good hij).preimage W)
      (fun m _ => hWm (hfm m))]
    exact prob_le_one
  have hcover : {ω | ∀ m < len, h n (x0 + L02_rule_S ξ (a + m)) ω < thr}
      ⊆ (⋂ j : Fin J, (fun ω s => Z j s ω) ⁻¹' Bset)
        ∪ ⋃ m ∈ Finset.range len, (W ⁻¹' first m ∩ {ω | h (n - n') (x m) ω < -κ}) := by
    intro ω hω
    by_cases hc : ω ∈ ⋂ j : Fin J, (fun ω s => Z j s ω) ⁻¹' Bset
    · exact Or.inl hc
    refine Or.inr ?_
    rw [Set.mem_iInter] at hc
    obtain ⟨j, hj⟩ := not_forall.1 hc
    obtain ⟨i, hi⟩ := not_forall.1 hj
    have hi' := not_not.1 hi
    set m0 := j.val * q + i.val with hm0
    have hm0len : m0 < len := by
      have h1 : i.val < q := lt_of_le_of_lt (Nat.lt_succ_iff.1 i.2) hLq
      have h2 : (j.val + 1) * q ≤ J * q := Nat.mul_le_mul_right q j.2
      rw [add_mul, one_mul] at h2
      omega
    have hg0 : W ω ∈ good m0 := by
      have e : x m0 = site j i := by
        simp only [hx, hsite, hm0, add_assoc]
      show (fun u => L02_rule_fine h n n' (u, x m0) ω) ∈ L02_rule_Gset n'
      rw [e]
      exact hi'
    have hU : W ω ∈ ⋃ i ∈ Finset.Iic m0, first i := by
      have e : (⋃ i ∈ Finset.Iic m0, first i) = ⋃ i ∈ Finset.Iic m0, good i := by
        have h1 := partialSups_disjointed good
        have h2 := congrFun (congrArg DFunLike.coe h1) m0
        rw [partialSups_eq_biUnion_range, partialSups_eq_biUnion_range,
          ← Nat.range_succ_eq_Iic] at *
        assumption
      rw [e]
      exact Set.mem_iUnion₂.2 ⟨m0, Finset.mem_Iic.2 le_rfl, hg0⟩
    obtain ⟨m, hm, hfirstm⟩ := Set.mem_iUnion₂.1 hU
    have hmlen : m < len := lt_of_le_of_lt (Finset.mem_Iic.1 hm) hm0len
    refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmlen, hfirstm, ?_⟩
    have hgm' : W ω ∈ good m := disjointed_subset good m hfirstm
    have hfine : mlat n' + 1 / 2 ≤ L02_rule_fine h n n' (n', x m) ω := hgm'.2
    have hfull : L02_rule_fine h n n' (n', x m) ω = h n (x m) ω - h (n - n') (x m) ω := by
      unfold L02_rule_fine
      simp only [min_self, max_eq_right hn'0, sub_add_cancel]
    have hlow : h n (x m) ω < thr := hω m hmlen
    show h (n - n') (x m) ω < -κ
    linarith
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add hfail.le ?_))
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun m _ => hcoarse m).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left zero_le hsum

end Stage

/-! ### The rule -/

/-- The first time at which `Q` holds, or `M` if there is none before. -/
private noncomputable def L02_rule_first (M : ℕ) (Q : ℕ → Prop) : ℕ := by
  classical
  exact Nat.find (show ∃ t, Q t ∨ M ≤ t from ⟨M, Or.inr le_rfl⟩)

private theorem L02_rule_first_eq (M : ℕ) (Q : ℕ → Prop) (k : ℕ) :
    L02_rule_first M Q = k ↔ (Q k ∨ M ≤ k) ∧ ∀ j < k, ¬(Q j ∨ M ≤ j) := by
  classical
  unfold L02_rule_first
  exact Nat.find_eq_iff _

private theorem L02_rule_first_le (M : ℕ) (Q : ℕ → Prop) : L02_rule_first M Q ≤ M := by
  classical
  unfold L02_rule_first
  exact Nat.find_min' _ (Or.inr le_rfl)

private theorem L02_rule_mlat_le (n : ℝ) (hn : 1 ≤ n) : |mlat n| ≤ 3 * n := by
  have h1 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h2 : Real.log n ≤ n := Real.log_le_self (by linarith)
  unfold mlat
  rw [abs_le]
  constructor <;> linarith

/-- Fourth moment of `m - h_n(x)`. -/
private theorem L02_rule_fourth {χ : 𝓢(ℝ, ℝ)} {N r n n' : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (h3 : S08_variance) (hχ : Admissible χ) (H : L02_rule_Split χ N r n n' P h Fl)
    (hn : 1 ≤ n) (x : Z4) :
    ∫⁻ ω, ENNReal.ofReal ((mlat n - h n x ω) ^ 4) ∂P ≤ ENNReal.ofReal
      ((648 + 8 * ∫ z, z ^ 4 ∂(gaussianReal 0 1)) * n ^ 4) := by
  have hn0 : 0 ≤ n := by linarith
  obtain ⟨_, hmono, hV0, _, _, htau, _⟩ := h3 χ hχ
  have htau0 : tau χ 0 = 0 := by
    have h1 := htau 0 le_rfl
    refine hmono.injOn h1.1 (Set.mem_Ici.2 le_rfl) ?_
    rw [h1.2, hV0]
  have hv : covH χ N n n x x = n := by
    unfold covH
    rw [min_self, H.n_def, sub_self, htau0, sub_self]
    exact H.n_def
  have hlaw := L02_rule_marginal H n x ⟨hn0, le_rfl⟩
  rw [hv] at hlaw
  set v := n.toNNReal with hvdef
  have hvc : (v : ℝ) = n := Real.coe_toNNReal _ hn0
  set m4 := ∫ z, z ^ 4 ∂(gaussianReal 0 1) with hm4
  have hm40 : 0 ≤ m4 := integral_nonneg fun z => by positivity
  have hmom : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 v) ∧
      ∫ z, z ^ 4 ∂(gaussianReal 0 v) = n ^ 2 * m4 := by
    constructor
    · have hmem : MemLp (fun z : ℝ => z) ((4 : ℕ) : ℝ≥0) (gaussianReal 0 v) :=
        memLp_id_gaussianReal 4
      have h1 := hmem.integrable_norm_pow'
      refine h1.congr (Eventually.of_forall fun z => ?_)
      simp [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
    · have hmap : (gaussianReal (0 : ℝ) 1).map (fun z => Real.sqrt v * z) = gaussianReal 0 v := by
        rw [gaussianReal_map_const_mul]
        congr 1
        · exact mul_zero _
        · rw [mul_one]
          exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
      rw [← hmap, integral_map (measurable_const_mul _).aemeasurable
        (by fun_prop : Continuous fun z : ℝ => z ^ 4).aestronglyMeasurable]
      simp only [mul_pow]
      rw [integral_const_mul, ← hm4]
      have e : Real.sqrt v ^ 4 = n ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt v.coe_nonneg, hvc]
      rw [e]
  have hm := (H.input.measurable_h n x).aemeasurable (μ := P)
  have hint : Integrable (fun ω => h n x ω ^ 4) P := by
    have h1 : Integrable (fun z : ℝ => z ^ 4) (P.map (h n x)) := by
      rw [hlaw]
      exact hmom.1
    exact h1.comp_aemeasurable hm
  have hval : ∫ ω, h n x ω ^ 4 ∂P = n ^ 2 * m4 := by
    rw [← hmom.2, ← hlaw, integral_map hm
      (by fun_prop : Continuous fun z : ℝ => z ^ 4).aestronglyMeasurable]
  have hbound : ∀ ω, (mlat n - h n x ω) ^ 4 ≤ 648 * n ^ 4 + 8 * h n x ω ^ 4 := by
    intro ω
    set a := mlat n with ha
    set b := h n x ω with hb
    have h1 : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
      have s1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
      have s2 : ((a - b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) s1 2
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have h2 : a ^ 4 ≤ 81 * n ^ 4 := by
      have h3' := L02_rule_mlat_le n hn
      have h4 : |a| ^ 4 ≤ (3 * n) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h3' 4
      rw [Even.pow_abs (show Even 4 by decide)] at h4
      linarith
    linarith
  have hi : Integrable (fun ω => 648 * n ^ 4 + 8 * h n x ω ^ 4) P :=
    (integrable_const _).add (hint.const_mul _)
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hbound ω)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun ω => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const, integral_const_mul,
    hval]
  have hp : n ^ 2 ≤ n ^ 4 := pow_le_pow_right₀ hn (by norm_num)
  have h9 : n ^ 2 * m4 ≤ n ^ 4 * m4 := mul_le_mul_of_nonneg_right hp hm40
  simp only [probReal_univ, one_smul]
  nlinarith [h9]

private theorem L02_rule_site {Ω : Type} [MeasurableSpace Ω] {H : Z4 → Ω → ℝ}
    (hH : ∀ x, Measurable (H x)) (t : ℕ) :
    Measurable fun p : (ℕ → Z4) × Ω => H (p.1 t) p.2 := by
  have h6 : Measurable fun q : Z4 × Ω => H q.1 q.2 :=
    measurable_from_prod_countable_right fun x => hH x
  have h7 : Measurable fun p : (ℕ → Z4) × Ω => p.1 t :=
    (measurable_pi_apply (X := fun _ : ℕ => Z4) t).comp measurable_fst
  exact h6.comp (h7.prodMk measurable_snd)

/-- The times at which the rule may stop. -/
private def L02_rule_Q {Ω : Type} (H : Z4 → Ω → ℝ) (K : ℕ) (a len : ℕ → ℕ) (thr : ℕ → ℝ)
    (ω : Ω) (X : ℕ → Z4) (t : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 K, a k ≤ t ∧ t < a k + len k ∧ thr k ≤ H (X t) ω

/-- The event that nothing is found in stage `j`. -/
private def L02_rule_Fail {Ω : Type} (H : Z4 → Ω → ℝ) (a len : ℕ → ℕ) (thr : ℕ → ℝ) (j : ℕ) :
    Set ((ℕ → Z4) × Ω) :=
  {p | j = 0 ∨ ∀ m < len j, H (p.1 (a j + m)) p.2 < thr j}

private theorem L02_rule_Fail_meas {Ω : Type} [MeasurableSpace Ω] {H : Z4 → Ω → ℝ}
    (hH : ∀ x, Measurable (H x)) (a len : ℕ → ℕ) (thr : ℕ → ℝ) (j : ℕ) :
    MeasurableSet (L02_rule_Fail H a len thr j) := by
  have e : L02_rule_Fail H a len thr j = {_p | j = 0} ∪ ⋂ m ∈ Set.Iio (len j),
      {p : (ℕ → Z4) × Ω | H (p.1 (a j + m)) p.2 < thr j} := by
    ext p
    simp only [L02_rule_Fail, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_Iio]
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.biInter (Set.to_countable _)
    fun m _ => measurableSet_lt (L02_rule_site hH _) measurable_const)

private theorem L02_rule_sigma {Ω : Type} [MeasurableSpace Ω] {H : Z4 → Ω → ℝ}
    (hH : ∀ x, Measurable (H x)) (K M : ℕ) (a len : ℕ → ℕ) (thr : ℕ → ℝ) :
    Measurable (Function.uncurry fun ω X => L02_rule_first M (L02_rule_Q H K a len thr ω X)) ∧
    ∀ ω, Sandpile.IsWalkStopping fun X =>
      L02_rule_first M (L02_rule_Q H K a len thr ω X) := by
  have hQm : ∀ t : ℕ, MeasurableSet
      {p : Ω × (ℕ → Z4) | L02_rule_Q H K a len thr p.1 p.2 t} := by
    intro t
    have e : {p : Ω × (ℕ → Z4) | L02_rule_Q H K a len thr p.1 p.2 t}
        = ⋃ k ∈ Finset.Icc 1 K, {p | a k ≤ t ∧ t < a k + len k ∧ thr k ≤ H (p.2 t) p.1} := by
      ext p
      simp only [L02_rule_Q, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [e]
    refine Finset.measurableSet_biUnion _ fun k _ => ?_
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
    exact measurableSet_le measurable_const ((L02_rule_site hH t).comp measurable_swap)
  refine ⟨?_, fun ω k X Y hXY hX => ?_⟩
  · refine measurable_to_countable' fun t => ?_
    have e : (Function.uncurry fun ω X =>
          L02_rule_first M (L02_rule_Q H K a len thr ω X)) ⁻¹' {t}
        = ({p : Ω × (ℕ → Z4) | L02_rule_Q H K a len thr p.1 p.2 t} ∪ {_p | M ≤ t})
          ∩ ⋂ j ∈ Set.Iio t,
            ({p : Ω × (ℕ → Z4) | L02_rule_Q H K a len thr p.1 p.2 j} ∪ {_p | M ≤ j})ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.uncurry,
        L02_rule_first_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter,
        Set.mem_compl_iff, Set.mem_Iio]
    rw [e]
    refine ((hQm t).union (MeasurableSet.const _)).inter ?_
    exact MeasurableSet.biInter (Set.to_countable _) fun j _ =>
      ((hQm j).union (MeasurableSet.const _)).compl
  · have hQXY : ∀ t ≤ k,
        (L02_rule_Q H K a len thr ω X t ↔ L02_rule_Q H K a len thr ω Y t) := by
      intro t ht
      simp only [L02_rule_Q, hXY t ht]
    change L02_rule_first M (L02_rule_Q H K a len thr ω X) = k at hX
    change L02_rule_first M (L02_rule_Q H K a len thr ω Y) = k
    rw [L02_rule_first_eq] at hX ⊢
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← hQXY k le_rfl]
      exact hX.1
    · rw [← hQXY j hj.le]
      exact hX.2 j hj

private theorem L02_rule_aK {T N : ℝ} (hT : 0 < T) (K : ℕ) :
    ∑ i ∈ Finset.Ico 1 (K + 1), ⌊T * N ^ 2 / 2 ^ i⌋₊ ≤ ⌊T * N ^ 2⌋₊ := by
  refine Nat.le_floor ?_
  have h6 : ∑ i ∈ Finset.Ico 1 (K + 1), ((1 : ℝ) / 2) ^ i ≤ 1 := by
    have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) (x := (1 : ℝ) / 2)
      (by norm_num) (by norm_num)
    refine this.trans (by norm_num)
  have h7 : ((∑ i ∈ Finset.Ico 1 (K + 1), ⌊T * N ^ 2 / 2 ^ i⌋₊ : ℕ) : ℝ) ≤ T * N ^ 2 *
      ∑ i ∈ Finset.Ico 1 (K + 1),
      ((1 : ℝ) / 2) ^ i := by
    rw [Nat.cast_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_pow, one_pow, mul_one_div]
    exact Nat.floor_le (by positivity)
  exact h7.trans (mul_le_of_le_one_right (by positivity) h6)

private theorem L02_rule_qlow {T N r : ℝ} (hT : 0 < T) (hr1 : 1 ≤ r) {k J len : ℕ}
    (hk1 : 1 ≤ k) (hlarge : ⌈4 / T⌉₊ + 1 ≤ k) (hr : r = N * Real.exp (-(4 * k)))
    (hJ1 : 1 ≤ J) (hJe : (J : ℝ) ≤ Real.exp k) (hlen : len = ⌊T * N ^ 2 / 2 ^ k⌋₊) :
    r ^ 2 * Real.exp (4 * k) + 1 ≤ ((len / J : ℕ) : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set q := len / J with hq
  have hTk : 4 ≤ T * Real.exp k := by
    have h6 : 4 / T ≤ k := by
      have h7 : (4 / T : ℝ) ≤ (⌈4 / T⌉₊ : ℝ) := Nat.le_ceil _
      have h8 : ((⌈4 / T⌉₊ : ℕ) : ℝ) ≤ k := by
        exact_mod_cast (Nat.le_succ _).trans hlarge
      exact h7.trans h8
    rw [div_le_iff₀ hT] at h6
    have h9 : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
    nlinarith
  have hN2 : N ^ 2 = r ^ 2 * Real.exp (8 * k) := by
    rw [hr, mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    have e : ((2 : ℕ) : ℝ) * -(4 * (k : ℝ)) + 8 * k = 0 := by push_cast; ring
    rw [e, Real.exp_zero, mul_one]
  have hlenlow : T * r ^ 2 * Real.exp (7 * k) - 1 ≤ (len : ℝ) := by
    have h6 : T * r ^ 2 * Real.exp (7 * k) ≤ T * N ^ 2 / 2 ^ k := by
      rw [le_div_iff₀ (by positivity), hN2]
      have h7 : (2 : ℝ) ^ k ≤ Real.exp k := by
        have h8 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h9 := pow_le_pow_left₀ (by norm_num) h8 k
        rwa [← Real.exp_nat_mul, mul_one] at h9
      have e : Real.exp (8 * (k : ℝ)) = Real.exp (7 * k) * Real.exp k := by
        rw [← Real.exp_add]
        ring_nf
      rw [e]
      have h10 : 0 ≤ T * r ^ 2 * Real.exp (7 * k) := by positivity
      calc T * r ^ 2 * Real.exp (7 * k) * 2 ^ k
          ≤ T * r ^ 2 * Real.exp (7 * k) * Real.exp k := mul_le_mul_of_nonneg_left h7 h10
        _ = T * (r ^ 2 * (Real.exp (7 * k) * Real.exp k)) := by ring
    have h11 : T * N ^ 2 / 2 ^ k < (len : ℝ) + 1 := by
      rw [hlen]
      exact Nat.lt_floor_add_one _
    linarith
  have hdiv : (len : ℝ) < J * ((q : ℝ) + 1) := by
    have h6 : len < J * (len / J + 1) := Nat.lt_mul_div_succ _ (by omega)
    exact_mod_cast h6
  have h6 : (len : ℝ) < Real.exp k * ((q : ℝ) + 1) :=
    hdiv.trans_le (mul_le_mul_of_nonneg_right hJe (by positivity))
  have e7 : Real.exp (7 * (k : ℝ)) = Real.exp k * Real.exp (6 * k) := by
    rw [← Real.exp_add]
    ring_nf
  have h7 : T * r ^ 2 * Real.exp (6 * k) - 1 < (q : ℝ) + 1 := by
    have h8 : (1 : ℝ) ≤ Real.exp k := Real.one_le_exp (by positivity)
    have h9 : Real.exp k * (T * r ^ 2 * Real.exp (6 * k) - 1)
        < Real.exp k * ((q : ℝ) + 1) := by
      refine lt_of_le_of_lt ?_ h6
      refine le_trans ?_ hlenlow
      rw [e7]
      nlinarith
    exact lt_of_mul_lt_mul_left h9 (Real.exp_pos _).le
  have h10 : 4 * (r ^ 2 * Real.exp (5 * k)) ≤ T * r ^ 2 * Real.exp (6 * k) := by
    have e6 : Real.exp (6 * (k : ℝ)) = Real.exp k * Real.exp (5 * k) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e6]
    have h11 : 0 ≤ r ^ 2 * Real.exp (5 * k) := by positivity
    calc 4 * (r ^ 2 * Real.exp (5 * k)) ≤ T * Real.exp k * (r ^ 2 * Real.exp (5 * k)) :=
          mul_le_mul_of_nonneg_right hTk h11
      _ = T * r ^ 2 * (Real.exp k * Real.exp (5 * k)) := by ring
  have h12 : r ^ 2 * Real.exp (4 * k) ≤ r ^ 2 * Real.exp (5 * k) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (sq_nonneg _)
  have h13 : (1 : ℝ) ≤ r ^ 2 * Real.exp (4 * k) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (Real.one_le_exp (by positivity))
  linarith

private theorem L02_rule_stayP {Cs cs r : ℝ} (hCs : 0 < Cs) (hcs : 0 < cs)
    (Hstay : ∀ L : ℕ, 1 ≤ L → ∀ R : ℝ, 1 ≤ R →
      L02_rule_mu {ξ | ∃ i ≤ L, R ≤ ‖toE (L02_rule_S ξ i)‖} ≤
        ENNReal.ofReal (Cs * Real.exp (-cs * R ^ 2 / (L : ℝ))))
    (hr1 : 1 ≤ r) {k J Lr : ℕ} (hk1 : 1 ≤ k) (hJe : (J : ℝ) ≤ Real.exp k)
    (hLr1 : 1 ≤ Lr) (hLrr : (Lr : ℝ) ≤ r ^ 2) (a q : ℕ) :
    L02_rule_mu (⋃ j ∈ Finset.range J, LatticeProb.shiftInc (a + j * q) ⁻¹'
        {η | ∃ i ≤ Lr, k * r ≤ ‖toE (L02_rule_S η i)‖})
      ≤ ENNReal.ofReal (Cs * Real.exp (1 / cs) * Real.exp (-k)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set Ks := Cs * Real.exp (1 / cs) with hKs
  have h6 : ∀ j ∈ Finset.range J, L02_rule_mu (LatticeProb.shiftInc (a + j * q) ⁻¹'
      {η | ∃ i ≤ Lr, k * r ≤ ‖toE (L02_rule_S η i)‖})
      ≤ ENNReal.ofReal (Cs * Real.exp (-cs * (k : ℝ) ^ 2)) := by
    intro j _
    refine (L02_rule_shift_le _ _).trans ((Hstay Lr hLr1 (k * r)
      (one_le_mul_of_one_le_of_one_le hkR hr1)).trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCs.le)
    have hL0 : (0 : ℝ) < Lr := by exact_mod_cast hLr1
    rw [div_le_iff₀ hL0, mul_pow]
    have h7 : cs * (k : ℝ) ^ 2 * Lr ≤ cs * (k : ℝ) ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_left hLrr (by positivity)
    nlinarith
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h6).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast J,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : (k : ℝ) - cs * (k : ℝ) ^ 2 ≤ 1 / cs - k := by
    have h9 : 0 ≤ (cs * k - 1) ^ 2 / cs := div_nonneg (sq_nonneg _) hcs.le
    have h10 : (cs * k - 1) ^ 2 / cs = cs * (k : ℝ) ^ 2 - 2 * k + 1 / cs := by
      field_simp
      ring
    linarith
  calc (J : ℝ) * (Cs * Real.exp (-cs * (k : ℝ) ^ 2))
      ≤ Real.exp k * (Cs * Real.exp (-cs * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hJe (by positivity)
    _ = Cs * Real.exp (k - cs * (k : ℝ) ^ 2) := by
        rw [show (k : ℝ) - cs * (k : ℝ) ^ 2 = k + -cs * (k : ℝ) ^ 2 by ring, Real.exp_add]
        ring
    _ ≤ Cs * Real.exp (1 / cs - k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h8) hCs.le
    _ = Ks * Real.exp (-k) := by
        rw [hKs, sub_eq_add_neg, Real.exp_add]
        ring

private theorem L02_rule_closeP {Cc R r : ℝ} (hCc : 0 < Cc)
    (Hclose : ∀ m : ℕ, 1 ≤ m → ∀ D : ℝ, 0 ≤ D →
      L02_rule_mu {ξ | ‖toE (L02_rule_S ξ m)‖ ≤ D} ≤
        ENNReal.ofReal (Cc * (2 * D + 1) ^ 4 / (m : ℝ) ^ 2))
    (hR : 1 ≤ R) (hr1 : 1 ≤ r) {k J q : ℕ} (hk1 : 1 ≤ k) (hJe : (J : ℝ) ≤ Real.exp k)
    (hqlow : r ^ 2 * Real.exp (4 * k) + 1 ≤ q) (a : ℕ) :
    L02_rule_mu (⋃ jj ∈ (Finset.range J ×ˢ Finset.range J).filter (fun jj => jj.1 < jj.2),
        LatticeProb.shiftInc (a + jj.1 * q) ⁻¹'
          {η | ‖toE (L02_rule_S η ((jj.2 - jj.1) * q))‖ ≤ (2 * k + R + 1) * r})
      ≤ ENNReal.ofReal (Cc * (2 * R + 7) ^ 4 * Real.exp (-k)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hr0' : 0 < r := by linarith
  have hq1 : 1 ≤ q := by
    have h6 : (0 : ℝ) < q := by
      have : 0 ≤ r ^ 2 * Real.exp (4 * k) := by positivity
      linarith
    exact_mod_cast h6
  set Kc := Cc * (2 * R + 7) ^ 4 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set D := (2 * k + R + 1) * r with hD
  have hD0 : 0 ≤ D := by positivity
  set b := Cc * (2 * D + 1) ^ 4 / (q : ℝ) ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have h6 : ∀ jj ∈ (Finset.range J ×ˢ Finset.range J).filter (fun jj => jj.1 < jj.2),
      L02_rule_mu (LatticeProb.shiftInc (a + jj.1 * q) ⁻¹'
        {η | ‖toE (L02_rule_S η ((jj.2 - jj.1) * q))‖ ≤ D}) ≤ ENNReal.ofReal b := by
    intro jj hjj
    have hlt := (Finset.mem_filter.1 hjj).2
    have hm : q ≤ (jj.2 - jj.1) * q := Nat.le_mul_of_pos_left _ (by omega)
    refine (L02_rule_shift_le _ _).trans
      ((Hclose _ (hq1.trans hm) D hD0).trans (ENNReal.ofReal_le_ofReal ?_))
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hq0 2)
      (pow_le_pow_left₀ hq0.le (by exact_mod_cast hm) 2)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h6).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((((Finset.range J ×ˢ Finset.range J).filter
      (fun jj => jj.1 < jj.2)).card : ℕ) : ℝ) ≤ Real.exp (2 * k) := by
    have h7 := Finset.card_filter_le (Finset.range J ×ˢ Finset.range J)
      (fun jj => jj.1 < jj.2)
    rw [Finset.card_product, Finset.card_range] at h7
    have e : Real.exp (2 * (k : ℝ)) = Real.exp k * Real.exp k := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    refine (Nat.cast_le.2 h7).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hJe hJe (Nat.cast_nonneg _) (Real.exp_pos _).le
  have h2D : 2 * D + 1 ≤ (2 * R + 7) * Real.exp k * r := by
    have h7 : 2 * D + 1 ≤ (4 * k + 2 * R + 3) * r := by
      rw [hD]
      nlinarith
    have h8 : 4 * (k : ℝ) + 2 * R + 3 ≤ (2 * R + 7) * Real.exp k := by
      have h9 : (k : ℝ) + 1 ≤ Real.exp k := Real.add_one_le_exp _
      nlinarith
    exact h7.trans (mul_le_mul_of_nonneg_right h8 hr0'.le)
  have hb' : b ≤ Cc * (2 * R + 7) ^ 4 * Real.exp (-(4 * k)) := by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    rw [hb, div_le_iff₀ (pow_pos hq0 2)]
    have h7 : (2 * D + 1) ^ 4 ≤ ((2 * R + 7) * Real.exp k * r) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2D 4
    have h8 : (r ^ 2 * Real.exp (4 * k)) ^ 2 ≤ (q : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have e : Cc * ((2 * R + 7) * Real.exp k * r) ^ 4
        = Cc * (2 * R + 7) ^ 4 * Real.exp (-(4 * k)) * (r ^ 2 * Real.exp (4 * k)) ^ 2 := by
      have e1 : Real.exp (k : ℝ) ^ 4 = Real.exp (4 * k) := by
        rw [← Real.exp_nat_mul]
        norm_num
      have e2 : Real.exp (4 * (k : ℝ)) ^ 2 = Real.exp (4 * k) * Real.exp (4 * k) := sq _
      have e3 : Real.exp (-(4 * (k : ℝ))) * Real.exp (4 * k) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [mul_pow, mul_pow, mul_pow, e1, e2]
      linear_combination (-(Cc * (2 * R + 7) ^ 4 * r ^ 4 * Real.exp (4 * k))) * e3
    calc Cc * (2 * D + 1) ^ 4 ≤ Cc * ((2 * R + 7) * Real.exp k * r) ^ 4 :=
          mul_le_mul_of_nonneg_left h7 hCc.le
      _ = _ := e
      _ ≤ Cc * (2 * R + 7) ^ 4 * Real.exp (-(4 * k)) * (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
  calc _ ≤ Real.exp (2 * k) * (Cc * (2 * R + 7) ^ 4 * Real.exp (-(4 * k))) :=
        mul_le_mul hcard hb' hb0 (Real.exp_pos _).le
    _ = Kc * Real.exp (2 * k + -(4 * k)) := by
        rw [hKc, Real.exp_add]
        ring
    _ ≤ Kc * Real.exp (-k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hKc0

private theorem L02_rule_bad_meas (J Lr q a : ℕ) (x y : ℝ) :
    MeasurableSet
      ((⋃ j ∈ Finset.range J, LatticeProb.shiftInc (a + j * q) ⁻¹'
          {η | ∃ i ≤ Lr, x ≤ ‖toE (L02_rule_S η i)‖})
        ∪ ⋃ jj ∈ (Finset.range J ×ˢ Finset.range J).filter (fun jj => jj.1 < jj.2),
          LatticeProb.shiftInc (a + jj.1 * q) ⁻¹'
            {η | ‖toE (L02_rule_S η ((jj.2 - jj.1) * q))‖ ≤ y}) := by
  have hsm : ∀ s, Measurable (LatticeProb.shiftInc s : (ℕ → Z4) → ℕ → Z4) := fun s =>
    LatticeProb.measurable_shiftInc s
  refine MeasurableSet.union (Finset.measurableSet_biUnion _ fun j _ => ?_)
    (Finset.measurableSet_biUnion _ fun jj _ => ?_)
  · refine hsm _ ?_
    have e : {η : ℕ → Z4 | ∃ i ≤ Lr, x ≤ ‖toE (L02_rule_S η i)‖}
        = ⋃ i ∈ Set.Iic Lr, (fun η => L02_rule_S η i) ⁻¹' {z | x ≤ ‖toE z‖} := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic, Set.mem_preimage, exists_prop]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
      L02_rule_measurable_S i (Set.to_countable _).measurableSet
  · exact hsm _ (L02_rule_measurable_S _
      (Set.to_countable {x : Z4 | ‖toE x‖ ≤ y}).measurableSet)

private theorem L02_rule_trial {χ : 𝓢(ℝ, ℝ)} {r c : ℝ} (hn'0 : 0 < Vsc χ r)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h' : ℝ → Z4 → Ω' → ℝ} {Fl' : Z4 → Ω' → ℝ} (hL' : IsLatticeInput χ r P' h' Fl')
    (hr_ev : ENNReal.ofReal c ≤ jointLaw 0 P' {p | ∃ i ≤ ⌊r ^ 2⌋₊,
      Below (Vsc χ r) 1 h' p.2 (p.1 i) ∧ mlat (Vsc χ r) + 1 / 2 ≤ h' (Vsc χ r) (p.1 i) p.2}) :
    ENNReal.ofReal c ≤ ∫⁻ η, (P'.map fun ω (p : ℝ × Z4) => h' p.1 p.2 ω)
      (L02_rule_succ (Vsc χ r) ⌊r ^ 2⌋₊ η) ∂L02_rule_mu := by
  set n' := Vsc χ r with hn'
  set Lr := ⌊r ^ 2⌋₊ with hLr
  set ν := P'.map fun ω (p : ℝ × Z4) => h' p.1 p.2 ω with hν
  have hmZ : Measurable fun ω (p : ℝ × Z4) => h' p.1 p.2 ω :=
    Measurable.of_eval fun p => hL'.measurable_h _ _
  set p : (ℕ → Z4) → ℝ≥0∞ := fun η => ν (L02_rule_succ n' Lr η) with hp
  set G : Set ((ℕ → Z4) × (ℝ × Z4 → ℝ)) := {w | ∃ i ≤ Lr,
    (fun u => w.2 (u, w.1 i)) ∈ L02_rule_Gset n'} with hG
  have hGm : MeasurableSet G := by
    have e : G = ⋃ i ∈ Set.Iic Lr, ⋃ x : Z4,
        {X : ℕ → Z4 | X i = x} ×ˢ
          {z : ℝ × Z4 → ℝ | (fun u => z (u, x)) ∈ L02_rule_Gset n'} := by
      ext w
      constructor
      · rintro ⟨i, hi, hw⟩
        exact Set.mem_iUnion₂.2 ⟨i, hi, Set.mem_iUnion.2 ⟨_, rfl, hw⟩⟩
      · intro hw
        obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.1 hw
        obtain ⟨x, hx, hw⟩ := Set.mem_iUnion.1 hw
        have hx' : w.1 i = x := hx
        refine ⟨i, hi, ?_⟩
        rw [hx']
        exact hw
    rw [e]
    refine MeasurableSet.biUnion (Set.to_countable _) fun i _ =>
      MeasurableSet.iUnion fun x => ?_
    exact ((measurable_pi_apply (X := fun _ : ℕ => Z4) i)
      (measurableSet_singleton x)).prod
      (L02_rule_measurable_slice x (L02_rule_measurableSet_Gset n'))
  have e1 : {w : (ℕ → Z4) × Ω' | ∃ i ≤ Lr, Below n' 1 h' w.2 (w.1 i) ∧
        mlat n' + 1 / 2 ≤ h' n' (w.1 i) w.2}
      = Prod.map id (fun ω (p : ℝ × Z4) => h' p.1 p.2 ω) ⁻¹' G := by
    ext w
    refine exists_congr fun i => and_congr_right fun _ => ?_
    exact L02_rule_below_iff hn'0.le h' w.2 (w.1 i) (hL'.continuous _ _)
  have e2 : jointLaw 0 P' (Prod.map id (fun ω (p : ℝ × Z4) => h' p.1 p.2 ω) ⁻¹' G)
      = ∫⁻ η, p η ∂L02_rule_mu := by
    unfold jointLaw
    rw [← Measure.map_apply (measurable_id.prodMap hmZ) hGm,
      ← Measure.map_prod_map _ _ measurable_id hmZ, Measure.map_id, ← hν,
      Measure.prod_apply hGm, L02_rule_walk,
      lintegral_map (measurable_measure_prodMk_left hGm) (L02_rule_measurable_path 0)]
    refine lintegral_congr fun η => ?_
    simp only [hp]
    congr 1
    ext z
    refine exists_congr fun i => and_congr_right fun _ => ?_
    simp only [L02_rule_path, zero_add]
  rw [e1, e2] at hr_ev
  exact hr_ev

private theorem L02_rule_block_bound {p : (ℕ → Z4) → ℝ≥0∞} {c : ℝ} {J Lr q k : ℕ}
    (hpm : Measurable p) (hp1 : ∀ η, p η ≤ 1)
    (hpd : ∀ ξ η : ℕ → Z4, (∀ i < Lr, ξ i = η i) → p ξ = p η) (hc : 0 < c)
    (hpint : ENNReal.ofReal c ≤ ∫⁻ η, p η ∂L02_rule_mu) (hLq : Lr ≤ q) (hJk : (k : ℝ) ≤ J)
    (a : ℕ) :
    ∫⁻ ξ, ∏ j ∈ Finset.range J, (1 - p (LatticeProb.shiftInc (a + j * q) ξ)) ∂L02_rule_mu
      ≤ ENNReal.ofReal (Real.exp (-c * k)) := by
  have hdep : ∀ ξ η : ℕ → Z4, (∀ i < Lr, ξ i = η i) → 1 - p ξ = 1 - p η := by
    intro ξ η hξη
    rw [hpd ξ η hξη]
  rw [L02_rule_blocks hLq (fun η => 1 - p η) (measurable_const.sub hpm) hdep]
  have h6 : ∫⁻ η, (1 - p η) ∂L02_rule_mu ≤ ENNReal.ofReal (Real.exp (-c)) := by
    have hfin : ∫⁻ η, p η ∂L02_rule_mu ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      exact (lintegral_mono hp1).trans (by simp)
    rw [lintegral_sub hpm hfin (Eventually.of_forall hp1), lintegral_one, measure_univ]
    refine (tsub_le_tsub_left hpint 1).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hc.le]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-c)])
  refine (pow_le_pow_left' h6 J).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  nlinarith

/-- A late stage fails with small probability. -/
private theorem L02_rule_late (h3 : S08_variance) (h4 : S09_latticeInput) (h5 : S03_origin)
    {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {T N r n n' R Cs cs Cc c10 c3 c2 A : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ} (hH : L02_rule_Split χ N r n n' P h Fl)
    (hT : 0 < T) (hR : 1 ≤ R)
    (hrange : ∀ t : ℝ, 0 < t → ∀ x : Z4, R * t < ‖toE x‖ → Klat χ t x = 0)
    (hCs : 0 < Cs) (hcs : 0 < cs)
    (Hstay : ∀ L : ℕ, 1 ≤ L → ∀ R : ℝ, 1 ≤ R →
      L02_rule_mu {ξ | ∃ i ≤ L, R ≤ ‖toE (L02_rule_S ξ i)‖} ≤
        ENNReal.ofReal (Cs * Real.exp (-cs * R ^ 2 / (L : ℝ))))
    (hCc : 0 < Cc)
    (Hclose : ∀ m : ℕ, 1 ≤ m → ∀ D : ℝ, 0 ≤ D →
      L02_rule_mu {ξ | ‖toE (L02_rule_S ξ m)‖ ≤ D} ≤
        ENNReal.ofReal (Cc * (2 * D + 1) ^ 4 / (m : ℝ) ^ 2))
    (hc100 : 0 < c10)
    (hhit : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (h' : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ r P' h' Fl' →
      ENNReal.ofReal c10 ≤ jointLaw 0 P' {p | ∃ i ≤ ⌊r ^ 2⌋₊,
        Below (Vsc χ r) 1 h' p.2 (p.1 i) ∧
          mlat (Vsc χ r) + 1 / 2 ≤ h' (Vsc χ r) (p.1 i) p.2})
    (hA0 : 0 ≤ A) (hc3 : c3 = 1 / (8 + 4 * A)) (hc2c : c2 ≤ c10) (hc23 : c2 ≤ c3)
    (hc21 : c2 ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hlarge : ⌈4 / T⌉₊ + 1 ≤ k) (hr : r = N * Real.exp (-(4 * k)))
    (hr1 : 1 ≤ r) (a len : ℕ → ℕ) (thr : ℕ → ℝ) (hlen : len k = ⌊T * N ^ 2 / 2 ^ k⌋₊)
    (hgap : n - n' ≤ 4 * k + 2 * A) (hthrk : thr k + k ≤ mlat n' + 1 / 2) (x0 : Z4) :
    jointLaw x0 P (L02_rule_Fail (h n) a len thr k)
      ≤ ENNReal.ofReal
        ((Cs * Real.exp (1 / cs) + Cc * (2 * R + 7) ^ 4 + 2) * Real.exp (-c2 * k)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hr0' : 0 < r := by linarith
  have hn'0 : 0 < n' := hH.n'_pos
  have hn' : Vsc χ r = n' := hH.n'_def
  have hL := hH.input
  set Ks := Cs * Real.exp (1 / cs) with hKs
  set Kc := Cc * (2 * R + 7) ^ 4 with hKc
  have hKs0 : 0 ≤ Ks := by positivity
  have hKc0 : 0 ≤ Kc := by positivity
  set Fail := L02_rule_Fail (h n) a len thr with hFail
  have hFm : ∀ j, MeasurableSet (Fail j) := fun j =>
    L02_rule_Fail_meas (hL.measurable_h n) a len thr j
  obtain ⟨Ω', _, P', _, h', Fl', hL'⟩ := h4 χ hχ r hr1
  set J := ⌊Real.exp k⌋₊ with hJ
  set Lr := ⌊r ^ 2⌋₊ with hLr
  set q := len k / J with hq
  have hJ1 : 1 ≤ J := Nat.le_floor (by
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity))
  have hJe : (J : ℝ) ≤ Real.exp k := Nat.floor_le (Real.exp_pos _).le
  have hJk : (k : ℝ) ≤ J := by
    have h6 : k ≤ J := Nat.le_floor (by linarith [Real.add_one_le_exp (k : ℝ)])
    exact_mod_cast h6
  have hLr1 : 1 ≤ Lr := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_pow₀ hr1)
  have hLrr : (Lr : ℝ) ≤ r ^ 2 := Nat.floor_le (sq_nonneg _)
  have hJq : J * q ≤ len k := Nat.mul_div_le _ _
  have hqlow : r ^ 2 * Real.exp (4 * k) + 1 ≤ q :=
    L02_rule_qlow hT hr1 hk1 hlarge hr hJ1 hJe hlen
  have hLq : Lr < q := by
    have h6 : (Lr : ℝ) < q := by
      have h7 : r ^ 2 ≤ r ^ 2 * Real.exp (4 * k) :=
        le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by positivity))
      linarith
    exact_mod_cast h6
  have hq1 : 1 ≤ q := by omega
  -- the bad paths
  set stayBad : Set (ℕ → Z4) := ⋃ j ∈ Finset.range J,
    LatticeProb.shiftInc (a k + j * q) ⁻¹' {η | ∃ i ≤ Lr, k * r ≤ ‖toE (L02_rule_S η i)‖}
    with hstayBad
  set closeBad : Set (ℕ → Z4) := ⋃ jj ∈ (Finset.range J ×ˢ Finset.range J).filter
      (fun jj => jj.1 < jj.2),
    LatticeProb.shiftInc (a k + jj.1 * q) ⁻¹'
      {η | ‖toE (L02_rule_S η ((jj.2 - jj.1) * q))‖ ≤ (2 * k + R + 1) * r} with hcloseBad
  have hstayP : L02_rule_mu stayBad ≤ ENNReal.ofReal (Ks * Real.exp (-k)) :=
    L02_rule_stayP hCs hcs Hstay hr1 hk1 hJe hLr1 hLrr (a k) q
  have hcloseP : L02_rule_mu closeBad ≤ ENNReal.ofReal (Kc * Real.exp (-k)) :=
    L02_rule_closeP hCc Hclose hR hr1 hk1 hJe hqlow (a k)
  set ν := P'.map fun ω (p : ℝ × Z4) => h' p.1 p.2 ω with hν
  have hmZ : Measurable fun ω (p : ℝ × Z4) => h' p.1 p.2 ω :=
    Measurable.of_eval fun p => hL'.measurable_h _ _
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance
  set p : (ℕ → Z4) → ℝ≥0∞ := fun η => ν (L02_rule_succ n' Lr η) with hp
  have hpm : Measurable p :=
    measurable_measure_prodMk_left (L02_rule_measurableSet_joint n' Lr)
  have hp1 : ∀ η, p η ≤ 1 := fun η => prob_le_one
  have hpint : ENNReal.ofReal c10 ≤ ∫⁻ η, p η ∂L02_rule_mu := by
    have h6 := L02_rule_trial (hn'.symm ▸ hn'0 : 0 < Vsc χ r) hL' (hhit Ω' P' h' Fl' hL')
    rwa [hn'] at h6
  have hblocks : ∫⁻ ξ, ∏ j ∈ Finset.range J,
      (1 - p (LatticeProb.shiftInc (a k + j * q) ξ)) ∂L02_rule_mu
      ≤ ENNReal.ofReal (Real.exp (-c10 * k)) :=
    L02_rule_block_bound hpm hp1
      (fun ξ η hξη => by simp only [hp, L02_rule_succ_dep n' Lr ξ η hξη])
      hc100 hpint hLq.le hJk (a k)
  -- along one path
  have hpath : ∀ ξ : ℕ → Z4,
      P (Prod.mk (LatticeProb.sitePath x0 ξ) ⁻¹' Fail k) ≤
        (stayBad ∪ closeBad).indicator 1 ξ
        + (∏ j ∈ Finset.range J, (1 - p (LatticeProb.shiftInc (a k + j * q) ξ)))
        + ENNReal.ofReal (Real.exp (-c3 * k)) := by
    intro ξ
    by_cases hbad : ξ ∈ stayBad ∪ closeBad
    · refine prob_le_one.trans ?_
      rw [Set.indicator_of_mem hbad, Pi.one_apply, add_assoc]
      exact le_self_add
    rw [Set.indicator_of_notMem hbad, zero_add]
    rw [Set.mem_union, not_or] at hbad
    have hstay : ∀ j < J, ∀ i ≤ Lr,
        ‖toE (L02_rule_S (LatticeProb.shiftInc (a k + j * q) ξ) i)‖ < k * r := by
      intro j hj i hi
      by_contra hcon
      exact hbad.1 (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, i, hi, not_lt.1 hcon⟩)
    have hsep : ∀ j < J, ∀ j' < J, j < j' → (2 * (k : ℝ) + R + 1) * r <
        ‖toE (L02_rule_S ξ (a k + j' * q) - L02_rule_S ξ (a k + j * q))‖ := by
      intro j hj j' hj' hjj
      by_contra hcon
      refine hbad.2 (Set.mem_iUnion₂.2 ⟨(j, j'), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 hj, Finset.mem_range.2 hj'⟩, hjj⟩, ?_⟩)
      have e : L02_rule_S ξ (a k + j' * q) - L02_rule_S ξ (a k + j * q)
          = L02_rule_S (LatticeProb.shiftInc (a k + j * q) ξ) ((j' - j) * q) := by
        have h6 : a k + j' * q = (a k + j * q) + (j' - j) * q := by
          have h7 : j * q + (j' - j) * q = j' * q := by
            rw [← add_mul, Nat.add_sub_cancel' hjj.le]
          omega
        rw [h6, L02_rule_S_add, add_sub_cancel_left]
      rw [e] at hcon
      exact not_lt.1 hcon
    have hsec : Prod.mk (LatticeProb.sitePath x0 ξ) ⁻¹' Fail k
        = {ω | ∀ m < len k, h n (x0 + L02_rule_S ξ (a k + m)) ω < thr k} := by
      ext ω
      show (k = 0 ∨ _) ↔ _
      rw [or_iff_right (by omega : k ≠ 0)]
      exact Iff.rfl
    rw [hsec]
    refine (L02_rule_stage h3 h5 hχ hH hL' hR hrange x0 ξ (κ := k) (B := 4 * k + 2 * A)
      (thr := thr k) (by positivity) hLq hJq hstay hsep hgap hthrk).trans ?_
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hB : (0 : ℝ) < 2 * (4 * k + 2 * A) := by positivity
    rw [hc3, div_le_iff₀ hB]
    have h6 : 2 * (4 * (k : ℝ) + 2 * A) ≤ (8 + 4 * A) * k := by
      have h7 : A ≤ A * k := le_mul_of_one_le_right hA0 hkR
      nlinarith
    have h8 : (0 : ℝ) < 8 + 4 * A := by positivity
    have e : -(1 / (8 + 4 * A)) * (k : ℝ) * (2 * (4 * k + 2 * A))
        = -(k * (2 * (4 * k + 2 * A)) / (8 + 4 * A)) := by ring
    rw [e, neg_le_neg_iff, div_le_iff₀ h8]
    nlinarith
  have hjoint : jointLaw x0 P (Fail k)
      = ∫⁻ ξ, P (Prod.mk (LatticeProb.sitePath x0 ξ) ⁻¹' Fail k) ∂L02_rule_mu := by
    unfold jointLaw
    rw [Measure.prod_apply (hFm k), L02_rule_walk,
      lintegral_map (measurable_measure_prodMk_left (hFm k)) (L02_rule_measurable_path x0)]
  have hbadm : MeasurableSet (stayBad ∪ closeBad) :=
    L02_rule_bad_meas J Lr q (a k) (k * r) ((2 * k + R + 1) * r)
  rw [hjoint]
  refine (lintegral_mono hpath).trans ?_
  have hm1 : Measurable fun ξ : ℕ → Z4 =>
      (stayBad ∪ closeBad).indicator (1 : (ℕ → Z4) → ℝ≥0∞) ξ :=
    measurable_one.indicator hbadm
  have hm2 : Measurable fun ξ : ℕ → Z4 =>
      ∏ j ∈ Finset.range J, (1 - p (LatticeProb.shiftInc (a k + j * q) ξ)) :=
    Finset.measurable_prod _ fun j _ =>
      measurable_const.sub (hpm.comp (LatticeProb.measurable_shiftInc _))
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hm1, lintegral_const,
    measure_univ, mul_one, lintegral_indicator_one hbadm]
  refine (add_le_add (add_le_add ((measure_union_le _ _).trans (add_le_add hstayP hcloseP))
    hblocks) le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : ∀ c : ℝ, c2 ≤ c → Real.exp (-c * k) ≤ Real.exp (-c2 * k) := fun c hc =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _))
  have e1 : Real.exp (-(k : ℝ)) ≤ Real.exp (-c2 * k) := by
    have h6 := he 1 hc21
    rwa [neg_one_mul] at h6
  have e2 := he c10 hc2c
  have e3 := he c3 hc23
  have h7 := mul_le_mul_of_nonneg_left e1 hKs0
  have h8 := mul_le_mul_of_nonneg_left e1 hKc0
  nlinarith

private theorem L02_rule_pointwise {Ω : Type} (H : Z4 → Ω → ℝ) {K M : ℕ} {a len : ℕ → ℕ}
    {m C1 : ℝ} (hC1 : 0 ≤ C1) (haS : ∀ k, 1 ≤ k → a (k + 1) = a k + len k)
    (haM : a (K + 1) ≤ M) (p : (ℕ → Z4) × Ω) :
    ENNReal.ofReal (max (m - H (p.1 (L02_rule_first M
        (L02_rule_Q H K a len (fun k => m - C1 * k) p.2 p.1))) p.2) 0 ^ 2)
      ≤ (∑ k ∈ Finset.Icc 1 K,
          (L02_rule_Fail H a len (fun k => m - C1 * k) (k - 1)).indicator
            (fun _ => ENNReal.ofReal ((C1 * k) ^ 2)) p)
        + (L02_rule_Fail H a len (fun k => m - C1 * k) K).indicator
            (fun p => ENNReal.ofReal ((m - H (p.1 M) p.2) ^ 2)) p := by
  set thr : ℕ → ℝ := fun k => m - C1 * k with hthr
  set Q := L02_rule_Q H K a len thr with hQ
  set Fail := L02_rule_Fail H a len thr with hFail
  set Y : (ℕ → Z4) × Ω → ℝ := fun p => m - H (p.1 M) p.2 with hY
  set s := L02_rule_first M (Q p.2 p.1) with hs
  have hspec := (L02_rule_first_eq M (Q p.2 p.1) s).1 rfl
  have hsM : s ≤ M := L02_rule_first_le _ _
  have hbefore : ∀ t < s, ¬Q p.2 p.1 t := fun t ht hq => hspec.2 t ht (Or.inl hq)
  have hfails : ∀ j ∈ Finset.Icc 1 K, a j + len j ≤ s → p ∈ Fail j := by
    intro j hj hle
    refine Or.inr fun m hm => ?_
    by_contra hcon
    exact hbefore (a j + m) (by omega)
      ⟨j, hj, Nat.le_add_right _ _, by omega, not_lt.1 hcon⟩
  by_cases hQs : Q p.2 p.1 s
  · obtain ⟨k, hk, hak, hak', hth⟩ := hQs
    have hk1 := (Finset.mem_Icc.1 hk).1
    have hF : p ∈ Fail (k - 1) := by
      rcases eq_or_lt_of_le hk1 with h1' | h1'
      · exact Or.inl (by omega)
      refine hfails (k - 1) (Finset.mem_Icc.2 ⟨by omega, by
        have := (Finset.mem_Icc.1 hk).2
        omega⟩) ?_
      have h6 := haS (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk1] at h6
      omega
    have h6 : max (m - H (p.1 s) p.2) 0 ≤ C1 * k := by
      refine max_le ?_ (by positivity)
      simp only [hthr] at hth
      linarith
    refine le_add_right (le_trans ?_ (Finset.single_le_sum
      (f := fun k => (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 2)) p)
      (fun _ _ => zero_le) hk))
    rw [Set.indicator_of_mem hF]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) h6 2)
  · have hMs : M ≤ s := by
      rcases hspec.1 with h6 | h6
      · exact absurd h6 hQs
      · exact h6
    have hsM' : s = M := le_antisymm hsM hMs
    have hF : p ∈ Fail K := by
      rcases Nat.eq_zero_or_pos K with h6 | h6
      · exact Or.inl h6
      refine hfails K (Finset.mem_Icc.2 ⟨h6, le_rfl⟩) ?_
      rw [← haS K h6]
      omega
    refine le_add_left ?_
    rw [Set.indicator_of_mem hF, hsM']
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : (max (Y p) 0) ^ 2 ≤ Y p ^ 2 := by
      rcases le_total (Y p) 0 with h8 | h8
      · rw [max_eq_right h8]
        simpa using sq_nonneg (Y p)
      · rw [max_eq_left h8]
    exact h7

private theorem L02_rule_sum {α : Type} [MeasurableSpace α] (μ : Measure α)
    (Fail : ℕ → Set α) (hFm : ∀ j, MeasurableSet (Fail j)) {K : ℕ} {C1 C2 c2 : ℝ}
    (hC20 : 0 ≤ C2) (hc20 : 0 < c2)
    (hprob : ∀ j ≤ K, μ (Fail j) ≤ ENNReal.ofReal (C2 * Real.exp (-c2 * j))) :
    ∑ k ∈ Finset.Icc 1 K, ∫⁻ p,
        (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 2)) p ∂μ
      ≤ ENNReal.ofReal
        (C1 ^ 2 * C2 * Real.exp c2 * ∑' k : ℕ, (k : ℝ) ^ 2 * Real.exp (-c2 * k)) := by
  have hsum : Summable fun k : ℕ => (k : ℝ) ^ 2 * Real.exp (-c2 * k) :=
    Real.summable_pow_mul_exp_neg_nat_mul 2 hc20
  have h6 : ∀ k ∈ Finset.Icc 1 K, ∫⁻ p,
      (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 2)) p ∂μ
      ≤ ENNReal.ofReal (C1 ^ 2 * C2 * Real.exp c2 * ((k : ℝ) ^ 2 * Real.exp (-c2 * k))) := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    rw [lintegral_indicator_const (hFm _)]
    refine (mul_le_mul_right (hprob (k - 1) (by omega)) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have e : Real.exp (-c2 * ((k - 1 : ℕ) : ℝ)) = Real.exp c2 * Real.exp (-c2 * k) := by
      rw [← Real.exp_add, Nat.cast_sub hk'.1, Nat.cast_one]
      ring_nf
    rw [e]
    ring
  refine (Finset.sum_le_sum h6).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun k _ => by positivity)
    (by positivity)

private theorem L02_rule_default {α : Type} [MeasurableSpace α] (μ : Measure α) (F : Set α)
    (hF : MeasurableSet F) (Y : α → ℝ) (hY : Measurable Y) {lam s b : ℝ} (hlam0 : 0 < lam)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (h1 : μ F ≤ ENNReal.ofReal s)
    (h4th : ∫⁻ p, ENNReal.ofReal (Y p ^ 4) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ p, F.indicator (fun p => ENNReal.ofReal (Y p ^ 2)) p ∂μ
      ≤ ENNReal.ofReal (lam * s + 1 / (4 * lam) * b) := by
  have h6 : ∀ p, F.indicator (fun p => ENNReal.ofReal (Y p ^ 2)) p
      ≤ F.indicator (fun _ => ENNReal.ofReal lam) p
        + ENNReal.ofReal (1 / (4 * lam)) * ENNReal.ofReal (Y p ^ 4) := by
    intro p
    by_cases hp : p ∈ F
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add hlam0.le (mul_nonneg (by positivity) (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h7 : 0 ≤ (Y p ^ 2 - 2 * lam) ^ 2 / (4 * lam) :=
        div_nonneg (sq_nonneg _) (by positivity)
      have h8 : (Y p ^ 2 - 2 * lam) ^ 2 / (4 * lam)
          = lam + 1 / (4 * lam) * Y p ^ 4 - Y p ^ 2 := by
        field_simp
        ring
      linarith
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
      exact zero_le
  refine (lintegral_mono h6).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hF), lintegral_indicator_const hF,
    lintegral_const_mul _ (hY.pow_const 4).ennreal_ofReal]
  refine (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h4th _)).trans ?_
  rw [← ENNReal.ofReal_mul hlam0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hlam0.le hs) (mul_nonneg (by positivity) hb)]

private theorem L02_rule_nle {N n CV cst δ : ℝ} (hN1' : 1 ≤ N) (hδ0 : 0 < δ)
    (b1 : |n - Real.log N - cst| ≤ CV / N ^ 2) :
    n ≤ (1 / δ + (|cst| + |CV|)) * N ^ δ := by
  have hN0 : 0 < N := by linarith
  set A := |CV| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set B0 := |cst| + A with hB0
  have hB00 : 0 ≤ B0 := by positivity
  have hCN : CV / N ^ 2 ≤ A :=
    (div_le_div_of_nonneg_right (le_abs_self CV) (sq_nonneg _)).trans
      (div_le_self hA0 (one_le_pow₀ hN1'))
  have c1' := (abs_le.1 (b1.trans hCN)).2
  have h8 : Real.log N ≤ N ^ δ / δ := Real.log_le_rpow_div hN0.le hδ0
  have h9 : 1 ≤ N ^ δ := Real.one_le_rpow hN1' hδ0.le
  have h10 : B0 ≤ B0 * N ^ δ := le_mul_of_one_le_right hB00 h9
  have e : (1 / δ + B0) * N ^ δ = N ^ δ / δ + B0 * N ^ δ := by ring
  have h11 := le_abs_self (cst)
  rw [e]
  rw [hB0] at h10 ⊢
  linarith

private theorem L02_rule_num {N n r0 δ B0 c2 C2 Cq : ℝ} {K : ℕ} (hN1' : 1 ≤ N) (hn1 : 1 ≤ n)
    (hr01 : 1 ≤ r0) (hc20 : 0 < c2) (hC20 : 0 ≤ C2) (hCq0 : 0 ≤ Cq) (hδ0 : 0 < δ)
    (hδ : δ = c2 / 16) (hB00 : 0 ≤ B0) (h7 : n ≤ (1 / δ + B0) * N ^ δ)
    (hKlow : Real.log (N / r0) / 4 - 1 ≤ K) :
    n ^ 2 * Real.exp (c2 * K / 2) * (C2 * Real.exp (-c2 * K))
        + 1 / (4 * (n ^ 2 * Real.exp (c2 * K / 2))) * (Cq * n ^ 4)
      ≤ (C2 + Cq / 4) * ((1 / δ + B0) ^ 2 * Real.exp (c2 / 2) * r0 ^ (c2 / 8)) := by
  have hN0 : 0 < N := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  set lam := n ^ 2 * Real.exp (c2 * K / 2) with hlam
  have e1 : lam * (C2 * Real.exp (-c2 * K)) + 1 / (4 * lam) * (Cq * n ^ 4)
      = (C2 + Cq / 4) * (n ^ 2 * Real.exp (-(c2 * K / 2))) := by
    have e2 : Real.exp (-c2 * K) = (Real.exp (c2 * K / 2))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]
      ring_nf
    rw [hlam, e2, Real.exp_neg]
    have hne : Real.exp (c2 * K / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hexpK : Real.exp (-(c2 * K / 2))
      ≤ Real.exp (c2 / 2) * r0 ^ (c2 / 8) * (N ^ (c2 / 8))⁻¹ := by
    have hr00 : (0 : ℝ) < r0 := by linarith
    rw [Real.rpow_def_of_pos hr00, Real.rpow_def_of_pos hN0, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_div hN0.ne' hr00.ne'] at hKlow
    nlinarith
  have hnN : n ^ 2 ≤ (1 / δ + B0) ^ 2 * N ^ (c2 / 8) := by
    have h12 := pow_le_pow_left₀ hn0.le h7 2
    have e : ((1 / δ + B0) * N ^ δ) ^ 2 = (1 / δ + B0) ^ 2 * N ^ (c2 / 8) := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ δ) 2, ← Real.rpow_mul hN0.le]
      congr 2
      rw [hδ]
      push_cast
      ring
    rwa [e] at h12
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hNp : (0 : ℝ) < N ^ (c2 / 8) := Real.rpow_pos_of_pos hN0 _
  refine (mul_le_mul hnN hexpK (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
  field_simp

private theorem L02_rule_fourth_joint {χ : 𝓢(ℝ, ℝ)} {N r n n' : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ}
    {Fl : Z4 → Ω → ℝ} (h3 : S08_variance) (hχ : Admissible χ)
    (hH : L02_rule_Split χ N r n n' P h Fl) (hn1 : 1 ≤ n) (M : ℕ) (x0 : Z4) :
    ∫⁻ p, ENNReal.ofReal ((mlat n - h n (p.1 M) p.2) ^ 4) ∂jointLaw x0 P
      ≤ ENNReal.ofReal ((648 + 8 * ∫ z, z ^ 4 ∂(gaussianReal 0 1)) * n ^ 4) := by
  have hYm : Measurable fun p : (ℕ → Z4) × Ω => mlat n - h n (p.1 M) p.2 :=
    measurable_const.sub (L02_rule_site (hH.input.measurable_h n) M)
  set Cq := 648 + 8 * ∫ z, z ^ 4 ∂(gaussianReal 0 1) with hCq
  unfold jointLaw
  rw [lintegral_prod _ ((hYm.pow_const 4).ennreal_ofReal.aemeasurable)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (Cq * n ^ 4)) fun X => ?_).trans ?_
  · exact L02_rule_fourth h3 hχ hH hn1 (X M)
  · rw [lintegral_const, L02_rule_walk,
      Measure.map_apply (L02_rule_measurable_path x0) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]

private theorem L02_rule_thr {n n' k A : ℝ} (hn'0 : 0 < n') (hn'n : n' < n) (hA0 : 0 ≤ A)
    (hkR : 1 ≤ k) (hgap : n - n' ≤ 4 * k + 2 * A) :
    mlat n - (10 + 4 * A) * k + k ≤ mlat n' + 1 / 2 := by
  have h6 : Real.log n' ≤ Real.log n := Real.log_le_log hn'0 hn'n.le
  have h7 : A ≤ A * k := le_mul_of_one_le_right hA0 hkR
  simp only [mlat]
  nlinarith

theorem L02_rule_holds (h1 : L01_hit) (h2 : S02_range) (h3 : S08_variance)
    (h4 : S09_latticeInput) (h5 : S03_origin) : L02_rule := by
  intro χ hχ T hT
  obtain ⟨R, hR, hrange, _⟩ := h2 χ hχ
  obtain ⟨c1, hc1, hev⟩ := h1 χ hχ 1 one_pos
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  obtain ⟨_, hmono, hV0, htend, _, _, CV, hCV⟩ := h3 χ hχ
  obtain ⟨Cs, cs, hCs, hcs, Hstay⟩ := L02_rule_maxdisp
  obtain ⟨Cc, hCc, Hclose⟩ := L02_rule_close
  set r0 := max 1 N1 with hr0
  have hr01 : 1 ≤ r0 := le_max_left _ _
  set c10 := min c1 1 with hc10
  have hc100 : 0 < c10 := lt_min hc1 one_pos
  set A := |CV| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  set B0 := |cstar χ| + A with hB0
  have hB00 : 0 ≤ B0 := by positivity
  set C1 := 10 + 4 * A with hC1
  set c3 := 1 / (8 + 4 * A) with hc3
  have hc30 : 0 < c3 := by positivity
  set k0 := ⌈4 / T⌉₊ + 1 with hk0
  set c2 := min (min c10 c3) 1 with hc2
  have hc20 : 0 < c2 := lt_min (lt_min hc100 hc30) one_pos
  have hc21 : c2 ≤ 1 := min_le_right _ _
  set Ks := Cs * Real.exp (1 / cs) with hKs
  set Kc := Cc * (2 * R + 7) ^ 4 with hKc
  set C2 := Ks + Kc + 2 + Real.exp k0 with hC2
  have hKs0 : 0 ≤ Ks := by positivity
  have hKc0 : 0 ≤ Kc := by positivity
  have hC20 : 0 ≤ C2 := by positivity
  have hC21 : 1 ≤ C2 := by
    have := Real.exp_pos (k0 : ℝ)
    rw [hC2]
    linarith
  set Cq := 648 + 8 * ∫ z, z ^ 4 ∂(gaussianReal 0 1) with hCq
  have hCq0 : 0 ≤ Cq := by
    have : 0 ≤ ∫ z, z ^ 4 ∂(gaussianReal 0 1) := integral_nonneg fun z => by positivity
    positivity
  set δ := c2 / 16 with hδ
  have hδ0 : 0 < δ := by positivity
  set E0 := (C2 + Cq / 4) * ((1 / δ + B0) ^ 2 * Real.exp (c2 / 2) * r0 ^ (c2 / 8)) with hE0
  set Smain := C1 ^ 2 * C2 * Real.exp c2 * ∑' k : ℕ, (k : ℝ) ^ 2 * Real.exp (-c2 * k)
    with hSmain
  refine ⟨Smain + E0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop r0,
    htend.eventually_ge_atTop 1] with N hN1' hNr0 hVN
  intro Ω _ P _ h Fl hL x0
  set n := Vsc χ N with hn
  have hN0 : 0 < N := by linarith
  set M := ⌊T * N ^ 2⌋₊ with hM
  set K := ⌊Real.log (N / r0) / 4⌋₊ with hK
  set len : ℕ → ℕ := fun k => ⌊T * N ^ 2 / 2 ^ k⌋₊ with hlen
  set a : ℕ → ℕ := fun k => ∑ i ∈ Finset.Ico 1 k, len i with ha
  set thr : ℕ → ℝ := fun k => mlat n - C1 * k with hthr
  set thr : ℕ → ℝ := fun k => mlat n - C1 * k with hthr
  have hHm : ∀ x, Measurable (h n x) := fun x => hL.measurable_h n x
  obtain ⟨hσm, hσs⟩ := L02_rule_sigma hHm K M a len thr
  refine ⟨_, hσm, hσs, fun ω X => L02_rule_first_le _ _, ?_⟩
  -- the stages
  have haS : ∀ k, 1 ≤ k → a (k + 1) = a k + len k := fun k hk => by
    simp only [ha]
    exact Finset.sum_Ico_succ_top hk _
  have haM : a (K + 1) ≤ M := L02_rule_aK hT K
  set Fail := L02_rule_Fail (h n) a len thr with hFail
  have hFm : ∀ j, MeasurableSet (Fail j) := fun j => L02_rule_Fail_meas hHm a len thr j
  have hlog0 : 0 ≤ Real.log (N / r0) / 4 := by
    have : 1 ≤ N / r0 := (one_le_div (by linarith)).2 hNr0
    exact div_nonneg (Real.log_nonneg this) (by norm_num)
  have hprob : ∀ j ≤ K, jointLaw x0 P (Fail j) ≤ ENNReal.ofReal (C2 * Real.exp (-c2 * j)) := by
    intro k hkK
    rcases Nat.eq_zero_or_pos k with hk | hk1
    · refine prob_le_one.trans ?_
      rw [hk, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      exact ENNReal.one_le_ofReal.2 hC21
    rcases lt_or_ge k k0 with hsmall | hlarge
    · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
      have h6 : Real.exp (c2 * k) ≤ C2 := by
        have h7 : c2 * k ≤ k0 := by
          have h8 : (k : ℝ) ≤ k0 := by exact_mod_cast hsmall.le
          exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hc21).trans h8
        refine (Real.exp_le_exp.2 h7).trans ?_
        rw [hC2]
        linarith
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
      exact (one_le_div (Real.exp_pos _)).2 h6
    -- a late stage
    set r := N * Real.exp (-(4 * k)) with hr
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hrr0 : r0 ≤ r := by
      have h6 : (k : ℝ) ≤ Real.log (N / r0) / 4 :=
        (Nat.cast_le.2 hkK).trans (Nat.floor_le hlog0)
      have h7 : Real.exp (4 * k) ≤ N / r0 := by
        have h8 : 4 * (k : ℝ) ≤ Real.log (N / r0) := by linarith
        refine (Real.exp_le_exp.2 h8).trans (le_of_eq (Real.exp_log ?_))
        positivity
      rw [hr, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < r0), mul_comm] at h7
      exact h7
    have hr1 : 1 ≤ r := hr01.trans hrr0
    have hr0' : 0 < r := by linarith
    have hrN : r < N := by
      rw [hr]
      exact mul_lt_of_lt_one_right hN0 (Real.exp_lt_one_iff.2 (by linarith))
    set n' := Vsc χ r with hn'
    have hn'0 : 0 < n' := by
      have h6 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr0'.le) hr0'
      rwa [hV0] at h6
    have hn'n : n' < n := hmono (Set.mem_Ici.2 hr0'.le) (Set.mem_Ici.2 hN0.le) hrN
    have hH : L02_rule_Split χ N r n n' P h Fl :=
      ⟨hL, rfl, rfl, hr0', hrN.le, hn'0, hn'n⟩
    have hgap : n - n' ≤ 4 * k + 2 * A := by
      have b1 := hCV N hN1'
      have b2 := hCV r hr1
      have hCN : CV / N ^ 2 ≤ A :=
        (div_le_div_of_nonneg_right (le_abs_self CV) (sq_nonneg _)).trans
          (div_le_self hA0 (one_le_pow₀ hN1'))
      have hCr : CV / r ^ 2 ≤ A :=
        (div_le_div_of_nonneg_right (le_abs_self CV) (sq_nonneg _)).trans
          (div_le_self hA0 (one_le_pow₀ hr1))
      have hlr : Real.log r = Real.log N - 4 * k := by
        rw [hr, Real.log_mul hN0.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have c1' := (abs_le.1 (b1.trans hCN)).2
      have c2' := (abs_le.1 (b2.trans hCr)).1
      rw [← hn] at c1'
      rw [← hn', hlr] at c2'
      linarith
    have hthrk : thr k + k ≤ mlat n' + 1 / 2 :=
      L02_rule_thr hn'0 hn'n hA0 hkR hgap
    have hhit : ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (h' : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ r P' h' Fl' →
        ENNReal.ofReal c10 ≤ jointLaw 0 P' {p | ∃ i ≤ ⌊r ^ 2⌋₊,
          Below (Vsc χ r) 1 h' p.2 (p.1 i) ∧
            mlat (Vsc χ r) + 1 / 2 ≤ h' (Vsc χ r) (p.1 i) p.2} := by
      intro Ω' _ P' _ h' Fl' hL'
      have hr_ev := hN1 r ((le_max_right _ _).trans hrr0) Ω' P' h' Fl' hL' 0
      dsimp only at hr_ev
      rw [one_mul] at hr_ev
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hr_ev
    refine (L02_rule_late h3 h4 h5 hχ (c2 := c2) hH hT hR hrange hCs hcs Hstay hCc Hclose hc100
      hhit hA0 hc3 ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) hc21 hk1 hlarge hr hr1 a len thr rfl
      hgap hthrk x0).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
  -- the bound for the rule
  set Y : (ℕ → Z4) × Ω → ℝ := fun p => mlat n - h n (p.1 M) p.2 with hY
  set lam := n ^ 2 * Real.exp (c2 * K / 2) with hlam
  have hn1 : 1 ≤ n := hVN
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < n := by linarith
    positivity
  have hYm : Measurable Y := measurable_const.sub (L02_rule_site hHm M)
  have hmain : ∑ k ∈ Finset.Icc 1 K, ∫⁻ p,
      (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 2)) p ∂jointLaw x0 P
      ≤ ENNReal.ofReal Smain :=
    L02_rule_sum (jointLaw x0 P) Fail hFm hC20 hc20 hprob
  have hdef : ∫⁻ p, (Fail K).indicator (fun p => ENNReal.ofReal (Y p ^ 2)) p ∂jointLaw x0 P
      ≤ ENNReal.ofReal E0 := by
    have hH : ∃ r n', L02_rule_Split χ N r n n' P h Fl := by
      refine ⟨N * Real.exp (-1), Vsc χ (N * Real.exp (-1)), hL, rfl, rfl, by positivity, ?_,
        ?_, ?_⟩
      · exact mul_le_of_le_one_right hN0.le (Real.exp_le_one_iff.2 (by norm_num))
      · have h7 : (0 : ℝ) < N * Real.exp (-1) := by positivity
        have h8 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h7.le) h7
        rwa [hV0] at h8
      · have h7 : (0 : ℝ) < N * Real.exp (-1) := by positivity
        refine hmono (Set.mem_Ici.2 h7.le) (Set.mem_Ici.2 hN0.le) ?_
        exact mul_lt_of_lt_one_right hN0 (Real.exp_lt_one_iff.2 (by norm_num))
    obtain ⟨r1, n1, hH⟩ := hH
    have h4th : ∫⁻ p, ENNReal.ofReal (Y p ^ 4) ∂jointLaw x0 P ≤ ENNReal.ofReal (Cq * n ^ 4) :=
      L02_rule_fourth_joint h3 hχ hH hn1 M x0
    refine (L02_rule_default (jointLaw x0 P) (Fail K) (hFm K) Y hYm hlam0
      (mul_nonneg hC20 (Real.exp_pos _).le) (mul_nonneg hCq0 (by positivity))
      (hprob K le_rfl) h4th).trans (ENNReal.ofReal_le_ofReal ?_)
    have hKlow : Real.log (N / r0) / 4 - 1 ≤ K := by
      have h7 : Real.log (N / r0) / 4 < K + 1 := Nat.lt_floor_add_one _
      linarith
    exact L02_rule_num hN1' hn1 hr01 hc20 hC20 hCq0 hδ0 hδ hB00
      (L02_rule_nle hN1' hδ0 (hCV N hN1')) hKlow
  have hSm0 : 0 ≤ Smain := by
    have : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ 2 * Real.exp (-c2 * k) := tsum_nonneg fun k => by positivity
    positivity
  have hE00 : 0 ≤ E0 := by
    have : 0 ≤ r0 ^ (c2 / 8) := Real.rpow_nonneg (by linarith) _
    positivity
  show ∫⁻ p, ENNReal.ofReal (max (mlat n - h n (p.1 (L02_rule_first M
      (L02_rule_Q (h n) K a len thr p.2 p.1))) p.2) 0 ^ 2) ∂jointLaw x0 P
    ≤ ENNReal.ofReal (Smain + E0)
  have hpoint : ∀ p : (ℕ → Z4) × Ω,
      ENNReal.ofReal (max (mlat n - h n (p.1 (L02_rule_first M
          (L02_rule_Q (h n) K a len thr p.2 p.1))) p.2) 0 ^ 2)
        ≤ (∑ k ∈ Finset.Icc 1 K,
            (Fail (k - 1)).indicator (fun _ => ENNReal.ofReal ((C1 * k) ^ 2)) p)
          + (Fail K).indicator (fun p => ENNReal.ofReal (Y p ^ 2)) p := fun p =>
    L02_rule_pointwise (h n) (m := mlat n) (C1 := C1) (by positivity) haS haM p
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_add_left (Finset.measurable_sum _ fun k _ =>
      measurable_const.indicator (hFm (k - 1))),
    lintegral_finsetSum _ fun k _ => measurable_const.indicator (hFm (k - 1)),
    ENNReal.ofReal_add hSm0 hE00]
  exact add_le_add hmain hdef

end D4
