/-
NG10. The tested limit field is not Gaussian (l.1647-1668 and l.1691-1722).

If `U` were Gaussian of variance `σ²`, the conditional expectations `h_m` of `U` on the first
`m` noise coordinates would be `σ`-Lipschitz by the exponential moments (l.1651-1657), so the
Gaussian deficit of `h_1` would vanish (l.1658-1668), `h_1` would be affine (l.1669), and the
two shift bounds (l.1691-1722) would contradict each other.
-/
import D4.Stage2.NonGauss
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.Convex.Approximation

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### `L²` convergence -/

private lemma NG10_norm_toLp_sq {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma NG10_tendsto_sq {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ k, MemLp (f k) 2 P) (hg : MemLp g 2 P)
    (h : Tendsto (fun k => eLpNorm (fun ω => f k ω - g ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, f k ω ^ 2 ∂P) atTop (𝓝 (∫ ω, g ω ^ 2 ∂P)) := by
  have ht : Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  have h2 := (ht.norm).pow 2
  simp only [NG10_norm_toLp_sq] at h2
  exact h2

private lemma NG10_tendsto_mul {P : Measure Ω} {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ}
    {g φ : Ω → ℝ} (hf : ∀ᶠ i in l, MemLp (f i) 2 P) (hg : MemLp g 2 P) (hφ : MemLp φ 2 P)
    (h : Tendsto (fun i => eLpNorm (fun ω => f i ω - g ω) 2 P) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, f i ω * φ ω ∂P) l (𝓝 (∫ ω, g ω * φ ω ∂P)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun i => (eLpNorm (fun ω => f i ω - g ω) 2 P).toReal * ‖hφ.toLp φ‖) l
      (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).mul_const ‖hφ.toLp φ‖
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [hf] with i hi
  have hd : MemLp (fun ω => f i ω - g ω) 2 P := hi.sub hg
  have e : ∫ ω, f i ω * φ ω ∂P - ∫ ω, g ω * φ ω ∂P = inner ℝ (hd.toLp _) (hφ.toLp φ) := by
    have i1 : Integrable (fun ω => f i ω * φ ω) P := hi.integrable_mul hφ
    have i2 : Integrable (fun ω => g ω * φ ω) P := hg.integrable_mul hφ
    rw [← integral_sub i1 i2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hd.coeFn_toLp, hφ.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [e]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp]

/-! ### The Gaussian measures -/

private lemma NG10_openPos (m : ℕ) : (stdPi m).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold stdPi
  infer_instance

private lemma NG10_integrable_lip {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : Integrable f (stdPi n) := by
  have hi : ∀ i : Fin n, Integrable (fun w : Fin n → ℝ => |w i|) (stdPi n) := by
    intro i
    have h1 : Integrable (fun s : ℝ => |s|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).abs
    unfold stdPi
    exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1)
        i).integrable_comp_of_integrable
      h1
  have hb : Integrable (fun w : Fin n → ℝ => |f 0| + K * ∑ i, |w i|) (stdPi n) :=
    (integrable_const _).add ((integrable_finsetSum _ fun i _ => hi i).const_mul _)
  refine hb.mono' hf.continuous.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  have h1 := hf.dist_le_mul w 0
  rw [Real.dist_eq, dist_zero_right] at h1
  have h2 : ‖w‖ ≤ ∑ i, |w i| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  have h4 := abs_sub_abs_le_abs_sub (f w) (f 0)
  rw [Real.norm_eq_abs]
  linarith

/-- The noise coordinates of an orthonormal family are independent standard Gaussians. -/
private lemma NG10_law {P : Measure Ω} [IsProbabilityMeasure P] {Wn : (E4 → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise P Wn) {a : ℕ → E4 → ℝ} (ha : IsTailBasis a) (m : ℕ) :
    P.map (noiseCoords Wn a m) = stdPi m := by
  have hm : ∀ i, MemLp (a i) 2 volume := fun i =>
    (ha.test i).1.continuous.memLp_of_hasCompactSupport (ha.test i).2.1
  have hz : ∀ i, Measurable (Wn (a i)) := fun i => hW.measurable _ (hm i)
  have hgp : IsGaussianProcess (fun (p : (_ : Fin m) × Unit) ω => Wn (a p.1) ω) P :=
    hW.gaussian.comp_right fun p : (_ : Fin m) × Unit => ⟨a p.1, hm p.1⟩
  have hind : iIndepFun (fun (i : Fin m) ω (_ : Unit) => Wn (a i) ω) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (i : Fin m) (_ : Unit) ω => Wn (a i) ω) hgp
      (fun i _ => (hz i).aemeasurable) fun i k hik _ _ => ?_
    have hik' : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
    rw [covariance, hW.centred _ (hm i), hW.centred _ (hm k)]
    simp only [sub_zero]
    rw [hW.covariance _ _ (hm i) (hm k), ha.orth, ite_eq_right hik']
  have hind' : iIndepFun (fun (i : Fin m) ω => Wn (a i) ω) P :=
    hind.comp (fun _ v => v ()) fun _ => measurable_pi_apply ()
  have hlaw : ∀ i : Fin m, P.map (Wn (a i)) = gaussianReal 0 1 := by
    intro i
    have hg : HasGaussianLaw (Wn (a i)) P := hW.gaussian.hasGaussianLaw_eval ⟨a i, hm i⟩
    have := hg.isGaussian_map
    rw [IsGaussian.eq_gaussianReal (P.map (Wn (a i)))]
    have h0 : ∫ x, x ∂P.map (Wn (a i)) = 0 := by
      rw [integral_map (f := fun x => x) (hz i).aemeasurable aestronglyMeasurable_id]
      exact hW.centred _ (hm i)
    have h1 : Var[id; P.map (Wn (a i))] = 1 := by
      rw [variance_map aemeasurable_id (hz i).aemeasurable, Function.id_comp,
        variance_of_integral_eq_zero (hz i).aemeasurable (hW.centred _ (hm i))]
      simp only [sq]
      rw [hW.covariance _ _ (hm i) (hm i), ha.orth, ite_eq_left rfl]
    simp only [id_eq]
    rw [h0, h1, Real.toNNReal_one]
    exact this
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin m => (hz i).aemeasurable).1 hind'
  unfold noiseCoords stdPi
  rw [h]
  simp only [hlaw]

/-! ### The conditional expectations are convex and Lipschitz (l.1647-1650) -/

private lemma NG10_limit {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {Z : Ω → Fin m → ℝ} (hZ : Measurable Z) (hlawZ : P.map Z = stdPi m) {B : ℝ≥0}
    (hn : ℕ → (Fin m → ℝ) → ℝ) (hLip : ∀ n, EuclLip B (hn n))
    (hcv : ∀ n, ConvexOn ℝ Set.univ (hn n)) {H : Ω → ℝ} (_hH : AEStronglyMeasurable H P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => hn n (Z ω) - H ω) 2 P) atTop (𝓝 0)) :
    ∃ (h : (Fin m → ℝ) → ℝ) (K : ℝ≥0), LipschitzWith K h ∧ ConvexOn ℝ Set.univ h ∧
      (fun ω => h (Z ω)) =ᵐ[P] H := by
  set K : ℝ≥0 := B * Real.toNNReal (Real.sqrt m) with hK
  have hL : ∀ n, LipschitzWith K (hn n) := by
    intro n
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [Real.dist_eq]
    refine (hLip n z z').trans ?_
    have h1 : ∑ i, (z i - z' i) ^ 2 ≤ m * dist z z' ^ 2 := by
      have h2 : ∀ i, (z i - z' i) ^ 2 ≤ dist z z' ^ 2 := by
        intro i
        have := dist_le_pi_dist z z' i
        rw [Real.dist_eq] at this
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : Real.sqrt (∑ i, (z i - z' i) ^ 2) ≤ Real.sqrt m * dist z z' := by
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]
    refine (mul_le_mul_of_nonneg_left h3 B.2).trans_eq ?_
    rw [hK, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg _), mul_assoc]
    rfl
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => hn n (Z ω)) P := fun n =>
    ((hL n).continuous.measurable.comp hZ).aestronglyMeasurable
  obtain ⟨ns, _, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlim).exists_seq_tendsto_ae
  set S : Set (Fin m → ℝ) := {x | ∃ l, Tendsto (fun k => hn (ns k) x) atTop (𝓝 l)} with hS
  have hSm : MeasurableSet S :=
    MeasureTheory.measurableSet_exists_tendsto fun k => (hL (ns k)).continuous.measurable
  have hS0 : stdPi m Sᶜ = 0 := by
    rw [← hlawZ, Measure.map_apply hZ hSm.compl]
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hae)
    exact fun h => hω ⟨_, h⟩
  have := NG10_openPos m
  have hdense : Dense S := Measure.dense_of_ae (ae_iff.2 hS0)
  have hcau : ∀ x, CauchySeq fun k => hn (ns k) x := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hK1 : (0 : ℝ) < 3 * (K + 1) := by have := K.2; positivity
    obtain ⟨y, hyS, hxy⟩ := hdense.exists_dist_lt x (div_pos hε hK1)
    obtain ⟨l, hl⟩ := hyS
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hl.cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hKx : (K : ℝ) * dist x y ≤ ε / 3 := by
      have h1 : (K + 1 : ℝ) * dist x y ≤ (K + 1) * (ε / (3 * (K + 1))) :=
        mul_le_mul_of_nonneg_left hxy.le (by positivity)
      have h2 : (K + 1 : ℝ) * (ε / (3 * (K + 1))) = ε / 3 := by
        have : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      have h3 := dist_nonneg (x := x) (y := y)
      nlinarith
    have h1 := ((hL (ns i)).dist_le_mul x y).trans hKx
    have h2 := ((hL (ns j)).dist_le_mul y x).trans (dist_comm x y ▸ hKx)
    have h3 := hN i hi j hj
    have h4 := dist_triangle4 (hn (ns i) x) (hn (ns i) y) (hn (ns j) y) (hn (ns j) x)
    linarith
  set h : (Fin m → ℝ) → ℝ := fun x => limUnder atTop fun k => hn (ns k) x with hh
  have ht : ∀ x, Tendsto (fun k => hn (ns k) x) atTop (𝓝 (h x)) := fun x =>
    (cauchySeq_tendsto_of_complete (hcau x)).choose_spec |> fun hc =>
      tendsto_nhds_limUnder ⟨_, hc⟩
  refine ⟨h, K, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact le_of_tendsto' ((ht x).dist (ht y)) fun k => (hL (ns k)).dist_le_mul x y
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    exact le_of_tendsto_of_tendsto' (ht _) (((ht x).const_smul a).add ((ht y).const_smul b))
      fun k => (hcv (ns k)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  · filter_upwards [hae] with ω hω
    exact tendsto_nhds_unique (ht (Z ω)) hω

/-! ### Exponential moments give the Lipschitz constant (l.1651-1657) -/

/-- The exponential moment of an affine function of standard Gaussians. -/
private lemma NG10_exp_affine {m : ℕ} (lam : Fin m → ℝ) (c t : ℝ) :
    Integrable (fun x : Fin m → ℝ => Real.exp (t * (∑ i, x i * lam i + c))) (stdPi m) ∧
      ∫ x, Real.exp (t * (∑ i, x i * lam i + c)) ∂stdPi m
        = Real.exp (t * c + t ^ 2 * (∑ i, lam i ^ 2) / 2) := by
  have e : (fun x : Fin m → ℝ => Real.exp (t * (∑ i, x i * lam i + c)))
      = fun x => Real.exp (t * c) * ∏ i, Real.exp (t * lam i * x i) := by
    funext x
    rw [← Real.exp_sum, ← Real.exp_add, mul_add, Finset.mul_sum, add_comm]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∀ i : Fin m, Integrable (fun s => Real.exp (t * lam i * s)) (gaussianReal 0 1) :=
    fun i => integrable_exp_mul_gaussianReal _
  have h2 : ∀ i : Fin m, ∫ s, Real.exp (t * lam i * s) ∂gaussianReal 0 1
      = Real.exp ((t * lam i) ^ 2 / 2) := by
    intro i
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (t * lam i)
    simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    exact h
  rw [e]
  unfold stdPi
  refine ⟨(Integrable.fintype_prod h1).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i s => Real.exp (t * lam i * s))]
  simp only [h2]
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma NG10_lip_of_exp {m : ℕ} {h : (Fin m → ℝ) → ℝ} (hc : Continuous h)
    (hcv : ConvexOn ℝ Set.univ h) {V : ℝ} (_hV : 0 ≤ V)
    (hexp : ∀ t : ℝ, 0 < t → Integrable (fun x => Real.exp (t * h x)) (stdPi m) ∧
      ∫ x, Real.exp (t * h x) ∂stdPi m ≤ Real.exp (V * t ^ 2 / 2)) :
    ∀ z z', h z - h z' ≤ Real.sqrt V * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
  obtain ⟨l, c, hle, hsup⟩ := hcv.real_univ_sSup_of_nat_affine_eq hc.lowerSemicontinuous
  set lam : ℕ → Fin m → ℝ := fun n i => l n (Pi.single i 1) with hlam
  have hl : ∀ n x, l n x = ∑ i, x i * lam n i := by
    intro n x
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hle' : ∀ n x, (∑ i, x i * lam n i) + c n ≤ h x := by
    intro n x
    rw [← hl]
    exact hle n x
  have hnorm : ∀ n, ∑ i, lam n i ^ 2 ≤ V := by
    intro n
    by_contra hcon
    rw [not_le] at hcon
    set d : ℝ := ∑ i, lam n i ^ 2 - V with hd
    have hd0 : 0 < d := by linarith
    set t : ℝ := (2 * |c n| + 2) / d with ht
    have ht0 : 0 < t := div_pos (by positivity) hd0
    have hA := NG10_exp_affine (lam n) (c n) t
    have h1 : ∫ x, Real.exp (t * (∑ i, x i * lam n i + c n)) ∂stdPi m
        ≤ ∫ x, Real.exp (t * h x) ∂stdPi m :=
      integral_mono hA.1 (hexp t ht0).1 fun x =>
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle' n x) ht0.le)
    rw [hA.2] at h1
    have h2 := Real.exp_le_exp.1 (h1.trans (hexp t ht0).2)
    have h3 : t * d = 2 * |c n| + 2 := by
      rw [ht]
      field_simp
    have h4 : t * (c n + t * d / 2) ≤ 0 := by
      have e : t * (c n + t * d / 2)
          = t * c n + t ^ 2 * (∑ i, lam n i ^ 2) / 2 - V * t ^ 2 / 2 := by
        rw [hd]; ring
      rw [e]; linarith
    have h5 : 0 < c n + t * d / 2 := by
      rw [h3]
      have := neg_abs_le (c n)
      linarith
    exact absurd h4 (not_le.2 (mul_pos ht0 h5))
  intro z z'
  have hz : h z = ⨆ n, (∑ i, z i * lam n i) + c n := by
    have e := congrFun hsup z
    rw [iSup_apply] at e
    rw [← e]
    exact iSup_congr fun n => by simp [hl]
  rw [sub_le_iff_le_add, hz]
  refine ciSup_le fun n => ?_
  have h1 : ∑ i, z i * lam n i = ∑ i, z' i * lam n i + ∑ i, lam n i * (z i - z' i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, lam n i * (z i - z' i)
      ≤ Real.sqrt V * Real.sqrt (∑ i, (z i - z' i) ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hnorm n)) (Real.sqrt_nonneg _))
  have h3 := hle' n z'
  rw [h1]
  linarith

private lemma NG10_gradSq {m : ℕ} {h : (Fin m → ℝ) → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hL : ∀ z z', h z - h z' ≤ Real.sqrt V * Real.sqrt (∑ i, (z i - z' i) ^ 2))
    (x : Fin m → ℝ) : gradSq h x ≤ V := by
  unfold gradSq
  by_cases hd : DifferentiableAt ℝ h x
  swap
  · simpa [fderiv_zero_of_not_differentiableAt hd] using hV
  set D := fderiv ℝ h x with hD
  set g : Fin m → ℝ := fun i => D (Pi.single i 1) with hg
  set S : ℝ := ∑ i, g i ^ 2 with hS
  change S ≤ V
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hDg : D g = S := by
    conv_lhs => rw [pi_eq_sum_univ' g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, sq]
  have hline : HasDerivAt (fun t : ℝ => h (x + t • g)) (D g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
    have h2 : HasFDerivAt h D (x + (0 : ℝ) • g) := by
      rw [zero_smul, add_zero]
      exact hd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have hC : 0 ≤ Real.sqrt V * Real.sqrt S :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have key : ∀ s t : ℝ, h (x + s • g) - h (x + t • g)
      ≤ Real.sqrt V * Real.sqrt S * |s - t| := by
    intro s t
    refine (hL _ _).trans_eq ?_
    have e : ∑ i, ((x + s • g) i - (x + t • g) i) ^ 2 = (s - t) ^ 2 * S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    ring
  have hlip : LipschitzWith (Real.toNNReal (Real.sqrt V * Real.sqrt S))
      (fun t : ℝ => h (x + t • g)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    refine ⟨key s t, ?_⟩
    rw [abs_sub_comm]
    exact key t s
  have h1 := hline.le_of_lipschitz hlip
  rw [Real.coe_toNNReal _ hC, hDg, Real.norm_of_nonneg hS0] at h1
  by_contra hcon
  rw [not_le] at hcon
  have h2 : Real.sqrt V < Real.sqrt S := Real.sqrt_lt_sqrt hV hcon
  have h3 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have h4 : 0 < Real.sqrt S := Real.sqrt_pos.2 (hV.trans_lt hcon)
  have h5 := mul_lt_mul_of_pos_right h2 h4
  linarith

/-! ### The tilted Gaussian integral -/

private lemma NG10_tilt (a θ : ℝ) :
    ∫ s, (a * s) * Real.exp (θ * s - θ ^ 2 / 2) ∂gaussianReal 0 1 = a * θ := by
  have h1 : ∫ s, s * Real.exp (θ * s) ∂gaussianReal 0 1 = θ * Real.exp (θ ^ 2 / 2) := by
    have hm : mgf id (gaussianReal 0 1) = fun t => Real.exp (t ^ 2 / 2) := by
      rw [mgf_id_gaussianReal]
      funext t
      simp
    have hi : θ ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
      have : integrableExpSet id (gaussianReal 0 1) = Set.univ :=
        Set.eq_univ_of_forall fun t => integrable_exp_mul_gaussianReal t
      simp [this]
    have d1 := hasDerivAt_mgf hi
    have d2 : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (θ * Real.exp (θ ^ 2 / 2)) θ := by
      have h := ((hasDerivAt_pow 2 θ).div_const 2).exp
      convert h using 1
      push_cast
      ring
    rw [hm] at d1
    simpa using d1.unique d2
  have e : (fun s => (a * s) * Real.exp (θ * s - θ ^ 2 / 2))
      = fun s => (a * Real.exp (-(θ ^ 2 / 2))) * (s * Real.exp (θ * s)) := by
    funext s
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [e, integral_const_mul, h1]
  have : Real.exp (-(θ ^ 2 / 2)) * Real.exp (θ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (a * θ) * this

/-! ### A Gaussian limit forces a linear shift (l.1647-1695) -/

private lemma NG10_core (h6b : NG06b_deficit) (h6c : NG06c_equality) {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} {L : ℝ → Ω → ℝ} {Wn : (E4 → ℝ) → Ω → ℝ}
    (hW : IsWhiteNoise P Wn) {a : ℕ → E4 → ℝ} (ha : IsTailBasis a)
    (hU : MemLp U 2 P) (hL : ∀ N : ℝ, 1 ≤ N → MemLp (L N) 2 P ∧ ∫ ω, L N ω ∂P = 0)
    (hlim : Tendsto (fun N => eLpNorm (fun ω => L N ω - U ω) 2 P) atTop (𝓝 0))
    {B : ℝ≥0} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (happ : ∀ N : ℝ, 1 ≤ N → ∀ m : ℕ, ∃ h : (Fin m → ℝ) → ℝ,
      EuclLip B h ∧ ConvexOn ℝ Set.univ h ∧
      (fun ω => h (noiseCoords Wn a m ω)) =ᵐ[P]
        P[L N | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance] ∧
      ∫ ω, (L N ω - h (noiseCoords Wn a m ω)) ^ 2 ∂P ≤ e m)
    {m0 : ℝ} {v0 : ℝ≥0} (hlaw : P.map U = gaussianReal m0 v0) :
    ∃ lam : ℝ, ∀ θ : ℝ,
      ∫ ω, U ω * Real.exp (θ * Wn (a 0) ω - θ ^ 2 / 2) ∂P = lam * θ := by
  have ha2 : ∀ i, MemLp (a i) 2 volume := fun i =>
    (ha.test i).1.continuous.memLp_of_hasCompactSupport (ha.test i).2.1
  have hzm : ∀ i, Measurable (Wn (a i)) := fun i => hW.measurable _ (ha2 i)
  have hZm : ∀ m, Measurable (noiseCoords Wn a m) := fun m =>
    measurable_pi_iff.2 fun i => hzm i
  have hZlaw := NG10_law hW ha
  have hUm : AEMeasurable U P := hU.aestronglyMeasurable.aemeasurable
  have hUi : Integrable U P := hU.integrable one_le_two
  -- the limit is centred, of variance `v0`
  have hU0 : ∫ ω, U ω ∂P = 0 := by
    have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const _
    have h := NG10_tendsto_mul (f := L) (g := U) (φ := fun _ => (1 : ℝ)) (l := atTop)
      ((eventually_ge_atTop 1).mono fun N hN => (hL N hN).1) hU h1 hlim
    simp only [mul_one] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact (hL N hN).2.symm
  have hm0 : m0 = 0 := by
    have h := integral_map (f := fun x => x) hUm aestronglyMeasurable_id
    rw [hlaw, integral_id_gaussianReal, hU0] at h
    exact h
  subst hm0
  have hUsq : ∫ ω, U ω ^ 2 ∂P = v0 := by
    have h := variance_map (X := id) (Y := U) (μ := P) aemeasurable_id hUm
    rw [hlaw, variance_id_gaussianReal, Function.id_comp,
      variance_of_integral_eq_zero hUm hU0] at h
    exact h.symm
  have hUexp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * U ω)) P ∧
      ∫ ω, Real.exp (t * U ω) ∂P = Real.exp (v0 * t ^ 2 / 2) := by
    intro t
    have hf : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (P.map U) :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (t * x)).aestronglyMeasurable
    constructor
    · refine (integrable_map_measure hf hUm).1 ?_
      rw [hlaw]
      exact integrable_exp_mul_gaussianReal t
    · have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v0)) t
      simp only [mgf, id_eq, zero_mul, zero_add] at h
      rw [← integral_map hUm hf, hlaw]
      exact h
  -- the conditional expectations
  have key : ∀ m : ℕ, ∃ (h : (Fin m → ℝ) → ℝ) (K : ℝ≥0), LipschitzWith K h ∧
      ConvexOn ℝ Set.univ h ∧
      (fun ω => h (noiseCoords Wn a m ω)) =ᵐ[P]
        P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance] ∧
      ∫ ω, (U ω - h (noiseCoords Wn a m ω)) ^ 2 ∂P ≤ e m := by
    intro m
    have hN : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n =>
      le_add_of_nonneg_left (Nat.cast_nonneg n)
    choose hn hn1 hn2 hn3 hn4 using fun n : ℕ => happ ((n : ℝ) + 1) (hN n) m
    have hNt : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hLU : Tendsto (fun n : ℕ => eLpNorm (L ((n : ℝ) + 1) - U) 2 P) atTop (𝓝 0) :=
      hlim.comp hNt
    have hHm : MemLp (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) 2 P :=
        hU.condExp one_le_two
    have hc : Tendsto (fun n => eLpNorm (fun ω => hn n (noiseCoords Wn a m ω)
        - (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) ω)
        2 P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLU
        (fun _ => zero_le) fun n => ?_
      have hsub : (fun ω => hn n (noiseCoords Wn a m ω)
          - (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) ω)
          =ᵐ[P] P[L ((n : ℝ) + 1) - U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]
              := by
        filter_upwards [hn3 n, condExp_sub ((hL _ (hN n)).1.integrable one_le_two) hUi
            (MeasurableSpace.comap (noiseCoords Wn a m) inferInstance)]
          with ω h1 h2
        rw [h2, Pi.sub_apply, h1]
      rw [eLpNorm_congr_ae hsub]
      exact eLpNorm_condExp_le_eLpNorm _ one_le_two
    obtain ⟨h, K, hK, hcv, hae⟩ := NG10_limit (hZm m) (hZlaw m) hn hn1 hn2
      hHm.aestronglyMeasurable hc
    refine ⟨h, K, hK, hcv, hae, ?_⟩
    have hA : ∀ n : ℕ, MemLp (fun ω => hn n (noiseCoords Wn a m ω)) 2 P := fun n =>
      ((hL _ (hN n)).1.condExp one_le_two ).ae_eq (hn3 n).symm
    have hf : ∀ n : ℕ, MemLp (fun ω => L ((n : ℝ) + 1) ω - hn n (noiseCoords Wn a m ω)) 2 P :=
      fun n => (hL _ (hN n)).1.sub (hA n)
    have hg : MemLp (fun ω => U ω
        - (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) ω) 2 P := hU.sub hHm
    have hfg : Tendsto (fun n : ℕ => eLpNorm (fun ω =>
        (L ((n : ℝ) + 1) ω - hn n (noiseCoords Wn a m ω))
            - (U ω - (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) ω)) 2 P)
        atTop (𝓝 0) := by
      have hs := hLU.add hc
      rw [add_zero] at hs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
        (fun _ => zero_le) fun n => ?_
      have e1 : (fun ω => (L ((n : ℝ) + 1) ω - hn n (noiseCoords Wn a m ω))
            - (U ω - (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) ω))
          = (fun ω => L ((n : ℝ) + 1) ω - U ω)
            - fun ω => hn n (noiseCoords Wn a m ω)
                - (P[U | MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]) ω := by
        funext ω
        simp only [Pi.sub_apply]
        ring
      rw [e1]
      exact eLpNorm_sub_le one_le_two
    have hlim2 := le_of_tendsto' (NG10_tendsto_sq hf hg hfg) hn4
    refine (integral_congr_ae ?_).trans_le hlim2
    filter_upwards [hae] with ω hω
    rw [hω]
  choose h K hK hcv hae herr using key
  -- the facts about `h_m`
  have horth : ∀ (m : ℕ) (w : Ω → ℝ),
      StronglyMeasurable[MeasurableSpace.comap (noiseCoords Wn a m) inferInstance] w →
      MemLp w 2 P → ∫ ω, w ω * U ω ∂P = ∫ ω, w ω * h m (noiseCoords Wn a m ω) ∂P := by
    intro m w hw hw2
    have hmm := (hZm m).comap_le
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) hw
      (hw2.integrable_mul hU) hUi
    have h2 := integral_congr_ae h1
    rw [integral_condExp hmm] at h2
    refine h2.trans (integral_congr_ae ?_)
    filter_upwards [hae m] with ω hω
    rw [Pi.mul_apply, hω]
  have hH2 : ∀ m, MemLp (fun ω => h m (noiseCoords Wn a m ω)) 2 P := fun m =>
    (hU.condExp one_le_two).ae_eq (hae m).symm
  have hHsm : ∀ m, StronglyMeasurable[MeasurableSpace.comap (noiseCoords Wn a m) inferInstance]
      (fun ω => h m (noiseCoords Wn a m ω)) := fun m =>
    ((hK m).continuous.measurable.comp (comap_measurable _)).stronglyMeasurable
  have htr : ∀ (m : ℕ) (f : (Fin m → ℝ) → ℝ), Continuous f →
      ∫ x, f x ∂stdPi m = ∫ ω, f (noiseCoords Wn a m ω) ∂P := by
    intro m f hf
    rw [← hZlaw m, integral_map (hZm m).aemeasurable hf.aestronglyMeasurable]
  have hmean : ∀ m, ∫ ω, h m (noiseCoords Wn a m ω) ∂P = 0 := by
    intro m
    rw [integral_congr_ae (hae m), integral_condExp (hZm m).comap_le, hU0]
  have hvar : ∀ m, (v0 : ℝ) - e m ≤ variance (h m) (stdPi m) := by
    intro m
    have h0 : ∫ x, h m x ∂stdPi m = 0 := by
      rw [htr m _ (hK m).continuous, hmean]
    rw [variance_of_integral_eq_zero (hK m).continuous.aemeasurable h0,
      htr m (fun x => h m x ^ 2) ((hK m).continuous.pow 2)]
    set H := fun ω => h m (noiseCoords Wn a m ω) with hH
    have o := horth m H (hHsm m) (hH2 m)
    have i1 : Integrable (fun ω => U ω ^ 2) P := hU.integrable_sq
    have i2 : Integrable (fun ω => H ω ^ 2) P := (hH2 m).integrable_sq
    have i3 : Integrable (fun ω => H ω * U ω) P := (hH2 m).integrable_mul hU
    have e1 : ∫ ω, (U ω - H ω) ^ 2 ∂P = ∫ ω, U ω ^ 2 ∂P - ∫ ω, H ω ^ 2 ∂P := by
      have e2 : (fun ω => (U ω - H ω) ^ 2)
          = fun ω => (U ω ^ 2 + H ω ^ 2) - 2 * (H ω * U ω) := by
        funext ω
        ring
      have o' : ∫ ω, H ω * U ω ∂P = ∫ ω, H ω ^ 2 ∂P := by
        rw [o]
        exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hH, sq])
      have i4 : Integrable (fun ω => U ω ^ 2 + H ω ^ 2) P := i1.add i2
      have i5 : Integrable (fun ω => 2 * (H ω * U ω)) P := i3.const_mul 2
      rw [e2, integral_sub i4 i5, integral_add i1 i2, integral_const_mul, o']
      ring
    have h1 := herr m
    change ∫ ω, (U ω - H ω) ^ 2 ∂P ≤ e m at h1
    rw [e1, hUsq] at h1
    change (v0 : ℝ) - e m ≤ ∫ ω, H ω ^ 2 ∂P
    linarith
  have hlipV : ∀ m, ∀ z z', h m z - h m z'
      ≤ Real.sqrt v0 * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
    intro m
    refine NG10_lip_of_exp (hK m).continuous (hcv m) v0.2 fun t ht => ?_
    have hφ : ConvexOn ℝ Set.univ fun x : ℝ => Real.exp (t * x) :=
      (convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ t))
    have hφc : Continuous fun x : ℝ => Real.exp (t * x) := by fun_prop
    have hJ := hφ.map_condExp_le_univ (μ := P) (f := U) (hZm m).comap_le
      hφc.lowerSemicontinuous hUi (hUexp t).1
    have hfc : Continuous fun x => Real.exp (t * h m x) :=
      Real.continuous_exp.comp ((hK m).continuous.const_mul t)
    have hle : (fun ω => Real.exp (t * h m (noiseCoords Wn a m ω)))
        ≤ᵐ[P] P[(fun x : ℝ => Real.exp (t * x)) ∘ U |
          MeasurableSpace.comap (noiseCoords Wn a m) inferInstance] := by
      filter_upwards [hJ, hae m] with ω h1 h2
      rw [h2]
      exact h1
    have hint : Integrable (fun ω => Real.exp (t * h m (noiseCoords Wn a m ω))) P :=
      integrable_condExp.mono' (hfc.measurable.comp (hZm m)).aestronglyMeasurable (by
        filter_upwards [hle] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hω)
    refine ⟨?_, ?_⟩
    · rw [← hZlaw m]
      exact (integrable_map_measure hfc.aestronglyMeasurable (hZm m).aemeasurable).2 hint
    · rw [htr m _ hfc]
      refine (integral_mono_ae hint integrable_condExp hle).trans_eq ?_
      rw [integral_condExp (hZm m).comap_le]
      exact (hUexp t).2
  have hgrad : ∀ m, ∫ x, gradSq (h m) x ∂stdPi m ≤ v0 := by
    intro m
    refine (integral_mono_of_nonneg
      (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (integrable_const (v0 : ℝ))
      (ae_of_all _ fun x => NG10_gradSq v0.2 (hlipV m) x)).trans_eq ?_
    simp
  -- the function of one variable
  set g : ℝ → ℝ := fun s => h 1 (fun _ => s) with hg
  have hgc : Continuous g := (hK 1).continuous.comp (continuous_pi fun _ => continuous_id)
  have hZ1 : ∀ ω, noiseCoords Wn a 1 ω = fun _ => Wn (a 0) ω := by
    intro ω
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hz0law : P.map (Wn (a 0)) = gaussianReal 0 1 := by
    have h1 := congrArg (Measure.map (fun x : Fin 1 → ℝ => x 0)) (hZlaw 1)
    rw [Measure.map_map (measurable_pi_apply 0) (hZm 1)] at h1
    refine h1.trans ?_
    unfold stdPi
    exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
  have htr1 : ∀ f : ℝ → ℝ, AEStronglyMeasurable f (gaussianReal 0 1) →
      ∫ s, f s ∂gaussianReal 0 1 = ∫ ω, f (Wn (a 0) ω) ∂P := by
    intro f hf
    rw [← hz0law] at hf ⊢
    exact integral_map (hzm 0).aemeasurable hf
  have hgL2 : MemLp g 2 (gaussianReal 0 1) := by
    rw [← hz0law]
    refine (memLp_map_measure_iff hgc.aestronglyMeasurable (hzm 0).aemeasurable).2 ?_
    refine (hH2 1).ae_eq (ae_of_all _ fun ω => ?_)
    simp only [Function.comp, hZ1, hg]
  have hslice : ∀ k (s : ℝ), Integrable (fun w => h (k + 1) (Fin.cons s w)) (stdPi k) := by
    intro k s
    have hc : LipschitzWith 1 (fun w : Fin k → ℝ => (Fin.cons s w : Fin (k + 1) → ℝ)) := by
      refine LipschitzWith.of_dist_le_mul fun w w' => ?_
      rw [NNReal.coe_one, one_mul]
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using dist_le_pi_dist w w' j
    exact NG10_integrable_lip ((hK (k + 1)).comp hc)
  have hsame : ∀ k, (fun s => ∫ w, h (k + 1) (Fin.cons s w) ∂stdPi k) = g := by
    intro k
    set gk : ℝ → ℝ := fun s => ∫ w, h (k + 1) (Fin.cons s w) ∂stdPi k with hgk
    have hcons : ∀ s s' (w : Fin k → ℝ), dist (Fin.cons s w : Fin (k + 1) → ℝ) (Fin.cons s' w)
        ≤ dist s s' := by
      intro s s' w
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    have hgkc : Continuous gk := by
      refine (LipschitzWith.of_dist_le_mul (K := K (k + 1)) fun s s' => ?_).continuous
      rw [dist_eq_norm, hgk]
      dsimp only
      rw [← integral_sub (hslice k s) (hslice k s')]
      refine (norm_integral_le_of_norm_le_const (C := K (k + 1) * dist s s')
        (ae_of_all _ fun w => ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [← dist_eq_norm]
      exact ((hK (k + 1)).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (hcons s s' w) (K (k + 1)).2)
    -- Fubini for the splitting of the first coordinate
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0).symm
    have hsplit : ∀ f : (Fin (k + 1) → ℝ) → ℝ, Integrable f (stdPi (k + 1)) →
        Integrable (fun s => ∫ w, f (Fin.cons s w) ∂stdPi k) (gaussianReal 0 1) ∧
          ∫ x, f x ∂stdPi (k + 1)
            = ∫ s, ∫ w, f (Fin.cons s w) ∂stdPi k ∂gaussianReal 0 1 := by
      intro f hf
      unfold stdPi at hf ⊢
      have h1 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
      have h2 := mp.integral_comp' f
      have e : (fun p : ℝ × (Fin k → ℝ) => f ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k + 1) => ℝ) 0).symm p)) = fun p => f (Fin.cons p.1 p.2) := by
        funext p
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
      rw [Function.comp_def, e] at h1
      rw [e] at h2
      exact ⟨h1.integral_prod_left, h2.symm.trans (integral_prod _ h1)⟩
    have hfi : Integrable (h (k + 1)) (stdPi (k + 1)) := NG10_integrable_lip (hK (k + 1))
    have hgki : Integrable gk (gaussianReal 0 1) := (hsplit _ hfi).1
    have hae' : gk =ᵐ[gaussianReal 0 1] g := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq gk g hgki (hgL2.integrable one_le_two)
        fun A hA _ => ?_
      rw [← integral_indicator hA, ← integral_indicator hA]
      have hind : Integrable (fun x : Fin (k + 1) → ℝ =>
          A.indicator (fun _ => (1 : ℝ)) (x 0) * h (k + 1) x) (stdPi (k + 1)) := by
        refine hfi.bdd_mul (c := 1) (((measurable_const.indicator hA).comp
          (measurable_pi_apply 0)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
        exact (norm_indicator_le_norm_self _ _).trans (by simp)
      have h1 := (hsplit _ hind).2
      have e1 : (fun s => ∫ w, A.indicator (fun _ => (1 : ℝ)) ((Fin.cons s w : Fin (k + 1) → ℝ) 0)
          * h (k + 1) (Fin.cons s w) ∂stdPi k) = A.indicator gk := by
        funext s
        simp only [Fin.cons_zero, integral_const_mul]
        by_cases hs : s ∈ A
        · simp [hs, hgk]
        · simp [hs]
      rw [e1] at h1
      rw [← h1]
      set w : Ω → ℝ := fun ω => A.indicator (fun _ => (1 : ℝ)) (Wn (a 0) ω) with hw
      have hwm : Measurable w := (measurable_const.indicator hA).comp (hzm 0)
      have hw2 : MemLp w 2 P :=
        MemLp.of_bound hwm.aestronglyMeasurable 1
          (ae_of_all _ fun ω => (norm_indicator_le_norm_self _ _).trans (by simp))
      have hwc : ∀ m : ℕ, ∀ i : Fin m, (i : ℕ) = 0 →
          StronglyMeasurable[MeasurableSpace.comap (noiseCoords Wn a m) inferInstance] w := by
        intro m i hi
        have e : w = (fun x : Fin m → ℝ => A.indicator (fun _ => (1 : ℝ)) (x i))
            ∘ noiseCoords Wn a m := by
          funext ω
          simp only [hw, Function.comp, noiseCoords, hi]
        rw [e]
        exact (((measurable_const.indicator hA).comp (measurable_pi_apply i)).comp
          (comap_measurable _)).stronglyMeasurable
      have o1 := horth (k + 1) w (hwc (k + 1) 0 rfl) hw2
      have o2 := horth 1 w (hwc 1 0 rfl) hw2
      have l1 : ∫ x, A.indicator (fun _ => (1 : ℝ)) (x 0) * h (k + 1) x ∂stdPi (k + 1)
          = ∫ ω, w ω * h (k + 1) (noiseCoords Wn a (k + 1) ω) ∂P := by
        rw [← hZlaw (k + 1)]
        exact integral_map (hZm (k + 1)).aemeasurable (by rw [hZlaw (k + 1)]; exact hind.1)
      have l2 : ∫ s, A.indicator g s ∂gaussianReal 0 1
          = ∫ ω, w ω * h 1 (noiseCoords Wn a 1 ω) ∂P := by
        rw [htr1 _ (hgc.aestronglyMeasurable.indicator hA)]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        by_cases hs : Wn (a 0) ω ∈ A
        · simp [hs, hw, hg, hZ1]
        · simp [hs, hw]
      rw [l1, l2, ← o1, ← o2]
    have := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := ℝ≥0))).isOpenPosMeasure
    exact (hgkc.ae_eq_iff_eq (gaussianReal 0 1) hgc).1 hae'
  have hdef : ∫ s, (deriv g s) ^ 2 ∂gaussianReal 0 1 ≤ variance g (gaussianReal 0 1) := by
    have h1 : ∀ k, (∫ s, (deriv g s) ^ 2 ∂gaussianReal 0 1) - variance g (gaussianReal 0 1)
        ≤ e (k + 1) := by
      intro k
      have h := h6b k (h (k + 1)) (K (k + 1)) (hK (k + 1))
      simp only [hsame k] at h
      have h2 := hgrad (k + 1)
      have h3 := hvar (k + 1)
      linarith
    have h2 := ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2 he) h1
    linarith
  have hgL : LipschitzWith (K 1) g := by
    refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    exact ((hK 1).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_pi_le_iff dist_nonneg).2 fun _ => le_rfl) (K 1).2)
  obtain ⟨α, β, haff⟩ := h6c g (K 1) hgL hdef
  have hβ : β = 0 := by
    have h1 : ∫ s, g s ∂gaussianReal 0 1 = 0 := by
      rw [htr1 g hgc.aestronglyMeasurable, ← hmean 1]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hg, hZ1])
    have hid : Integrable (fun s : ℝ => s) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
    simp only [haff] at h1
    rw [integral_add (hid.const_mul α) (integrable_const β), integral_const_mul,
      integral_id_gaussianReal, integral_const, probReal_univ] at h1
    simpa using h1
  refine ⟨α, fun θ => ?_⟩
  set w : Ω → ℝ := fun ω => Real.exp (θ * Wn (a 0) ω - θ ^ 2 / 2) with hw
  have hwc : Continuous fun s : ℝ => Real.exp (θ * s - θ ^ 2 / 2) := by fun_prop
  have hwm : Measurable w := hwc.measurable.comp (hzm 0)
  have hw2 : MemLp w 2 P := by
    refine (memLp_two_iff_integrable_sq hwm.aestronglyMeasurable).2 ?_
    have h1 : Integrable (fun s : ℝ => Real.exp (θ * s - θ ^ 2 / 2) ^ 2) (gaussianReal 0 1) := by
      have e : (fun s : ℝ => Real.exp (θ * s - θ ^ 2 / 2) ^ 2)
          = fun s => Real.exp (-θ ^ 2) * Real.exp ((2 * θ) * s) := by
        funext s
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [e]
      exact (integrable_exp_mul_gaussianReal _).const_mul _
    rw [← hz0law] at h1
    exact (integrable_map_measure (hwc.pow 2).aestronglyMeasurable (hzm 0).aemeasurable).1 h1
  have hwsm : StronglyMeasurable[MeasurableSpace.comap (noiseCoords Wn a 1) inferInstance] w := by
    have e : w = (fun x : Fin 1 → ℝ => Real.exp (θ * x 0 - θ ^ 2 / 2)) ∘ noiseCoords Wn a 1 := by
      funext ω
      simp only [hw, Function.comp, hZ1]
    rw [e]
    exact ((hwc.measurable.comp (measurable_pi_apply 0)).comp
      (comap_measurable _)).stronglyMeasurable
  have o := horth 1 w hwsm hw2
  calc ∫ ω, U ω * w ω ∂P = ∫ ω, w ω * U ω ∂P := by simp only [mul_comm]
    _ = ∫ ω, w ω * h 1 (noiseCoords Wn a 1 ω) ∂P := o
    _ = ∫ ω, (α * Wn (a 0) ω) * Real.exp (θ * Wn (a 0) ω - θ ^ 2 / 2) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        have e : h 1 (noiseCoords Wn a 1 ω) = α * Wn (a 0) ω := by
          have h1 := haff (Wn (a 0) ω)
          rw [hβ, add_zero] at h1
          rw [hZ1]
          exact h1
        simp only [e, hw]
        ring
    _ = ∫ s, (α * s) * Real.exp (θ * s - θ ^ 2 / 2) ∂gaussianReal 0 1 :=
        (htr1 (fun s => (α * s) * Real.exp (θ * s - θ ^ 2 / 2))
          (Continuous.aestronglyMeasurable (by fun_prop))).symm
    _ = α * θ := NG10_tilt α θ

/-! ### The statement -/

theorem NG10_nonGaussian_holds : NG10_nonGaussian := by
  intro h1 h5 h6b h6c hPC hSB hCL χ hχ Ω _ P _ X F hin Xlim D v W hcon ν hν T hT φ hφ hφ0 hφI
  obtain ⟨Wn, hN⟩ := h1 χ hχ Ω P X F hin Xlim D v W hcon
  obtain ⟨hU2, -, hlim⟩ := hCL χ hχ Ω P X F hin Xlim D v W hcon Wn hN ν hν T hT φ hφ
  set U := limitField ν P F Xlim W T φ with hU
  refine ⟨hU2.aestronglyMeasurable.aemeasurable, fun m0 v0 hlaw => ?_⟩
  obtain ⟨a, ha⟩ := h5
  obtain ⟨hL, ⟨B, e, he, happ⟩, -⟩ := hPC Ω P Wn hN.white ν hν T hT φ hφ hφ0 a ha
  have hlim' : Tendsto (fun N => eLpNorm (fun ω => testedCommon ν T N Wn φ ω - U ω) 2 P)
      atTop (𝓝 0) := hlim
  obtain ⟨lam, hlam⟩ := NG10_core h6b h6c (L := fun N => testedCommon ν T N Wn φ) hN.white ha
    hU2 hL hlim' he happ hlaw
  have ha2 : ∫ x, a 0 x ^ 2 = 1 := by
    have h := ha.orth 0 0
    rw [ite_eq_left rfl] at h
    simpa only [sq] using h
  obtain ⟨⟨C, c, hc, hpos⟩, hneg⟩ :=
    hSB Ω P Wn hN.white ν hν T hT φ hφ hφ0 hφI (a 0) (ha.test 0) ha.nonneg ha2
  have ha0 : MemLp (a 0) 2 volume :=
    (ha.test 0).1.continuous.memLp_of_hasCompactSupport (ha.test 0).2.1
  have hz := hN.white.measurable _ ha0
  have hz0law : P.map (Wn (a 0)) = gaussianReal 0 1 := by
    have h2 := congrArg (Measure.map (fun x : Fin 1 → ℝ => x 0)) (NG10_law hN.white ha 1)
    have hZ1m : Measurable (noiseCoords Wn a 1) :=
      measurable_pi_iff.2 fun i : Fin 1 => hN.white.measurable _
        ((ha.test i).1.continuous.memLp_of_hasCompactSupport (ha.test i).2.1)
    rw [Measure.map_map (measurable_pi_apply 0) hZ1m] at h2
    refine h2.trans ?_
    unfold stdPi
    exact (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).map_eq
  -- the shifted means converge to `lam * θ`
  have hE : ∀ θ : ℝ, Tendsto (fun N => ∫ ω, testedCommon ν T N Wn φ ω
      * Real.exp (θ * Wn (a 0) ω - θ ^ 2 / 2) ∂P) atTop (𝓝 (lam * θ)) := by
    intro θ
    have hwc : Continuous fun s : ℝ => Real.exp (θ * s - θ ^ 2 / 2) := by fun_prop
    have hw2 : MemLp (fun ω => Real.exp (θ * Wn (a 0) ω - θ ^ 2 / 2)) 2 P := by
      refine (memLp_two_iff_integrable_sq
        (hwc.measurable.comp hz).aestronglyMeasurable).2 ?_
      have h2 : Integrable (fun s : ℝ => Real.exp (θ * s - θ ^ 2 / 2) ^ 2)
          (gaussianReal 0 1) := by
        have e' : (fun s : ℝ => Real.exp (θ * s - θ ^ 2 / 2) ^ 2)
            = fun s => Real.exp (-θ ^ 2) * Real.exp ((2 * θ) * s) := by
          funext s
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [e']
        exact (integrable_exp_mul_gaussianReal _).const_mul _
      rw [← hz0law] at h2
      exact (integrable_map_measure (hwc.pow 2).aestronglyMeasurable hz.aemeasurable).1 h2
    have h := NG10_tendsto_mul (f := fun N => testedCommon ν T N Wn φ) (g := U) (l := atTop)
      ((eventually_ge_atTop 1).mono fun N hN => (hL N hN).1) hU2 hw2 hlim'
    rwa [hlam θ] at h
  -- the slope is positive
  have hlc : c ≤ lam := by
    by_contra hcon'
    rw [not_le] at hcon'
    have hd : 0 < c - lam := sub_pos.2 hcon'
    set θ : ℝ := (|C| + 1) / (c - lam) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by positivity) hd.le
    have h2 := ge_of_tendsto (hE θ) (hpos θ hθ0)
    have h3 : (c - lam) * θ = |C| + 1 := by
      rw [hθ]
      field_simp
    have h4 := le_abs_self C
    linarith
  -- and at most `ν ε M ∫ φ` for every small `ε`
  obtain ⟨M, hM⟩ := (ha.test 0).2.1.exists_bound_of_continuous (ha.test 0).1.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have haM : ∀ x, a 0 x ≤ M := fun x => (le_abs_self _).trans (hM x)
  set I : ℝ := ∫ x, φ x with hI
  set Q : ℝ := ν * M * I with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg hν.le hM0) hφI.le
  set ε : ℝ := min (T / 2) (c / (2 * (Q + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (div_pos hc (by positivity))
  have hεT : ε < T := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨C', hC'⟩ := hneg M haM ε hε0 hεT
  have hεQ : ε * Q ≤ c / 2 := by
    have h2 : ε * (2 * (Q + 1)) ≤ c :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  set t : ℝ := (|C'| + 1) / (c / 2) with ht
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (by linarith)
  have h2 := ge_of_tendsto (hE (-t)) (hC' (-t) (by linarith))
  rw [abs_neg, abs_of_nonneg ht0] at h2
  have e1 : t * ν * ε * M * I = t * (ε * Q) := by
    rw [hQ]; ring
  rw [e1] at h2
  have h3 : t * (ε * Q) ≤ t * (c / 2) := mul_le_mul_of_nonneg_left hεQ ht0
  have h4 : t * (c / 2) = |C'| + 1 := by
    rw [ht]
    have : c ≠ 0 := hc.ne'
    field_simp
  have h5 : t * c ≤ t * lam := mul_le_mul_of_nonneg_left hlc ht0
  have h6 := le_abs_self C'
  linarith

end D4

#print axioms D4.NG10_nonGaussian_holds
