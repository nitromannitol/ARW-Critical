/-
NG07 (l.1621-1637): the tested odometer `L_N` of the white noise is uniformly close to
convex Lipschitz functions of finitely many coordinates, hence precompact in `L²(P)`.
-/
import D4.Stage2.NonGauss
import Sandpile.Support.ContCell
import Sandpile.Support.TightD4Covariance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

/-- The indicator of the cell `Q_{N,y}`. -/
private noncomputable abbrev NG07_precompact_cell (N : ℝ) (y : Z4) : E4 → ℝ :=
  (cellSet N y).indicator 1

private lemma NG07_precompact_cell_memLp (N : ℝ) (hN : 0 < N) (y : Z4) :
    MemLp (NG07_precompact_cell N y) 2 volume := by
  refine memLp_indicator_const 2 (Sandpile.Support.measurableSet_cell 4 N y) (1 : ℝ)
    (Or.inr ?_)
  rw [Sandpile.Support.volume_cell 4 hN y]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private lemma NG07_precompact_sum_cell (N : ℝ) (Q : Finset Z4) (g : Z4 → ℝ) (z : E4) :
    ∑ y ∈ Q, g y * NG07_precompact_cell N y z =
      if (fun i => ⌊N * z i⌋) ∈ Q then g (fun i => ⌊N * z i⌋) else 0 := by
  have h : ∀ y, g y * NG07_precompact_cell N y z =
      if (fun i => ⌊N * z i⌋) = y then g y else 0 := by
    intro y
    have e : z ∈ cellSet N y ↔ (fun i => ⌊N * z i⌋) = y := funext_iff.symm
    by_cases hz : (fun i => ⌊N * z i⌋) = y
    · rw [ite_eq_left hz, NG07_precompact_cell, Set.indicator_of_mem (e.2 hz), Pi.one_apply,
        mul_one]
    · rw [ite_eq_right hz, NG07_precompact_cell, Set.indicator_of_notMem (mt e.1 hz), mul_zero]
  simp only [h]
  exact Finset.sum_ite_eq Q _ g

private lemma NG07_precompact_embed (N : ℝ) (Q : Finset Z4) (g : Z4 → ℝ)
    (hg : ∀ y ∉ Q, g y = 0) (z : E4) :
    embed N g z = ∑ y ∈ Q, g y * NG07_precompact_cell N y z := by
  rw [NG07_precompact_sum_cell]
  split_ifs with h
  · rfl
  · exact hg _ h

private lemma NG07_precompact_sq (N : ℝ) (hN : 0 < N) (Q : Finset Z4) (g : Z4 → ℝ) :
    ∫ z, (∑ y ∈ Q, g y * NG07_precompact_cell N y z) ^ 2 =
      (∑ y ∈ Q, g y ^ 2) * N⁻¹ ^ 4 := by
  have h : ∀ z, (∑ y ∈ Q, g y * NG07_precompact_cell N y z) ^ 2 =
      ∑ y ∈ Q, g y ^ 2 * NG07_precompact_cell N y z := by
    intro z
    rw [NG07_precompact_sum_cell, NG07_precompact_sum_cell N Q (fun y => g y ^ 2)]
    split_ifs <;> simp
  have hi : ∀ y, Integrable (NG07_precompact_cell N y) := by
    intro y
    refine (integrable_indicator_iff (Sandpile.Support.measurableSet_cell 4 N y)).2 ?_
    refine integrableOn_const ?_
    rw [Sandpile.Support.volume_cell 4 hN y]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hv : ∀ y, ∫ z, NG07_precompact_cell N y z = N⁻¹ ^ 4 := by
    intro y
    have e : volume (cellSet N y) = ENNReal.ofReal N⁻¹ ^ 4 :=
      Sandpile.Support.volume_cell 4 hN y
    have m : MeasurableSet (cellSet N y) := Sandpile.Support.measurableSet_cell 4 N y
    rw [NG07_precompact_cell, integral_indicator_one m, measureReal_def, e,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.2 hN.le)]
  simp only [h]
  rw [integral_finsetSum _ fun y _ => (hi y).const_mul _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by rw [integral_const_mul, hv]

private lemma NG07_precompact_energy (N : ℝ) (hN : 0 < N) (Q : Finset Z4) (g : Z4 → ℝ)
    (hg : ∀ y ∉ Q, g y = 0) :
    ∫ z, (N ^ 2 * embed N g z) ^ 2 = ∑ y ∈ Q, g y ^ 2 := by
  have h : ∀ z, (N ^ 2 * embed N g z) ^ 2 =
      N ^ 4 * (∑ y ∈ Q, g y * NG07_precompact_cell N y z) ^ 2 := by
    intro z
    rw [NG07_precompact_embed N Q g hg]
    ring
  simp only [h]
  rw [integral_const_mul, NG07_precompact_sq N hN]
  field_simp

private lemma NG07_precompact_l2 (N C c : ℝ) (hN : 0 < N) (hC : 0 ≤ C) (g : Z4 → ℝ)
    (hg : GradientClass N C c g) (Q : Finset Z4) : ∑ y ∈ Q, g y ^ 2 ≤ C ^ 2 := by
  calc ∑ y ∈ Q, g y ^ 2 ≤ ∑ y ∈ Q, C / N ^ 2 * g y :=
        Finset.sum_le_sum fun y _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hg.le y) (hg.nonneg y)
    _ = C / N ^ 2 * ∑ y ∈ Q, g y := by rw [Finset.mul_sum]
    _ ≤ C / N ^ 2 * (C * N ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((hg.summable.sum_le_tsum Q fun y _ => hg.nonneg y).trans hg.mass) (by positivity)
    _ = C ^ 2 := by field_simp

/-- The tail of the gradient outside the first `m` basis functions. -/
private noncomputable def NG07_precompact_q (a : ℕ → E4 → ℝ) (N : ℝ) (g : Z4 → ℝ)
    (m : ℕ) : ℝ :=
  (∫ z : E4, (N ^ 2 * embed N g z) ^ 2) -
    ∑ i ∈ Finset.range m, (∫ z : E4, N ^ 2 * embed N g z * a i z) ^ 2

private def NG07_precompact_set (a : ℕ → E4 → ℝ) (C c : ℝ) (m : ℕ) : Set ℝ :=
  insert 0 {t | ∃ N : ℝ, 1 ≤ N ∧ ∃ g : Z4 → ℝ, GradientClass N C c g ∧
    (∃ Q : Finset Z4, ∀ y ∉ Q, g y = 0) ∧ t = NG07_precompact_q a N g m}

private lemma NG07_precompact_bdd (a : ℕ → E4 → ℝ) (C c : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    BddAbove (NG07_precompact_set a C c m) := by
  refine ⟨C ^ 2, ?_⟩
  rintro t (rfl | ⟨N, hN, g, hg, ⟨Q, hQ⟩, rfl⟩)
  · positivity
  unfold NG07_precompact_q
  rw [NG07_precompact_energy N (by linarith) Q g hQ]
  have h1 := NG07_precompact_l2 N C c (by linarith) hC g hg Q
  have h2 : 0 ≤ ∑ i ∈ Finset.range m, (∫ z : E4, N ^ 2 * embed N g z * a i z) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private lemma NG07_precompact_vanish (a : ℕ → E4 → ℝ) (ha : IsTailBasis a) (C c : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) :
    Tendsto (fun m => sSup (NG07_precompact_set a C c m)) atTop (𝓝 0) := by
  have h0 : ∀ m, 0 ≤ sSup (NG07_precompact_set a C c m) := fun m =>
    le_csSup (NG07_precompact_bdd a C c hC m) (Set.mem_insert _ _)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m0, hm0⟩ := ha.tail C c hc (ε / 2) (half_pos hε)
  refine ⟨m0, fun m hm => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (h0 m)]
  refine lt_of_le_of_lt (csSup_le ⟨0, Set.mem_insert _ _⟩ ?_) (half_lt_self hε)
  rintro t (rfl | ⟨N, hN, g, hg, -, rfl⟩)
  · exact (half_pos hε).le
  refine le_trans (sub_le_sub_left ?_ _) (hm0 N hN g hg)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
    fun _ _ _ => sq_nonneg _

/-! ### The Gaussian frame -/

private lemma NG07_precompact_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u w : Lp ℝ 2 μ) (f g : α → ℝ) (hu : f =ᵐ[μ] u) (hw : g =ᵐ[μ] w) :
    ⟪u, w⟫ = ∫ z, f z * g z ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hw] with z h1 h2
  rw [← h1, ← h2]
  simp [mul_comm]

/-- An orthonormal family beginning with `A` whose span contains `S`. -/
private lemma NG07_precompact_onb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (m : ℕ) (A : Fin m → H) (hA : Orthonormal ℝ A) (S : Set H) (hS : S.Finite) :
    ∃ k : ℕ, ∃ b : Fin (m + k) → H, Orthonormal ℝ b ∧ (∀ i, b (Fin.castAdd k i) = A i) ∧
      ∀ G ∈ Submodule.span ℝ S, ∑ r, ⟪b r, G⟫ ^ 2 = ⟪G, G⟫ := by
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ H, V = Submodule.span ℝ (S ∪ Set.range A) := ⟨_, rfl⟩
  have : FiniteDimensional ℝ V := by
    rw [hV]
    exact FiniteDimensional.span_of_finite ℝ (hS.union (Set.finite_range A))
  have hAV : ∀ i, A i ∈ V := fun i => by
    rw [hV]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  obtain ⟨A', hA'⟩ : ∃ A' : Fin m → V, ∀ i, (A' i : H) = A i :=
    ⟨fun i => ⟨A i, hAV i⟩, fun _ => rfl⟩
  have hAo : Orthonormal ℝ A' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Submodule.coe_inner, hA', hA']
    exact orthonormal_iff_ite.1 hA i j
  have hm : m ≤ Module.finrank ℝ V := by
    simpa using hAo.linearIndependent.fintype_card_le_finrank
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨v, hv⟩ : ∃ v : Fin (m + k) → V,
      ∀ (r : Fin (m + k)) (h : r.1 < m), v r = A' ⟨r.1, h⟩ :=
    ⟨fun r => if h : r.1 < m then A' ⟨r.1, h⟩ else 0, fun r h => dite_eq_left h⟩
  have hvo : Orthonormal ℝ (Set.domRestrict {r : Fin (m + k) | r.1 < m} v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨r, hr⟩ ⟨t, ht⟩
    have hr' : r.1 < m := hr
    have ht' : t.1 < m := ht
    simp only [Set.domRestrict_apply, hv r hr', hv t ht', orthonormal_iff_ite.1 hAo,
      Fin.mk.injEq, Subtype.mk.injEq, Fin.val_inj]
  obtain ⟨b, hb⟩ := hvo.exists_orthonormalBasis_extension_of_card_eq
    (by rw [hk, Fintype.card_fin])
  refine ⟨k, fun r => (b r : H), ?_, fun i => ?_, fun G hG => ?_⟩
  · rw [orthonormal_iff_ite]
    intro r t
    rw [← Submodule.coe_inner]
    exact orthonormal_iff_ite.1 b.orthonormal r t
  · have h : (Fin.castAdd k i).1 < m := i.2
    show (b (Fin.castAdd k i) : H) = A i
    rw [hb _ h, hv _ h, hA']
    rfl
  have hGV : G ∈ V := by
    rw [hV]
    exact Submodule.span_mono Set.subset_union_left hG
  obtain ⟨G', hG'⟩ : ∃ G' : V, (G' : H) = G := ⟨⟨G, hGV⟩, rfl⟩
  have h := b.sum_sq_inner_right G'
  rw [← real_inner_self_eq_norm_sq] at h
  simp only [Submodule.coe_inner, hG'] at h
  exact h

/-- An orthonormal family of `L²`, beginning with `a_0, …, a_{m-1}`, whose span contains
the cell functions of the sites of `Q`. -/
private lemma NG07_precompact_frame (a : ℕ → E4 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (orth : ∀ i k, ∫ x, a i x * a k x = if i = k then (1 : ℝ) else 0)
    (m : ℕ) (N : ℝ) (hN : 0 < N) (Q : Finset Z4) :
    ∃ k : ℕ, ∃ F : Fin (m + k) → E4 → ℝ, (∀ r, MemLp (F r) 2 volume) ∧
      (∀ r s, ∫ z, F r z * F s z = if r = s then (1 : ℝ) else 0) ∧
      (∀ i : Fin m, F (Fin.castAdd k i) = a i) ∧
      ∀ g : Z4 → ℝ, ∑ r, (∫ z, (∑ y ∈ Q, g y * NG07_precompact_cell N y z) * F r z) ^ 2 =
        ∫ z, (∑ y ∈ Q, g y * NG07_precompact_cell N y z) ^ 2 := by
  have hc := NG07_precompact_cell_memLp N hN
  obtain ⟨cl, hcl⟩ : ∃ cl : Z4 → Lp ℝ 2 (volume : Measure E4),
      ∀ y, NG07_precompact_cell N y =ᵐ[volume] ⇑(cl y) :=
    ⟨fun y => (hc y).toLp _, fun y => (hc y).coeFn_toLp.symm⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin m → Lp ℝ 2 (volume : Measure E4),
      ∀ i : Fin m, a i =ᵐ[volume] ⇑(A i) :=
    ⟨fun i => (ha i).toLp _, fun i => (ha i).coeFn_toLp.symm⟩
  have hAo : Orthonormal ℝ A := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [NG07_precompact_inner _ _ _ _ (hA i) (hA j), orth]
    simp only [Fin.val_inj]
  obtain ⟨k, b, hbo, hbA, hbG⟩ :=
    NG07_precompact_onb m A hAo (cl '' (Q : Set Z4)) (Q.finite_toSet.image cl)
  obtain ⟨F, hF1, hF2⟩ : ∃ F : Fin (m + k) → E4 → ℝ,
      (∀ i : Fin m, F (Fin.castAdd k i) = a i) ∧ ∀ r, F r =ᵐ[volume] ⇑(b r) := by
    refine ⟨fun r => if h : r.1 < m then a r.1 else ⇑(b r), fun i => ?_, fun r => ?_⟩
    · have h : (Fin.castAdd k i).1 < m := i.2
      beta_reduce
      rw [dite_eq_left h]
      rfl
    · by_cases h : r.1 < m
      · have e : r = Fin.castAdd k ⟨r.1, h⟩ := Fin.ext rfl
        have e' : b r = A ⟨r.1, h⟩ := (congrArg b e).trans (hbA _)
        beta_reduce
        rw [dite_eq_left h, e']
        exact hA ⟨r.1, h⟩
      · beta_reduce
        rw [dite_eq_right h]
  refine ⟨k, F, fun r => (memLp_congr_ae (hF2 r)).2 (Lp.memLp _), fun r s => ?_, hF1,
    fun g => ?_⟩
  · rw [← NG07_precompact_inner _ _ _ _ (hF2 r) (hF2 s)]
    exact orthonormal_iff_ite.1 hbo r s
  have hGf : ∀ t : Finset Z4, (fun z => ∑ y ∈ t, g y * NG07_precompact_cell N y z)
      =ᵐ[volume] ⇑(∑ y ∈ t, g y • cl y) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ 2 (volume : Measure E4)).symm
    | insert y t hy ih =>
      simp only [Finset.sum_insert hy]
      filter_upwards [Lp.coeFn_add (g y • cl y) (∑ y ∈ t, g y • cl y),
        Lp.coeFn_smul (g y) (cl y), hcl y, ih] with z h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, ← h3, ← h4]
  have h := hbG (∑ y ∈ Q, g y • cl y) (Submodule.sum_mem _ fun y hy =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩))
  have e1 : ∀ r, ⟪b r, ∑ y ∈ Q, g y • cl y⟫ =
      ∫ z, (∑ y ∈ Q, g y * NG07_precompact_cell N y z) * F r z := by
    intro r
    rw [real_inner_comm]
    exact NG07_precompact_inner _ _ _ _ (hGf Q) (hF2 r)
  rw [NG07_precompact_inner _ _ _ _ (hGf Q) (hGf Q)] at h
  simp only [e1] at h
  simpa only [sq] using h

section Noise

variable {P : Measure Ω} [IsProbabilityMeasure P] {Wn : (E4 → ℝ) → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma NG07_precompact_memW (hW : IsWhiteNoise P Wn) (f : E4 → ℝ)
    (hf : MemLp f 2 volume) : MemLp (Wn f) 2 P :=
  (hW.gaussian.hasGaussianLaw_eval ⟨f, hf⟩).memLp_two

private lemma NG07_precompact_gauss (hW : IsWhiteNoise P Wn) {n : ℕ} (F : Fin n → E4 → ℝ)
    (hF : ∀ r, MemLp (F r) 2 volume)
    (orth : ∀ r s, ∫ z, F r z * F s z = if r = s then (1 : ℝ) else 0) :
    P.map (fun ω r => Wn (F r) ω) = stdPi n := by
  have hWm : ∀ r, Measurable (Wn (F r)) := fun r => hW.measurable _ (hF r)
  have hG : IsGaussianProcess (fun (p : (_ : Fin n) × Unit) ω => Wn (F p.1) ω) P :=
    hW.gaussian.comp_right fun p : (_ : Fin n) × Unit =>
      (⟨F p.1, hF p.1⟩ : {g : E4 → ℝ // MemLp g 2 volume})
  have hcov : ∀ r s, cov[Wn (F r), Wn (F s); P] = ∫ z, F r z * F s z := by
    intro r s
    rw [← hW.covariance _ _ (hF r) (hF s), covariance, hW.centred _ (hF r),
      hW.centred _ (hF s)]
    simp only [sub_zero]
  have hI : iIndepFun (fun r ω (_ : Unit) => Wn (F r) ω) P :=
    IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun r (_ : Unit) ω => Wn (F r) ω) hG
      (fun r _ => (hWm r).aemeasurable)
      fun r s hrs _ _ => by rw [hcov, orth, ite_eq_right hrs]
  have hZ : iIndepFun (fun r ω => Wn (F r) ω) P :=
    hI.comp (fun _ g => g ()) fun _ => by fun_prop
  have hlaw : ∀ r, P.map (Wn (F r)) = gaussianReal 0 1 := by
    intro r
    have hg : HasGaussianLaw (Wn (F r)) P := hG.hasGaussianLaw_eval ⟨r, ()⟩
    have hvar : Var[Wn (F r); P] = 1 := by
      rw [← covariance_self (hWm r).aemeasurable, hcov, orth, ite_eq_left rfl]
    rw [hg.map_eq_gaussianReal, hW.centred _ (hF r), hvar, Real.toNNReal_one]
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun r => (hWm r).aemeasurable).1 hZ]
  unfold stdPi
  exact congrArg Measure.pi (funext hlaw)

omit [IsProbabilityMeasure P] in
/-- A function in the span of an orthonormal family has the noise it should. -/
private lemma NG07_precompact_expand (hW : IsWhiteNoise P Wn) {n : ℕ} (F : Fin n → E4 → ℝ)
    (hF : ∀ r, MemLp (F r) 2 volume)
    (orth : ∀ r s, ∫ z, F r z * F s z = if r = s then (1 : ℝ) else 0)
    (f : E4 → ℝ) (hf : MemLp f 2 volume)
    (hp : ∑ r, (∫ z, f z * F r z) ^ 2 = ∫ z, f z ^ 2) :
    Wn f =ᵐ[P] fun ω => ∑ r, (∫ z, f z * F r z) * Wn (F r) ω := by
  set c : Fin n → ℝ := fun r => ∫ z, f z * F r z with hc
  have hf2 := NG07_precompact_memW hW f hf
  have hF2 := fun r => NG07_precompact_memW hW (F r) (hF r)
  have hS : MemLp (fun ω => ∑ r, c r * Wn (F r) ω) 2 P :=
    memLp_finsetSum _ fun r _ => (hF2 r).const_mul _
  have hD := hf2.sub hS
  have hsq : ∀ ω, (Wn f ω - ∑ r, c r * Wn (F r) ω) ^ 2 =
      Wn f ω * Wn f ω - 2 * ∑ r, c r * (Wn f ω * Wn (F r) ω) +
        ∑ r, ∑ s, c r * c s * (Wn (F r) ω * Wn (F s) ω) := by
    intro ω
    have e1 : ∑ r, c r * (Wn f ω * Wn (F r) ω) = Wn f ω * ∑ r, c r * Wn (F r) ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have e2 : ∑ r, ∑ s, c r * c s * (Wn (F r) ω * Wn (F s) ω) =
        (∑ r, c r * Wn (F r) ω) * ∑ r, c r * Wn (F r) ω := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rw [e1, e2]
    ring
  have i1 : Integrable (fun ω => Wn f ω * Wn f ω) P := hf2.integrable_mul hf2
  have i2 : ∀ r, Integrable (fun ω => c r * (Wn f ω * Wn (F r) ω)) P := fun r =>
    (show Integrable (fun ω => Wn f ω * Wn (F r) ω) P from
      hf2.integrable_mul (hF2 r)).const_mul _
  have i3 : ∀ r s, Integrable (fun ω => c r * c s * (Wn (F r) ω * Wn (F s) ω)) P :=
    fun r s => (show Integrable (fun ω => Wn (F r) ω * Wn (F s) ω) P from
      (hF2 r).integrable_mul (hF2 s)).const_mul _
  have i2' := (integrable_finsetSum Finset.univ fun r _ => i2 r).const_mul 2
  have i3' := integrable_finsetSum Finset.univ fun r _ =>
    integrable_finsetSum Finset.univ fun s _ => i3 r s
  have h0 : ∫ ω, (Wn f ω - ∑ r, c r * Wn (F r) ω) ^ 2 ∂P = 0 := by
    simp only [hsq]
    have e1 : ∫ ω, Wn f ω * Wn f ω ∂P = ∫ z, f z ^ 2 := by
      rw [hW.covariance _ _ hf hf]
      simp only [sq]
    have e2 : ∫ ω, ∑ r, c r * (Wn f ω * Wn (F r) ω) ∂P = ∑ r, c r ^ 2 := by
      rw [integral_finsetSum _ fun r _ => i2 r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_const_mul, hW.covariance _ _ hf (hF r), sq]
    have e3 : ∫ ω, ∑ r, ∑ s, c r * c s * (Wn (F r) ω * Wn (F s) ω) ∂P = ∑ r, c r ^ 2 := by
      rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => i3 r s]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [integral_finsetSum _ fun s _ => i3 r s]
      have e : ∀ s, ∫ ω, c r * c s * (Wn (F r) ω * Wn (F s) ω) ∂P =
          if r = s then c r * c s else 0 := by
        intro s
        rw [integral_const_mul, hW.covariance _ _ (hF r) (hF s), orth, mul_ite, mul_one,
          mul_zero]
      simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
    have i12 : Integrable (fun ω => Wn f ω * Wn f ω -
        2 * ∑ r, c r * (Wn f ω * Wn (F r) ω)) P := i1.sub i2'
    rw [integral_add i12 i3', integral_sub i1 i2', integral_const_mul, e1, e2, e3, ← hp]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hD.integrable_sq).1 h0
  filter_upwards [hz] with ω hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

/-- The finite Gaussian model of `L_N`: a convex Lipschitz function of `m + k` standard
Gaussians, the first `m` of them being `𝒲(a_i)`, with small derivatives in the others. -/
private lemma NG07_precompact_model (hW : IsWhiteNoise P Wn) (ν T N C c : ℝ) (hν : 0 < ν)
    (hN : 1 ≤ N) (hC : 0 < C) (φ : E4 → ℝ) (hφ : IsTestFn Set.univ φ)
    (a : ℕ → E4 → ℝ) (ha : ∀ i, MemLp (a i) 2 volume)
    (orth : ∀ i k, ∫ x, a i x * a k x = if i = k then (1 : ℝ) else 0) (m : ℕ)
    (Lf : (Z4 → ℝ) → ℝ)
    (hLf : ∀ ζ, Lf ζ = latticePairing N
      (Sandpile.odometer (fun z => 1 + 8 * ζ z) ⌊T * N ^ 2⌋₊) φ)
    (Q : Finset Z4) (hloc : ∀ ζ ζ' : Z4 → ℝ, (∀ y ∈ Q, ζ y = ζ' y) → Lf ζ = Lf ζ')
    (hgrad : ∀ ζ : Z4 → ℝ, ∃ g : Z4 → ℝ, GradientClass N C c g ∧ (∀ y ∉ Q, g y = 0) ∧
      ∀ ζ', Lf ζ + ∑ y ∈ Q, g y * (ζ' y - ζ y) ≤ Lf ζ') :
    ∃ k : ℕ, ∃ (f : (Fin (m + k) → ℝ) → ℝ) (X : Ω → Fin (m + k) → ℝ),
      Measurable X ∧ P.map X = stdPi (m + k) ∧
      (testedCommon ν T N Wn φ =ᵐ[P] fun ω => f (X ω)) ∧
      (∀ ω (i : Fin m), X ω (Fin.castAdd k i) = Wn (a i) ω) ∧
      (∀ x x', |f x - f x'| ≤ ν * C * Real.sqrt (∑ r, (x r - x' r) ^ 2)) ∧
      ConvexOn ℝ Set.univ f ∧
      ∀ x, ∑ i : Fin k, (fderiv ℝ f x (Pi.single (Fin.natAdd m i) 1)) ^ 2 ≤
        ν ^ 2 * sSup (NG07_precompact_set a C c m) := by
  have hN0 : 0 < N := by linarith
  obtain ⟨k, F, hF, hFo, hFa, hpars⟩ := NG07_precompact_frame a ha orth m N hN0 Q
  set I : ℝ := ∫ z, φ z with hI
  set μ : ℝ := Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊ with hμ
  set X : Ω → Fin (m + k) → ℝ := fun ω r => Wn (F r) ω with hX
  set M : Z4 → Fin (m + k) → ℝ := fun y r => ∫ z, NG07_precompact_cell N y z * F r z with hM
  set ζf : (Fin (m + k) → ℝ) → Z4 → ℝ := fun x y => ν * N ^ 2 * ∑ r, M y r * x r with hζf
  set f : (Fin (m + k) → ℝ) → ℝ := fun x => Lf (ζf x) - μ * I with hf
  have hXm : Measurable X := Measurable.of_eval fun r => hW.measurable _ (hF r)
  obtain ⟨-, -, -, -, -, -, hint⟩ := Sandpile.Support.exists_bound_of_isTestFn hφ
  have hcentre : ∀ ζ : Z4 → ℝ,
      latticePairing N (centredOdometer ν ⌊T * N ^ 2⌋₊ (fun z => 1 + 8 * ζ z)) φ =
        Lf ζ - μ * I := by
    intro ζ
    obtain ⟨_, L, _, _, _, hs, _⟩ := Sandpile.Support.exists_bound_of_isTestFn hφ
    set S : Finset Z4 := Sandpile.boxFinset (0 : Z4) (⌈|N| * L⌉₊ + 1) with hS
    have hmem : ∀ z : E4, φ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ S := fun z hz =>
      Sandpile.Support.floor_mem_boxFinset N z (hs z hz)
    have hp : ∀ u : Z4 → ℝ, latticePairing N u φ =
        ∑ x ∈ S, u x * Sandpile.Support.cellMass N φ x := fun u =>
      Sandpile.Support.latticePairing_eq_sum N u φ hint S hmem
    have h1 : I = ∑ x ∈ S, Sandpile.Support.cellMass N φ x := by
      have h := hp fun _ => 1
      simp only [one_mul] at h
      rw [← h, hI]
      unfold latticePairing embed
      simp only [one_mul]
    rw [hLf, hp, hp, h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold centredOdometer
    rw [← hμ]
    ring
  have hrep : ∀ᵐ ω ∂P, ∀ y ∈ Q, commonNoise ν N Wn ω y = ζf (X ω) y := by
    rw [Filter.eventually_all_finset]
    intro y hy
    have hsum : ∀ z, ∑ y' ∈ Q, (Pi.single y 1 : Z4 → ℝ) y' * NG07_precompact_cell N y' z =
        NG07_precompact_cell N y z := by
      intro z
      rw [Finset.sum_eq_single y]
      · rw [Pi.single_eq_same, one_mul]
      · intro b _ hb
        rw [Pi.single_eq_of_ne hb, zero_mul]
      · exact fun h => absurd hy h
    have hp := hpars (Pi.single y 1)
    simp only [hsum] at hp
    filter_upwards [NG07_precompact_expand hW F hF hFo _
      (NG07_precompact_cell_memLp N hN0 y) hp] with ω hω
    show ν * N ^ 2 * Wn (NG07_precompact_cell N y) ω = _
    rw [hω]
  have hfae : testedCommon ν T N Wn φ =ᵐ[P] fun ω => f (X ω) := by
    filter_upwards [hrep] with ω hω
    show latticePairing N (centredOdometer ν ⌊T * N ^ 2⌋₊
      (fun z => 1 + 8 * commonNoise ν N Wn ω z)) φ = _
    rw [hcentre, hloc _ _ hω]
  choose g hgc hg0 hgs using fun x => hgrad (ζf x)
  set D : (Fin (m + k) → ℝ) → Fin (m + k) → ℝ := fun x r =>
    ν * ∫ z, N ^ 2 * embed N (g x) z * F r z with hD
  have hDM : ∀ x r, D x r = ν * N ^ 2 * ∑ y ∈ Q, g x y * M y r := by
    intro x r
    have hi : ∀ y, Integrable (fun z => g x y * (NG07_precompact_cell N y z * F r z)) :=
      fun y => (show Integrable (fun z => NG07_precompact_cell N y z * F r z) from
        (NG07_precompact_cell_memLp N hN0 y).integrable_mul (hF r)).const_mul _
    have e : ∀ z, N ^ 2 * embed N (g x) z * F r z =
        N ^ 2 * ∑ y ∈ Q, g x y * (NG07_precompact_cell N y z * F r z) := by
      intro z
      rw [NG07_precompact_embed N Q (g x) (hg0 x), mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)
    simp only [hD, e]
    rw [integral_const_mul, integral_finsetSum _ fun y _ => hi y, ← mul_assoc]
    exact congrArg _ (Finset.sum_congr rfl fun y _ => integral_const_mul _ _)
  have hsub : ∀ x x', f x + ∑ r, D x r * (x' r - x r) ≤ f x' := by
    intro x x'
    have e : ∑ y ∈ Q, g x y * (ζf x' y - ζf x y) = ∑ r, D x r * (x' r - x r) := by
      simp only [hDM, hζf, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
    have h := hgs x (ζf x')
    rw [e] at h
    simp only [hf]
    linarith
  have hE : ∀ x, ∑ r, D x r ^ 2 = ν ^ 2 * ∫ z, (N ^ 2 * embed N (g x) z) ^ 2 := by
    intro x
    have h := hpars (g x)
    simp only [← NG07_precompact_embed N Q (g x) (hg0 x)] at h
    have e1 : ∀ r, D x r ^ 2 = ν ^ 2 * N ^ 4 * (∫ z, embed N (g x) z * F r z) ^ 2 := by
      intro r
      have e : ∀ z, N ^ 2 * embed N (g x) z * F r z = N ^ 2 * (embed N (g x) z * F r z) :=
        fun z => mul_assoc _ _ _
      simp only [hD, e]
      rw [integral_const_mul]
      ring
    have e2 : ∀ z, (N ^ 2 * embed N (g x) z) ^ 2 = N ^ 4 * embed N (g x) z ^ 2 :=
      fun z => by ring
    simp only [e1, e2]
    rw [← Finset.mul_sum, h, integral_const_mul]
    ring
  have hB : ∀ x, ∑ r, D x r ^ 2 ≤ (ν * C) ^ 2 := by
    intro x
    rw [hE, NG07_precompact_energy N hN0 Q (g x) (hg0 x), mul_pow]
    exact mul_le_mul_of_nonneg_left
      (NG07_precompact_l2 N C c hN0 hC.le (g x) (hgc x) Q) (sq_nonneg _)
  have hνC : 0 ≤ ν * C := by positivity
  have hlip1 : ∀ x x', f x - f x' ≤ ν * C * Real.sqrt (∑ r, (x r - x' r) ^ 2) := by
    intro x x'
    have h1 : f x - f x' ≤ ∑ r, D x r * (x r - x' r) := by
      have h := hsub x x'
      have e : ∑ r, D x r * (x' r - x r) = -∑ r, D x r * (x r - x' r) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      linarith
    refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_left hνC).2 (hB x)
  have hlip : ∀ x x', |f x - f x'| ≤ ν * C * Real.sqrt (∑ r, (x r - x' r) ^ 2) := by
    intro x x'
    refine abs_sub_le_iff.2 ⟨hlip1 x x', (hlip1 x' x).trans_eq ?_⟩
    exact congrArg (fun t => ν * C * Real.sqrt t)
      (Finset.sum_congr rfl fun r _ => by ring)
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ x' _ s t hs ht hst => ?_⟩
    set z := s • x + t • x' with hz
    have h1 := mul_le_mul_of_nonneg_left (hsub z x) hs
    have h2 := mul_le_mul_of_nonneg_left (hsub z x') ht
    have e : s * ∑ r, D z r * (x r - z r) + t * ∑ r, D z r * (x' r - z r) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hzr : z r = s * x r + t * x' r := rfl
      have ht' : t = 1 - s := by linarith
      rw [hzr, ht']
      ring
    have e' : s * f z + t * f z = f z := by rw [← add_mul, hst, one_mul]
    rw [smul_eq_mul, smul_eq_mul]
    linarith
  have hder : ∀ x r, (fderiv ℝ f x (Pi.single r 1)) ^ 2 ≤ D x r ^ 2 := by
    intro x r
    by_cases h : DifferentiableAt ℝ f x
    swap
    · rw [fderiv_zero_of_not_differentiableAt h]
      simpa using sq_nonneg (D x r)
    have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single r 1 : Fin (m + k) → ℝ))
        (Pi.single r 1) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single r 1 : Fin (m + k) → ℝ)).const_add x
      rwa [one_smul] at h
    have h0 : x + (0 : ℝ) • (Pi.single r 1 : Fin (m + k) → ℝ) = x := by
      rw [zero_smul, add_zero]
    have hfd : HasDerivAt (fun s : ℝ => f (x + s • (Pi.single r 1 : Fin (m + k) → ℝ)))
        (fderiv ℝ f x (Pi.single r 1)) 0 :=
      h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0.symm
    have hmin : IsLocalMin (fun s : ℝ =>
        f (x + s • (Pi.single r 1 : Fin (m + k) → ℝ)) - D x r * s) 0 := by
      refine Filter.Eventually.of_forall fun s => ?_
      have hs := hsub x (x + s • (Pi.single r 1 : Fin (m + k) → ℝ))
      have e : ∑ r', D x r' * ((x + s • (Pi.single r 1 : Fin (m + k) → ℝ)) r' - x r') =
          D x r * s := by
        simp only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      rw [e] at hs
      simp only [h0, mul_zero, sub_zero]
      linarith
    have := hmin.hasDerivAt_eq_zero (hfd.sub ((hasDerivAt_id (0 : ℝ)).const_mul (D x r)))
    rw [mul_one, sub_eq_zero] at this
    rw [this]
  refine ⟨k, f, X, hXm, NG07_precompact_gauss hW F hF hFo, hfae, fun ω i => ?_, hlip, hconv,
    fun x => ?_⟩
  · simp only [hX, hFa]
  refine (Finset.sum_le_sum fun i _ => hder x (Fin.natAdd m i)).trans ?_
  have hsplit := Fin.sum_univ_add fun r => D x r ^ 2
  have hfirst : ∑ i : Fin m, D x (Fin.castAdd k i) ^ 2 =
      ν ^ 2 * ∑ i ∈ Finset.range m, (∫ z, N ^ 2 * embed N (g x) z * a i z) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD, hFa, mul_pow]
  have hmem : NG07_precompact_q a N (g x) m ∈ NG07_precompact_set a C c m :=
    Set.mem_insert_of_mem _ ⟨N, hN, g x, hgc x, ⟨Q, hg0 x⟩, rfl⟩
  have hle := mul_le_mul_of_nonneg_left
    (le_csSup (NG07_precompact_bdd a C c hC.le m) hmem) (sq_nonneg ν)
  refine le_trans (le_of_eq ?_) hle
  unfold NG07_precompact_q
  rw [mul_sub, ← hE, ← hfirst, hsplit]
  ring

end Noise

/-! ### Splitting the coordinates -/

private lemma NG07_precompact_append (m k : ℕ) :
    Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 := by
  refine Measurable.of_eval fun r => ?_
  induction r using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (measurable_pi_apply i).comp measurable_fst
  | right i =>
    simp only [Fin.append_right]
    exact (measurable_pi_apply i).comp measurable_snd

private instance NG07_precompact_prob (n : ℕ) : IsProbabilityMeasure (stdPi n) := by
  unfold stdPi
  infer_instance

private lemma NG07_precompact_split (m k : ℕ) :
    ((stdPi m).prod (stdPi k)).map (fun p => Fin.append p.1 p.2) = stdPi (m + k) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (NG07_precompact_append m k) (MeasurableSet.univ_pi hs)]
  have e : (fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => s (Fin.castAdd k i)) ×ˢ
        (Set.univ.pi fun i => s (Fin.natAdd m i)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd k i),
        fun i => by simpa only [Fin.append_right] using h (Fin.natAdd m i)⟩
    · intro h r
      induction r using Fin.addCases with
      | left i => simpa only [Fin.append_left] using h.1 i
      | right i => simpa only [Fin.append_right] using h.2 i
  rw [e, Measure.prod_prod]
  unfold stdPi
  rw [Measure.pi_pi, Measure.pi_pi,
    Fin.prod_univ_add fun r => (gaussianReal 0 1 : Measure ℝ) (s r)]

private lemma NG07_precompact_abs (n : ℕ) :
    MemLp (fun z : Fin n → ℝ => ∑ i, |z i|) 2 (stdPi n) := by
  refine memLp_finsetSum _ fun i _ => ?_
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => (gaussianReal 0 1 : Measure ℝ)) i)
  exact h.norm

private lemma NG07_precompact_sqrt {n : ℕ} (z : Fin n → ℝ) :
    Real.sqrt (∑ i, z i ^ 2) ≤ ∑ i, |z i| := by
  refine (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 ?_
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |z i|)
    fun _ _ => abs_nonneg _
  simpa only [sq_abs] using h

private lemma NG07_precompact_dist {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = Real.sqrt (∫ x, (f x - g x) ^ 2 ∂μ) := by
  have h : (fun x => f x - g x) =ᵐ[μ] ⇑(hf.toLp f - hg.toLp g) := by
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [dist_eq_norm, norm_eq_sqrt_real_inner, NG07_precompact_inner _ _ _ _ h h]
  simp only [sq]

/-- Compactness: uniformly Lipschitz mean-zero approximations in finitely many Gaussian
coordinates give a subsequence converging in `L²(P)`. -/
private lemma NG07_precompact_compact {P : Measure Ω}
    (Z : (m : ℕ) → Ω → Fin m → ℝ) (hZ : ∀ m, Measurable (Z m))
    (hZl : ∀ m, P.map (Z m) = stdPi m) (L : ℕ → Ω → ℝ) (hL : ∀ k, MemLp (L k) 2 P)
    (B : ℝ) (hB : 0 ≤ B) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h : ℕ → (m : ℕ) → (Fin m → ℝ) → ℝ) (hlip : ∀ k m, EuclLip B (h k m))
    (hmean : ∀ k m, ∫ z, h k m z ∂stdPi m = 0)
    (herr : ∀ k m, ∫ ω, (L k ω - h k m (Z m ω)) ^ 2 ∂P ≤ e m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Linf : Ω → ℝ, MemLp Linf 2 P ∧
      Tendsto (fun k => eLpNorm (fun ω => L (s k) ω - Linf ω) 2 P) atTop (𝓝 0) := by
  have hl1 : ∀ k m z z', |h k m z - h k m z'| ≤ B * ∑ i, |z i - z' i| := fun k m z z' =>
    (hlip k m z z').trans
      (mul_le_mul_of_nonneg_left (NG07_precompact_sqrt fun i => z i - z' i) hB)
  have hcont : ∀ k m, Continuous (h k m) := by
    intro k m
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h0 : Tendsto (fun z' : Fin m → ℝ => B * ∑ i, |z' i - z i|) (𝓝 z) (𝓝 0) := by
      have hc : Continuous fun z' : Fin m → ℝ => B * ∑ i, |z' i - z i| := by fun_prop
      have := hc.tendsto z
      simpa using this
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    exact squeeze_zero (fun _ => norm_nonneg _) (fun z' => hl1 k m z' z) h0
  set M : ℕ → ℝ := fun m => ∫ z, ∑ i, |z i| ∂stdPi m with hM
  set R : (m : ℕ) → (Fin m → ℝ) → ℝ := fun m z => B * (M m + ∑ i, |z i|) with hR
  have hRm : ∀ m, MemLp (R m) 2 (stdPi m) := fun m =>
    ((memLp_const (M m)).add (NG07_precompact_abs m)).const_mul B
  have hsum : ∀ m, Integrable (fun z : Fin m → ℝ => ∑ i, |z i|) (stdPi m) := fun m =>
    (NG07_precompact_abs m).integrable one_le_two
  have hmem : ∀ k m, MemLp (h k m) 2 (stdPi m) := by
    intro k m
    refine ((memLp_const |h k m 0|).add ((NG07_precompact_abs m).const_mul B)).mono'
      (hcont k m).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have h1 := hl1 k m z 0
    simp only [Pi.zero_apply, sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (h k m z) (h k m 0)
    show |h k m z| ≤ |h k m 0| + B * ∑ i, |z i|
    linarith
  have hbound : ∀ k m z, |h k m z| ≤ R m z := by
    intro k m z
    have h0 : |h k m 0| ≤ B * M m := by
      have e1 : h k m 0 = ∫ w, (h k m 0 - h k m w) ∂stdPi m := by
        rw [integral_sub (integrable_const _) ((hmem k m).integrable one_le_two), hmean,
          integral_const]
        simp
      have h1 : ∀ᵐ w ∂stdPi m, ‖h k m 0 - h k m w‖ ≤ B * ∑ i, |w i| :=
        Eventually.of_forall fun w => by
          have := hl1 k m 0 w
          rw [Real.norm_eq_abs]
          simpa only [Pi.zero_apply, zero_sub, abs_neg] using this
      have h2 := norm_integral_le_of_norm_le ((hsum m).const_mul B) h1
      rw [integral_const_mul, ← e1] at h2
      exact h2
    have h1 := hl1 k m z 0
    simp only [Pi.zero_apply, sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (h k m z) (h k m 0)
    simp only [hR, mul_add]
    linarith
  set q : (m : ℕ) → ℕ → Fin m → ℝ := fun m n => TopologicalSpace.denseSeq (Fin m → ℝ) n
    with hq
  set v : ℕ → (Σ _ : ℕ, ℕ) → ℝ := fun k p => h k p.1 (q p.1 p.2) with hv
  have hK : IsCompact (Set.univ.pi fun p : (Σ _ : ℕ, ℕ) =>
      Set.Icc (-R p.1 (q p.1 p.2)) (R p.1 (q p.1 p.2))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨lim, -, s, hs, hlim⟩ := hK.tendsto_subseq (x := v)
    fun k p _ => abs_le.1 (hbound k p.1 (q p.1 p.2))
  have hpt : ∀ m z, ∃ H : ℝ, Tendsto (fun k => h (s k) m z) atTop (𝓝 H) := by
    intro m z
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    have hden : ∃ n, B * ∑ i, |z i - q m n i| < ε / 4 := by
      have hc : Continuous fun w : Fin m → ℝ => B * ∑ i, |z i - w i| := by fun_prop
      have hopen : IsOpen {w : Fin m → ℝ | B * ∑ i, |z i - w i| < ε / 4} :=
        isOpen_lt hc continuous_const
      refine (TopologicalSpace.denseRange_denseSeq (Fin m → ℝ)).exists_mem_open hopen ⟨z, ?_⟩
      show B * ∑ i, |z i - z i| < ε / 4
      simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
      linarith
    obtain ⟨n, hn⟩ := hden
    have hc : CauchySeq fun k => h (s k) m (q m n) :=
      (tendsto_pi_nhds.1 hlim ⟨m, n⟩).cauchySeq
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hc (ε / 4) (by linarith)
    refine ⟨K, fun i hi j hj => ?_⟩
    have h1 := (hl1 (s i) m z (q m n)).trans_lt hn
    have h2 := (hl1 (s j) m z (q m n)).trans_lt hn
    have h3 := hK i hi j hj
    rw [Real.dist_eq] at h3 ⊢
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  choose H hH using hpt
  have hHb : ∀ m z, |H m z| ≤ R m z := fun m z =>
    le_of_tendsto' (hH m z).abs fun k => hbound (s k) m z
  have hHm : ∀ m, AEStronglyMeasurable (H m) (stdPi m) := fun m =>
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hcont (s k) m).aestronglyMeasurable)
      (Eventually.of_forall (hH m))
  have hHmem : ∀ m, MemLp (H m) 2 (stdPi m) := fun m =>
    (hRm m).mono' (hHm m) (Eventually.of_forall (hHb m))
  have hconv : ∀ m, Tendsto (fun k => (hmem (s k) m).toLp _) atTop (𝓝 ((hHmem m).toLp _)) := by
    intro m
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    simp only [NG07_precompact_dist]
    rw [← Real.sqrt_zero]
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    have h0 : ∫ _z : Fin m → ℝ, (0 : ℝ) ∂stdPi m = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun z => (2 * R m z) ^ 2)
      (fun k => (((hcont (s k) m).aestronglyMeasurable.sub (hHm m)).pow 2))
      ((hRm m).const_mul 2).integrable_sq (fun k => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h1 := hbound (s k) m z
      have h2 := hHb m z
      have h3 := abs_sub (h (s k) m z) (H m z)
      linarith
    · have := ((hH m z).sub_const (H m z)).pow 2
      simpa using this
  have hcomp : ∀ k m, MemLp (fun ω => h k m (Z m ω)) 2 P := fun k m =>
    (hmem k m).comp_measurePreserving ⟨hZ m, hZl m⟩
  set u : ℕ → Lp ℝ 2 P := fun k => (hL (s k)).toLp _ with hu
  have hcau : CauchySeq u := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hsq : Tendsto (fun m => Real.sqrt (e m)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp he
      rwa [Real.sqrt_zero] at this
    obtain ⟨m, hm⟩ := (hsq.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)).exists
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 (hconv m).cauchySeq (ε / 4) (by linarith)
    refine ⟨K, fun i hi j hj => ?_⟩
    have hd : ∀ k, dist (u k) ((hcomp (s k) m).toLp _) < ε / 4 := by
      intro k
      rw [hu, NG07_precompact_dist]
      exact (Real.sqrt_le_sqrt (herr (s k) m)).trans_lt hm
    have hmid : dist ((hcomp (s i) m).toLp _) ((hcomp (s j) m).toLp _) < ε / 4 := by
      have h3 := hK i hi j hj
      rw [NG07_precompact_dist] at h3 ⊢
      have hmeas : AEStronglyMeasurable (fun z => (h (s i) m z - h (s j) m z) ^ 2)
          (P.map (Z m)) := by
        rw [hZl]
        exact ((hcont (s i) m).sub (hcont (s j) m)).pow 2 |>.aestronglyMeasurable
      have e1 := integral_map (μ := P) (hZ m).aemeasurable hmeas
      rw [hZl] at e1
      rwa [← e1]
    have h1 := hd i
    have h2 := hd j
    rw [dist_comm] at h2
    have t1 := dist_triangle4 (u i) ((hcomp (s i) m).toLp _) ((hcomp (s j) m).toLp _) (u j)
    linarith
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨s, hs, w, Lp.memLp w, ?_⟩
  have hw' : Tendsto u atTop (𝓝 ((Lp.memLp w).toLp w)) := by rwa [Lp.toLp_coeFn]
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun k => L (s k)) (fun k => hL (s k)) w
    (Lp.memLp w)).1 hw'

theorem NG07_precompact_holds : NG07_precompact := by
  intro hG4 h6a hCT Ω _ P _ Wn hW ν hν T hT φ hφ hφ0 a ha
  obtain ⟨C, c, hC, hc, H⟩ := hG4 φ hφ hφ0 T hT
  have haL : ∀ i, MemLp (a i) 2 volume := fun i =>
    (ha.test i).1.continuous.memLp_of_hasCompactSupport (ha.test i).2.1
  set Z : (m : ℕ) → Ω → Fin m → ℝ := fun m => noiseCoords Wn a m with hZ
  have hZm : ∀ m, Measurable (Z m) := fun m =>
    Measurable.of_eval fun i => hW.measurable _ (haL i)
  have hZl : ∀ m, P.map (Z m) = stdPi m := fun m =>
    NG07_precompact_gauss hW (fun i : Fin m => a i) (fun i => haL i) fun i j => by
      rw [ha.orth]
      simp only [Fin.val_inj]
  set e : ℕ → ℝ := fun m => ν ^ 2 * sSup (NG07_precompact_set a C c m) with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := (NG07_precompact_vanish a ha C c hc hC.le).const_mul (ν ^ 2)
    rwa [mul_zero] at this
  set B : ℝ := ν * C with hBdef
  have hB : 0 ≤ B := by positivity
  have hmean : ∀ N : ℝ, 1 ≤ N → ∫ ω, testedCommon ν T N Wn φ ω ∂P = 0 := by
    intro N hN
    have hN0 : 0 < N := by linarith
    set j : ℕ := ⌊T * N ^ 2⌋₊ with hj
    obtain ⟨hmeas, hlaw⟩ := hCT Ω P Wn hW ν hν N hN0
    obtain ⟨_, L, _, _, _, hs, hint⟩ := Sandpile.Support.exists_bound_of_isTestFn hφ
    set S : Finset Z4 := Sandpile.boxFinset (0 : Z4) (⌈|N| * L⌉₊ + 1) with hS
    have hmem : ∀ z : E4, φ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ S := fun z hz =>
      Sandpile.Support.floor_mem_boxFinset N z (hs z hz)
    have hp : ∀ ω, testedCommon ν T N Wn φ ω = ∑ x ∈ S,
        (Sandpile.odometer (coupledMasses ν N Wn ω) j x -
          Sandpile.meanOdometer (massesLaw ν) j) * Sandpile.Support.cellMass N φ x := fun ω =>
      Sandpile.Support.latticePairing_eq_sum N _ φ hint S hmem
    have hpos : Integrable (fun z : ℝ => max z 0) (gaussianReal 0 (ν ^ 2).toNNReal) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).pos_part
    have hU : ∀ x, Integrable (fun σ => Sandpile.odometer σ j x) (massesLaw ν) := fun x =>
      Sandpile.Support.integrable_odometer _ hpos (by norm_num) j x
    have hUm : ∀ x, ∫ σ, Sandpile.odometer σ j x ∂massesLaw ν =
        Sandpile.meanOdometer (massesLaw ν) j := fun x =>
      Sandpile.Support.integral_odometer_eq _ (by norm_num) j x
    have hU' : ∀ x, Integrable (fun ω => Sandpile.odometer (coupledMasses ν N Wn ω) j x) P := by
      intro x
      have h := hU x
      rw [← hlaw] at h
      exact h.comp_measurable hmeas
    have hUm' : ∀ x, ∫ ω, Sandpile.odometer (coupledMasses ν N Wn ω) j x ∂P =
        Sandpile.meanOdometer (massesLaw ν) j := by
      intro x
      have h : AEStronglyMeasurable (fun σ => Sandpile.odometer σ j x)
          (P.map (coupledMasses ν N Wn)) := by
        rw [hlaw]
        exact (hU x).aestronglyMeasurable
      have e1 := integral_map (μ := P) hmeas.aemeasurable h
      rw [hlaw, hUm] at e1
      exact e1.symm
    have hi : ∀ x ∈ S, Integrable (fun ω => (Sandpile.odometer (coupledMasses ν N Wn ω) j x -
        Sandpile.meanOdometer (massesLaw ν) j) * Sandpile.Support.cellMass N φ x) P :=
      fun x _ => ((hU' x).sub (integrable_const _)).mul_const _
    simp only [hp]
    rw [integral_finsetSum _ hi]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [integral_mul_const, integral_sub (hU' x) (integrable_const _), hUm', integral_const]
    simp
  have main : ∀ N : ℝ, 1 ≤ N → ∀ m : ℕ, MemLp (testedCommon ν T N Wn φ) 2 P ∧
      ∃ h : (Fin m → ℝ) → ℝ, EuclLip B h ∧ ConvexOn ℝ Set.univ h ∧
        (fun ω => h (Z m ω)) =ᵐ[P]
          P[testedCommon ν T N Wn φ | MeasurableSpace.comap (Z m) inferInstance] ∧
        ∫ ω, (testedCommon ν T N Wn φ ω - h (Z m ω)) ^ 2 ∂P ≤ e m ∧
        ∫ z, h z ∂stdPi m = 0 := by
    intro N hN m
    obtain ⟨Q, hloc, hgrad⟩ := H N hN
    obtain ⟨k, f, X, hXm, hXl, hfae, hXa, hlip, hconv, hder⟩ :=
      NG07_precompact_model hW ν T N C c hν hN hC φ hφ a haL ha.orth m
        _ (fun _ => rfl) Q hloc hgrad
    set K : ℝ≥0 := Real.toNNReal (B * Real.sqrt (m + k : ℕ)) with hK
    have hfK : LipschitzWith K f := by
      refine LipschitzWith.of_dist_le_mul fun x x' => ?_
      rw [hK, Real.coe_toNNReal _ (mul_nonneg hB (Real.sqrt_nonneg _)), Real.dist_eq]
      refine (hlip x x').trans ?_
      show B * Real.sqrt (∑ r, (x r - x' r) ^ 2) ≤ _
      rw [mul_assoc B]
      refine mul_le_mul_of_nonneg_left ?_ hB
      rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := x')),
        ← Real.sqrt_mul (Nat.cast_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have h1 : ∀ r, (x r - x' r) ^ 2 ≤ dist x x' ^ 2 := by
        intro r
        rw [← sq_abs, ← Real.dist_eq]
        exact pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x x' r) 2
      refine (Finset.sum_le_sum fun r _ => h1 r).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨hf2, hpoin⟩ := h6a m k f K hfK
    have hfX : MemLp (fun ω => f (X ω)) 2 P := hf2.comp_measurePreserving ⟨hXm, hXl⟩
    have hL2 : MemLp (testedCommon ν T N Wn φ) 2 P := (memLp_congr_ae hfae).2 hfX
    refine ⟨hL2, ?_⟩
    set h : (Fin m → ℝ) → ℝ := fun z => ∫ w, f (Fin.append z w) ∂stdPi k with hh
    set Y : Ω → Fin k → ℝ := fun ω i => X ω (Fin.natAdd m i) with hY
    have hYm : Measurable Y := Measurable.of_eval fun i => (measurable_pi_apply _).comp hXm
    have hXZ : ∀ ω, X ω = Fin.append (Z m ω) (Y ω) := by
      intro ω
      funext r
      induction r using Fin.addCases with
      | left i => rw [Fin.append_left, hXa]; rfl
      | right i => rw [Fin.append_right]
    have hap := NG07_precompact_append m k
    have hfm : Measurable f := hfK.continuous.measurable
    have hZY : P.map (fun ω => (Z m ω, Y ω)) = (stdPi m).prod (stdPi k) := by
      set sp : (Fin (m + k) → ℝ) → (Fin m → ℝ) × (Fin k → ℝ) :=
        fun x => (fun i => x (Fin.castAdd k i), fun i => x (Fin.natAdd m i)) with hsp
      have hspm : Measurable sp :=
        (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
          (Measurable.of_eval fun _ => measurable_pi_apply _)
      have e1 : (fun ω => (Z m ω, Y ω)) = sp ∘ X := by
        funext ω
        refine Prod.ext (funext fun i => ?_) rfl
        exact (hXa ω i).symm
      have e2 : sp ∘ (fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2) = id := by
        funext p
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · exact Fin.append_left _ _ _
        · exact Fin.append_right _ _ _
      rw [e1, ← Measure.map_map hspm hXm, hXl, ← NG07_precompact_split,
        Measure.map_map hspm hap, e2, Measure.map_id]
    have hfa : Integrable (fun p : (Fin m → ℝ) × (Fin k → ℝ) => f (Fin.append p.1 p.2))
        ((stdPi m).prod (stdPi k)) :=
      (hf2.comp_measurePreserving ⟨hap, NG07_precompact_split m k⟩).integrable one_le_two
    have hhi : Integrable h (stdPi m) := hfa.integral_prod_left
    have hfib : ∀ z, Integrable (fun w => f (Fin.append z w)) (stdPi k) := by
      intro z
      obtain ⟨z0, hz0⟩ := hfa.prod_right_ae.exists
      have hm : ∀ z, AEStronglyMeasurable (fun w => f (Fin.append z w)) (stdPi k) := fun z =>
        (hfm.comp (hap.comp measurable_prodMk_left)).aestronglyMeasurable
      have hd : Integrable (fun w => f (Fin.append z w) - f (Fin.append z0 w)) (stdPi k) := by
        refine Integrable.mono' (integrable_const
          (B * Real.sqrt (∑ i, (z i - z0 i) ^ 2))) ((hm z).sub (hm z0))
          (Eventually.of_forall fun w => ?_)
        refine (hlip _ _).trans_eq ?_
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, hBdef]
      refine (hd.add hz0).congr (Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply, sub_add_cancel]
    have hEL : EuclLip B h := by
      intro z z'
      rw [hh]
      simp only []
      rw [← integral_sub (hfib z) (hfib z')]
      have h1 : ∀ᵐ w ∂stdPi k, ‖f (Fin.append z w) - f (Fin.append z' w)‖ ≤
          B * Real.sqrt (∑ i, (z i - z' i) ^ 2) := by
        refine Eventually.of_forall fun w => (hlip _ _).trans_eq ?_
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, hBdef]
      refine (norm_integral_le_of_norm_le (integrable_const _) h1).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    have hhc : Continuous h := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      have h0 : Tendsto (fun z' : Fin m → ℝ => B * Real.sqrt (∑ i, (z' i - z i) ^ 2))
          (𝓝 z) (𝓝 0) := by
        have hc : Continuous fun z' : Fin m → ℝ => B * Real.sqrt (∑ i, (z' i - z i) ^ 2) := by
          fun_prop
        have := hc.tendsto z
        simpa using this
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      exact squeeze_zero (fun _ => norm_nonneg _) (fun z' => hEL z' z) h0
    have hhconv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun z _ z' _ s t hs ht hst => ?_⟩
      have h1 : ∀ w, f (Fin.append (s • z + t • z') w) ≤
          s * f (Fin.append z w) + t * f (Fin.append z' w) := by
        intro w
        have e1 : Fin.append (s • z + t • z') w =
            s • Fin.append z w + t • Fin.append z' w := by
          funext r
          induction r using Fin.addCases with
          | left i => simp only [Fin.append_left, Pi.add_apply, Pi.smul_apply]
          | right i =>
            simp only [Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← add_mul, hst, one_mul]
        rw [e1]
        exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst
      have h2 := integral_mono (hfib (s • z + t • z'))
        (((hfib z).const_mul s).add ((hfib z').const_mul t)) h1
      simp only [Pi.add_apply] at h2
      rw [integral_add ((hfib z).const_mul s) ((hfib z').const_mul t), integral_const_mul,
        integral_const_mul] at h2
      exact h2
    have hZYm : Measurable fun ω => (Z m ω, Y ω) := (hZm m).prodMk hYm
    have htr : ∀ G : (Fin m → ℝ) × (Fin k → ℝ) → ℝ,
        AEStronglyMeasurable G ((stdPi m).prod (stdPi k)) →
        ∫ ω, G (Z m ω, Y ω) ∂P = ∫ p, G p ∂(stdPi m).prod (stdPi k) := by
      intro G hG
      rw [← hZY] at hG ⊢
      exact (integral_map hZYm.aemeasurable hG).symm
    have hhZ : Integrable (fun ω => h (Z m ω)) P := by
      have h1 : Integrable h (P.map (Z m)) := by rwa [hZl]
      exact h1.comp_measurable (hZm m)
    have hcond : (fun ω => h (Z m ω)) =ᵐ[P]
        P[testedCommon ν T N Wn φ | MeasurableSpace.comap (Z m) inferInstance] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (hZm m).comap_le
        (hL2.integrable one_le_two) (fun _ _ _ => hhZ.integrableOn) (fun S hS _ => ?_)
        (hhc.stronglyMeasurable.comp_measurable (comap_measurable (Z m))).aestronglyMeasurable
      obtain ⟨A, hA, rfl⟩ := hS
      set χ : (Fin m → ℝ) → ℝ := A.indicator 1 with hχ
      have hχm : Measurable χ := measurable_const.indicator hA
      have hχb : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
        by_cases hz : z ∈ A <;> simp [hχ, hz]
      have hind : ∀ G : Ω → ℝ, ∫ ω in Z m ⁻¹' A, G ω ∂P = ∫ ω, χ (Z m ω) * G ω ∂P := by
        intro G
        rw [← integral_indicator (hZm m hA)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        by_cases hω : Z m ω ∈ A <;> simp [hχ, hω]
      have hχh : Integrable (fun z => χ z * h z) (stdPi m) :=
        hhi.bdd_mul hχm.aestronglyMeasurable (Eventually.of_forall hχb)
      have hχf : Integrable (fun p : (Fin m → ℝ) × (Fin k → ℝ) =>
          χ p.1 * f (Fin.append p.1 p.2)) ((stdPi m).prod (stdPi k)) :=
        hfa.bdd_mul (hχm.comp measurable_fst).aestronglyMeasurable
          (Eventually.of_forall fun p => hχb p.1)
      have e1 : ∫ ω, χ (Z m ω) * h (Z m ω) ∂P = ∫ z, χ z * h z ∂stdPi m := by
        have h1 : AEStronglyMeasurable (fun z => χ z * h z) (P.map (Z m)) := by
          rw [hZl]
          exact hχh.aestronglyMeasurable
        have h2 := integral_map (μ := P) (hZm m).aemeasurable h1
        rw [hZl] at h2
        exact h2.symm
      have e2 : ∫ ω, χ (Z m ω) * testedCommon ν T N Wn φ ω ∂P = ∫ z, χ z * h z ∂stdPi m := by
        have h1 : ∫ ω, χ (Z m ω) * testedCommon ν T N Wn φ ω ∂P =
            ∫ ω, χ (Z m ω) * f (Fin.append (Z m ω) (Y ω)) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hfae] with ω hω
          rw [hω, ← hXZ]
        rw [h1, htr (fun p => χ p.1 * f (Fin.append p.1 p.2)) hχf.aestronglyMeasurable,
          integral_prod _ hχf]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hh]
        exact integral_const_mul _ _
      rw [hind, hind, e1, e2]
    have herr : ∫ ω, (testedCommon ν T N Wn φ ω - h (Z m ω)) ^ 2 ∂P ≤ e m := by
      have h1 : ∫ ω, (testedCommon ν T N Wn φ ω - h (Z m ω)) ^ 2 ∂P =
          ∫ ω, (f (Fin.append (Z m ω) (Y ω)) - h (Z m ω)) ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfae] with ω hω
        rw [hω, ← hXZ]
      have h2 : AEStronglyMeasurable
          (fun p : (Fin m → ℝ) × (Fin k → ℝ) => (f (Fin.append p.1 p.2) - h p.1) ^ 2)
          ((stdPi m).prod (stdPi k)) :=
        (((hfm.comp hap).sub (hhc.measurable.comp measurable_fst)).pow_const
          2).aestronglyMeasurable
      rw [h1, htr (fun p => (f (Fin.append p.1 p.2) - h p.1) ^ 2) h2]
      refine hpoin.trans ?_
      have h3 := integral_mono_of_nonneg (μ := stdPi (m + k))
        (f := fun x => ∑ i : Fin k, (fderiv ℝ f x (Pi.single (Fin.natAdd m i) 1)) ^ 2)
        (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (integrable_const (e m)) (Eventually.of_forall hder)
      rwa [integral_const, probReal_univ, one_smul] at h3
    have hh0 : ∫ z, h z ∂stdPi m = 0 := by
      have h1 : ∫ z, h z ∂stdPi m = ∫ p, f (Fin.append p.1 p.2) ∂(stdPi m).prod (stdPi k) :=
        (integral_prod _ hfa).symm
      have h2 : ∫ ω, testedCommon ν T N Wn φ ω ∂P =
          ∫ ω, f (Fin.append (Z m ω) (Y ω)) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hfae] with ω hω
        rw [hω, ← hXZ]
      rw [h1, ← htr (fun p => f (Fin.append p.1 p.2)) hfa.aestronglyMeasurable, ← h2]
      exact hmean N hN
    exact ⟨h, hEL, hhconv, hcond, herr, hh0⟩
  refine ⟨fun N hN => ⟨(main N hN 0).1, hmean N hN⟩, ⟨Real.toNNReal B, e, he0, fun N hN m => ?_⟩,
    fun Nk _ hNk => ?_⟩
  · obtain ⟨-, h, h1, h2, h3, h4, -⟩ := main N hN m
    refine ⟨h, ?_, h2, h3, h4⟩
    rwa [Real.coe_toNNReal _ hB]
  choose h h1 _ _ h4 h5 using fun k m => (main (Nk k) (hNk k) m).2
  exact NG07_precompact_compact Z hZm hZl (fun k => testedCommon ν T (Nk k) Wn φ)
    (fun k => (main (Nk k) (hNk k) 0).1) B hB e he0 h h1 h5 h4

end D4

#print axioms D4.NG07_precompact_holds
