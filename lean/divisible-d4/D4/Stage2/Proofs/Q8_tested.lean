/-
The scenery field on tests of integral zero converges in law to `𝒳 + F` (l.1914-1915).

Along any sequence of scales there is a subsequence with a coupling on which the pairings
converge almost surely.  A linear combination of the pairings is a finite combination of the
lattice fields, so its law is the same on every space; on the limit side it is the pairing
with one test, so `Q2_variance` gives its law.
-/
import D4.Stage2.Large
import D4.Proofs.Shared.Transfer
import D4.Proofs.Shared.LatticeLaw
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The sites whose cells meet the ball of radius `R`. -/
private noncomputable def Q8_tested_set (N R : ℝ) : Finset Z4 :=
  Finset.Icc (fun _ => ⌊-(N * R)⌋) (fun _ => ⌊N * R⌋)

/-- The integral of `φ` over the cell of `x`. -/
private noncomputable def Q8_tested_coef (N : ℝ) (φ : E4 → ℝ) (x : Z4) : ℝ :=
  ∫ z, Set.indicator {z | cell N z = x} φ z

private lemma Q8_tested_cell_meas (N : ℝ) : Measurable (cell N) := by
  refine Measurable.of_eval fun i => Int.measurable_floor.comp ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).const_mul _).measurable

private lemma Q8_tested_mem {N R : ℝ} (hN : 0 ≤ N) {z : E4} (hz : ‖z‖ ≤ R) :
    cell N z ∈ Q8_tested_set N R := by
  have h : ∀ i, |N * z i| ≤ N * R := by
    intro i
    rw [abs_mul, abs_of_nonneg hN]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hz) hN
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z i
  exact Finset.mem_Icc.2 ⟨fun i => Int.floor_le_floor (abs_le.1 (h i)).1,
    fun i => Int.floor_le_floor (abs_le.1 (h i)).2⟩

/-- The pairing of a lattice field with a test is a finite sum. -/
private lemma Q8_tested_pairing {N R : ℝ} (hN : 0 ≤ N) {φ : E4 → ℝ} (hφ : Integrable φ)
    (hR : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) (ζ : Z4 → ℝ) :
    Integrable (fun z => ζ (cell N z) * φ z) ∧
      latticePairing N ζ φ = ∑ x ∈ Q8_tested_set N R, Q8_tested_coef N φ x * ζ x := by
  have hc : ∀ x, Integrable (Set.indicator {z | cell N z = x} φ) := fun x =>
    hφ.indicator (Q8_tested_cell_meas N (measurableSet_singleton x))
  have e : (fun z => ζ (cell N z) * φ z) = fun z => ∑ x ∈ Q8_tested_set N R,
      ζ x * Set.indicator {z | cell N z = x} φ z := by
    funext z
    by_cases hz : φ z = 0
    · simp [hz, Set.indicator_apply]
    rw [Finset.sum_eq_single (cell N z)]
    · rw [Set.indicator_of_mem (by exact rfl)]
    · intro x _ hx
      rw [Set.indicator_of_notMem (by exact fun h => hx h.symm), mul_zero]
    · exact fun h => absurd (Q8_tested_mem hN (hR z hz)) h
  have hi : Integrable (fun z => ζ (cell N z) * φ z) := by
    rw [e]
    exact integrable_finsetSum _ fun x _ => (hc x).const_mul _
  refine ⟨hi, ?_⟩
  change ∫ z, ζ (cell N z) * φ z = _
  rw [e, integral_finsetSum _ fun x _ => (hc x).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

/-- The law of a finite combination of a centred Gaussian family. -/
private lemma Q8_tested_gauss {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : T → Ω → ℝ) (hW : IsGaussianProcess W P)
    (h0 : ∀ x, ∫ ω, W x ω ∂P = 0) (C : T → T → ℝ) (hC : ∀ x y, ∫ ω, W x ω * W y ω ∂P = C x y)
    (s : Finset T) (c : T → ℝ) :
    P.map (fun ω => ∑ k ∈ s, c k * W k ω) =
      gaussianReal 0 (∑ k ∈ s, ∑ l ∈ s, c k * c l * C k l).toNNReal := by
  have h2 : ∀ x, MemLp (W x) 2 P := fun x => (hW.hasGaussianLaw_eval x).memLp_two
  have hS : HasGaussianLaw (fun ω => ∑ k ∈ s, c k * W k ω) P := by
    have h' := (hW.hasGaussianLaw s).map_fun (∑ k : s, c k • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : s => ℝ) k)
    have e : (fun ω => (∑ k : s, c k • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : s => ℝ) k) fun i : s => W i ω) = fun ω => ∑ k ∈ s, c k * W k ω := by
      funext ω
      rw [sum_apply, ← Finset.sum_coe_sort s (fun k => c k * W k ω)]
      rfl
    exact (congrArg (HasGaussianLaw · P) e).mp h'
  have hm : ∫ ω, ∑ k ∈ s, c k * W k ω ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ => ((h2 k).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, h0, mul_zero]
  have hsq : ∫ ω, (∑ k ∈ s, c k * W k ω) ^ 2 ∂P = ∑ k ∈ s, ∑ l ∈ s, c k * c l * C k l := by
    have e : ∀ ω, (∑ k ∈ s, c k * W k ω) ^ 2 =
        ∑ k ∈ s, ∑ l ∈ s, c k * c l * (W k ω * W l ω) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hi : ∀ k l, Integrable (fun ω => c k * c l * (W k ω * W l ω)) P :=
      fun k l => ((h2 k).integrable_mul (h2 l)).const_mul _
    simp_rw [e]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hi k l]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, hC]
  rw [hS.map_eq_gaussianReal, hm, variance_of_integral_eq_zero hS.memLp_two.aemeasurable hm,
    hsq]

/-- Two random vectors whose linear combinations have the same laws have the same law. -/
private lemma Q8_tested_ext {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ} (V : Ω → Fin m → ℝ) (V' : Ω' → Fin m → ℝ) (hV : AEMeasurable V P)
    (hV' : AEMeasurable V' P')
    (h : ∀ t : Fin m → ℝ, P.map (fun ω => ∑ i, t i * V ω i) =
      P'.map (fun ω => ∑ i, t i * V' ω i)) :
    P.map V = P'.map V' := by
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV).2 inferInstance
  have : IsProbabilityMeasure (P'.map V') :=
    (Measure.isProbabilityMeasure_map_iff hV').2 inferInstance
  refine Measure.ext_of_charFunDual ?_
  funext L
  set t : Fin m → ℝ := fun i => L (Pi.single i 1) with ht
  have hL : ∀ v : Fin m → ℝ, L v = ∑ i, t i * v i := by
    intro v
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have key : ∀ {Ξ : Type} [MeasurableSpace Ξ] (Q : Measure Ξ) (U : Ξ → Fin m → ℝ),
      AEMeasurable U Q → charFunDual (Q.map U) L =
        ∫ x : ℝ, Complex.exp (x * Complex.I) ∂Q.map (fun ω => ∑ i, t i * U ω i) := by
    intro Ξ _ Q U hU
    have hs : AEMeasurable (fun ω => ∑ i, t i * U ω i) Q :=
      (show Measurable fun v : Fin m → ℝ => ∑ i, t i * v i by fun_prop).comp_aemeasurable hU
    have hc : Continuous fun v : Fin m → ℝ => Complex.exp (L v * Complex.I) := by
      have := L.continuous
      fun_prop
    rw [charFunDual_apply, integral_map hU hc.aestronglyMeasurable, integral_map hs
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (x * Complex.I)).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [hL])
  rw [key P V hV, key P' V' hV', h t]

theorem Q8_tested_holds (_h1 : S12_pinnedGrowthLattice) (h2 : S14_coupling)
    (h3 : Q2_variance) : Q8_tested := by
  intro χ hχ Ω _ P _ X F hin Xlim hXl m φ hφ h0 f ε hε
  have hφc : ∀ i, Continuous (φ i) := fun i => (hφ i).1.continuous
  have hφi : ∀ i, Integrable (φ i) := fun i =>
    (hφc i).integrable_of_hasCompactSupport (hφ i).2.1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i z, φ i z ≠ 0 → ‖z‖ ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_iUnion fun i => (hφ i).2.1.isCompact).isBounded.subset_closedBall
      (0 : E4)
    refine ⟨R, fun i z hz => ?_⟩
    have := hR (Set.mem_iUnion.2 ⟨i, subset_tsupport (φ i) hz⟩)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  by_contra hcon
  have hbad : ∀ k : ℕ, ∃ N : ℝ, (k : ℝ) + 1 ≤ N ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω')
      (P' : Measure Ω'), IsProbabilityMeasure P' ∧ ∃ (h : ℝ → Z4 → Ω' → ℝ)
      (Fl : Z4 → Ω' → ℝ), IsLatticeInput χ N P' h Fl ∧
      ε < |(∫ ω, f (fun i => latticePairing N (YN χ N h Fl ω) (φ i)) ∂P') -
        ∫ ω, f (fun i => Xlim (φ i) ω + ∫ x, F x ω * φ i x) ∂P| := by
    intro k
    rw [eventually_atTop] at hcon
    push Not at hcon
    exact hcon ((k : ℝ) + 1)
  choose Nk hNk Ω' mΩ P' hP' h' Fl' hL' hbig using hbad
  have : ∀ k, IsProbabilityMeasure (P' k) := hP'
  have hN1 : ∀ k, 1 ≤ Nk k := fun k =>
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg k)) (hNk k)
  have hNt : Tendsto Nk atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (le_add_of_nonneg_right zero_le_one) (hNk k))
      tendsto_natCast_atTop_atTop
  obtain ⟨s, hs, Ω2, _, P2, _, h2', Fl2, X2, F2, Xlim2, hC⟩ := h2 χ hχ Nk hNt hN1
  set M : ℕ → ℝ := fun k => Nk (s k) with hM
  have hM0 : ∀ k, 0 ≤ M k := fun k => le_trans zero_le_one (hN1 _)
  -- the pairings of the lattice fields have the same law on every space with a lattice input
  set V2 : ℕ → Ω2 → Fin m → ℝ := fun k ω i =>
    latticePairing (M k) (YN χ (M k) (h2' k) (Fl2 k) ω) (φ i) with hV2
  set V1 : (k : ℕ) → Ω' (s k) → Fin m → ℝ := fun k ω i =>
    latticePairing (M k) (YN χ (M k) (h' (s k)) (Fl' (s k)) ω) (φ i) with hV1
  have hsum : ∀ (k : ℕ) (ζ : Z4 → ℝ) (t : Fin m → ℝ),
      ∑ i, t i * latticePairing (M k) ζ (φ i) = ∑ x ∈ Q8_tested_set (M k) R,
        (∑ i, t i * Q8_tested_coef (M k) (φ i) x) * ζ x := by
    intro k ζ t
    have e : ∀ i, t i * latticePairing (M k) ζ (φ i) = ∑ x ∈ Q8_tested_set (M k) R,
        t i * Q8_tested_coef (M k) (φ i) x * ζ x := by
      intro i
      rw [(Q8_tested_pairing (hM0 k) (hφi i) (hR i) ζ).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  have hlaw : ∀ (k : ℕ) (Ξ : Type) [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
      (h : ℝ → Z4 → Ξ → ℝ) (Fl : Z4 → Ξ → ℝ), IsLatticeInput χ (M k) Q h Fl →
      (∀ i, Measurable fun ω => latticePairing (M k) (YN χ (M k) h Fl ω) (φ i)) ∧
      ∀ t : Fin m → ℝ,
        Q.map (fun ω => ∑ i, t i * latticePairing (M k) (YN χ (M k) h Fl ω) (φ i)) =
          gaussianReal 0 (∑ x ∈ Q8_tested_set (M k) R, ∑ y ∈ Q8_tested_set (M k) R,
            (∑ i, t i * Q8_tested_coef (M k) (φ i) x) *
              (∑ i, t i * Q8_tested_coef (M k) (φ i) y) *
              (covH χ (M k) (Vsc χ (M k)) (Vsc χ (M k)) x y + covF χ (M k) x y)).toNNReal := by
    intro k Ξ _ Q _ h Fl hL
    have hV : (Vsc χ (M k)) ∈ Set.Icc 0 (Vsc χ (M k)) :=
      ⟨LatticeLaw_Vsc_nonneg hχ _, le_rfl⟩
    set W : Z4 → Ξ → ℝ := fun x ω => h (Vsc χ (M k)) x ω + Fl x ω with hW
    have hWm : ∀ x, Measurable (W x) := fun x =>
      (hL.measurable_h _ _).add (hL.measurable_F _)
    have hWg : IsGaussianProcess W Q := by
      refine hL.gaussian.of_isGaussianProcess fun x => ?_
      exact ⟨{Sum.inl (Vsc χ (M k), x), Sum.inr x},
        ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ({Sum.inl (Vsc χ (M k), x), Sum.inr x} :
              Finset ((ℝ × Z4) ⊕ Z4)) => ℝ) ⟨Sum.inl (Vsc χ (M k), x), by simp⟩ +
          ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ({Sum.inl (Vsc χ (M k), x), Sum.inr x} :
              Finset ((ℝ × Z4) ⊕ Z4)) => ℝ) ⟨Sum.inr x, by simp⟩,
        fun ω => rfl⟩
    have h2h : ∀ x, MemLp (h (Vsc χ (M k)) x) 2 Q := fun x =>
      (hL.gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ (M k), x))).memLp_two
    have h2F : ∀ x, MemLp (Fl x) 2 Q := fun x =>
      (hL.gaussian.hasGaussianLaw_eval (Sum.inr x)).memLp_two
    have h0W : ∀ x, ∫ ω, W x ω ∂Q = 0 := fun x => by
      simp only [hW]
      rw [integral_add ((h2h x).integrable one_le_two) ((h2F x).integrable one_le_two),
        hL.centred_h, hL.centred_F, add_zero]
    have hCW : ∀ x y, ∫ ω, W x ω * W y ω ∂Q =
        covH χ (M k) (Vsc χ (M k)) (Vsc χ (M k)) x y + covF χ (M k) x y := by
      intro x y
      have i1 : Integrable (fun ω => h (Vsc χ (M k)) x ω * h (Vsc χ (M k)) y ω) Q :=
        (h2h x).integrable_mul (h2h y)
      have i2 : Integrable (fun ω => h (Vsc χ (M k)) x ω * Fl y ω) Q :=
        (h2h x).integrable_mul (h2F y)
      have i3 : Integrable (fun ω => h (Vsc χ (M k)) y ω * Fl x ω) Q :=
        (h2h y).integrable_mul (h2F x)
      have i4 : Integrable (fun ω => Fl x ω * Fl y ω) Q := (h2F x).integrable_mul (h2F y)
      have e : ∀ ω, W x ω * W y ω =
          h (Vsc χ (M k)) x ω * h (Vsc χ (M k)) y ω + h (Vsc χ (M k)) x ω * Fl y ω +
            h (Vsc χ (M k)) y ω * Fl x ω + Fl x ω * Fl y ω := fun ω => by
        simp only [hW]; ring
      have i12 : Integrable (fun ω => h (Vsc χ (M k)) x ω * h (Vsc χ (M k)) y ω +
          h (Vsc χ (M k)) x ω * Fl y ω) Q := i1.add i2
      have i123 : Integrable (fun ω => h (Vsc χ (M k)) x ω * h (Vsc χ (M k)) y ω +
          h (Vsc χ (M k)) x ω * Fl y ω + h (Vsc χ (M k)) y ω * Fl x ω) Q := i12.add i3
      rw [integral_congr_ae (ae_of_all _ e), integral_add i123 i4, integral_add i12 i3,
        integral_add i1 i2, hL.cov_h _ hV _ hV, hL.cov_F, hL.cov_hF, hL.cov_hF, add_zero,
        add_zero]
    have hYN : ∀ ω, YN χ (M k) h Fl ω = fun x => W x ω := fun ω => rfl
    refine ⟨fun i => ?_, fun t => ?_⟩
    · have e : (fun ω => latticePairing (M k) (YN χ (M k) h Fl ω) (φ i)) =
          fun ω => ∑ x ∈ Q8_tested_set (M k) R, Q8_tested_coef (M k) (φ i) x * W x ω :=
        funext fun ω => (Q8_tested_pairing (hM0 k) (hφi i) (hR i) _).2
      rw [e]
      exact Finset.measurable_sum _ fun x _ => (hWm x).const_mul _
    · simp_rw [hsum k _ t, hYN]
      exact Q8_tested_gauss W hWg h0W _ hCW _ _
  have hV2m : ∀ k, Measurable (V2 k) := fun k =>
    Measurable.of_eval fun i => (hlaw k Ω2 P2 _ _ (hC.lattice k)).1 i
  have hV12 : ∀ k, ∫ ω, f (V2 k ω) ∂P2 = ∫ ω, f (V1 k ω) ∂P' (s k) := by
    intro k
    have hV1m : Measurable (V1 k) :=
      Measurable.of_eval fun i => (hlaw k _ (P' (s k)) _ _ (hL' (s k))).1 i
    have hlawV : P2.map (V2 k) = (P' (s k)).map (V1 k) := by
      refine Q8_tested_ext _ _ (hV2m k).aemeasurable hV1m.aemeasurable fun t => ?_
      simp only [hV2, hV1]
      rw [(hlaw k Ω2 P2 _ _ (hC.lattice k)).2 t,
        (hlaw k _ (P' (s k)) _ _ (hL' (s k))).2 t]
    rw [← integral_map (hV2m k).aemeasurable f.continuous.aestronglyMeasurable,
      ← integral_map hV1m.aemeasurable f.continuous.aestronglyMeasurable, hlawV]
  -- the limit vector, on the coupling and on the given space
  set W2 : Ω2 → Fin m → ℝ := fun ω i => Xlim2 (φ i) ω + ∫ x, F2 x ω * φ i x with hW2
  set W1 : Ω → Fin m → ℝ := fun ω i => Xlim (φ i) ω + ∫ x, F x ω * φ i x with hW1
  have hlim : ∀ (Ξ : Type) [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
      (Y : ℝ≥0 → E4 → Ξ → ℝ) (G : E4 → Ξ → ℝ), IsInput χ Q Y G →
      ∀ Ylim : (E4 → ℝ) → Ξ → ℝ, IsScaleLimit Q Y Ylim →
      AEMeasurable (fun ω i => Ylim (φ i) ω + ∫ x, G x ω * φ i x) Q ∧
      ∀ t : Fin m → ℝ,
        Q.map (fun ω => ∑ i, t i * (Ylim (φ i) ω + ∫ x, G x ω * φ i x)) =
          gaussianReal 0 (membraneCov4 (nuStar ^ 2) (fun x => ∑ i, t i * φ i x)
            (fun x => ∑ i, t i * φ i x)).toNNReal := by
    intro Ξ _ Q _ Y G hI Ylim hY
    refine ⟨AEMeasurable.of_eval fun i =>
      (h3 χ hχ Ξ Q Y G hI Ylim hY (φ i) (hφ i) (h0 i)).1, fun t => ?_⟩
    set ψ : E4 → ℝ := fun x => ∑ i, t i * φ i x with hψ
    have hψt : IsTestFn Set.univ ψ := by
      refine ⟨ContDiff.sum fun i _ => contDiff_const.mul (hφ i).1, ?_, Set.subset_univ _⟩
      refine HasCompactSupport.intro (isCompact_iUnion fun i => (hφ i).2.1.isCompact)
        fun x hx => Finset.sum_eq_zero fun i _ => ?_
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩), mul_zero]
    have hψ0 : ∫ x, ψ x = 0 := by
      simp only [hψ]
      rw [integral_finsetSum _ fun i _ => (hφi i).const_mul _]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, h0, mul_zero]
    have hint : ∀ (g : E4 → ℝ), Continuous g → ∀ i, Integrable fun x => g x * φ i x :=
      fun g hg i => (hg.mul (hφc i)).integrable_of_hasCompactSupport (hφ i).2.1.mul_left
    have hcomb : ∀ g : E4 → ℝ, Continuous g →
        ∫ x, g x * ψ x = ∑ i, t i * ∫ x, g x * φ i x := by
      intro g hg
      have e : ∀ x, g x * ψ x = ∑ i, t i * (g x * φ i x) := fun x => by
        simp only [hψ]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [integral_congr_ae (ae_of_all _ e),
        integral_finsetSum _ fun i _ => (hint g hg i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hYc : ∀ (l : ℕ) (ω : Ξ), Continuous fun x => Y (l : ℝ≥0) x ω := fun l ω =>
      (hI.scale.continuous ω).comp (continuous_const.prodMk continuous_id)
    have hm : ∀ χ' : E4 → ℝ, IsTestFn Set.univ χ' →
        TendstoInMeasure Q (fun (l : ℕ) ω => ∫ x, Y (l : ℝ≥0) x ω * χ' x) atTop (Ylim χ') := by
      intro χ' hχ'
      exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        ((hY χ' hχ').2.comp tendsto_natCast_atTop_atTop)
    have hvec := Transfer_pi (P := Q)
      (Z := fun (l : ℕ) ω i => ∫ x, Y (l : ℝ≥0) x ω * φ i x)
      (Zl := fun ω i => Ylim (φ i) ω) fun i => hm _ (hφ i)
    obtain ⟨n1, hn1, hae1⟩ := hvec.exists_seq_tendsto_ae
    have hsub : TendstoInMeasure Q
        (fun (j : ℕ) ω => ∫ x, Y (n1 j : ℝ≥0) x ω * ψ x) atTop (Ylim ψ) :=
      fun e he => (hm ψ hψt e he).comp hn1.tendsto_atTop
    obtain ⟨n2, hn2, hae2⟩ := hsub.exists_seq_tendsto_ae
    have hlin : ∀ᵐ ω ∂Q, Ylim ψ ω = ∑ i, t i * Ylim (φ i) ω := by
      filter_upwards [hae1, hae2] with ω h1ω h2ω
      refine tendsto_nhds_unique h2ω ?_
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ =>
        ((tendsto_pi_nhds.1 h1ω i).comp hn2.tendsto_atTop).const_mul (t i)
      exact h.congr fun j => (hcomb _ (hYc _ ω)).symm
    have e : (fun ω => ∑ i, t i * (Ylim (φ i) ω + ∫ x, G x ω * φ i x)) =ᵐ[Q]
        fun ω => Ylim ψ ω + ∫ x, G x ω * ψ x := by
      filter_upwards [hlin] with ω hω
      rw [hω, hcomb _ (hI.pinned.continuous ω), ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Measure.map_congr e]
    exact (h3 χ hχ Ξ Q Y G hI Ylim hY ψ hψt hψ0).2
  have hW12 : ∫ ω, f (W2 ω) ∂P2 = ∫ ω, f (W1 ω) ∂P := by
    obtain ⟨m2, l2⟩ := hlim Ω2 P2 X2 F2 hC.input Xlim2 hC.scaleLimit
    obtain ⟨m1, l1⟩ := hlim Ω P X F hin Xlim hXl
    have hlawW : P2.map W2 = P.map W1 :=
      Q8_tested_ext _ _ m2 m1 fun t => (l2 t).trans (l1 t).symm
    rw [← integral_map (show AEMeasurable W2 P2 from m2) f.continuous.aestronglyMeasurable,
      ← integral_map (show AEMeasurable W1 P from m1) f.continuous.aestronglyMeasurable, hlawW]
  -- convergence on the coupling
  have hpin : ∀ᵐ ω ∂P2, ∀ i, Tendsto (fun k => latticePairing (M k) (fun x => Fl2 k x ω) (φ i))
      atTop (𝓝 (∫ x, F2 x ω * φ i x)) := by
    filter_upwards [hC.pinned] with ω hω i
    have hU := Metric.tendstoUniformlyOn_iff.1 (hω R)
    refine Metric.tendsto_nhds.2 fun e he => ?_
    set I : ℝ := ∫ x, |φ i x| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    filter_upwards [hU (e / (I + 1)) (div_pos he (by linarith))] with k hk
    have i1 := (Q8_tested_pairing (hM0 k) (hφi i) (hR i) (fun x => Fl2 k x ω)).1
    have i2 : Integrable fun x => F2 x ω * φ i x :=
      ((hC.input.pinned.continuous ω).mul (hφc i)).integrable_of_hasCompactSupport
        (hφ i).2.1.mul_left
    have hd : dist (latticePairing (M k) (fun x => Fl2 k x ω) (φ i)) (∫ x, F2 x ω * φ i x) ≤
        e / (I + 1) * I := by
      change dist (∫ z, Fl2 k (cell (M k) z) ω * φ i z) _ ≤ _
      rw [dist_eq_norm, ← integral_sub i1 i2, hI, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((hφi i).abs.const_mul _) (ae_of_all _ fun z => ?_)
      rw [← sub_mul, norm_mul, Real.norm_eq_abs (φ i z)]
      by_cases hz : φ i z = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h := hk z (by rw [Metric.mem_closedBall, dist_zero_right]; exact hR i z hz)
      rw [dist_comm, dist_eq_norm] at h
      exact h.le
    refine hd.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left (lt_add_one I) he
  set A : ℕ → Ω2 → Fin m → ℝ := fun k ω i =>
    latticePairing (M k) (fun x => h2' k (Vsc χ (M k)) x ω) (φ i) with hA
  have hvec := Transfer_pi (P := P2) (Z := A) (Zl := fun ω i => Xlim2 (φ i) ω) fun i =>
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hC.fine (φ i) (hφ i))
  obtain ⟨ns, hns, hae⟩ := hvec.exists_seq_tendsto_ae
  have hV2t : ∀ᵐ ω ∂P2, Tendsto (fun j => V2 (ns j) ω) atTop (𝓝 (W2 ω)) := by
    filter_upwards [hae, hpin] with ω h1ω h2ω
    refine tendsto_pi_nhds.2 fun i => ?_
    have h := (tendsto_pi_nhds.1 h1ω i).add ((h2ω i).comp hns.tendsto_atTop)
    refine h.congr fun j => ?_
    have e : V2 (ns j) ω i = A (ns j) ω i +
        latticePairing (M (ns j)) (fun x => Fl2 (ns j) x ω) (φ i) := by
      simp only [hV2, hA]
      rw [(Q8_tested_pairing (hM0 _) (hφi i) (hR i) _).2,
        (Q8_tested_pairing (hM0 _) (hφi i) (hR i) _).2,
        (Q8_tested_pairing (hM0 _) (hφi i) (hR i) _).2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        unfold YN
        ring
    rw [e]
    rfl
  have hfin : Tendsto (fun j => ∫ ω, f (V2 (ns j) ω) ∂P2) atTop (𝓝 (∫ ω, f (W2 ω) ∂P2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun j => (f.continuous.measurable.comp (hV2m _)).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all _ fun ω => f.norm_coe_le_norm _) ?_
    filter_upwards [hV2t] with ω hω
    exact (f.continuous.tendsto _).comp hω
  rw [hW12] at hfin
  have hge : ε ≤ |(∫ ω, f (W1 ω) ∂P) - ∫ ω, f (W1 ω) ∂P| := by
    refine ge_of_tendsto' ((hfin.sub_const _).abs) fun j => ?_
    rw [hV12]
    exact (hbig (s (ns j))).le
  rw [sub_self, abs_zero] at hge
  exact absurd hε (not_lt.2 hge)

end D4

#print axioms D4.Q8_tested_holds
