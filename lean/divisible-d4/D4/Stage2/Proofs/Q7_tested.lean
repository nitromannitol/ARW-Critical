import D4.Stage2.Large
import D4.Proofs.Shared.CouplingData

/-! eq:large against finitely many tests orthonormal in `L²(U)` (l.1912-1922): on a
coupling the pairings of the lattice field converge to those of `W(T)`, Bessel bounds them
by eq:largeS, and Fatou passes the bound to the limit; the joint law moves it to every
space. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Bessel's inequality for finitely many orthonormal functions. -/
private lemma Q7_tested_bessel {μ : Measure E4} {m : ℕ} {φ : Fin m → E4 → ℝ} {d : E4 → ℝ}
    (hd : MemLp d 2 μ) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (hon : ∀ i k, ∫ x, φ i x * φ k x ∂μ = if i = k then 1 else 0) :
    ∑ i, (∫ x, d x * φ i x ∂μ) ^ 2 ≤ ∫ x, d x ^ 2 ∂μ := by
  set c : Fin m → ℝ := fun i => ∫ x, d x * φ i x ∂μ with hc
  set p : E4 → ℝ := fun x => ∑ i, c i * φ i x with hp
  have hpL : MemLp p 2 μ := memLp_finsetSum Finset.univ fun i _ => (hφ i).const_mul (c i)
  have hdφ : ∀ i, Integrable (fun x => d x * φ i x) μ := fun i => hd.integrable_mul (hφ i)
  have hφφ : ∀ i k, Integrable (fun x => φ i x * φ k x) μ := fun i k =>
    (hφ i).integrable_mul (hφ k)
  have h1 : ∫ x, d x * p x ∂μ = ∑ i, c i ^ 2 := by
    have : (fun x => d x * p x) = fun x => ∑ i, c i * (d x * φ i x) := by
      funext x
      rw [hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, integral_finsetSum _ fun i _ => (hdφ i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, sq]
  have h2 : ∫ x, p x ^ 2 ∂μ = ∑ i, c i ^ 2 := by
    have : (fun x => p x ^ 2) = fun x => ∑ i, ∑ k, (c i * c k) * (φ i x * φ k x) := by
      funext x
      rw [hp, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      (hφφ i k).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (hφφ i k).const_mul _]
    simp only [integral_const_mul, hon, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ i), sq]
  have h3 : 0 ≤ ∫ x, (d x - p x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h4 : ∫ x, (d x - p x) ^ 2 ∂μ
      = ∫ x, d x ^ 2 ∂μ - 2 * ∫ x, d x * p x ∂μ + ∫ x, p x ^ 2 ∂μ := by
    have hdp : Integrable (fun x => d x * p x) μ := hd.integrable_mul hpL
    have : (fun x => (d x - p x) ^ 2) = fun x => d x ^ 2 - 2 * (d x * p x) + p x ^ 2 := by
      funext x
      ring
    have h5 : Integrable (fun x => d x ^ 2 - 2 * (d x * p x)) μ :=
      hd.integrable_sq.sub (hdp.const_mul 2)
    rw [this, integral_add h5 hpL.integrable_sq,
      integral_sub hd.integrable_sq (hdp.const_mul 2), integral_const_mul]
  rw [h4, h1, h2] at h3
  linarith

/-- The squared `L²` norm as an integral of squares. -/
private lemma Q7_tested_norm {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem Q7_tested_holds (main : MainTheorem) (m04 : M04_properties) (s14 : S14_coupling)
    (r12 : R12_tested) (ng02 : NG02_jointLaw) (q7 : Q7_lattice) : Q7_tested := by
  intro χ hχ U hU w hw
  obtain ⟨C0, hC0⟩ := q7 χ hχ U hU w hw
  set C : ℝ := max C0 0 with hC
  refine ⟨C, ?_⟩
  intro Ω _ P _ X F hin Xlim D v W hc T hT m φ hφ hon Z
  have hT0 : (0 : ℝ) < T := by linarith
  -- the tests with integral zero
  set ψ : Fin m → E4 → ℝ := fun i x => φ i x - w x * ∫ y in U, φ i y with hψ
  have hZ : ∀ i ω, Z i ω = ∫ x, W T ω x * ψ i x := fun i ω => rfl
  have hwc : Continuous w := hw.1.1.continuous
  have hwU : ∫ y in U, w y = 1 := hw.2.2
  have hφc : ∀ i, Continuous (φ i) := fun i => (hφ i).1.continuous
  have hψt : ∀ i, IsTestFn Set.univ (ψ i) := fun i =>
    ⟨(hφ i).1.sub (hw.1.1.mul contDiff_const), (hφ i).2.1.sub (hw.1.2.1.mul_right),
      Set.subset_univ _⟩
  have hφ0 : ∀ i x, x ∉ U → φ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((hφ i).2.2 h)
  have hw0 : ∀ x, x ∉ U → w x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hw.1.2.2 h)
  have hψ0 : ∀ i x, x ∉ U → ψ i x = 0 := fun i x hx => by
    simp only [hψ, hφ0 i x hx, hw0 x hx, zero_mul, sub_zero]
  have hφi : ∀ i, Integrable (φ i) := fun i =>
    (hφc i).integrable_of_hasCompactSupport (hφ i).2.1
  have hwi : Integrable w := hwc.integrable_of_hasCompactSupport hw.1.2.1
  have hψint : ∀ i, ∫ x, ψ i x = 0 := by
    intro i
    have h1 : ∫ y in U, φ i y = ∫ x, φ i x := setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => hφ0 i x hx
    have h2 : ∫ x, w x = 1 := by
      rw [← hwU]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hw0 x hx).symm
    simp only [hψ]
    rw [integral_sub (hφi i) (hwi.mul_const _), integral_mul_const, h2, one_mul, h1, sub_self]
  -- a coupling
  obtain ⟨t, Ω', _, P', _, h, Fl, X', F', Xlim', D', v', W', hcd, hc'⟩ :=
    CouplingData_exists main.construction_exists s14 m04 χ hχ (fun k => (k : ℝ))
      tendsto_natCast_atTop_atTop
  set N : ℕ → ℝ := fun k => (t k : ℝ) with hNdef
  have hN : Tendsto N atTop atTop := hcd.coupling.large
  set j : ℕ → ℕ := fun k => ⌊T * N k ^ 2⌋₊ with hj
  set Z' : Fin m → Ω' → ℝ := fun i ω => ∫ x, W' T ω x * ψ i x with hZ'
  set Zk : ℕ → Fin m → Ω' → ℝ := fun k i ω => latticePairing (N k) (fun x =>
    Sval (YN χ (N k) (h k) (Fl k) ω) (j k) x - mlat (Vsc χ (N k))) (ψ i) with hZk
  -- R12 on the coupling
  obtain ⟨c0, h12⟩ := r12 χ hχ T hT0
  have h12' := fun i => h12 Ω' P' N h Fl X' F' Xlim' D' hcd v' W' hc' (ψ i) (hψt i)
  have hfin : IsFiniteMeasure (volume.restrict (⋃ i, tsupport (ψ i))) :=
    isFiniteMeasure_restrict.2
      (isCompact_iUnion fun i => (hψt i).2.1.isCompact).measure_lt_top.ne
  obtain ⟨wA, hlim, -⟩ := hc'.limits T hT0
  have hWint : Integrable (fun q : Ω' × E4 => W' T q.1 q.2)
      (P'.prod (volume.restrict (⋃ i, tsupport (ψ i)))) :=
    memLp_one_iff_integrable.1
      (hlim _ (isCompact_iUnion fun i => (hψt i).2.1.isCompact)).2.2.1
  have hlimit : ∀ i, (fun ω => ∫ x, (c0 + W' T ω x) * ψ i x) =ᵐ[P'] Z' i := by
    intro i
    obtain ⟨B, hB⟩ := (hψt i).2.1.exists_bound_of_continuous (hψt i).1.continuous
    have hψi : Integrable (ψ i) :=
      (hψt i).1.continuous.integrable_of_hasCompactSupport (hψt i).2.1
    filter_upwards [hWint.prod_right_ae] with ω hω
    have h1 : IntegrableOn (fun x => W' T ω x * ψ i x) (⋃ i, tsupport (ψ i)) :=
      hω.mul_bdd (c := B) (hψt i).1.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have h2 : Integrable (fun x => W' T ω x * ψ i x) :=
      h1.integrable_of_forall_notMem_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩), mul_zero]
    simp only [hZ', add_mul]
    rw [integral_add (hψi.const_mul c0) h2, integral_const_mul, hψint i, mul_zero, zero_add]
  -- a subsequence along which all pairings converge a.e.
  have hmeas : TendstoInMeasure P' (fun k ω i => Zk k i ω) atTop (fun ω i => Z' i ω) := by
    have h1 : ∀ i, TendstoInMeasure P' (fun k => Zk k i) atTop (Z' i) := by
      intro i
      refine (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (h12' i).2.2).congr_right
        (hlimit i)
    intro ε hε
    have h2 : Tendsto (fun k => ∑ i, P' {ω | ε ≤ edist (Zk k i ω) (Z' i ω)}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => h1 i ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun k => ?_
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le P' _)
    intro ω hω
    rw [Set.mem_ofPred_eq, edist_pi_def] at hω
    obtain ⟨i, -, hi⟩ := (Finset.le_sup_iff (show ⊥ < ε from hε)).1 hω
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  -- the bound before the limit
  set S : ℕ → Ω' → ℝ≥0∞ := fun k ω => ∑ i, ENNReal.ofReal (Zk k i ω ^ 2) with hS
  set b : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (C * (N k ^ 2 / j k) ^ (1 / 5 : ℝ)) ^ 2 with hb
  have hbound : ∀ᶠ k in atTop, ∫⁻ ω, S k ω ∂P' ≤ b k := by
    have h1 : ∀ᶠ k in atTop, 1 ≤ (T - 64) * N k ^ 2 :=
      (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < T - 64)
        ((tendsto_pow_atTop two_ne_zero).comp hN)).eventually_ge_atTop 1
    filter_upwards [hN.eventually hC0, h1] with k hk hk1
    have hjk : 64 * N k ^ 2 ≤ (j k : ℝ) := by
      have h2 := Nat.lt_floor_add_one (T * N k ^ 2)
      simp only [hj]
      nlinarith
    obtain ⟨hd, hdn⟩ := hk Ω' P' (h k) (Fl k) (hcd.coupling.lattice k) (j k) hjk
    set d : Ω' × E4 → ℝ := fun q =>
      embed (N k) (Sval (YN χ (N k) (h k) (Fl k) q.1) (j k)) q.2 -
        ∫ y in U, embed (N k) (Sval (YN χ (N k) (h k) (Fl k) q.1) (j k)) y * w y with hddef
    have hUfin : IsFiniteMeasure (volume.restrict U) :=
      isFiniteMeasure_restrict.2 hU.1.2.1.measure_lt_top.ne
    have hsq := (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).1 hd
    have hae2 : ∀ᵐ ω ∂P', S k ω ≤ ∫⁻ x in U, ENNReal.ofReal (d (ω, x) ^ 2) := by
      filter_upwards [hsq.prod_right_ae, hd.aestronglyMeasurable.prodMk_left] with ω hω hωm
      have hdL : MemLp (fun x => d (ω, x)) 2 (volume.restrict U) :=
        (memLp_two_iff_integrable_sq hωm).2 hω
      set e : E4 → ℝ := embed (N k) (Sval (YN χ (N k) (h k) (Fl k) ω) (j k)) with he
      set cw : ℝ := ∫ y in U, e y * w y with hcw
      have heL : MemLp e 2 (volume.restrict U) := by
        have : e = fun x => d (ω, x) + cw := by
          funext x
          simp only [hddef, he, hcw, sub_add_cancel]
        rw [this]
        exact hdL.add (memLp_const cw)
      have hφL : ∀ i, MemLp (φ i) 2 (volume.restrict U) := fun i =>
        ((hφc i).memLp_of_hasCompactSupport (hφ i).2.1).restrict U
      have hwL : MemLp w 2 (volume.restrict U) :=
        (hwc.memLp_of_hasCompactSupport hw.1.2.1).restrict U
      have hpair : ∀ i, Zk k i ω = ∫ x in U, d (ω, x) * φ i x := by
        intro i
        have heφ : IntegrableOn (fun x => e x * φ i x) U := heL.integrable_mul (hφL i)
        have hew : IntegrableOn (fun x => e x * w x) U := heL.integrable_mul hwL
        have hψU : IntegrableOn (ψ i) U :=
          ((hψt i).1.continuous.integrable_of_hasCompactSupport (hψt i).2.1).integrableOn
        have heψe : (fun x => e x * ψ i x)
            = fun x => e x * φ i x - e x * w x * ∫ y in U, φ i y := by
          funext x
          simp only [hψ]
          ring
        have heψ : IntegrableOn (fun x => e x * ψ i x) U := by
          rw [heψe]
          exact heφ.sub (hew.mul_const _)
        set mm : ℝ := mlat (Vsc χ (N k)) with hmm
        have h1 : Zk k i ω = ∫ x in U, (e x - mm) * ψ i x := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero
            fun x hx => by rw [hψ0 i x hx, mul_zero]]
          rfl
        have h2 : ∫ x in U, ψ i x = 0 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hψ0 i), hψint i]
        have h3 : ∫ x in U, (e x - mm) * ψ i x = ∫ x in U, e x * ψ i x := by
          simp only [sub_mul]
          rw [integral_sub heψ (hψU.const_mul mm), integral_const_mul, h2, mul_zero, sub_zero]
        have h4 : (fun x => d (ω, x) * φ i x) = fun x => e x * φ i x - cw * φ i x := by
          funext x
          simp only [hddef, he, hcw, sub_mul]
        have h5 : IntegrableOn (φ i) U := (hφi i).integrableOn
        rw [h1, h3, heψe, h4, integral_sub heφ (hew.mul_const _),
          integral_sub heφ (h5.const_mul cw), integral_mul_const, integral_const_mul]
      have hbes := Q7_tested_bessel hdL hφL hon
      have h6 : ∫⁻ x in U, ENNReal.ofReal (d (ω, x) ^ 2)
          = ENNReal.ofReal (∫ x in U, d (ω, x) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ fun x => sq_nonneg _)).symm
      rw [h6, hS]
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hpair]
      exact hbes
    calc ∫⁻ ω, S k ω ∂P'
        ≤ ∫⁻ ω, ∫⁻ x in U, ENNReal.ofReal (d (ω, x) ^ 2) ∂volume ∂P' := lintegral_mono_ae hae2
      _ = ∫⁻ q, ENNReal.ofReal (d q ^ 2) ∂P'.prod (volume.restrict U) :=
          (lintegral_prod _ hsq.aemeasurable.ennreal_ofReal).symm
      _ = eLpNorm d 2 (P'.prod (volume.restrict U)) ^ 2 :=
          (Q7_tested_norm _ _ hd.aestronglyMeasurable).symm
      _ ≤ b k := by
          refine pow_le_pow_left' (hdn.trans (ENNReal.ofReal_le_ofReal ?_)) 2
          exact mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _)
  -- the limit of the bound
  have hblim : Tendsto b atTop (𝓝 (ENNReal.ofReal (C * T ^ (-(1 / 5 : ℝ))) ^ 2)) := by
    have hN2 : Tendsto (fun k => N k ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hN
    have h1 : Tendsto (fun k => (j k : ℝ) / N k ^ 2) atTop (𝓝 T) :=
      (tendsto_nat_floor_mul_div_atTop hT0.le).comp hN2
    have h2 : Tendsto (fun k => N k ^ 2 / j k) atTop (𝓝 T⁻¹) :=
      (h1.inv₀ hT0.ne').congr fun k => inv_div _ _
    have h3 : Tendsto (fun k => (N k ^ 2 / j k) ^ (1 / 5 : ℝ)) atTop
        (𝓝 (T ^ (-(1 / 5 : ℝ)))) := by
      rw [Real.rpow_neg hT0.le, ← Real.inv_rpow hT0.le]
      exact h2.rpow_const (Or.inr (by norm_num))
    exact (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (ENNReal.tendsto_ofReal (h3.const_mul C))
  -- Fatou
  have hZ'm : ∀ i, AEStronglyMeasurable (Z' i) P' := fun i =>
    (h12' i).2.1.aestronglyMeasurable.congr (hlimit i)
  have hsum : ∫⁻ ω, ∑ i, ENNReal.ofReal (Z' i ω ^ 2) ∂P'
      ≤ ENNReal.ofReal (C * T ^ (-(1 / 5 : ℝ))) ^ 2 := by
    have h1 : ∀ᵐ ω ∂P', ∑ i, ENNReal.ofReal (Z' i ω ^ 2) = liminf (fun n => S (ns n) ω) atTop := by
      filter_upwards [hae] with ω hω
      refine (Tendsto.liminf_eq ?_).symm
      refine tendsto_finsetSum _ fun i _ => ENNReal.tendsto_ofReal ?_
      exact ((tendsto_pi_nhds.1 hω) i).pow 2
    have hSm : ∀ n, AEMeasurable (S (ns n)) P' := fun n =>
      Finset.aemeasurable_fun_sum _ fun i _ =>
        (((h12' i).1 (ns n)).aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_congr_ae h1]
    refine (lintegral_liminf_le' hSm).trans ?_
    have h2 : Tendsto (fun n => b (ns n)) atTop
        (𝓝 (ENNReal.ofReal (C * T ^ (-(1 / 5 : ℝ))) ^ 2)) := hblim.comp hns.tendsto_atTop
    rw [← h2.liminf_eq]
    exact liminf_le_liminf (hns.tendsto_atTop.eventually hbound)
  have hZ'2 : ∀ i, MemLp (Z' i) 2 P' := by
    intro i
    refine (memLp_two_iff_integrable_sq (hZ'm i)).2 ⟨(hZ'm i).pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_)
      (hsum.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    exact Finset.single_le_sum (f := fun i => ENNReal.ofReal (Z' i ω ^ 2))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  have hsum' : ∑ i, ∫ ω, Z' i ω ^ 2 ∂P' ≤ (C * T ^ (-(1 / 5 : ℝ))) ^ 2 := by
    have h0 : 0 ≤ C * T ^ (-(1 / 5 : ℝ)) :=
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hT0.le _)
    have h1 : ∫⁻ ω, ∑ i, ENNReal.ofReal (Z' i ω ^ 2) ∂P'
        = ENNReal.ofReal (∑ i, ∫ ω, Z' i ω ^ 2 ∂P') := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _,
        lintegral_finsetSum' _ fun i _ => ((hZ'm i).aemeasurable.pow_const 2).ennreal_ofReal]
      exact Finset.sum_congr rfl fun i _ =>
        (ofReal_integral_eq_lintegral_ofReal (hZ'2 i).integrable_sq
          (ae_of_all _ fun ω => sq_nonneg _)).symm
    rw [h1, ← ENNReal.ofReal_pow h0] at hsum
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsum
  -- back to the given space
  have hlaw := (ng02 χ hχ Ω P X F hin Xlim D v W hc Ω' P' X' F' hcd.coupling.input Xlim' D' v'
    W' hc').1 m (fun _ => T) ψ (fun _ => hT0)
    (fun i => ⟨(hψt i).1.continuous, (hψt i).2.1⟩) 0 (fun k => k.elim0) (fun k => k.elim0)
    0 (fun k => k.elim0) (fun k => k.elim0)
  have hlaw_i : ∀ i, IdentDistrib (Z i) (Z' i) P P' := fun i =>
    hlaw.comp ((measurable_pi_apply i).comp measurable_fst)
  refine ⟨fun i => (hlaw_i i).memLp_iff.2 (hZ'2 i), ?_⟩
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hsum'
  exact ((hlaw_i i).pow (n := 2)).integral_eq

end D4

#print axioms D4.Q7_tested_holds
