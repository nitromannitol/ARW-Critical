/- The bound on the lattice passes to the limit: the pairing of `W(T)` with the tests
`φ_ε^x` is bounded in `L²` uniformly in `ε`. -/
import D4.Stage3.Pieces
import D4.Stage2.All2
import D4.Proofs.Shared.CouplingData

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma SH2b_limitBound_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → ℝ} (hu : MemLp u 2 P) : ‖hu.toLp u‖ ^ 2 = ∫ ω, u ω ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with ω hω
  rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A limit in `L¹` of variables with bounded second moments has the same bound. -/
private lemma SH2b_limitBound_fatou {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C : ℝ} (h : TendstoL1 P f g)
    (hb : ∀ᶠ k in atTop, MemLp (f k) 2 P ∧ ∫ ω, f k ω ^ 2 ∂P ≤ C) :
    MemLp g 2 P ∧ ∫ ω, g ω ^ 2 ∂P ≤ C := by
  obtain ⟨hf, hg, ht⟩ := h
  have hC : 0 ≤ C := by
    obtain ⟨k, -, hk⟩ := hb.exists
    exact (integral_nonneg fun ω => sq_nonneg _).trans hk
  have hmeas : TendstoInMeasure P f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ht
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hle : ∀ᶠ j in atTop, eLpNorm (f (ns j)) 2 P ≤ ENNReal.ofReal (Real.sqrt C) := by
    filter_upwards [hns.tendsto_atTop.eventually hb] with j hj
    rw [← ENNReal.ofReal_toReal hj.1.eLpNorm_ne_top, ← Lp.norm_toLp _ hj.1]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rw [SH2b_limitBound_norm]
    exact hj.2
  have hge : eLpNorm g 2 P ≤ ENNReal.ofReal (Real.sqrt C) :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun j => (hf (ns j)).aestronglyMeasurable) g
      hg.aestronglyMeasurable hae).trans
      (liminf_le_of_frequently_le' hle.frequently)
  have h2 : MemLp g 2 P := hge.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h2, ?_⟩
  have h3 : ‖h2.toLp g‖ ≤ Real.sqrt C := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hge
  rw [← SH2b_limitBound_norm h2]
  calc ‖h2.toLp g‖ ^ 2 ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = C := Real.sq_sqrt hC

theorem SH2b_limitBound_holds : SH2b_limitBound := by
  intro h2a χ hχ Ω _ P _ X F hin Xlim D v W hc T hT φ hφ x
  obtain ⟨c0, hR12⟩ := R12_tested_proved χ hχ T hT
  obtain ⟨C, hC⟩ := h2a χ hχ T hT φ hφ x
  obtain ⟨t, Ω1, _, P1, _, h, Fl, X1, F1, Xlim1, D1, v1, W1, hcd, hc1⟩ :=
    CouplingData_exists ConstructionExists_proved S14_coupling_proved M04_properties_proved
      χ hχ (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w, φ w ≠ 0 → ‖w‖ ≤ R := by
    obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨max R 0, le_max_right _ _, fun w hw => le_trans ?_ (le_max_left R 0)⟩
    have := hR (subset_tsupport φ hw)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  set K : Set E4 := Metric.closedBall x R with hKdef
  have hK : IsCompact K := isCompact_closedBall x R
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨wA, hlim, -⟩ := hc1.limits T hT
  have hW : Integrable (fun q : Ω1 × E4 => W1 T q.1 q.2) (P1.prod (volume.restrict K)) :=
    memLp_one_iff_integrable.1 (hlim K hK).2.2.1
  set I : ℝ := ∫ w, φ w with hI
  refine ⟨2 * C + 2 * (c0 * I) ^ 2, fun ε hε hε1 => ?_⟩
  set ψ : E4 → ℝ := shrink ε x φ with hψdef
  have hψ : IsTestFn Set.univ ψ := isTestFn_shrink hφ hε x
  have hψK : ∀ z, z ∉ K → ψ z = 0 := by
    intro z hz
    by_contra hne
    have h1 : φ (ε⁻¹ • (z - x)) ≠ 0 := by
      intro h0
      exact hne (by simp only [hψdef, shrink, h0, mul_zero])
    have h2 := hR _ h1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε] at h2
    refine hz ?_
    rw [hKdef, Metric.mem_closedBall, dist_eq_norm]
    exact h2.trans (mul_le_of_le_one_left hR0 hε1)
  have hg := SH2b_limitBound_fatou (C := C) (hR12 Ω1 P1 _ h Fl X1 F1 Xlim1 D1 hcd v1 W1 hc1 ψ hψ)
    (by
      filter_upwards [hcd.coupling.large.eventually hC] with k hk
      exact hk ε hε hε1 Ω1 P1 (h k) (Fl k) (hcd.coupling.lattice k))
  set g : Ω1 → ℝ := fun ω => ∫ z, (c0 + W1 T ω z) * ψ z with hgdef
  set Z : Ω1 → ℝ := fun ω => ∫ z, W1 T ω z * ψ z with hZdef
  have hZg : Z =ᵐ[P1] fun ω => g ω - c0 * I := by
    filter_upwards [hW.prod_right_ae] with ω hω
    have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
    obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
    have h1 : IntegrableOn (fun z => W1 T ω z * ψ z) K :=
      hω.mul_bdd (c := M) hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hM)
    have h2 : Integrable (fun z => W1 T ω z * ψ z) :=
      h1.integrable_of_forall_notMem_eq_zero fun z hz => by rw [hψK z hz, mul_zero]
    have h3 : g ω = c0 * I + Z ω := by
      simp only [hgdef, hZdef, add_mul]
      rw [integral_add (hψi.const_mul c0) h2, integral_const_mul, hψdef,
        integral_shrink φ hε x]
    rw [h3]
    ring
  have hZ2 : MemLp Z 2 P1 := (hg.1.sub (memLp_const (c0 * I))).ae_eq hZg.symm
  have hZb : ∫ ω, Z ω ^ 2 ∂P1 ≤ 2 * C + 2 * (c0 * I) ^ 2 := by
    have hi : Integrable (fun ω => 2 * g ω ^ 2 + 2 * (c0 * I) ^ 2) P1 :=
      (hg.1.integrable_sq.const_mul 2).add (integrable_const _)
    refine (integral_mono_ae hZ2.integrable_sq hi ?_).trans ?_
    · filter_upwards [hZg] with ω hω
      rw [hω]
      nlinarith [sq_nonneg (g ω + c0 * I)]
    · rw [integral_add (hg.1.integrable_sq.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      linarith [hg.2]
  -- the same law on the given space
  have hlaw := (NG02_jointLaw_proved χ hχ Ω P X F hin Xlim D v W hc Ω1 P1 X1 F1
    hcd.coupling.input Xlim1 D1 v1 W1 hc1).1 1 (fun _ => T) (fun _ => ψ) (fun _ => hT)
    (fun _ => ⟨hψ.1.continuous, hψ.2.1⟩) 0 Fin.elim0 (fun k => k.elim0) 0 Fin.elim0
    (fun k => k.elim0)
  have hid : IdentDistrib (fun ω => ∫ z, W T ω z * ψ z) Z P P1 :=
    hlaw.comp ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst)
  refine ⟨hid.memLp_iff.2 hZ2, ?_⟩
  exact ((hid.comp (measurable_id.pow_const 2)).integral_eq).le.trans hZb

end D4
