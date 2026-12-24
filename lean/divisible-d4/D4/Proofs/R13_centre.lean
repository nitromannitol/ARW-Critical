-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The centring (l.1510-1523): the mean odometer, centred by `m`, converges to
`c_0 + \bar W(T)`, and `E W(T,x)` does not depend on `x`.

The convergence of the pairings in `L¹` gives the convergence of their means.  On
the lattice the mean on a test `φ` is `(E u_j(0) - m) ∫ φ`.
-/
import D4.Pieces.Removal
import D4.Pieces.Scales
import Sandpile.Support.TightD4Covariance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The cells met by the support of a compactly supported function. -/
private lemma R13_centre_cells (N : ℝ) (φ : E4 → ℝ) (hc : HasCompactSupport φ) :
    ∃ s : Finset Z4, ∀ z, φ z ≠ 0 → cell N z ∈ s := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E4)
  refine ⟨Fintype.piFinset fun _ => Finset.Icc ⌊-(|N| * R)⌋ ⌊|N| * R⌋, fun z hz => ?_⟩
  have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR (subset_tsupport φ hz))
  refine Fintype.mem_piFinset.2 fun i => ?_
  have hi : |N * z i| ≤ |N| * R := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hzR) (abs_nonneg N)
    exact PiLp.norm_apply_le z i
  obtain ⟨h1, h2⟩ := abs_le.1 hi
  exact Finset.mem_Icc.2 ⟨Int.floor_mono h1, Int.floor_mono h2⟩

/-- A lattice pairing is a finite sum over the cells. -/
private lemma R13_centre_pairing (N : ℝ) (φ : E4 → ℝ) (hφ : Integrable φ) (s : Finset Z4)
    (hs : ∀ z, φ z ≠ 0 → cell N z ∈ s) (g : Z4 → ℝ) :
    latticePairing N g φ = ∑ x ∈ s, g x * ∫ z in cell N ⁻¹' {x}, φ z := by
  classical
  have hcell : Measurable (cell N) := by
    refine measurable_pi_iff.2 fun i => Int.measurable_floor.comp ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).measurable).const_mul N
  have hm : ∀ x : Z4, MeasurableSet (cell N ⁻¹' {x}) := fun x =>
    hcell (measurableSet_singleton x)
  have e : ∀ z, embed N g z * φ z = ∑ x ∈ s, g x * (cell N ⁻¹' {x}).indicator φ z := by
    intro z
    show g (cell N z) * φ z = _
    by_cases hz : φ z = 0
    · rw [hz, mul_zero]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [Set.indicator_apply]
      split <;> simp [hz]
    · rw [Finset.sum_eq_single (cell N z)]
      · rw [Set.indicator_of_mem (show z ∈ cell N ⁻¹' {cell N z} from rfl)]
      · intro x _ hx
        rw [Set.indicator_of_notMem (show z ∉ cell N ⁻¹' {x} from fun h => hx h.symm), mul_zero]
      · intro h
        exact absurd (hs z hz) h
  unfold latticePairing
  simp_rw [e]
  rw [integral_finsetSum _ fun x _ => (hφ.indicator (hm x)).const_mul _]
  exact Finset.sum_congr rfl fun x _ => by rw [integral_const_mul, integral_indicator (hm x)]

theorem R13_centre_holds (h2 : S15_representation) : R13_centre := by
  intro χ hχ T hT c0 Ω _ P _ Nk h Fl X F Xlim D hC v W hW hL
  set j : ℕ → ℕ := fun k => ⌊T * Nk k ^ 2⌋₊ with hj
  set m : ℕ → ℝ := fun k => Sandpile.meanOdometer (massesLaw nuStar) (j k) with hm
  set ml : ℕ → ℝ := fun k => mlat (Vsc χ (Nk k)) with hml
  have hstar : 0 < nuStar := by
    unfold nuStar
    positivity
  -- the mean at one site
  have hsite : ∀ (k : ℕ) (x : Z4),
      Integrable (fun ω => Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x) P ∧
      ∫ ω, Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x ∂P = m k := by
    intro k x
    have hin := hC.coupling.lattice k
    have hLh : Integrable (h k (Vsc χ (Nk k)) x) P :=
      ((hin.gaussian.hasGaussianLaw_eval (Sum.inl (Vsc χ (Nk k), x))).memLp_two).integrable
        one_le_two
    have hLF : Integrable (Fl k x) P :=
      ((hin.gaussian.hasGaussianLaw_eval (Sum.inr x)).memLp_two).integrable one_le_two
    have hY : Integrable (fun ω => YN χ (Nk k) (h k) (Fl k) ω x) P := hLh.add hLF
    have hY0 : ∫ ω, YN χ (Nk k) (h k) (Fl k) ω x ∂P = 0 := by
      unfold YN
      rw [integral_add hLh hLF, hin.centred_h, hin.centred_F, add_zero]
    have hid := (h2 χ hχ (Nk k) (hC.coupling.one_le k) Ω P (h k) (Fl k) hin nuStar hstar
      (j k)).comp (measurable_pi_apply x)
    have hpos : Integrable (fun z : ℝ => max z 0) (gaussianReal 0 (nuStar ^ 2).toNNReal) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).pos_part
    have hu : Integrable (fun σ => Sandpile.odometer σ (j k) x) (massesLaw nuStar) := by
      unfold massesLaw
      exact Sandpile.Support.integrable_odometer _ hpos (by norm_num) _ _
    have humean : ∫ σ, Sandpile.odometer σ (j k) x ∂(massesLaw nuStar) = m k := by
      show _ = Sandpile.meanOdometer (massesLaw nuStar) (j k)
      unfold massesLaw
      exact Sandpile.Support.integral_odometer_eq _ (by norm_num) _ _
    have e : ((fun f : Z4 → ℝ => f x) ∘ fun ω y => nuStar / nuStar *
          (Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) y - YN χ (Nk k) (h k) (Fl k) ω y))
        = fun ω => Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x
            - YN χ (Nk k) (h k) (Fl k) ω x := by
      funext ω
      simp [div_self hstar.ne']
    rw [e] at hid
    have hd := hid.integrable_iff.1 hu
    have hdm : ∫ ω, (Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x
        - YN χ (Nk k) (h k) (Fl k) ω x) ∂P = m k := hid.integral_eq.symm.trans humean
    have es : (fun ω => Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x)
        = fun ω => (Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x
            - YN χ (Nk k) (h k) (Fl k) ω x) + YN χ (Nk k) (h k) (Fl k) ω x := by
      funext ω
      ring
    rw [es]
    refine ⟨hd.add hY, ?_⟩
    rw [integral_add hd hY, hdm, hY0, add_zero]
  -- the fields `W(T, ·)`
  set wbar : E4 → ℝ := fun x => ∫ ω, W T ω x ∂P with hwbar
  have hWK : ∀ K : Set E4, IsCompact K →
      Integrable (fun q : Ω × E4 => W T q.1 q.2) (P.prod (volume.restrict K)) := by
    intro K hK
    obtain ⟨wA, hlim, _⟩ := hW.limits T hT
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact ((hlim K hK).2.2.1).integrable le_rfl
  have hloc : LocallyIntegrable wbar := by
    rw [locallyIntegrable_iff]
    intro K hK
    exact (hWK K hK).integral_prod_right
  -- the means of the pairings
  have key : ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      Tendsto (fun k => (m k - ml k) * ∫ x, φ x) atTop (𝓝 (∫ x, (c0 + wbar x) * φ x)) := by
    intro φ hφ
    have hφc : Continuous φ := hφ.1.continuous
    have hφs : HasCompactSupport φ := hφ.2.1
    have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφs
    obtain ⟨hfi, hgi, ht⟩ := hL φ hφ
    have hlhs : ∀ k, ∫ ω, latticePairing (Nk k) (fun x =>
        Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - ml k) φ ∂P = (m k - ml k) * ∫ x, φ x := by
      intro k
      obtain ⟨s, hs⟩ := R13_centre_cells (Nk k) φ hφs
      set cx : Z4 → ℝ := fun x => ∫ z in cell (Nk k) ⁻¹' {x}, φ z with hcx
      have hone : ∑ x ∈ s, cx x = ∫ x, φ x := by
        have := R13_centre_pairing (Nk k) φ hφi s hs fun _ => 1
        simp only [one_mul] at this
        rw [hcx, ← this]
        unfold latticePairing embed
        simp only [one_mul]
      have hint : ∀ x, Integrable
          (fun ω => (Sval (YN χ (Nk k) (h k) (Fl k) ω) (j k) x - ml k) * cx x) P := fun x =>
        ((hsite k x).1.sub (integrable_const _)).mul_const _
      simp_rw [R13_centre_pairing (Nk k) φ hφi s hs]
      rw [integral_finsetSum _ fun x _ => hint x, ← hone, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_mul_const, integral_sub (hsite k x).1 (integrable_const _), (hsite k x).2,
        integral_const, probReal_univ, one_smul]
    have hlimit := tendsto_integral_of_L1' _ (Eventually.of_forall hfi) ht
    have hrhs : ∫ ω, (∫ x, (c0 + W T ω x) * φ x) ∂P = ∫ x, (c0 + wbar x) * φ x := by
      obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : E4)
      set K : Set E4 := Metric.closedBall 0 R with hKdef
      have hK : IsCompact K := isCompact_closedBall _ _
      have hφ0 : ∀ x ∉ K, φ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hR h)
      obtain ⟨C, hCφ⟩ := hφs.exists_bound_of_continuous hφc
      have hWφ : Integrable (fun q : Ω × E4 => W T q.1 q.2 * φ q.2) (P.prod volume) := by
        have h1 : Integrable (fun q : Ω × E4 => W T q.1 q.2 * φ q.2)
            (P.prod (volume.restrict K)) :=
          (hWK K hK).mul_bdd (c := C) (hφc.measurable.comp measurable_snd).aestronglyMeasurable
            (Eventually.of_forall fun q => hCφ q.2)
        have h3 : P.prod (volume.restrict K) = (P.prod volume).restrict (Set.univ ×ˢ K) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [h3] at h1
        refine IntegrableOn.integrable_of_forall_notMem_eq_zero h1 fun q hq => ?_
        rw [hφ0 q.2 fun h => hq ⟨Set.mem_univ _, h⟩, mul_zero]
      have hprod : Integrable (Function.uncurry fun ω x => (c0 + W T ω x) * φ x)
          (P.prod volume) := by
        have e : (Function.uncurry fun ω x => (c0 + W T ω x) * φ x)
            = fun q : Ω × E4 => c0 * φ q.2 + W T q.1 q.2 * φ q.2 := by
          funext q
          simp only [Function.uncurry]
          ring
        rw [e]
        exact ((integrable_const c0).mul_prod hφi).add hWφ
      rw [integral_integral_swap hprod]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ x : E4, x ∈ K → Integrable (fun ω => W T ω x) P :=
        (ae_restrict_iff' hK.measurableSet).1 (hWK K hK).prod_left_ae
      filter_upwards [hae] with x hx
      by_cases hxK : x ∈ K
      · rw [integral_mul_const, integral_add (integrable_const _) (hx hxK), integral_const,
          probReal_univ, one_smul]
      · simp [hφ0 x hxK]
    rw [hrhs] at hlimit
    exact hlimit.congr hlhs
  -- one test of integral one, then every test
  let bump : ContDiffBump (0 : E4) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbump : IsTestFn Set.univ (bump.normed volume) :=
    ⟨bump.contDiff_normed, bump.hasCompactSupport_normed, Set.subset_univ _⟩
  set L : ℝ := ∫ x, (c0 + wbar x) * bump.normed volume x with hLdef
  have hlim : Tendsto (fun k => m k - ml k) atTop (𝓝 L) := by
    have := key _ hbump
    simpa only [bump.integral_normed, mul_one] using this
  have hall : ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
      ∫ x, (c0 + wbar x) * φ x = L * ∫ x, φ x := fun φ hφ =>
    tendsto_nhds_unique (key φ hφ) (hlim.mul_const _)
  have hloc' : LocallyIntegrable fun x => c0 + wbar x - L :=
    ((locallyIntegrable_const c0).add hloc).sub (locallyIntegrable_const L)
  have hzero : ∀ᵐ x : E4, c0 + wbar x - L = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc' fun g hg hgs => ?_
    have hgt : IsTestFn Set.univ g := ⟨hg, hgs, Set.subset_univ _⟩
    have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgs
    have h1 : Integrable fun x => (c0 + wbar x) * g x := by
      have := ((locallyIntegrable_const c0).add hloc).integrable_smul_left_of_hasCompactSupport
        hg.continuous hgs
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp [mul_comm]
    have e : (fun x => g x • (c0 + wbar x - L))
        = fun x => (c0 + wbar x) * g x - L * g x := by
      funext x
      rw [smul_eq_mul]
      ring
    rw [e, integral_sub h1 (hgi.const_mul L), integral_const_mul, hall g hgt, sub_self]
  refine ⟨L - c0, ?_, ?_⟩
  · filter_upwards [hzero] with x hx
    show wbar x = L - c0
    linarith
  · rw [add_sub_cancel]
    exact hlim

end D4
