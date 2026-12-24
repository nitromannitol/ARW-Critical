-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Convergence in distribution of finitely many tests (l.1506-1524).
-/
import D4.Proofs.Shared.Pairing

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem R14_finiteDim_holds (s11 : S11_scaleLimit) (s13 : S13_pinnedGrowth)
    (s14 : S14_coupling) (s15 : S15_representation) (m03 : M03_limit) (m04 : M04_properties)
    (h01 : H01_finitePoints) (h02 : H02_finiteContinuous) (h04 : H04_unique)
    (h07 : H07_measurable) (c21 : C21_coefficients) (c26 : C26_chargeLimit)
    (e12 : E12_evolutionLimit) (r04 : R04_finite) (r05 : R05_pinned) (r10 : R10_limits)
    (r11 : R11_transfer) (r12 : R12_tested) (r13 : R13_centre) (r17 : R17_lawBounds) :
    R14_finiteDim := by
  intro ν hν T hT χ hχ Ω _ P _ X F hin Xlim D v W hc m φ hφ
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  obtain ⟨c0, h12⟩ := r12 χ hχ T hT
  have hmul : Measurable fun u : Fin m → ℝ => fun i => ν / nuStar * u i :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply i).const_mul _
  have hZm : AEMeasurable (fun ω i => ν / nuStar * limitPairing P F Xlim W T (φ i) ω) P := by
    have h := (r11 χ hχ Ω P X F hin Xlim D v W hc Ω P X F hin Xlim D v W hc T hT m φ
      hφ).aemeasurable_fst
    exact hmul.comp_aemeasurable h
  have hXm : ∀ N : ℝ, AEMeasurable (fun (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
      latticePairing N (fun x => Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x -
        Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) (φ i)) (massesLaw ν) := by
    intro N
    refine (measurable_pi_iff.2 fun i => ?_).aemeasurable
    exact Pairing_meas N (hφ i) _ fun x => (Sandpile.measurable_odometer _ x).sub_const _
  refine ⟨hXm, hZm, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hns.eventually_ge_atTop 1)
  obtain ⟨s, hs, Ω', _, P', _, h, Fl, X', F', Xlim', hcoup⟩ := s14 χ hχ
    (fun k => ns (k + K)) (hns.comp (tendsto_add_atTop_nat K))
    (fun k => hK _ (Nat.le_add_left K k))
  refine ⟨fun k => s k + K, ?_⟩
  obtain ⟨Nk, hNk⟩ : ∃ Nk : ℕ → ℝ, Nk = fun k => ns (s k + K) := ⟨_, rfl⟩
  rw [← hNk] at hcoup
  obtain ⟨Xl, D', v', W', hc'⟩ := construction_of_pieces s11 s13 m03 m04 h01 h02 h04 h07 c21 c26
    e12 r04 r05 r10 r17 χ hχ Ω' P' X' F' hcoup.input
  have hmf := m04 χ hχ Ω' P' X' F' hcoup.input D' hc'.barrier
  have hgood : ∀ᵐ ω ∂P', ∀ b, 1 ≤ b → GoodMeasure (D' b ω) := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [hmf.1 b hb] with ω hω using fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h hb
  have hmono : ∀ᵐ ω ∂P', ∀ b b', 1 ≤ b → b ≤ b' → D' b ω ≤ D' b' ω := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun b' => ?_
    by_cases hb : 1 ≤ b ∧ b ≤ b'
    · filter_upwards [hmf.2.2.1 b b' hb.1 hb.2] with ω hω using fun _ _ => hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hb
  -- the coupling's own scale limit is the one the construction has to use
  have hc'' : IsConstruction P' X' F' Xl D' v' W' := hc'
  have hcd : CData χ Nk P' h Fl X' F' Xl D' := by
    refine ⟨⟨hcoup.large, hcoup.one_le, hcoup.lattice, hcoup.input, hc'.scaleLimit,
      hcoup.coarse, hcoup.pinned, fun ψ hψ => ?_⟩, hc'.barrier, hgood, hmono⟩
    have h1 := (hcoup.scaleLimit ψ hψ).2
    have h2 := (hc'.scaleLimit ψ hψ).2
    have h3 : Xlim' ψ =ᵐ[P'] Xl ψ := by
      have e1 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
      have e2 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h2
      exact tendstoInMeasure_ae_unique e1 e2
    refine (hcoup.fine ψ hψ).congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [h3] with ω hω
    rw [hω]
  have h12' := h12 Ω' P' Nk h Fl X' F' Xl D' hcd v' W' hc''
  obtain ⟨Wbar, hWbar, hmean⟩ := r13 χ hχ T hT c0 Ω' P' Nk h Fl X' F' Xl D' hcd v' W' hc''
    h12'
  -- the representation of the odometer on the coupling
  have hrep : ∀ k, IdentDistrib (fun σ x => Sandpile.odometer σ ⌊T * Nk k ^ 2⌋₊ x)
      (fun ω x => ν / nuStar * (Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x -
        YN χ (Nk k) (h k) (Fl k) ω x)) (massesLaw ν) P' := fun k =>
    s15 χ hχ (Nk k) (hcoup.one_le k) Ω' P' (h k) (Fl k) (hcoup.lattice k) ν hν _
  have hmeanν : ∀ k, Sandpile.meanOdometer (massesLaw ν) ⌊T * Nk k ^ 2⌋₊ =
      ν / nuStar * Sandpile.meanOdometer (massesLaw nuStar) ⌊T * Nk k ^ 2⌋₊ := by
    intro k
    have h1 := ((hrep k).comp (measurable_pi_apply 0)).integral_eq
    have h2 := ((s15 χ hχ (Nk k) (hcoup.one_le k) Ω' P' (h k) (Fl k) (hcoup.lattice k) nuStar
      hstar ⌊T * Nk k ^ 2⌋₊).comp (measurable_pi_apply 0)).integral_eq
    simp only [Function.comp_def, div_self hstar.ne', one_mul] at h1 h2
    unfold Sandpile.meanOdometer
    rw [h1, h2, integral_const_mul]
  have hid : ∀ k, IdentDistrib
      (fun (σ : Sandpile.Site 4 → ℝ) (i : Fin m) => latticePairing (Nk k) (fun x =>
        Sandpile.odometer σ ⌊T * Nk k ^ 2⌋₊ x -
          Sandpile.meanOdometer (massesLaw ν) ⌊T * Nk k ^ 2⌋₊) (φ i))
      (fun ω (i : Fin m) => latticePairing (Nk k) (fun x =>
        ν / nuStar * (Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x -
          YN χ (Nk k) (h k) (Fl k) ω x) -
          Sandpile.meanOdometer (massesLaw ν) ⌊T * Nk k ^ 2⌋₊) (φ i))
      (massesLaw ν) P' := by
    intro k
    refine (hrep k).comp (u := fun (f : Z4 → ℝ) (i : Fin m) => latticePairing (Nk k) (fun x =>
      f x - Sandpile.meanOdometer (massesLaw ν) ⌊T * Nk k ^ 2⌋₊) (φ i)) ?_
    exact measurable_pi_iff.2 fun i =>
      Pairing_meas _ (hφ i) _ fun x => (measurable_pi_apply x).sub_const _
  -- the four terms
  obtain ⟨term, hterm⟩ : ∃ f : Fin m × Fin 4 → ℕ → Ω' → ℝ, f = fun p k ω =>
      ![latticePairing (Nk k) (fun x => Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x -
          mlat (Vsc χ (Nk k))) (φ p.1),
        latticePairing (Nk k) (fun x => h k (Vsc χ (Nk k)) x ω) (φ p.1),
        latticePairing (Nk k) (fun x => Fl k x ω) (φ p.1),
        (Sandpile.meanOdometer (massesLaw nuStar) ⌊T * Nk k ^ 2⌋₊ - mlat (Vsc χ (Nk k))) *
          ∫ x, φ p.1 x] p.2 := ⟨_, rfl⟩
  obtain ⟨lim, hlim⟩ : ∃ g : Fin m × Fin 4 → Ω' → ℝ, g = fun p ω =>
      ![∫ x, (c0 + W' T ω x) * φ p.1 x, Xl (φ p.1) ω, ∫ x, F' x ω * φ p.1 x,
        (c0 + Wbar) * ∫ x, φ p.1 x] p.2 := ⟨_, rfl⟩
  have hFm : ∀ k (i : Fin m), Measurable fun ω =>
      latticePairing (Nk k) (fun x => Fl k x ω) (φ i) := fun k i =>
    Pairing_meas _ (hφ i) _ fun x => (hcoup.lattice k).measurable_F x
  have hHm : ∀ k (i : Fin m), Measurable fun ω =>
      latticePairing (Nk k) (fun x => h k (Vsc χ (Nk k)) x ω) (φ i) := fun k i =>
    Pairing_meas _ (hφ i) _ fun x => (hcoup.lattice k).measurable_h _ x
  have htm : ∀ p k, AEMeasurable (term p k) P' := by
    rintro ⟨i, j⟩ k
    rw [hterm]
    fin_cases j
    · exact ((h12' (φ i) (hφ i)).1 k).aemeasurable
    · exact (hHm k i).aemeasurable
    · exact (hFm k i).aemeasurable
    · exact aemeasurable_const
  have hconv : ∀ p, TendstoInMeasure P' (term p) atTop (lim p) := by
    rintro ⟨i, j⟩
    rw [hterm, hlim]
    fin_cases j
    · exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (h12' (φ i) (hφ i)).2.2
    · exact tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hcd.coupling.fine (φ i) (hφ i))
    · refine tendstoInMeasure_of_tendsto_ae (fun k => (hFm k i).aestronglyMeasurable) ?_
      filter_upwards [hcoup.pinned] with ω hω
      exact Pairing_pinned Nk Fl F' ω (hcoup.input.pinned.continuous ω) hω (hφ i)
    · refine tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) ?_
      exact Eventually.of_forall fun _ => hmean.mul_const _
  have hU := (Pairing_joint term lim hconv).tendstoInDistribution fun k =>
    AEMeasurable.of_eval fun p => htm p k
  have hΦ := hU.continuous_comp (g := fun u : Fin m × Fin 4 → ℝ => fun i : Fin m =>
    ν / nuStar * (u (i, 0) - u (i, 1) - u (i, 2) - u (i, 3))) (by fun_prop)
  -- the limit on the coupling is the right side there
  have hlimZ : (fun u : Fin m × Fin 4 → ℝ => fun i : Fin m =>
        ν / nuStar * (u (i, 0) - u (i, 1) - u (i, 2) - u (i, 3))) ∘ (fun ω p => lim p ω)
      =ᵐ[P'] fun ω i => ν / nuStar * limitPairing P' F' Xl W' T (φ i) ω := by
    have hcent : ∀ᵐ ω ∂P', ∀ i, (∫ x, (c0 + W' T ω x) * φ i x) - (c0 + Wbar) * ∫ x, φ i x =
        ∫ x, (W' T ω x - ∫ ω', W' T ω' x ∂P') * φ i x := by
      obtain ⟨wA, hwA⟩ := hc'.limits T hT
      exact ae_all_iff.2 fun i =>
        Pairing_centred (W' T) c0 Wbar hWbar (hφ i) (hwA.1 _ (hφ i).2.1).2.2.1
    filter_upwards [hcent] with ω hω
    funext i
    simp only [Function.comp_apply, hlim, limitPairing, Matrix.cons_val, ← hω i]
    ring
  have h11 := r11 χ hχ Ω P X F hin Xlim D v W hc Ω' P' X' F' hcoup.input Xl D' v' W' hc'' T hT
    m φ hφ
  have hlaw : IdentDistrib (fun ω i => ν / nuStar * limitPairing P F Xlim W T (φ i) ω)
      (fun ω i => ν / nuStar * limitPairing P' F' Xl W' T (φ i) ω) P P' :=
    h11.comp hmul
  have hsame : ∀ k, (massesLaw ν).map (fun (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
        latticePairing (Nk k) (fun x => Sandpile.odometer σ ⌊T * Nk k ^ 2⌋₊ x -
          Sandpile.meanOdometer (massesLaw ν) ⌊T * Nk k ^ 2⌋₊) (φ i)) =
      P'.map ((fun u : Fin m × Fin 4 → ℝ => fun i : Fin m =>
        ν / nuStar * (u (i, 0) - u (i, 1) - u (i, 2) - u (i, 3))) ∘ fun ω p => term p k ω) := by
    intro k
    rw [(hid k).map_eq]
    congr 1
    funext ω i
    rw [hmeanν k]
    simp only [Function.comp_apply, hterm, Matrix.cons_val]
    exact Pairing_split _ _ _ _ (hφ i) _ _ _
  have htarget : P.map (fun ω i => ν / nuStar * limitPairing P F Xlim W T (φ i) ω) =
      P'.map ((fun u : Fin m × Fin 4 → ℝ => fun i : Fin m =>
        ν / nuStar * (u (i, 0) - u (i, 1) - u (i, 2) - u (i, 3))) ∘ fun ω p => lim p ω) := by
    rw [hlaw.map_eq]
    exact Measure.map_congr hlimZ.symm
  have e1 : ∀ k, ns (s k + K) = Nk k := fun k => by rw [hNk]
  simp only [e1, hsame, htarget]
  exact hΦ.tendsto

end D4
