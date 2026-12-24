/- NG08 (l.1638-1646): along subsequences the tested odometers of (eq:common) have the
joint law of `U_T` with the noise, so they converge to `U_T` in `L²`, and `U_T` is a
function of the noise. -/
import D4.Stage2.NonGauss
import D4.Stage2.Proofs.Shared.TestLaplacian
import Sandpile.Support.LinStationary
import Sandpile.Support.ContCell
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The lattice pairing as a finite sum -/

private lemma NG08_identify_sites (N : ℝ) {φ : E4 → ℝ} (hφ : HasCompactSupport φ) :
    ∃ s : Finset Z4, ∀ z : E4, φ z ≠ 0 → (fun i => ⌊N * z i⌋) ∈ s := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  refine ⟨Fintype.piFinset fun _ => Finset.Icc ⌊-(|N| * R)⌋ ⌊|N| * R⌋, fun z hz => ?_⟩
  have hz' : ‖z‖ ≤ R := by simpa using hR (subset_tsupport φ hz)
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have hi : |N * z i| ≤ |N| * R := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg N)
    exact (Real.norm_eq_abs (z i) ▸ PiLp.norm_apply_le z i).trans hz'
  exact ⟨Int.floor_mono (abs_le.1 hi).1, Int.floor_mono (abs_le.1 hi).2⟩

private lemma NG08_identify_integrable (N : ℝ) (f : Z4 → ℝ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) : Integrable (fun z => embed N f z * φ z) := by
  obtain ⟨s, hs⟩ := NG08_identify_sites N hφ.2.1
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  rw [show (fun z => embed N f z * φ z) = fun z => ∑ x ∈ s,
      (Sandpile.Support.cell 4 N x).indicator (fun w => f x * φ w) z from
    funext (Sandpile.Support.embed_mul_eq_sum N f φ s hs)]
  exact integrable_finsetSum s fun x _ =>
    (hi.const_mul (f x)).indicator (Sandpile.Support.measurableSet_cell 4 N x)

private lemma NG08_identify_meas (N : ℝ) {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ)
    (f : (Z4 → ℝ) → Z4 → ℝ) (hf : ∀ x, Measurable fun σ => f σ x) :
    Measurable fun σ => latticePairing N (f σ) φ := by
  obtain ⟨s, hs⟩ := NG08_identify_sites N hφ.2.1
  have hi : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  simp_rw [fun σ => Sandpile.Support.latticePairing_eq_sum N (f σ) φ hi s hs]
  exact Finset.measurable_sum s fun x _ => (hf x).mul_const _

/-! ### Laws of limits -/

private lemma NG08_identify_law {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (V : ℕ → Ω → E) (V' : ℕ → Ω' → E) (L : Ω → E) (L' : Ω' → E)
    (hV : ∀ k, AEMeasurable (V k) P) (hV' : ∀ k, AEMeasurable (V' k) P')
    (h : TendstoInMeasure P V atTop L) (h' : TendstoInMeasure P' V' atTop L')
    (heq : ∀ k, P.map (V k) = P'.map (V' k)) : P.map L = P'.map L' := by
  have d := h.tendstoInDistribution hV
  have d' := h'.tendstoInDistribution hV'
  have d2 : TendstoInDistribution V atTop L' (fun _ => P) P' :=
    ⟨hV, d'.aemeasurable_limit, d'.tendsto.congr fun k => Subtype.ext (heq k).symm⟩
  exact tendstoInDistribution_unique V d d2

private lemma NG08_identify_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {u : Fin m → ℕ → Ω → ℝ} {l : Fin m → Ω → ℝ}
    (hf : TendstoInMeasure P f atTop g) (hu : ∀ i, TendstoInMeasure P (u i) atTop (l i)) :
    TendstoInMeasure P (fun k ω => (f k ω, fun i => u i k ω)) atTop
      (fun ω => (g ω, fun i => l i ω)) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hsum : Tendsto (fun k => P {ω | ε ≤ dist (f k ω) (g ω)} +
      ∑ i, P {ω | ε ≤ dist (u i k ω) (l i ω)}) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_dist.1 hf ε hε).add
      (tendsto_finsetSum Finset.univ fun i _ => tendstoInMeasure_iff_dist.1 (hu i) ε hε)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun k => ?_
  refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _)
    (add_le_add le_rfl (measure_iUnion_fintype_le P _)))
  intro ω hω
  rcases le_max_iff.1 (show ε ≤ max (dist (f k ω) (g ω))
      (dist (fun i => u i k ω) (fun i => l i ω)) from hω) with h | h
  · exact Or.inl h
  refine Or.inr (Set.mem_iUnion.2 ?_)
  by_contra hcon
  push Not at hcon
  exact absurd h (not_le.2 ((dist_pi_lt_iff hε).2 fun i => not_le.1 (hcon i)))

/-! ### The limit side -/

variable {Ω : Type} [MeasurableSpace Ω]

private lemma NG08_identify_split {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} {Xlim : (E4 → ℝ) → Ω → ℝ}
    {D : ℕ → Ω → Measure E4} {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞} {W : ℝ → Ω → E4 → ℝ}
    (hc : IsConstruction P X F Xlim D v W) {T : ℝ} (hT : 0 < T) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) :
    ∀ᵐ ω ∂P, Integrable (fun x => (W T ω x - ∫ ω', W T ω' x ∂P) * φ x) ∧
      limitPairing P F Xlim W T φ ω = (∫ x, W T ω x * φ x)
        - (∫ x, (∫ ω', W T ω' x ∂P) * φ x) - Xlim φ ω - ∫ x, F x ω * φ x := by
  have hK : IsCompact (tsupport φ) := hφ.2.1.isCompact
  obtain ⟨wA, h, -⟩ := hc.limits T hT
  have hW : Integrable (fun q : Ω × E4 => W T q.1 q.2) (P.prod (volume.restrict (tsupport φ))) :=
    memLp_one_iff_integrable.1 (h _ hK).2.2.1
  have key : ∀ u : E4 → ℝ, IntegrableOn u (tsupport φ) → Integrable (fun x => u x * φ x) := by
    intro u hu
    exact (hu.mul_continuousOn hφ.1.continuous.continuousOn hK).integrable_of_forall_notMem_eq_zero
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hm := key _ hW.integral_prod_right
  filter_upwards [hW.prod_right_ae] with ω hω
  have h1 := key _ hω
  have h2 : Integrable (fun x => (W T ω x - ∫ ω', W T ω' x ∂P) * φ x) := by
    simp_rw [sub_mul]
    exact h1.sub hm
  refine ⟨h2, ?_⟩
  simp only [limitPairing, sub_mul]
  rw [integral_sub h1 hm]

/-- The joint law of `U_T(φ)` and finitely many coordinates of the noise is the same on
every space carrying the right side. -/
private lemma NG08_identify_joint (g02 : NG02_jointLaw) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hin : IsInput χ P X F)
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4}
    {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞} {W : ℝ → Ω → E4 → ℝ}
    (hc : IsConstruction P X F Xlim D v W)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X' : ℝ≥0 → E4 → Ω' → ℝ} {F' : E4 → Ω' → ℝ} (hin' : IsInput χ P' X' F')
    {Xlim' : (E4 → ℝ) → Ω' → ℝ} {D' : ℕ → Ω' → Measure E4}
    {v' : ℕ → ℕ → Ω' → ℝ → E4 → ℝ≥0∞} {W' : ℝ → Ω' → E4 → ℝ}
    (hc' : IsConstruction P' X' F' Xlim' D' v' W')
    (ν : ℝ) {T : ℝ} (hT : 0 < T) {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ)
    (a : ℕ → E4 → ℝ) (ha : ∀ i, IsTestFn Set.univ (a i)) (k : ℕ) :
    IdentDistrib
      (fun ω => (limitField ν P F Xlim W T φ ω, fun i : Fin k => noiseLimit F Xlim (a i) ω))
      (fun ω => (limitField ν P' F' Xlim' W' T φ ω,
        fun i : Fin k => noiseLimit F' Xlim' (a i) ω)) P P' := by
  obtain ⟨h1, h2⟩ := g02 χ hχ Ω P X F hin Xlim D v W hc Ω' P' X' F' hin' Xlim' D' v' W' hc'
  set ψ : Fin (k + 1) → E4 → ℝ := Fin.cons φ (fun i => Laplacian.laplacian (a i)) with hψ
  have htest : ∀ j, IsTestFn Set.univ (ψ j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [hψ] using hφ
    · simpa [hψ] using testFn_laplacian (ha i)
  have h := h1 1 (fun _ => T) (fun _ => φ) (fun _ => hT)
    (fun _ => ⟨hφ.1.continuous, hφ.2.1⟩) (k + 1) ψ htest (k + 1) ψ
    (fun j => ⟨(htest j).1.continuous, (htest j).2.1⟩)
  set c : ℝ := ∫ x, (∫ ω', W T ω' x ∂P) * φ x with hcdef
  have hcc : c = ∫ x, (∫ ω', W' T ω' x ∂P') * φ x :=
    integral_congr_ae (by
      filter_upwards [h2 T hT] with x hx
      rw [hx])
  set g : (Fin 1 → ℝ) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) → ℝ × (Fin k → ℝ) :=
    fun q => (ν / nuStar * (q.1 0 - c - q.2.1 0 - q.2.2 0),
      fun i => (q.2.1 i.succ + q.2.2 i.succ) / (8 * nuStar)) with hg
  have hgm : Measurable g := by rw [hg]; fun_prop
  have h3 := h.comp hgm
  have e1 : (g ∘ fun ω => ((fun _ : Fin 1 => ∫ x, W T ω x * φ x), (fun j => Xlim (ψ j) ω),
        (fun j => ∫ x, F x ω * ψ j x))) =ᵐ[P]
      fun ω => (limitField ν P F Xlim W T φ ω, fun i : Fin k => noiseLimit F Xlim (a i) ω) := by
    filter_upwards [NG08_identify_split hc hT hφ] with ω hω
    simp only [Function.comp_apply, hg, hψ, Fin.cons_zero, Fin.cons_succ, limitField, hω.2,
      noiseLimit, hcdef]
  have e2 : (g ∘ fun ω => ((fun _ : Fin 1 => ∫ x, W' T ω x * φ x), (fun j => Xlim' (ψ j) ω),
        (fun j => ∫ x, F' x ω * ψ j x))) =ᵐ[P']
      fun ω => (limitField ν P' F' Xlim' W' T φ ω,
        fun i : Fin k => noiseLimit F' Xlim' (a i) ω) := by
    filter_upwards [NG08_identify_split hc' hT hφ] with ω hω
    simp only [Function.comp_apply, hg, hψ, Fin.cons_zero, Fin.cons_succ, limitField, hω.2,
      noiseLimit, hcc]
  exact (IdentDistrib.of_ae_eq h3.aemeasurable_fst e1).symm.trans
    (h3.trans (IdentDistrib.of_ae_eq h3.aemeasurable_snd e2))

/-! ### The identification -/

/-- A subsequential limit of the tested odometers has, with the coordinates of the noise,
the joint law of `U_T(φ)`. -/
private lemma NG08_identify_limit (g01 : NG01_latticeNoise) (g02 : NG02_jointLaw)
    (g02b : NG02b_coupled) (g03b : CellLimit) (law : CT02_cellLaw)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hin : IsInput χ P X F)
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4}
    {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞} {W : ℝ → Ω → E4 → ℝ}
    (hc : IsConstruction P X F Xlim D v W) {Wn : (E4 → ℝ) → Ω → ℝ}
    (hn : IsNoise P F Xlim Wn) {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 < T) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) (a : ℕ → E4 → ℝ) (ha : ∀ i, IsTestFn Set.univ (a i))
    (Nk : ℕ → ℝ) (hNk : Tendsto Nk atTop atTop) (h1N : ∀ k, 1 ≤ Nk k) (Linf : Ω → ℝ)
    (hLm : AEStronglyMeasurable Linf P)
    (_hLN : ∀ k, AEStronglyMeasurable (testedCommon ν T (Nk k) Wn φ) P)
    (hlim : Tendsto (fun k => eLpNorm (fun ω => testedCommon ν T (Nk k) Wn φ ω - Linf ω) 2 P)
      atTop (𝓝 0)) (m : ℕ) :
    IdentDistrib (fun ω => (Linf ω, noiseCoords Wn a m ω))
      (fun ω => (limitField ν P F Xlim W T φ ω, noiseCoords Wn a m ω)) P P := by
  obtain ⟨s, hs, Ω', mΩ', P', hP', h, Fl, X', F', Xlim', D', v', W', hcp, hc', hconv⟩ :=
    g02b χ hχ Nk hNk h1N
  have hmem : ∀ i, MemLp (a i) 2 (volume : Measure E4) := fun i =>
    (ha i).1.continuous.memLp_of_hasCompactSupport (ha i).2.1
  -- the two functionals of the masses
  set Φ : ℕ → (Z4 → ℝ) → ℝ := fun j σ =>
    latticePairing (Nk (s j)) (centredOdometer ν ⌊T * Nk (s j) ^ 2⌋₊ σ) φ with hΦ
  set Ψ : Fin m → ℕ → (Z4 → ℝ) → ℝ := fun i j σ =>
    noisePairing ν (Nk (s j)) (fun x => (σ x - 1) / 8) (a i) with hΨ
  have hΦm : ∀ j, Measurable (Φ j) := fun j =>
    NG08_identify_meas _ hφ _ fun x => (Sandpile.measurable_odometer _ x).sub_const _
  have hΨm : ∀ i j, Measurable (Ψ i j) := fun i j =>
    (NG08_identify_meas _ (ha i) _ fun x =>
      ((measurable_pi_apply x).sub_const _).div_const _).const_mul _
  set V : ℕ → (Z4 → ℝ) → ℝ × (Fin m → ℝ) := fun j σ => (Φ j σ, fun i => Ψ i j σ) with hV
  have hVm : ∀ j, Measurable (V j) := fun j =>
    (hΦm j).prodMk (Measurable.of_eval fun i : Fin m => hΨm i j)
  set σ : ℕ → Ω → Z4 → ℝ := fun j => coupledMasses ν (Nk (s j)) Wn with hσ
  set σ' : ℕ → Ω' → Z4 → ℝ := fun j ω x =>
    1 + 8 * latticeNoise χ (Nk (s j)) (h j) (Fl j) ν ω x with hσ'
  have hσlaw : ∀ j, Measurable (σ j) ∧ P.map (σ j) = massesLaw ν := fun j =>
    law Ω P Wn hn.white ν hν _ (lt_of_lt_of_le one_pos (h1N _))
  have hσ'law : ∀ j, Measurable (σ' j) ∧ P'.map (σ' j) = massesLaw ν := fun j => by
    have h0 := g01.1 χ hχ (Nk (s j)) (h1N _) Ω' P' (h j) (Fl j) (hcp.lattice j) ν hν
    exact ⟨h0.1, h0.2.1⟩
  have heq : ∀ j, P.map (fun ω => V j (σ j ω)) = P'.map (fun ω => V j (σ' j ω)) := by
    intro j
    change P.map (V j ∘ σ j) = P'.map (V j ∘ σ' j)
    rw [← Measure.map_map (hVm j) (hσlaw j).1, ← Measure.map_map (hVm j) (hσ'law j).1,
      (hσlaw j).2, (hσ'law j).2]
  -- convergence on the given space
  have hsub : Tendsto (fun j => Nk (s j)) atTop atTop := hNk.comp hs.tendsto_atTop
  have hcommon : ∀ (i : Fin m) j ω,
      Ψ i j (σ j ω) = noisePairing ν (Nk (s j)) (commonNoise ν (Nk (s j)) Wn ω) (a i) := by
    intro i j ω
    simp only [hΨ]
    congr 1
    funext x
    simp only [hσ, coupledMasses, commonNoise]
    ring
  have hL : TendstoInMeasure P (fun j ω => Φ j (σ j ω)) atTop Linf :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hlim.comp hs.tendsto_atTop)
  have hZ : ∀ i : Fin m, TendstoInMeasure P (fun j ω => Ψ i j (σ j ω)) atTop (Wn (a i)) := by
    intro i
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    have h0 := ((g03b Ω P Wn hn.white ν hν (a i) (ha i)).2).comp hsub
    refine h0.congr fun j => ?_
    exact congrArg (fun u => eLpNorm u 2 P) (funext fun ω => by
      simp only [Pi.sub_apply, hcommon i j ω])
  -- convergence on the coupled space
  have hL' : TendstoInMeasure P' (fun j ω => Φ j (σ' j ω)) atTop
      (limitField ν P' F' Xlim' W' T φ) := hconv ν hν T hT φ hφ
  have hZ' : ∀ i : Fin m, TendstoInMeasure P' (fun j ω => Ψ i j (σ' j ω)) atTop
      (noiseLimit F' Xlim' (a i)) := by
    intro i
    have h0 := g01.2 χ hχ (fun k => Nk (s k)) Ω' P' h Fl X' F' Xlim' hcp ν hν (a i) (ha i)
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    refine h0.2.1.congr fun j => ?_
    have hlat : ∀ ω, Ψ i j (σ' j ω) = noisePairing ν (Nk (s j))
        (latticeNoise χ (Nk (s j)) (h j) (Fl j) ν ω) (a i) := by
      intro ω
      simp only [hΨ]
      congr 1
      funext x
      simp only [hσ']
      ring
    exact congrArg (fun u => eLpNorm u 2 P') (funext fun ω => by
      simp only [Pi.sub_apply, hlat ω])
  have hlaw := NG08_identify_law P P' (fun j ω => V j (σ j ω)) (fun j ω => V j (σ' j ω)) _ _
    (fun j => ((hVm j).comp (hσlaw j).1).aemeasurable)
    (fun j => ((hVm j).comp (hσ'law j).1).aemeasurable)
    (NG08_identify_prod hL hZ) (NG08_identify_prod hL' hZ') heq
  have hjoint := NG08_identify_joint g02 χ hχ hin hc hcp.input hc' ν hT hφ a ha m
  have hae : (fun ω => (limitField ν P F Xlim W T φ ω,
        fun i : Fin m => noiseLimit F Xlim (a i) ω)) =ᵐ[P]
      fun ω => (limitField ν P F Xlim W T φ ω, noiseCoords Wn a m ω) := by
    have : ∀ᵐ ω ∂P, ∀ i : Fin m, Wn (a i) ω = noiseLimit F Xlim (a i) ω :=
      ae_all_iff.2 fun i => hn.laplacian (a i) (ha i)
    filter_upwards [this] with ω hω
    refine Prod.ext rfl (funext fun i => ?_)
    exact (hω i).symm
  have h4 := (IdentDistrib.of_ae_eq hjoint.aemeasurable_fst hae).symm.trans hjoint
  have hm1 : AEMeasurable (fun ω => (Linf ω, noiseCoords Wn a m ω)) P :=
    hLm.aemeasurable.prodMk
      (Measurable.of_eval fun i : Fin m => hn.white.measurable _ (hmem (i : ℕ))).aemeasurable
  have h5 : IdentDistrib (fun ω => (Linf ω, noiseCoords Wn a m ω))
      (fun ω => (limitField ν P' F' Xlim' W' T φ ω,
        fun i : Fin m => noiseLimit F' Xlim' (a i) ω)) P P' :=
    ⟨hm1, h4.aemeasurable_snd, hlaw⟩
  exact h5.trans h4.symm

/-! ### Nonnegative tests -/

private lemma NG08_identify_euclLip {m : ℕ} {B : ℝ} {h : (Fin m → ℝ) → ℝ} (hh : EuclLip B h) :
    Continuous h := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun y => (Real.dist_eq _ _).le.trans (hh y z)) ?_)
  have hc : Continuous fun y : Fin m → ℝ => B * Real.sqrt (∑ i, (y i - z i) ^ 2) := by fun_prop
  simpa using hc.tendsto z

omit [MeasurableSpace Ω] in
private lemma NG08_identify_limsup (f : ℕ → Ω → ℝ) (m' : MeasurableSpace Ω)
    (hf : ∀ n, Measurable[m'] (f n)) :
    Measurable[m'] (fun ω => limsup (fun n => f n ω) atTop) :=
  Measurable.limsup hf

private lemma NG08_identify_nonneg (g01 : NG01_latticeNoise) (g02 : NG02_jointLaw)
    (g02b : NG02b_coupled) (g03b : CellLimit) (law : CT02_cellLaw) (g05 : NG05_basisTail)
    (pc : Precompact)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hin : IsInput χ P X F)
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4}
    {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞} {W : ℝ → Ω → E4 → ℝ}
    (hc : IsConstruction P X F Xlim D v W) {Wn : (E4 → ℝ) → Ω → ℝ}
    (hn : IsNoise P F Xlim Wn) {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 < T) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) (hpos : ∀ x, 0 ≤ φ x) :
    MemLp (limitField ν P F Xlim W T φ) 2 P ∧
    (∀ N : ℝ, 1 ≤ N → MemLp (testedCommon ν T N Wn φ) 2 P) ∧
    Tendsto (fun N => eLpNorm (fun ω => testedCommon ν T N Wn φ ω -
      limitField ν P F Xlim W T φ ω) 2 P) atTop (𝓝 0) ∧
    ∃ g : Ω → ℝ, Measurable[noiseSigma Wn] g ∧ limitField ν P F Xlim W T φ =ᵐ[P] g := by
  obtain ⟨a, hbasis⟩ := g05
  obtain ⟨hL2, ⟨B, e, he, happ⟩, hsubseq⟩ := pc Ω P Wn hn.white ν hν T hT φ hφ hpos a hbasis
  have hamem : ∀ i, MemLp (a i) 2 (volume : Measure E4) := fun i =>
    (hbasis.test i).1.continuous.memLp_of_hasCompactSupport (hbasis.test i).2.1
  set U := limitField ν P F Xlim W T φ with hU
  -- the core: along every sequence there is a subsequence with limit `U`
  have core : ∀ Nk : ℕ → ℝ, Tendsto Nk atTop atTop → (∀ k, 1 ≤ Nk k) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ MemLp U 2 P ∧
        Tendsto (fun k => eLpNorm (fun ω => testedCommon ν T (Nk (s k)) Wn φ ω - U ω) 2 P)
          atTop (𝓝 0) ∧
        ∃ g : Ω → ℝ, Measurable[noiseSigma Wn] g ∧ U =ᵐ[P] g := by
    intro Nk hNk h1N
    obtain ⟨s, hs, Linf, hLinf, hlim⟩ := hsubseq Nk hNk h1N
    have hjoint : ∀ m, IdentDistrib (fun ω => (Linf ω, noiseCoords Wn a m ω))
        (fun ω => (U ω, noiseCoords Wn a m ω)) P P := fun m =>
      NG08_identify_limit g01 g02 g02b g03b law χ hχ hin hc hn hν hT hφ a hbasis.test
        (fun k => Nk (s k)) (hNk.comp hs.tendsto_atTop) (fun k => h1N _)
            Linf hLinf.aestronglyMeasurable
        (fun k => (hL2 _ (h1N _)).1.aestronglyMeasurable) hlim m
    have hUL : MemLp U 2 P := ((hjoint 0).comp measurable_fst).memLp_iff.1 hLinf
    -- the approximation by functions of finitely many coordinates
    have happrox : ∀ m j : ℕ, ∃ h : (Fin m → ℝ) → ℝ, Continuous h ∧
        eLpNorm (fun ω => h (noiseCoords Wn a m ω) - U ω) 2 P ≤
          eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω - Linf ω) 2 P +
            ENNReal.ofReal (Real.sqrt (e m)) ∧
        eLpNorm (fun ω => Linf ω - h (noiseCoords Wn a m ω)) 2 P ≤
          eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω - Linf ω) 2 P +
            ENNReal.ofReal (Real.sqrt (e m)) := by
      intro m j
      obtain ⟨h, hlip, -, hce, hle⟩ := happ (Nk (s j)) (h1N _) m
      have hh := NG08_identify_euclLip hlip
      have hLN := (hL2 (Nk (s j)) (h1N _)).1
      have hhm : MemLp (fun ω => h (noiseCoords Wn a m ω)) 2 P :=
        (memLp_congr_ae hce).2 (MemLp.condExp one_le_two hLN)
      have hd := hLN.sub hhm
      have h1 : eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω -
          h (noiseCoords Wn a m ω)) 2 P ≤ ENNReal.ofReal (Real.sqrt (e m)) := by
        have h2 := hd.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
        refine le_of_eq_of_le h2 (ENNReal.ofReal_le_ofReal ?_)
        rw [Real.sqrt_eq_rpow, one_div]
        simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hle (by positivity)
      have h3 : eLpNorm (fun ω => Linf ω - h (noiseCoords Wn a m ω)) 2 P ≤
          eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω - Linf ω) 2 P +
            ENNReal.ofReal (Real.sqrt (e m)) := by
        have h4 := eLpNorm_add_le (μ := P) (p := 2)
          (f := Linf - testedCommon ν T (Nk (s j)) Wn φ)
          (g := testedCommon ν T (Nk (s j)) Wn φ - fun ω => h (noiseCoords Wn a m ω)) one_le_two
        have e0 : (Linf - testedCommon ν T (Nk (s j)) Wn φ) +
            (testedCommon ν T (Nk (s j)) Wn φ - fun ω => h (noiseCoords Wn a m ω)) =
            fun ω => Linf ω - h (noiseCoords Wn a m ω) := by
          funext ω
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        rw [e0] at h4
        refine h4.trans (add_le_add (le_of_eq ?_) h1)
        exact eLpNorm_sub_comm _ _ _ _
      refine ⟨h, hh, ?_, h3⟩
      have h5 : IdentDistrib (fun ω => Linf ω - h (noiseCoords Wn a m ω))
          (fun ω => U ω - h (noiseCoords Wn a m ω)) P P :=
        (hjoint m).comp (measurable_fst.sub (hh.measurable.comp measurable_snd))
      rw [show (fun ω => h (noiseCoords Wn a m ω) - U ω)
          = -(fun ω => U ω - h (noiseCoords Wn a m ω)) from by
            funext ω; simp, eLpNorm_neg, ← h5.eLpNorm_eq]
      exact h3
    have he0 : Tendsto (fun m => ENNReal.ofReal (Real.sqrt (e m))) atTop (𝓝 0) := by
      have h0 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp he)
      simpa using h0
    have hzero : eLpNorm (fun ω => U ω - Linf ω) 2 P = 0 := by
      have hm : ∀ m, eLpNorm (fun ω => U ω - Linf ω) 2 P ≤
          ENNReal.ofReal (Real.sqrt (e m)) + ENNReal.ofReal (Real.sqrt (e m)) := by
        intro m
        have hj : Tendsto (fun j =>
            (eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω - Linf ω) 2 P +
              ENNReal.ofReal (Real.sqrt (e m))) +
            (eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω - Linf ω) 2 P +
              ENNReal.ofReal (Real.sqrt (e m)))) atTop
            (𝓝 ((0 + ENNReal.ofReal (Real.sqrt (e m))) +
              (0 + ENNReal.ofReal (Real.sqrt (e m))))) :=
          (hlim.add_const _).add (hlim.add_const _)
        rw [zero_add] at hj
        refine ge_of_tendsto' hj fun j => ?_
        obtain ⟨h, hh, h1, h2⟩ := happrox m j
        have hhm : AEStronglyMeasurable (fun ω => h (noiseCoords Wn a m ω)) P :=
          (hh.measurable.comp (Measurable.of_eval fun i : Fin m =>
            hn.white.measurable _ (hamem i))).aestronglyMeasurable
        have h4 := eLpNorm_add_le (μ := P) (p := 2) (f := U - fun ω => h (noiseCoords Wn a m ω))
          (g := (fun ω => h (noiseCoords Wn a m ω)) - Linf) one_le_two
        rw [sub_add_sub_cancel] at h4
        refine h4.trans (add_le_add ?_ ?_)
        · rw [eLpNorm_sub_comm]
          exact h1
        · rw [eLpNorm_sub_comm]
          exact h2
      have h0 := he0.add he0
      rw [add_zero] at h0
      exact le_antisymm (ge_of_tendsto' h0 hm) zero_le
    have hae : U =ᵐ[P] Linf := by
      have h0 := (eLpNorm_eq_zero_iff two_ne_zero).1 hzero
      filter_upwards [h0] with ω hω
      exact sub_eq_zero.1 hω
    refine ⟨s, hs, hUL, ?_, ?_⟩
    · refine hlim.congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [hae] with ω hω
      rw [hω]
    · have hj : ∀ n : ℕ, ∃ j, eLpNorm (fun ω => testedCommon ν T (Nk (s j)) Wn φ ω - Linf ω) 2 P
          ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
        (ENNReal.tendsto_nhds_zero.1 hlim _ (by simp)).exists
      choose j hj using hj
      choose h hh h1 _h2 using fun n => happrox n (j n)
      set f : ℕ → Ω → ℝ := fun n ω => h n (noiseCoords Wn a n ω) with hf
      have hfm : ∀ n, Measurable[noiseSigma Wn] (f n) := by
        intro n
        have hco : Measurable[noiseSigma Wn] (noiseCoords Wn a n) := by
          let : MeasurableSpace Ω := noiseSigma Wn
          refine Measurable.of_eval fun i => ?_
          exact (comap_measurable (Wn (a i))).mono
            (le_iSup (fun g : {g : E4 → ℝ // MemLp g 2 volume} =>
              MeasurableSpace.comap (Wn g.1) (borel ℝ)) ⟨a i, hamem i⟩) le_rfl
        exact (hh n).measurable.comp hco
      have hfa : ∀ n, AEStronglyMeasurable (f n) P := fun n =>
        ((hh n).measurable.comp (Measurable.of_eval fun i : Fin n =>
          hn.white.measurable _ (hamem i))).aestronglyMeasurable
      have hfl : Tendsto (fun n => eLpNorm (f n - U) 2 P) atTop (𝓝 0) := by
        have h0 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
        have h6 := h0.add he0
        rw [add_zero] at h6
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6
          (fun _ => zero_le) fun n => ?_
        refine (h1 n).trans (add_le_add ((hj n).trans (le_of_eq ?_)) le_rfl)
        simp
      obtain ⟨ns, _, hns⟩ :=
        (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hfl).exists_seq_tendsto_ae
      refine ⟨fun ω => limsup (fun i => f (ns i) ω) atTop,
        NG08_identify_limsup _ _ fun i => hfm (ns i), ?_⟩
      filter_upwards [hns] with ω hω
      exact hω.limsup_eq.symm
  have hone : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨_, _, hUL, _, hg⟩ := core _ hone fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨hUL, fun N hN => (hL2 N hN).1, ?_, hg⟩
  refine tendsto_of_subseq_tendsto fun Nk hNk => ?_
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (hNk.eventually_ge_atTop 1)
  obtain ⟨s, _, _, hlim, _⟩ := core (fun n => Nk (n + n0))
    (hNk.comp (tendsto_add_atTop_nat n0)) fun n => hn0 _ (Nat.le_add_left _ _)
  exact ⟨fun k => s k + n0, hlim⟩

/-! ### Signed tests -/

private lemma NG08_identify_signed {φ : E4 → ℝ} (hφ : IsTestFn Set.univ φ) :
    ∃ φ1 φ2 : E4 → ℝ, IsTestFn Set.univ φ1 ∧ IsTestFn Set.univ φ2 ∧
      (∀ x, 0 ≤ φ1 x) ∧ (∀ x, 0 ≤ φ2 x) ∧ ∀ x, φ x = φ1 x - φ2 x := by
  obtain ⟨M, hM⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall 0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let ρ : ContDiffBump (0 : E4) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have h2 : IsTestFn Set.univ (fun x => M * ρ x) :=
    ⟨contDiff_const.mul ρ.contDiff, ρ.hasCompactSupport.mul_left, Set.subset_univ _⟩
  refine ⟨fun x => φ x + M * ρ x, fun x => M * ρ x,
    ⟨hφ.1.add h2.1, hφ.2.1.add h2.2.1, Set.subset_univ _⟩, h2, fun x => ?_,
    fun x => mul_nonneg hM0 ρ.nonneg, fun x => by ring⟩
  by_cases hx : x ∈ tsupport φ
  · have h1 : ρ x = 1 := by
      refine ρ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall ?_ (hR hx))
      exact (le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)
    have h3 := (abs_le.1 (Real.norm_eq_abs (φ x) ▸ hM x)).1
    change 0 ≤ φ x + M * ρ x
    rw [h1, mul_one]
    linarith
  · change 0 ≤ φ x + M * ρ x
    rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
    exact mul_nonneg hM0 ρ.nonneg

private lemma NG08_identify_linear {χ : 𝓢(ℝ, ℝ)} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hin : IsInput χ P X F)
    {Xlim : (E4 → ℝ) → Ω → ℝ} {D : ℕ → Ω → Measure E4}
    {v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞} {W : ℝ → Ω → E4 → ℝ}
    (hc : IsConstruction P X F Xlim D v W) (ν : ℝ) {T : ℝ} (hT : 0 < T) {φ φ1 φ2 : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) (h1 : IsTestFn Set.univ φ1) (h2 : IsTestFn Set.univ φ2)
    (hd : ∀ x, φ x = φ1 x - φ2 x) :
    limitField ν P F Xlim W T φ =ᵐ[P] fun ω =>
      limitField ν P F Xlim W T φ1 ω - limitField ν P F Xlim W T φ2 ω := by
  have hint : ∀ (u : E4 → ℝ), Continuous u → ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      Integrable (fun x => u x * ψ x) := fun u hu ψ hψ =>
    (hu.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.1.mul_left
  have hsplit : ∀ (u : E4 → ℝ), Continuous u →
      ∫ x, u x * φ x = (∫ x, u x * φ1 x) - ∫ x, u x * φ2 x := by
    intro u hu
    rw [← integral_sub (hint u hu φ1 h1) (hint u hu φ2 h2)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hd x, mul_sub])
  -- the scale field
  have hXc : ∀ (l : ℝ≥0) ω, Continuous fun x => X l x ω := fun l ω =>
    (hin.scale.continuous ω).comp (Continuous.prodMk_right l)
  have hXm : ∀ (l : ℝ≥0) (ψ : E4 → ℝ), IsTestFn Set.univ ψ →
      AEStronglyMeasurable (fun ω => ∫ x, X l x ω * ψ x) P := by
    intro l ψ hψ
    have hj : StronglyMeasurable (Function.uncurry fun (x : E4) (ω : Ω) => X l x ω) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (hXc l)
        fun x => (hin.scale.measurable l x).stronglyMeasurable
    have hj' : StronglyMeasurable fun p : Ω × E4 => X l p.2 p.1 * ψ p.2 :=
      (hj.comp_measurable measurable_swap).mul
        (hψ.1.continuous.stronglyMeasurable.comp_measurable measurable_snd)
    exact (hj'.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hXl : Xlim φ =ᵐ[P] fun ω => Xlim φ1 ω - Xlim φ2 ω := by
    have t0 := (hc.scaleLimit φ hφ)
    have t1 := (hc.scaleLimit φ1 h1)
    have t2 := (hc.scaleLimit φ2 h2)
    have hsum := (t0.2.add t1.2).add t2.2
    rw [add_zero, add_zero] at hsum
    have hle : ∀ l : ℝ≥0, eLpNorm (fun ω => Xlim φ ω - (Xlim φ1 ω - Xlim φ2 ω)) 2 P ≤
        eLpNorm (fun ω => (∫ x, X l x ω * φ x) - Xlim φ ω) 2 P +
        eLpNorm (fun ω => (∫ x, X l x ω * φ1 x) - Xlim φ1 ω) 2 P +
        eLpNorm (fun ω => (∫ x, X l x ω * φ2 x) - Xlim φ2 ω) 2 P := by
      intro l
      set A : Ω → ℝ := fun ω => (∫ x, X l x ω * φ x) - Xlim φ ω with hA
      set A1 : Ω → ℝ := fun ω => (∫ x, X l x ω * φ1 x) - Xlim φ1 ω with hA1
      set A2 : Ω → ℝ := fun ω => (∫ x, X l x ω * φ2 x) - Xlim φ2 ω with hA2
      have mA : AEStronglyMeasurable A P := (hXm l φ hφ).sub t0.1.aestronglyMeasurable
      have mA1 : AEStronglyMeasurable A1 P := (hXm l φ1 h1).sub t1.1.aestronglyMeasurable
      have mA2 : AEStronglyMeasurable A2 P := (hXm l φ2 h2).sub t2.1.aestronglyMeasurable
      have e0 : (fun ω => Xlim φ ω - (Xlim φ1 ω - Xlim φ2 ω)) = (A1 - A) - A2 := by
        funext ω
        simp only [hA, hA1, hA2, Pi.sub_apply, hsplit _ (hXc l ω)]
        ring
      rw [e0]
      refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
      rw [add_comm (eLpNorm A 2 P)]
      exact eLpNorm_sub_le one_le_two
    have hz := le_antisymm (ge_of_tendsto' hsum hle) zero_le
    have h0 := (eLpNorm_eq_zero_iff two_ne_zero).1 hz
    filter_upwards [h0] with ω hω
    exact sub_eq_zero.1 hω
  filter_upwards [NG08_identify_split hc hT hφ, NG08_identify_split hc hT h1,
    NG08_identify_split hc hT h2, hXl] with ω _ s1 s2 hx
  have hW : (∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ x) =
      (∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ1 x) -
        ∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ2 x := by
    rw [← integral_sub s1.1 s2.1]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [hd x, mul_sub])
  have hF := hsplit (fun x => F x ω) (hin.pinned.continuous ω)
  simp only [limitField, limitPairing, hW, hx, hF]
  ring

/-! ### The statement -/

theorem NG08_identify_holds : NG08_identify := by
  intro g01 g02 g02b g03b law g05 pc _
  have key : ForData fun Ω _ P _ F Xlim W => ∀ Wn, IsNoise P F Xlim Wn →
      ∀ ν : ℝ, 0 < ν → ∀ T : ℝ, 0 < T → ∀ φ : E4 → ℝ, IsTestFn Set.univ φ →
        MemLp (limitField ν P F Xlim W T φ) 2 P ∧
        (∀ N : ℝ, 1 ≤ N → MemLp (testedCommon ν T N Wn φ) 2 P) ∧
        Tendsto (fun N => eLpNorm (fun ω => testedCommon ν T N Wn φ ω -
          limitField ν P F Xlim W T φ ω) 2 P) atTop (𝓝 0) ∧
        ∃ g : Ω → ℝ, Measurable[noiseSigma Wn] g ∧ limitField ν P F Xlim W T φ =ᵐ[P] g := by
    intro χ hχ Ω _ P _ X F hin Xlim D v W hc Wn hn ν hν T hT φ hφ
    obtain ⟨φ1, φ2, h1, h2, p1, p2, hd⟩ := NG08_identify_signed hφ
    obtain ⟨u1, l1, t1, g1, m1, a1⟩ := NG08_identify_nonneg g01 g02 g02b g03b law g05 pc
      χ hχ hin hc hn hν hT h1 p1
    obtain ⟨u2, l2, t2, g2, m2, a2⟩ := NG08_identify_nonneg g01 g02 g02b g03b law g05 pc
      χ hχ hin hc hn hν hT h2 p2
    have hU := NG08_identify_linear hin hc ν hT hφ h1 h2 hd
    have hL : ∀ N : ℝ, testedCommon ν T N Wn φ =
        testedCommon ν T N Wn φ1 - testedCommon ν T N Wn φ2 := by
      intro N
      funext ω
      simp only [testedCommon, latticePairing, Pi.sub_apply]
      rw [← integral_sub (NG08_identify_integrable _ _ h1) (NG08_identify_integrable _ _ h2)]
      exact integral_congr_ae (Eventually.of_forall fun z => by
        simp only [hd z, mul_sub])
    refine ⟨(u1.sub u2).ae_eq hU.symm, fun N hN => ?_, ?_,
      fun ω => g1 ω - g2 ω, m1.sub m2, ?_⟩
    · rw [hL N]
      exact (l1 N hN).sub (l2 N hN)
    · have hsum := t1.add t2
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      have e0 : (fun ω => testedCommon ν T N Wn φ ω - limitField ν P F Xlim W T φ ω) =ᵐ[P]
          (fun ω => testedCommon ν T N Wn φ1 ω - limitField ν P F Xlim W T φ1 ω) -
            fun ω => testedCommon ν T N Wn φ2 ω - limitField ν P F Xlim W T φ2 ω := by
        filter_upwards [hU] with ω hω
        simp only [Pi.sub_apply, hω, hL N]
        ring
      rw [eLpNorm_congr_ae e0]
      exact eLpNorm_sub_le one_le_two
    · filter_upwards [hU, a1, a2] with ω h0 h3 h4
      rw [h0, h3, h4]
  constructor
  · intro χ hχ Ω _ P _ X F hin Xlim D v W hc Wn hn ν hν T hT φ hφ
    have h := key χ hχ Ω P X F hin Xlim D v W hc Wn hn ν hν T hT φ hφ
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro χ hχ Ω _ P _ X F hin Xlim D v W hc Wn hn ν hν T hT φ hφ
    exact (key χ hχ Ω P X F hin Xlim D v W hc Wn hn ν hν T hT φ hφ).2.2.2

end D4
#print axioms D4.NG08_identify_holds
