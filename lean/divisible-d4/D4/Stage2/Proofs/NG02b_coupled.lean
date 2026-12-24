/-
NG02b (l.1572-1576): along a subsequence there is a coupling with the right side on which
the tested odometers of the lattice noise converge in probability to `U_T`.
-/
import D4.Stage2.NonGauss
import D4.Pieces.Removal
import D4.Proofs.Shared.Pairing

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Convergence in measure passes to differences. -/
private lemma NG02b_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : ℕ → Ω → ℝ}
    {a b : Ω → ℝ} (hf : TendstoInMeasure P f atTop a) (hg : TendstoInMeasure P g atTop b) :
    TendstoInMeasure P (fun k ω => f k ω - g k ω) atTop (fun ω => a ω - b ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun k => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  rw [Set.mem_ofPred_eq, sub_sub_sub_comm] at hω
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  have := norm_sub_le (f k ω - a ω) (g k ω - b ω)
  linarith [hc.1, hc.2]

/-- Convergence in measure passes to constant multiples. -/
private lemma NG02b_const_mul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {a : Ω → ℝ} (c : ℝ) (hf : TendstoInMeasure P f atTop a) :
    TendstoInMeasure P (fun k ω => c * f k ω) atTop (fun ω => c * a ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hc : (0 : ℝ) < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf (ε / (|c| + 1)) (div_pos hε hc)) (fun _ => zero_le) fun k => measure_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [← mul_sub, norm_mul, Real.norm_eq_abs c] at hω
  rw [div_le_iff₀ hc]
  nlinarith [norm_nonneg (f k ω - a ω)]

/-- The mean odometer of the masses of variance `ν²`, on a coupling. -/
private lemma NG02b_mean (g01 : NG01_latticeNoise) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ)
    {N : ℝ} (hN : 1 ≤ N) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hin : IsLatticeInput χ N P h Fl) {ν : ℝ} (hν : 0 < ν) (j : ℕ) :
    Sandpile.meanOdometer (massesLaw ν) j =
      ν / nuStar * ∫ ω, (Sval (YN χ N h Fl ω) j 0 - YN χ N h Fl ω 0) ∂P := by
  obtain ⟨hm, hlaw, hid⟩ := g01.1 χ hχ N hN Ω P h Fl hin ν hν
  unfold Sandpile.meanOdometer
  rw [← hlaw, integral_map hm.aemeasurable
    (Sandpile.measurable_odometer j 0).aestronglyMeasurable, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => hid ω j 0)

theorem NG02b_coupled_holds (s14 : S14_coupling) (con : ConstructionExists)
    (m04 : M04_properties) (r12 : R12_tested) (r13 : R13_centre) (g01 : NG01_latticeNoise) :
    NG02b_coupled := by
  intro χ hχ Nk0 hNk0 h1
  obtain ⟨s, hs, Ω, mΩ, P, hP, h, Fl, X, F, Xlim', hcoup⟩ := s14 χ hχ Nk0 hNk0 h1
  obtain ⟨Nk, hNk⟩ : ∃ Nk : ℕ → ℝ, Nk = fun k => Nk0 (s k) := ⟨_, rfl⟩
  rw [← hNk] at hcoup
  obtain ⟨Xl, D, v, W, hc⟩ := con χ hχ Ω P X F hcoup.input
  have hmf := m04 χ hχ Ω P X F hcoup.input D hc.barrier
  have hgood : ∀ᵐ ω ∂P, ∀ b, 1 ≤ b → GoodMeasure (D b ω) := by
    refine ae_all_iff.2 fun b => ?_
    by_cases hb : 1 ≤ b
    · filter_upwards [hmf.1 b hb] with ω hω using fun _ => hω
    · exact Eventually.of_forall fun ω h => absurd h hb
  have hmono : ∀ᵐ ω ∂P, ∀ b b', 1 ≤ b → b ≤ b' → D b ω ≤ D b' ω := by
    refine ae_all_iff.2 fun b => ae_all_iff.2 fun b' => ?_
    by_cases hb : 1 ≤ b ∧ b ≤ b'
    · filter_upwards [hmf.2.2.1 b b' hb.1 hb.2] with ω hω using fun _ _ => hω
    · exact Eventually.of_forall fun ω h1 h2 => absurd ⟨h1, h2⟩ hb
  -- the construction has its own scale limit, equal to that of the coupling
  have hcd : CData χ Nk P h Fl X F Xl D := by
    refine ⟨⟨hcoup.large, hcoup.one_le, hcoup.lattice, hcoup.input, hc.scaleLimit,
      hcoup.coarse, hcoup.pinned, fun ψ hψ => ?_⟩, hc.barrier, hgood, hmono⟩
    have h3 : Xlim' ψ =ᵐ[P] Xl ψ :=
      tendstoInMeasure_ae_unique
        (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hcoup.scaleLimit ψ hψ).2)
        (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hc.scaleLimit ψ hψ).2)
    refine (hcoup.fine ψ hψ).congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [h3] with ω hω
    rw [hω]
  refine ⟨s, hs, Ω, mΩ, P, hP, h, Fl, X, F, Xl, D, v, W, hNk ▸ hcd.coupling, hc,
    fun ν hν T hT φ hφ => ?_⟩
  have e1 : ∀ k, Nk0 (s k) = Nk k := fun k => by rw [hNk]
  simp only [e1]
  have hstar : 0 < nuStar := by unfold nuStar; positivity
  obtain ⟨c0, h12⟩ := r12 χ hχ T hT
  have h12' := h12 Ω P Nk h Fl X F Xl D hcd v W hc
  obtain ⟨Wbar, hWbar, hmean⟩ := r13 χ hχ T hT c0 Ω P Nk h Fl X F Xl D hcd v W hc h12'
  have hmeanν : ∀ k, Sandpile.meanOdometer (massesLaw ν) ⌊T * Nk k ^ 2⌋₊ =
      ν / nuStar * Sandpile.meanOdometer (massesLaw nuStar) ⌊T * Nk k ^ 2⌋₊ := by
    intro k
    rw [NG02b_mean g01 hχ (hcoup.one_le k) (hcoup.lattice k) hν,
      NG02b_mean g01 hχ (hcoup.one_le k) (hcoup.lattice k) hstar, div_self hstar.ne', one_mul]
  -- the four terms
  have hA : TendstoInMeasure P
      (fun k ω => latticePairing (Nk k) (fun x =>
        Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x - mlat (Vsc χ (Nk k))) φ)
      atTop (fun ω => ∫ x, (c0 + W T ω x) * φ x) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (h12' φ hφ).2.2
  have hB : TendstoInMeasure P
      (fun k ω => latticePairing (Nk k) (fun x => h k (Vsc χ (Nk k)) x ω) φ)
      atTop (Xl φ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hcd.coupling.fine φ hφ)
  have hC : TendstoInMeasure P
      (fun k ω => latticePairing (Nk k) (fun x => Fl k x ω) φ)
      atTop (fun ω => ∫ x, F x ω * φ x) := by
    refine tendstoInMeasure_of_tendsto_ae (fun k => (Pairing_meas (Nk k) hφ
      (fun ω x => Fl k x ω) fun x => (hcoup.lattice k).measurable_F x).aestronglyMeasurable) ?_
    filter_upwards [hcoup.pinned] with ω hω
    exact Pairing_pinned Nk Fl F ω (hcoup.input.pinned.continuous ω) hω hφ
  have hE : TendstoInMeasure P
      (fun k (_ : Ω) => (Sandpile.meanOdometer (massesLaw nuStar) ⌊T * Nk k ^ 2⌋₊ -
        mlat (Vsc χ (Nk k))) * ∫ x, φ x)
      atTop (fun _ => (c0 + Wbar) * ∫ x, φ x) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => hmean.mul_const _)
  have hall := NG02b_const_mul (ν / nuStar) (NG02b_sub (NG02b_sub (NG02b_sub hA hB) hC) hE)
  refine hall.congr (fun k => Eventually.of_forall fun ω => ?_) ?_
  · have hid := (g01.1 χ hχ (Nk k) (hcoup.one_le k) Ω P (h k) (Fl k)
      (hcoup.lattice k) ν hν).2.2 ω ⌊T * Nk k ^ 2⌋₊
    refine (Pairing_split (Nk k) (ν / nuStar)
      (Sandpile.meanOdometer (massesLaw nuStar) ⌊T * Nk k ^ 2⌋₊) (mlat (Vsc χ (Nk k))) hφ
      (fun x => Sval (YN χ (Nk k) (h k) (Fl k) ω) ⌊T * Nk k ^ 2⌋₊ x)
      (fun x => h k (Vsc χ (Nk k)) x ω) (fun x => Fl k x ω)).symm.trans ?_
    congr 1
    funext x
    unfold centredOdometer
    rw [hid x, hmeanν k]
    rfl
  · have hcent : ∀ᵐ ω ∂P, (∫ x, (c0 + W T ω x) * φ x) - (c0 + Wbar) * ∫ x, φ x =
        ∫ x, (W T ω x - ∫ ω', W T ω' x ∂P) * φ x := by
      obtain ⟨wA, hwA⟩ := hc.limits T hT
      exact Pairing_centred (W T) c0 Wbar hWbar hφ (hwA.1 _ hφ.2.1).2.2.1
    filter_upwards [hcent] with ω hω
    unfold limitField limitPairing
    rw [← hω]
    ring

end D4

#print axioms D4.NG02b_coupled_holds
