-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C19, eq:meanC (l.1065-1070): eq:conditional at `k = 0` and eq:collapse give
`J_M(z) = lim_L J_{M,L}(z)` by the Cauchy criterion, and the mean of the total charge.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import D4.Pieces.Heat
import D4.Proofs.Shared.Payoff
import D4.Proofs.Shared.PathLaw
import D4.Proofs.Shared.LatticeLaw

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The cube containing a point of `cube M q` is that cube. -/
private lemma C19_mean_cubeOf {M : ℕ} (hM : 1 ≤ M) {q x : Z4} (hx : x ∈ cube M q) :
    cubeOf M x = cube M q ∧ (fun i => x i % (M : ℤ)) = fun i => x i - (M : ℤ) * q i := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hdiv : ∀ i, x i / (M : ℤ) = q i := by
    intro i
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
    refine le_antisymm ?_ ?_
    · have h' : x i < (q i + 1) * (M : ℤ) := by
        rw [add_mul, one_mul, mul_comm (q i)]
        exact h.2
      have := (Int.ediv_lt_iff_lt_mul hM0).2 h'
      omega
    · refine (Int.le_ediv_iff_mul_le hM0).2 ?_
      rw [mul_comm]
      exact h.1
  refine ⟨?_, ?_⟩
  · unfold cubeOf
    congr 1
    funext i
    exact hdiv i
  · funext i
    rw [Int.emod_def, hdiv]

private lemma C19_mean_sum {M : ℕ} (hM : 1 ≤ M) (q : Z4) (f : Z4 → ℝ) :
    ∑ x ∈ cube M q, f (fun i => x i % (M : ℤ)) = ∑ y ∈ cube M 0, f y := by
  have h1 : ∑ x ∈ cube M q, f (fun i => x i % (M : ℤ))
      = ∑ x ∈ cube M q, f (fun i => x i - (M : ℤ) * q i) :=
    Finset.sum_congr rfl fun x hx => by rw [(C19_mean_cubeOf hM hx).2]
  rw [h1]
  refine Finset.sum_bij' (fun x _ => fun i => x i - (M : ℤ) * q i)
    (fun y _ => fun i => y i + (M : ℤ) * q i) (fun x hx => ?_) (fun y hy => ?_)
    (fun x _ => ?_) (fun y _ => ?_) (fun x _ => rfl)
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
    simp only [Pi.zero_apply, mul_zero, zero_add]
    omega
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
    simp only [Pi.zero_apply, mul_zero, zero_add] at h
    omega
  · funext i
    simp
  · funext i
    simp

private lemma C19_mean_card (M : ℕ) (q : Z4) : (cube M q).card = M ^ 4 := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp

/-- The mean of the total charge against `J_{M,L}`, for `L` large. -/
private lemma C19_mean_key (h1 : C13_collapse) (h2 : C18_conditional) (h3 : C15_scalar)
    (h5 : S08_variance) (h6 : C02_bounds) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {M : ℕ}
    (hM : 1 ≤ M) {b d ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ L0 : ℝ, 0 < L0 ∧ ∀ L : ℝ, L0 ≤ L →
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (Ψ : ℝ → Z4 → Ω' → ℝ) (Fl' : Z4 → Ω' → ℝ), IsLatticeInput χ (tau χ L) P' Ψ Fl' →
    ∀ᶠ N : ℝ in atTop,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ), IsLatticeInput χ N P h Fl → ∀ q : Z4,
      |N ^ 2 / (M : ℝ) ^ 4 * ∫ ω, total (cube M q) (payoff (Vsc χ N) b d h ω) ∂P -
        b * Real.exp (2 * d) * JML χ M L P' Ψ (b + d)| ≤ ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨L1, hL1⟩ := h1 χ hχ M hM b d (ε / 2) hb hε2
  refine ⟨max L1 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro L hL Ω' _ P' _ Ψ Fl' HΨ
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hL)
  filter_upwards [hL1 L (le_trans (le_max_left _ _) hL),
    h2 χ hχ M hM b d L 0 (ε / 2) hb hL0 le_rfl hε2 Ω' P' Ψ Fl' HΨ, eventually_gt_atTop 0]
    with N hC13 hC18 hN
  intro Ω _ P _ h Fl H q
  have hV : 0 ≤ Vsc χ N := LatticeLaw_Vsc_nonneg hχ N
  set n := Vsc χ N with hn
  have h00 : ∀ x : Z4, h 0 x =ᵐ[P] 0 := fun x => pathLaw_zero h5 hχ hN H x hV
  -- the payoff is integrable
  have hpm : Measurable fun ω => payoff n b d h ω :=
    Measurable.of_eval fun y =>
      LatticeLaw_measurable_payoff hV H.measurable_h H.continuous y measurable_const
  have hqi : ∀ (Q : Finset Z4) (x : Z4),
      Integrable (fun ω => charge Q (payoff n b d h ω) x) P := by
    intro Q x
    have hg : Integrable (fun ω => |h n x ω| + (|mlat n| + |d|)) P :=
      (((pathLaw_memLp H n x).integrable one_le_two).abs).add (integrable_const _)
    refine Integrable.mono' hg
      (pathPay_charge_measurable h6 Q x hpm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    refine (pathPay_charge_norm h6 Q _ x).trans (max_le ?_ (by positivity))
    unfold payoff
    split_ifs
    · refine max_le ?_ (by positivity)
      have h1 := le_abs_self (h n x ω)
      have h2 := neg_le_abs (mlat n)
      have h3 := le_abs_self d
      linarith
    · positivity
  set J : Z4 → ℝ := fun y => Jint χ (fun H => charge (cube M 0) H y) L P' Ψ (b + d) with hJ
  have hx : ∀ x : Z4,
      |N ^ 2 * ∫ ω, charge (cubeOf M x) (payoff n b d h ω) x ∂P
        - b * Real.exp (2 * d) * J (fun i => x i % (M : ℤ))| ≤ ε := by
    intro x
    obtain ⟨hdi, hdb⟩ := hC13 Ω P h Fl H x
    obtain ⟨hmi, hmb⟩ := hC18 Ω P h Fl H x
    set f := fun ω => charge (cubeOf M x) (payoff n b d h ω) x with hf
    set g := fun ω => charge (cubeOf M x) (payoff n b d (colPath n L h x) ω) x with hg
    have hfi : Integrable f P := hqi _ x
    have hgi : Integrable g P := by
      refine (hfi.sub hdi).congr (Eventually.of_forall fun ω => ?_)
      simp [hf, hg]
    have hm : coarseSigma h 0 ≤ (inferInstance : MeasurableSpace Ω) := by
      refine iSup₂_le fun s _ => iSup_le fun y => ?_
      exact (H.measurable_h s y).comap_le
    set main : Ω → ℝ := fun ω => open scoped Classical in
      (if ∀ s ∈ Set.Icc 0 (0 : ℝ), h s x ω - slope n * s ≤ b then
        (b + slope n * 0 - h 0 x ω) * Real.exp (2 * h 0 x ω - 2 * 0) else 0) *
      (Real.exp (2 * d) * J (fun i => x i % (M : ℤ))) with hmain
    have hmi' : Integrable main P := hmi
    have hmb' : ∫ ω, |N ^ 2 * (P[g|coarseSigma h 0]) ω - main ω| ∂P ≤ ε / 2 := hmb
    have hmc : main =ᵐ[P] fun _ => b * Real.exp (2 * d) * J (fun i => x i % (M : ℤ)) := by
      filter_upwards [h00 x] with ω hω
      have h0 : h 0 x ω = 0 := hω
      have hc : ∀ s ∈ Set.Icc 0 (0 : ℝ), h s x ω - slope n * s ≤ b := by
        intro s hs
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        rw [hs0, h0, mul_zero, sub_zero]
        exact hb.le
      simp only [hmain, ite_eq_left hc, h0, mul_zero, add_zero, sub_zero, Real.exp_zero, mul_one,
        mul_assoc]
    have hA : |N ^ 2 * ∫ ω, g ω ∂P - b * Real.exp (2 * d) * J (fun i => x i % (M : ℤ))|
        ≤ ε / 2 := by
      have h1 : ∫ ω, (N ^ 2 * (P[g|coarseSigma h 0]) ω - main ω) ∂P
          = N ^ 2 * ∫ ω, g ω ∂P - b * Real.exp (2 * d) * J (fun i => x i % (M : ℤ)) := by
        rw [integral_sub (integrable_condExp.const_mul _) hmi', integral_const_mul,
          integral_condExp hm, integral_congr_ae hmc, integral_const]
        simp
      rw [← h1]
      exact (abs_integral_le_integral_abs).trans hmb'
    have hB : |N ^ 2 * ∫ ω, f ω ∂P - N ^ 2 * ∫ ω, g ω ∂P| ≤ ε / 2 := by
      rw [← mul_sub, ← integral_sub hfi hgi, abs_mul, abs_of_nonneg (sq_nonneg N)]
      exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg N)).trans hdb
    refine (abs_sub_le _ (N ^ 2 * ∫ ω, g ω ∂P) _).trans ?_
    linarith
  -- sum over the cube
  have hM4 : (0 : ℝ) < (M : ℝ) ^ 4 := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have htot : ∫ ω, total (cube M q) (payoff n b d h ω) ∂P
      = ∑ x ∈ cube M q, ∫ ω, charge (cubeOf M x) (payoff n b d h ω) x ∂P := by
    unfold total
    rw [integral_finsetSum _ fun x _ => hqi _ x]
    exact Finset.sum_congr rfl fun x hx => by rw [(C19_mean_cubeOf hM hx).1]
  have hJM : JML χ M L P' Ψ (b + d)
      = (∑ x ∈ cube M q, J (fun i => x i % (M : ℤ))) / (M : ℝ) ^ 4 := by
    rw [C19_mean_sum hM q J]
    exact (h3 χ hχ M hM L hL0 Ω' P' Ψ Fl' HΨ).2.2.2 (b + d)
  have heq : N ^ 2 / (M : ℝ) ^ 4 * ∫ ω, total (cube M q) (payoff n b d h ω) ∂P -
        b * Real.exp (2 * d) * JML χ M L P' Ψ (b + d)
      = (∑ x ∈ cube M q, (N ^ 2 * ∫ ω, charge (cubeOf M x) (payoff n b d h ω) x ∂P
          - b * Real.exp (2 * d) * J (fun i => x i % (M : ℤ)))) / (M : ℝ) ^ 4 := by
    rw [htot, hJM, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [heq, abs_div, abs_of_pos hM4, div_le_iff₀ hM4]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hx x).trans ?_)
  rw [Finset.sum_const, C19_mean_card, nsmul_eq_mul, mul_comm]
  push_cast
  exact le_rfl

theorem C19_mean_holds (h1 : C13_collapse) (h2 : C18_conditional) (h3 : C15_scalar)
    (h4 : C27_ageFamily) (h5 : S08_variance) (h6 : C02_bounds) : C19_mean := by
  intro χ hχ
  obtain ⟨Ω0, _, P0, _, Ψ0, Fl0, hfam⟩ := h4 χ hχ
  obtain ⟨-, hmonoV, hV0, -, -, htau, -⟩ := h5 χ hχ
  have htauT : Tendsto (tau χ) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eventually_gt_atTop (max (Vsc χ (max B 0)) 0)] with s hs
    have hs0 : 0 ≤ s := (lt_of_le_of_lt (le_max_right _ _) hs).le
    obtain ⟨ht0, htV⟩ := htau s hs0
    by_contra h
    have h' : tau χ s ≤ max B 0 := (not_le.1 h).le.trans (le_max_left _ _)
    have := hmonoV.monotoneOn (Set.mem_Ici.2 ht0) (Set.mem_Ici.2 (le_max_right B 0)) h'
    rw [htV] at this
    exact absurd (lt_of_le_of_lt (le_max_left _ _) hs) (not_lt.2 this)
  -- large ages of a family are lattice inputs
  have hage : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ), IsAgeFamily χ P Ψ Fl →
      ∀ᶠ L : ℝ in atTop, IsLatticeInput χ (tau χ L) P (Ψ L) (Fl L) := by
    intro Ω _ P _ Ψ Fl hA
    filter_upwards [eventually_gt_atTop 0, htauT.eventually_ge_atTop 1] with L hL ht
    exact hA L hL ht
  -- two age families at large ages nearly agree
  have hclose : ∀ M : ℕ, 1 ≤ M → ∀ z : ℝ, 0 < z → ∀ ε : ℝ, 0 < ε →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ), IsAgeFamily χ P Ψ Fl →
      ∃ L0 : ℝ, ∀ L L' : ℝ, L0 ≤ L → L0 ≤ L' →
        |JML χ M L P (Ψ L) z - JML χ M L' P0 (Ψ0 L') z| ≤ ε := by
    intro M hM z hz ε hε Ω _ P _ Ψ Fl hA
    have hzε : 0 < z * ε / 2 := by positivity
    obtain ⟨K0, -, hK⟩ := C19_mean_key h1 h2 h3 h5 h6 hχ hM (d := 0) hz hzε
    obtain ⟨A, hA'⟩ := eventually_atTop.1 (hage Ω P Ψ Fl hA)
    obtain ⟨A0, hA0'⟩ := eventually_atTop.1 (hage Ω0 P0 Ψ0 Fl0 hfam)
    refine ⟨max K0 (max A A0), fun L L' hL hL' => ?_⟩
    have e1 := hK L (le_trans (le_max_left _ _) hL) Ω P (Ψ L) (Fl L)
      (hA' L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL))
    have e2 := hK L' (le_trans (le_max_left _ _) hL') Ω0 P0 (Ψ0 L') (Fl0 L')
      (hA0' L' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL'))
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
      (((htauT.eventually e1).and (htauT.eventually e2)).and (hage Ω0 P0 Ψ0 Fl0 hfam)).exists
    have f1 := hs1 Ω0 P0 (Ψ0 s) (Fl0 s) hs3 0
    have f2 := hs2 Ω0 P0 (Ψ0 s) (Fl0 s) hs3 0
    simp only [add_zero, mul_zero, Real.exp_zero, mul_one] at f1 f2
    have h := abs_sub_le (z * JML χ M L P (Ψ L) z)
      ((tau χ s) ^ 2 / (M : ℝ) ^ 4 * ∫ ω, total (cube M 0)
        (payoff (Vsc χ (tau χ s)) z 0 (Ψ0 s) ω) ∂P0) (z * JML χ M L' P0 (Ψ0 L') z)
    rw [abs_sub_comm] at f1
    have h' : |z * JML χ M L P (Ψ L) z - z * JML χ M L' P0 (Ψ0 L') z| ≤ z * ε := by
      linarith
    rw [← mul_sub, abs_mul, abs_of_pos hz] at h'
    exact le_of_mul_le_mul_left h' hz
  -- the limit
  have hlim : ∀ M : ℕ, 1 ≤ M → ∀ z : ℝ, ∃ j : ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Ψ : ℝ → ℝ → Z4 → Ω → ℝ) (Fl : ℝ → Z4 → Ω → ℝ), IsAgeFamily χ P Ψ Fl →
        Tendsto (fun L => JML χ M L P (Ψ L) z) atTop (𝓝 j) := by
    intro M hM z
    rcases le_or_gt z 0 with hz | hz
    · refine ⟨0, fun Ω _ P _ Ψ Fl hA => tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_gt_atTop 0, hage Ω P Ψ Fl hA] with L hL H
      exact ((h3 χ hχ M hM L hL Ω P (Ψ L) (Fl L) H).2.1 z hz).symm
    have hcau : Cauchy (map (fun L => JML χ M L P0 (Ψ0 L) z) atTop) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨L0, hL0⟩ := hclose M hM z hz (ε / 4) (by positivity) Ω0 P0 Ψ0 Fl0 hfam
      refine ⟨(fun L => JML χ M L P0 (Ψ0 L) z) '' Set.Ici L0,
        image_mem_map (Ici_mem_atTop L0), ?_⟩
      rintro _ ⟨L, hL, rfl⟩ _ ⟨L', hL', rfl⟩
      have a1 := hL0 L L0 hL le_rfl
      have a2 := hL0 L' L0 hL' le_rfl
      rw [Real.dist_eq]
      have h := abs_sub_le (JML χ M L P0 (Ψ0 L) z) (JML χ M L0 P0 (Ψ0 L0) z)
        (JML χ M L' P0 (Ψ0 L') z)
      rw [abs_sub_comm (JML χ M L0 P0 (Ψ0 L0) z)] at h
      linarith
    obtain ⟨j, hj⟩ := CompleteSpace.complete hcau
    have hj' : Tendsto (fun L => JML χ M L P0 (Ψ0 L) z) atTop (𝓝 j) := hj
    refine ⟨j, fun Ω _ P _ Ψ Fl hA => ?_⟩
    have hdiff : Tendsto (fun L => JML χ M L P (Ψ L) z - JML χ M L P0 (Ψ0 L) z) atTop (𝓝 0) := by
      refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨L0, hL0⟩ := hclose M hM z hz (ε / 2) (half_pos hε) Ω P Ψ Fl hA
      refine ⟨L0, fun L hL => ?_⟩
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hL0 L L hL hL) (half_lt_self hε)
    have h := hdiff.add hj'
    rw [zero_add] at h
    exact h.congr fun L => sub_add_cancel _ _
  choose J hJ using fun (M : ℕ) (hM : 1 ≤ M) (z : ℝ) => hlim M hM z
  refine ⟨fun M z => if hM : 1 ≤ M then J M hM z else 0, ?_, ?_⟩
  · intro M hM z Ω _ P _ Ψ Fl hA
    simp only [dite_eq_left hM]
    exact hJ M hM z Ω P Ψ Fl hA
  intro M hM b d ε hb hε
  have hC : 0 < b * Real.exp (2 * d) := mul_pos hb (Real.exp_pos _)
  obtain ⟨K0, -, hK⟩ := C19_mean_key h1 h2 h3 h5 h6 hχ hM (d := d) hb (half_pos hε)
  have hT := hJ M hM (b + d) Ω0 P0 Ψ0 Fl0 hfam
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.1 hT (ε / 2 / (b * Real.exp (2 * d)))
    (div_pos (half_pos hε) hC)
  obtain ⟨A0, hA0'⟩ := eventually_atTop.1 (hage Ω0 P0 Ψ0 Fl0 hfam)
  set L := max K0 (max A A0) with hL
  have e1 := hK L (le_max_left _ _) Ω0 P0 (Ψ0 L) (Fl0 L)
    (hA0' L (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hAL := hA L (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.dist_eq, lt_div_iff₀ hC] at hAL
  filter_upwards [e1] with N hN
  intro Ω _ P _ h Fl H q
  have f1 := hN Ω P h Fl H q
  simp only [dite_eq_left hM]
  have f2 : |b * Real.exp (2 * d) * JML χ M L P0 (Ψ0 L) (b + d)
      - b * Real.exp (2 * d) * J M hM (b + d)| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hC, mul_comm]
    exact hAL.le
  refine (abs_sub_le _ (b * Real.exp (2 * d) * JML χ M L P0 (Ψ0 L) (b + d)) _).trans ?_
  linarith

end D4
