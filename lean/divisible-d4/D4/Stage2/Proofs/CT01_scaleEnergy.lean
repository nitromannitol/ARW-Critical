/-
CT01: the Fourier `H^{-r}` energy of the cut-off lattice field `h_n` has expectation
bounded uniformly in `N` (l.319-336).  The field is split into its increments over the
scales `(N e^{-j-1}, N e^{-j}]`; they are uncorrelated, have bounded variance and range
`R N e^{-j}`.
-/
import D4.Stage2.MeanTime
import D4.Proofs.Shared.ScaleFacts
import D4.Proofs.Shared.S14_coupling_Fine
import LatticeProb.Analysis.Sobolev.PlancherelPackaging
import D4.Stage2.Proofs.Shared.FreqSplit

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace D4

/-! ### The Fourier side -/

/-- The Fourier coefficient of the cell of `x`, weighted by the cut-off. -/
private noncomputable def CT01_coef (N : ℝ) (cut : E4 → ℝ) (x : Z4) (ξ : E4) : ℂ :=
  𝓕 (fun z => (((cell N ⁻¹' {x}).indicator cut z : ℝ) : ℂ)) ξ

private lemma CT01_int (N : ℝ) {cut : E4 → ℝ} (hcut : Integrable cut) (x : Z4) :
    Integrable (fun z => (((cell N ⁻¹' {x}).indicator cut z : ℝ) : ℂ)) :=
  (hcut.indicator (S14_coupling_measurableSet_cell N x)).ofReal

private lemma CT01_coef_cont (N : ℝ) {cut : E4 → ℝ} (hcut : Integrable cut) (x : Z4) :
    Continuous (CT01_coef N cut x) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (CT01_int N hcut x)

private lemma CT01_coef_le {N : ℝ} (hN : 0 < N) {cut : E4 → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hcut : Integrable cut) (hb : ∀ z, ‖cut z‖ ≤ M) (x : Z4) (ξ : E4) :
    ‖CT01_coef N cut x ξ‖ ≤ M / N ^ 4 := by
  have hA := S14_coupling_measurableSet_cell N x
  have hfin : volume (cell N ⁻¹' {x}) ≠ ∞ := by
    rw [S14_coupling_vol_cell hN]; exact ENNReal.ofReal_ne_top
  refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
  have h1 : ∫ z, ‖(((cell N ⁻¹' {x}).indicator cut z : ℝ) : ℂ)‖
      ≤ ∫ z, (cell N ⁻¹' {x}).indicator (fun _ => M) z := by
    refine integral_mono (CT01_int N hcut x).norm
      ((integrable_indicator_iff hA).2 (integrableOn_const hfin)) fun z => ?_
    rw [Complex.norm_real, norm_indicator_eq_indicator_norm]
    exact Set.indicator_le_indicator (hb z)
  refine h1.trans (le_of_eq ?_)
  rw [integral_indicator_const _ hA, measureReal_def, S14_coupling_vol_cell hN,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- The cut-off step function as a finite sum over sites. -/
private lemma CT01_split {N ρ : ℝ} (hN : 0 < N) {cut : E4 → ℝ}
    (hρ : ∀ z, cut z ≠ 0 → ‖z‖ ≤ ρ) (f : Z4 → ℝ) (z : E4) :
    cut z * f (cell N z)
      = ∑ x ∈ S14_coupling_sites N ρ, f x * (cell N ⁻¹' {x}).indicator cut z := by
  by_cases hz : cut z = 0
  · rw [hz, zero_mul]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [hz]
  · rw [Finset.sum_eq_single (cell N z)]
    · rw [Set.indicator_of_mem (by simp), mul_comm]
    · intro x _ hx
      rw [Set.indicator_of_notMem (by simpa using Ne.symm hx), mul_zero]
    · exact fun h => absurd (S14_coupling_cell_mem hN (hρ z hz)) h

private lemma CT01_fourier {N ρ : ℝ} (hN : 0 < N) {cut : E4 → ℝ} (hcut : Integrable cut)
    (hρ : ∀ z, cut z ≠ 0 → ‖z‖ ≤ ρ) (f : Z4 → ℝ) (ξ : E4) :
    𝓕 (fun z => ((cut z * f (cell N z) : ℝ) : ℂ)) ξ
      = ∑ x ∈ S14_coupling_sites N ρ, (f x : ℂ) * CT01_coef N cut x ξ := by
  have h1 : (fun z => ((cut z * f (cell N z) : ℝ) : ℂ))
      = fun z => ∑ x ∈ S14_coupling_sites N ρ,
          (f x : ℂ) * (((cell N ⁻¹' {x}).indicator cut z : ℝ) : ℂ) := by
    funext z
    rw [CT01_split hN hρ f z]
    push_cast
    rfl
  unfold CT01_coef
  rw [h1]
  simp only [Real.fourier_eq, Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  · intro x _
    exact (Real.fourierIntegral_convergent_iff ξ).2 ((CT01_int N hcut x).const_mul _)

/-! ### The increments over the scales -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {χ : 𝓢(ℝ, ℝ)} {N : ℝ}
  {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

/-- The increment of `h` carrying the scales `(a, b]`. -/
private noncomputable def CT01_inc (χ : ℝ → ℝ) (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (a b : ℝ)
    (x : Z4) (ω : Ω) : ℝ :=
  h (Vsc χ N - Vsc χ a) x ω - h (Vsc χ N - Vsc χ b) x ω

private lemma CT01_int_scale (h3 : S03_origin) (h8 : S08_variance) (hχ : Admissible χ)
    (hN : 0 < N) (z : Z4) :
    IntegrableOn (fun t => Klat χ t z / t) (Set.Ioc 0 N) := by
  have h0 := (h8 χ hχ).2.2.2.2.1 N hN
  refine Integrable.mono' h0
    ((W04_edge_measurable_Klat χ.continuous hχ.nonneg z).div measurable_id).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
  exact div_le_div_of_nonneg_right (((h3 χ hχ).1 t ht.1).2 z) ht.1.le

private lemma CT01_split_scale (h3 : S03_origin) (h8 : S08_variance) (hχ : Admissible χ)
    (hN : 0 < N) (z : Z4) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    ∫ t in Set.Ioc a N, Klat χ t z / t
      = (∫ t in Set.Ioc a b, Klat χ t z / t) + ∫ t in Set.Ioc b N, Klat χ t z / t := by
  have hi := CT01_int_scale h3 h8 hχ hN z
  rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc ha hb))
    (hi.mono_set (Set.Ioc_subset_Ioc (ha.trans hab) le_rfl)), Set.Ioc_union_Ioc_eq_Ioc hab hb]

private lemma CT01_covH (h8 : S08_variance) (hχ : Admissible χ)
    (H : IsLatticeInput χ N P h Fl) (hN : 0 < N) {a c : ℝ} (ha : 0 ≤ a) (haN : a ≤ N)
    (hc : 0 ≤ c) (hcN : c ≤ N) (x y : Z4) :
    ∫ ω, h (Vsc χ N - Vsc χ a) x ω * h (Vsc χ N - Vsc χ c) y ω ∂P
      = ∫ t in Set.Ioc (max a c) N, Klat χ t (x - y) / t := by
  obtain ⟨-, hmono, hV0, -, -, htau, -⟩ := h8 χ hχ
  have hm := hmono.monotoneOn
  have hVnn : ∀ t, 0 ≤ t → 0 ≤ Vsc χ t := fun t ht => by
    have := hm Set.self_mem_Ici ht ht
    rwa [hV0] at this
  have hmem : ∀ t, 0 ≤ t → t ≤ N → Vsc χ N - Vsc χ t ∈ Set.Icc 0 (Vsc χ N) := by
    intro t ht htN
    have := hm ht hN.le htN
    exact ⟨by linarith, by linarith [hVnn t ht]⟩
  rw [H.cov_h _ (hmem a ha haN) _ (hmem c hc hcN)]
  unfold covH
  have hac : 0 ≤ max a c := ha.trans (le_max_left _ _)
  have h1 : min (Vsc χ N - Vsc χ a) (Vsc χ N - Vsc χ c) = Vsc χ N - Vsc χ (max a c) := by
    rcases le_total a c with h | h
    · rw [max_eq_right h, min_eq_right (by linarith [hm ha hc h])]
    · rw [max_eq_left h, min_eq_left (by linarith [hm hc ha h])]
  have h2 : tau χ (Vsc χ (max a c)) = max a c := by
    obtain ⟨t0, t1⟩ := htau _ (hVnn _ hac)
    exact hmono.injOn t0 hac t1
  rw [h1, sub_sub_cancel, h2]

private lemma CT01_memLp (H : IsLatticeInput χ N P h Fl) (s : ℝ) (x : Z4) :
    MemLp (h s x) 2 P :=
  (H.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two

/-- The covariance of two increments, in terms of the four integrals. -/
private lemma CT01_cov_inc (h8 : S08_variance) (hχ : Admissible χ)
    (H : IsLatticeInput χ N P h Fl) (hN : 0 < N) {a b c d : ℝ} (ha : 0 ≤ a) (haN : a ≤ N)
    (hb : 0 ≤ b) (hbN : b ≤ N) (hc : 0 ≤ c) (hcN : c ≤ N) (hd : 0 ≤ d) (hdN : d ≤ N)
    (x y : Z4) :
    ∫ ω, CT01_inc χ N h a b x ω * CT01_inc χ N h c d y ω ∂P
      = (∫ t in Set.Ioc (max a c) N, Klat χ t (x - y) / t)
        - (∫ t in Set.Ioc (max a d) N, Klat χ t (x - y) / t)
        - (∫ t in Set.Ioc (max b c) N, Klat χ t (x - y) / t)
        + ∫ t in Set.Ioc (max b d) N, Klat χ t (x - y) / t := by
  have i : ∀ s r : ℝ, Integrable (fun ω => h s x ω * h r y ω) P := fun s r =>
    (CT01_memLp H s x).integrable_mul (CT01_memLp H r y)
  rw [← CT01_covH h8 hχ H hN ha haN hc hcN x y, ← CT01_covH h8 hχ H hN ha haN hd hdN x y,
    ← CT01_covH h8 hχ H hN hb hbN hc hcN x y, ← CT01_covH h8 hχ H hN hb hbN hd hdN x y,
    ← integral_sub (i _ _) (i _ _), ← integral_sub ((i _ _).sub' (i _ _)) (i _ _),
    ← integral_add (((i _ _).sub' (i _ _)).sub' (i _ _)) (i _ _)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [CT01_inc]
  ring

private lemma CT01_var_inc (h3 : S03_origin) (h8 : S08_variance) (hχ : Admissible χ)
    (H : IsLatticeInput χ N P h Fl) (hN : 0 < N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbN : b ≤ N) (x y : Z4) :
    ∫ ω, CT01_inc χ N h a b x ω * CT01_inc χ N h a b y ω ∂P
      = ∫ t in Set.Ioc a b, Klat χ t (x - y) / t := by
  have haN := hab.trans hbN
  have hb := ha.trans hab
  rw [CT01_cov_inc h8 hχ H hN ha haN hb hbN ha haN hb hbN, max_self, max_self,
    max_eq_right hab, max_eq_left hab, CT01_split_scale h3 h8 hχ hN _ ha hab hbN]
  ring

private lemma CT01_orth_inc (h8 : S08_variance) (hχ : Admissible χ)
    (H : IsLatticeInput χ N P h Fl) (hN : 0 < N) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hdN : d ≤ N) (x y : Z4) :
    ∫ ω, CT01_inc χ N h a b x ω * CT01_inc χ N h c d y ω ∂P = 0 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have hcN := hcd.trans hdN
  have hbN := hbc.trans hcN
  rw [CT01_cov_inc h8 hχ H hN ha (hab.trans hbN) hb hbN hc hcN hd hdN,
    max_eq_right (hab.trans hbc), max_eq_right ((hab.trans hbc).trans hcd), max_eq_right hbc,
    max_eq_right (hbc.trans hcd)]
  ring

/-! ### Real combinations of one increment -/

private noncomputable def CT01_R (χ : ℝ → ℝ) (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (S : Finset Z4)
    (α : Z4 → ℝ) (a b : ℝ) (ω : Ω) : ℝ := ∑ x ∈ S, α x * CT01_inc χ N h a b x ω

private lemma CT01_R_memLp (H : IsLatticeInput χ N P h Fl) (S : Finset Z4) (α : Z4 → ℝ)
    (a b : ℝ) : MemLp (CT01_R χ N h S α a b) 2 P :=
  memLp_finsetSum S fun x _ => ((CT01_memLp H _ x).sub (CT01_memLp H _ x)).const_mul _

private lemma CT01_R_mul (H : IsLatticeInput χ N P h Fl) (S : Finset Z4) (α : Z4 → ℝ)
    (a b c d : ℝ) :
    ∫ ω, CT01_R χ N h S α a b ω * CT01_R χ N h S α c d ω ∂P
      = ∑ x ∈ S, ∑ y ∈ S, α x * α y *
          ∫ ω, CT01_inc χ N h a b x ω * CT01_inc χ N h c d y ω ∂P := by
  have m : ∀ a b : ℝ, ∀ x, MemLp (CT01_inc χ N h a b x) 2 P := fun a b x =>
    (CT01_memLp H _ x).sub (CT01_memLp H _ x)
  have i : ∀ x y, Integrable (fun ω => α x * α y *
      (CT01_inc χ N h a b x ω * CT01_inc χ N h c d y ω)) P := fun x y =>
    ((m a b x).integrable_mul (m c d y)).const_mul _
  have e : (fun ω => CT01_R χ N h S α a b ω * CT01_R χ N h S α c d ω)
      = fun ω => ∑ x ∈ S, ∑ y ∈ S,
          α x * α y * (CT01_inc χ N h a b x ω * CT01_inc χ N h c d y ω) := by
    funext ω
    unfold CT01_R
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => i x y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => i x y]
  exact Finset.sum_congr rfl fun y _ => integral_const_mul _ _

/-- Counting pairs: a sum over pairs of sites of a kernel of range `r`. -/
private lemma CT01_pairs (S : Finset Z4) (α : Z4 → ℝ) (k : Z4 → ℝ) {A c r : ℝ} (hA : 0 ≤ A)
    (hα : ∀ x, |α x| ≤ A) (hk : ∀ z, |k z| ≤ c) (_hr : 0 ≤ r)
    (h0 : ∀ z, r < ‖toE z‖ → k z = 0) :
    ∑ x ∈ S, ∑ y ∈ S, α x * α y * k (x - y)
      ≤ S.card * (2 * (⌈r⌉₊ : ℝ) + 1) ^ 4 * (A ^ 2 * c) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hk 0)
  have hx : ∀ x ∈ S, ∑ y ∈ S, α x * α y * k (x - y)
      ≤ (2 * (⌈r⌉₊ : ℝ) + 1) ^ 4 * (A ^ 2 * c) := by
    intro x _
    set T : Finset Z4 := Fintype.piFinset fun i : Fin 4 =>
      Finset.Icc (x i - (⌈r⌉₊ : ℤ)) (x i + (⌈r⌉₊ : ℤ)) with hT
    have hTc : (T.card : ℝ) = (2 * (⌈r⌉₊ : ℝ) + 1) ^ 4 := by
      have : ∀ i : Fin 4, (Finset.Icc (x i - (⌈r⌉₊ : ℤ)) (x i + (⌈r⌉₊ : ℤ))).card
          = 2 * ⌈r⌉₊ + 1 := by
        intro i
        rw [Int.card_Icc]
        omega
      rw [hT, Fintype.card_piFinset]
      simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    have h1 : ∀ y ∈ S, α x * α y * k (x - y) ≤ if y ∈ T then A ^ 2 * c else 0 := by
      intro y _
      split_ifs with hy
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul (mul_le_mul (hα x) (hα y) (abs_nonneg _) hA) (hk _) (abs_nonneg _)
          (mul_nonneg hA hA)
      · rw [h0 (x - y), mul_zero]
        by_contra hlt
        refine hy (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
        have h2 : |toE (x - y) i| ≤ r := by
          have := PiLp.norm_apply_le (toE (x - y)) i
          rw [Real.norm_eq_abs] at this
          exact this.trans (not_lt.1 hlt)
        have h3 : |((x i - y i : ℤ) : ℝ)| ≤ (⌈r⌉₊ : ℝ) := by
          refine le_trans ?_ (Nat.le_ceil r)
          simpa [toE] using h2
        have h4 : |x i - y i| ≤ (⌈r⌉₊ : ℤ) := by exact_mod_cast h3
        obtain ⟨p, q⟩ := abs_le.1 h4
        omega
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, ← hTc]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right))
      (mul_nonneg (sq_nonneg _) hc)
  refine (Finset.sum_le_sum hx).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### The split of the frequencies -/

private lemma CT01_geom {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-(a * j)) ≤ (1 - Real.exp (-a))⁻¹ := by
  have h1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have e : ∀ j : ℕ, Real.exp (-(a * j)) = Real.exp (-a) ^ j := fun j => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [e]
  rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le h1]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le h1).sum_le_tsum _
    fun j _ => pow_nonneg (Real.exp_pos _).le _

/-! ### The proof -/

/-- The breakpoints `N e^{-j}`, `j ≤ J`, followed by `0`. -/
private noncomputable def CT01_b (N : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then N * Real.exp (-j) else 0

theorem CT01_scaleEnergy_holds (h2 : S02_range) (h3 : S03_origin) (h8 : S08_variance) :
    CT01_scaleEnergy := by
  intro χ hχ cut hcutT r hr
  obtain ⟨hsmooth, hsupp, -⟩ := hcutT
  have hcc : Continuous cut := hsmooth.continuous
  have hcut : Integrable cut := hcc.integrable_of_hasCompactSupport hsupp
  have hcut2 : MemLp cut 2 volume := hcc.memLp_of_hasCompactSupport hsupp
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hcc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ z, cut z ≠ 0 → ‖z‖ ≤ ρ := by
    obtain ⟨ρ, hρ⟩ := hsupp.isBounded.exists_norm_le
    exact ⟨max ρ 0, le_max_right _ _,
      fun z hz => (hρ z (subset_tsupport _ hz)).trans (le_max_left _ _)⟩
  obtain ⟨R, hR1, hR, -⟩ := h2 χ hχ
  obtain ⟨-, hmono, hV0, -, -, -, Cv, hCv⟩ := h8 χ hχ
  have hm := hmono.monotoneOn
  set CV : ℝ := max (1 + 2 * |Cv|) (Vsc χ 3) with hCV
  have hCV0 : 0 ≤ CV := le_trans (by positivity) (le_max_left _ _)
  set A : ℝ := (2 * ρ + 5) ^ 4 * (2 * R + 3) ^ 4 * M ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set K2 : ℝ := ∫ z, cut z ^ 2 with hK2
  have hK20 : 0 ≤ K2 := integral_nonneg fun z => sq_nonneg _
  set vb : ℝ≥0∞ := volume (Metric.ball (0 : E4) 1) with hvb
  have hvbt : vb ≠ ∞ := measure_ball_lt_top.ne
  set Ctot : ℝ := 2 * A * CV * vb.toReal * (1 - Real.exp (-2))⁻¹
    + CV * K2 * (1 - Real.exp (-r))⁻¹ with hCtot
  refine ⟨Ctot.toNNReal, fun N hN Ω _ P _ h Fl H => ?_⟩
  have hN0 : 0 < N := by linarith
  set S : Finset Z4 := S14_coupling_sites N ρ with hS
  set J : ℕ := ⌊Real.log N⌋₊ with hJ
  set b : ℕ → ℝ := CT01_b N J with hb
  -- the breakpoints
  have hbj : ∀ j, j ≤ J → b j = N * Real.exp (-j) := fun j hj => ite_eq_left hj
  have hbJ : b (J + 1) = 0 := ite_eq_right (by omega)
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    rw [hb]; unfold CT01_b; split_ifs <;> positivity
  have hbN : ∀ j, b j ≤ N := by
    intro j
    rw [hb]; unfold CT01_b
    split_ifs
    · exact mul_le_of_le_one_right hN0.le (Real.exp_le_one_iff.2 (by simp))
    · exact hN0.le
  have hbanti : Antitone b := by
    refine antitone_nat_of_succ_le fun j => ?_
    by_cases hj : j + 1 ≤ J
    · rw [hbj _ hj, hbj j (by omega)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hN0.le
      push_cast; linarith
    · have : b (j + 1) = 0 := ite_eq_right hj
      rw [this]; exact hb0 j
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
  have hJlog : (J : ℝ) ≤ Real.log N := Nat.floor_le hlog
  have hb1 : ∀ j, j ≤ J → 1 ≤ b j := by
    intro j hj
    have h1 : (j : ℝ) ≤ Real.log N := le_trans (Nat.cast_le.2 hj) hJlog
    rw [hbj j hj]
    calc (1 : ℝ) = N * Real.exp (-Real.log N) := by
          rw [Real.exp_neg, Real.exp_log hN0, mul_inv_cancel₀ hN0.ne']
      _ ≤ N * Real.exp (-j) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hN0.le
  -- the increments
  set Δ : ℕ → Z4 → Ω → ℝ := fun j x ω => CT01_inc χ N h (b (j + 1)) (b j) x ω with hΔ
  set c : ℕ → Z4 → ℝ := fun j z => ∫ t in Set.Ioc (b (j + 1)) (b j), Klat χ t z / t with hc
  have hvar : ∀ j x y, ∫ ω, Δ j x ω * Δ j y ω ∂P = c j (x - y) := fun j x y =>
    CT01_var_inc h3 h8 hχ H hN0 (hb0 _) (hbanti (Nat.le_succ j)) (hbN _) x y
  have hiK : ∀ j z, IntegrableOn (fun t => Klat χ t z / t) (Set.Ioc (b (j + 1)) (b j)) :=
    fun j z => (CT01_int_scale h3 h8 hχ hN0 z).mono_set (Set.Ioc_subset_Ioc (hb0 _) (hbN _))
  have hcle : ∀ j z, |c j z| ≤ c j 0 := by
    intro j z
    rw [hc, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hiK j 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := (hb0 _).trans_lt ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    exact div_le_div_of_nonneg_right (((h3 χ hχ).1 t ht0).2 z) ht0.le
  have hcrange : ∀ j z, R * b j < ‖toE z‖ → c j z = 0 := by
    intro j z hz
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht0 : 0 < t := (hb0 _).trans_lt ht.1
    rw [hR t ht0 z (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 (by linarith)) hz),
      zero_div]
  have hc0V : ∀ j, c j 0 = Vsc χ (b j) - Vsc χ (b (j + 1)) := by
    intro j
    have hiV : IntegrableOn (fun t => Klat χ t 0 / t) (Set.Ioc 0 (b j)) :=
      (CT01_int_scale h3 h8 hχ hN0 0).mono_set (Set.Ioc_subset_Ioc le_rfl (hbN _))
    have h1 := setIntegral_union (μ := volume) (f := fun t => Klat χ t 0 / t)
      (Set.Ioc_disjoint_Ioc_of_le (a := 0) (d := b j) (le_refl (b (j + 1)))) measurableSet_Ioc
      (hiV.mono_set (Set.Ioc_subset_Ioc le_rfl (hbanti (Nat.le_succ j)))) (hiK j 0)
    rw [Set.Ioc_union_Ioc_eq_Ioc (hb0 _) (hbanti (Nat.le_succ j))] at h1
    simp only [hc, Vsc]
    linarith
  have hc0CV : ∀ j, j ≤ J → c j 0 ≤ CV := by
    intro j hj
    rw [hc0V]
    rcases lt_or_eq_of_le hj with hlt | heq
    · have e : b (j + 1) = b j * Real.exp (-1) := by
        rw [hbj _ hlt, hbj j hj, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast; ring
      have hlg : Real.log (b (j + 1)) = Real.log (b j) - 1 := by
        rw [e, Real.log_mul (by linarith [hb1 j hj]) (Real.exp_pos _).ne', Real.log_exp]
        ring
      have q : ∀ M' : ℝ, 1 ≤ M' → |Vsc χ M' - Real.log M' - cstar χ| ≤ |Cv| := by
        intro M' hM'
        refine (hCv M' hM').trans ((div_le_div_of_nonneg_right (le_abs_self _)
          (sq_nonneg _)).trans (div_le_self (abs_nonneg _) (one_le_pow₀ hM')))
      have q1 := abs_le.1 (q _ (hb1 j hj))
      have q2 := abs_le.1 (q _ (hb1 (j + 1) hlt))
      refine le_trans ?_ (le_max_left _ _)
      linarith [q1.2, q2.1]
    · have h1 : b (j + 1) = 0 := by rw [heq]; exact hbJ
      have h3' : b j ≤ 3 := by
        have h4 : Real.log N < J + 1 := Nat.lt_floor_add_one _
        rw [hbj j hj, heq]
        calc N * Real.exp (-J) = Real.exp (Real.log N - J) := by
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hN0]
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
          _ ≤ 3 := Real.exp_one_lt_three.le
      rw [h1, hV0, sub_zero]
      exact (hm (hb0 j) (show (0 : ℝ) ≤ 3 by norm_num) h3').trans (le_max_right _ _)
  have hc00 : ∀ j, 0 ≤ c j 0 := fun j => (abs_nonneg _).trans (hcle j 0)
  -- the transform of one increment
  set Z : ℕ → E4 → Ω → ℂ := fun j ξ ω => ∑ x ∈ S, (Δ j x ω : ℂ) * CT01_coef N cut x ξ with hZ
  have hZsq : ∀ j ξ ω, ‖Z j ξ ω‖ ^ 2
      = CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).re) (b (j + 1)) (b j) ω ^ 2
        + CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).im) (b (j + 1)) (b j) ω ^ 2 := by
    intro j ξ ω
    have e1 : (Z j ξ ω).re
        = CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).re) (b (j + 1)) (b j) ω := by
      simp only [hZ, hΔ, CT01_R, Complex.re_sum, Complex.re_ofReal_mul]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    have e2 : (Z j ξ ω).im
        = CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).im) (b (j + 1)) (b j) ω := by
      simp only [hZ, hΔ, CT01_R, Complex.im_sum, Complex.im_ofReal_mul]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [Complex.sq_norm, Complex.normSq_apply, e1, e2]
    ring
  have hsq : ∀ (α : Z4 → ℝ) (u v : ℝ), Integrable (fun ω => CT01_R χ N h S α u v ω ^ 2) P :=
    fun α u v => (CT01_R_memLp H S α u v).integrable_sq
  have hZint : ∀ j ξ, Integrable (fun ω => ‖Z j ξ ω‖ ^ 2) P := fun j ξ => by
    simp only [hZsq]
    exact (hsq _ _ _).add (hsq _ _ _)
  -- its second moment at one frequency
  have hER : ∀ j, j ≤ J → ∀ α : Z4 → ℝ, (∀ x, |α x| ≤ M / N ^ 4) →
      ∫ ω, CT01_R χ N h S α (b (j + 1)) (b j) ω ^ 2 ∂P ≤ A * CV * Real.exp (-(4 * j)) := by
    intro j hj α hα
    have e : ∫ ω, CT01_R χ N h S α (b (j + 1)) (b j) ω ^ 2 ∂P
        = ∑ x ∈ S, ∑ y ∈ S, α x * α y * c j (x - y) := by
      simp only [sq]
      rw [CT01_R_mul H]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [← hvar j x y]
    have hRb : 0 ≤ R * b j := mul_nonneg (by linarith) (hb0 _)
    rw [e]
    refine (CT01_pairs S α (c j) (by positivity) hα (hcle j) hRb (hcrange j)).trans ?_
    have h1 : (S.card : ℝ) ≤ ((2 * ρ + 5) * N) ^ 4 := by
      have hcard : S.card = (2 * ⌈N * ρ⌉₊ + 3) ^ 4 := by
        have : (Finset.Icc (-(⌈N * ρ⌉₊ + 1 : ℤ)) (⌈N * ρ⌉₊ + 1)).card
            = 2 * ⌈N * ρ⌉₊ + 3 := by
          rw [Int.card_Icc]; omega
        rw [hS]
        unfold S14_coupling_sites
        rw [Fintype.card_piFinset]
        simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      have := Nat.ceil_lt_add_one (mul_nonneg hN0.le hρ0)
      nlinarith
    have h4 : 2 * (⌈R * b j⌉₊ : ℝ) + 1 ≤ (2 * R + 3) * (N * Real.exp (-j)) := by
      have := Nat.ceil_lt_add_one hRb
      rw [← hbj j hj]
      nlinarith [hb1 j hj]
    refine (mul_le_mul (mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h4 4) (by positivity)
      (by positivity)) (mul_le_mul_of_nonneg_left (hc0CV j hj) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hc00 j)) (by positivity)).trans (le_of_eq ?_)
    have e4 : Real.exp (-(4 * (j : ℝ))) = Real.exp (-j) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e4, hA]
    field_simp
  set G : ℕ → E4 → ℝ≥0∞ := fun j ξ => ∫⁻ ω, ‖Z j ξ ω‖ₑ ^ 2 ∂P with hG
  have hen : ∀ w : ℂ, ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := fun w => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hG1 : ∀ j, j ≤ J → ∀ ξ, G j ξ
      ≤ ENNReal.ofReal (2 * A * CV * Real.exp (-(4 * j))) := by
    intro j hj ξ
    have hco : ∀ x, ‖CT01_coef N cut x ξ‖ ≤ M / N ^ 4 := fun x =>
      CT01_coef_le hN0 hM0 hcut hM x ξ
    simp only [hG, hen]
    rw [← ofReal_integral_eq_lintegral_ofReal (hZint j ξ)
      (Eventually.of_forall fun ω => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hZsq]
    rw [integral_add (hsq _ _ _) (hsq _ _ _)]
    have p := hER j hj _ fun x => (Complex.abs_re_le_norm _).trans (hco x)
    have q := hER j hj _ fun x => (Complex.abs_im_le_norm _).trans (hco x)
    linarith
  -- the integral over all frequencies, by Plancherel
  have hcellm : Measurable (cell N) := measurable_pi_iff.2 fun i =>
    (measurable_const.mul
      ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable)).floor
  have hΔm : ∀ j x, Measurable (Δ j x) := fun j x =>
    (H.measurable_h _ x).sub (H.measurable_h _ x)
  have hZm : ∀ j, Measurable fun q : E4 × Ω => Z j q.1 q.2 := fun j =>
    Finset.measurable_sum S fun x _ =>
      (Complex.measurable_ofReal.comp ((hΔm j x).comp measurable_snd)).mul
        ((CT01_coef_cont N hcut x).measurable.comp measurable_fst)
  have hGm : ∀ j, Measurable (G j) := fun j =>
    ((hZm j).enorm.pow_const 2).lintegral_prod_right'
  have hG2 : ∀ j, j ≤ J → ∫⁻ ξ, G j ξ ≤ ENNReal.ofReal (CV * K2) := by
    intro j hj
    set g : E4 × Ω → ℝ := fun q => cut q.1 * Δ j (cell N q.1) q.2 with hg
    have hgm : Measurable g := by
      have h0 : Measurable fun q : Ω × Z4 => Δ j q.2 q.1 :=
        measurable_from_prod_countable_left fun x => hΔm j x
      exact (hcc.measurable.comp measurable_fst).mul
        (h0.comp (measurable_snd.prodMk (hcellm.comp measurable_fst)))
    have h1 : ∀ ω, ∫⁻ ξ, ‖Z j ξ ω‖ₑ ^ 2 = ∫⁻ z, ‖(g (z, ω) : ℂ)‖ₑ ^ 2 := by
      intro ω
      have e : (fun z => g (z, ω)) = fun z => ∑ x ∈ S,
          Δ j x ω * (cell N ⁻¹' {x}).indicator cut z :=
        funext fun z => CT01_split hN0 hρ (fun x => Δ j x ω) z
      have i1 : Integrable (fun z => g (z, ω)) := by
        rw [e]
        exact integrable_finsetSum _ fun x _ =>
          (hcut.indicator (S14_coupling_measurableSet_cell N x)).const_mul _
      have i2 : MemLp (fun z => g (z, ω)) 2 volume := by
        rw [e]
        exact memLp_finsetSum _ fun x _ =>
          (hcut2.indicator (S14_coupling_measurableSet_cell N x)).const_mul _
      refine Eq.trans ?_ (lintegral_fourier_sq (F := fun z => ((g (z, ω) : ℝ) : ℂ))
        i2.ofReal i1.ofReal)
      refine lintegral_congr fun ξ => ?_
      have := CT01_fourier hN0 hcut hρ (fun x => Δ j x ω) ξ
      rw [show (fun z => ((g (z, ω) : ℝ) : ℂ))
        = fun z => ((cut z * Δ j (cell N z) ω : ℝ) : ℂ) from rfl, this]
    have h4 : ∀ z, ∫⁻ ω, ‖(g (z, ω) : ℂ)‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (cut z ^ 2 * c j 0) := by
      intro z
      have m : MemLp (Δ j (cell N z)) 2 P := (CT01_memLp H _ _).sub (CT01_memLp H _ _)
      have i : Integrable (fun ω => g (z, ω) ^ 2) P := (m.const_mul (cut z)).integrable_sq
      have e : ∀ ω, ‖(g (z, ω) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (g (z, ω) ^ 2) := fun ω => by
        rw [hen, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [e]
      rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun ω => sq_nonneg _)]
      congr 1
      have e2 : ∀ ω, g (z, ω) ^ 2 = cut z ^ 2 * (Δ j (cell N z) ω * Δ j (cell N z) ω) :=
        fun ω => by simp only [hg]; ring
      simp only [e2]
      rw [integral_const_mul, hvar, sub_self]
    have hsw : ∫⁻ ξ, G j ξ = ∫⁻ z, ∫⁻ ω, ‖(g (z, ω) : ℂ)‖ₑ ^ 2 ∂P := by
      simp only [hG]
      rw [lintegral_lintegral_swap ((hZm j).enorm.pow_const 2).aemeasurable]
      simp only [h1]
      exact lintegral_lintegral_swap
        (((Complex.measurable_ofReal.comp (hgm.comp measurable_swap)).enorm.pow_const
          2).aemeasurable)
    rw [hsw]
    simp only [h4]
    have i : Integrable (fun z => cut z ^ 2 * CV) := hcut2.integrable_sq.mul_const _
    refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hc0CV j hj) (sq_nonneg _))).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal i
      (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) hCV0), integral_mul_const,
      mul_comm, hK2]
  -- the energy
  intro E
  have h00 : ∀ x, ∀ᵐ ω ∂P, h 0 x ω = 0 := by
    intro x
    have i : Integrable (fun ω => h 0 x ω * h 0 x ω) P :=
      (CT01_memLp H 0 x).integrable_mul (CT01_memLp H 0 x)
    have h1 : ∫ ω, h 0 x ω * h 0 x ω ∂P = 0 := by
      have := CT01_covH h8 hχ H hN0 hN0.le le_rfl hN0.le le_rfl x x
      rwa [sub_self, max_self, Set.Ioc_self, setIntegral_empty] at this
    filter_upwards [(integral_eq_zero_iff_of_nonneg
      (fun ω => mul_self_nonneg (h 0 x ω)) i).1 h1] with ω hω
    exact mul_self_eq_zero.1 hω
  set W : E4 → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-r)) with hW
  have hWm : Measurable W := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
    exact (Continuous.measurable (by fun_prop))
  set Y : E4 → Ω → ℂ := fun ξ ω =>
    ∑ x ∈ S, (h (Vsc χ N) x ω : ℂ) * CT01_coef N cut x ξ with hY
  have hYm : Measurable fun q : E4 × Ω => Y q.1 q.2 :=
    Finset.measurable_sum S fun x _ =>
      (Complex.measurable_ofReal.comp ((H.measurable_h _ x).comp measurable_snd)).mul
        ((CT01_coef_cont N hcut x).measurable.comp measurable_fst)
  have hE : ∀ ω, E ω = ∫⁻ ξ, W ξ * ‖Y ξ ω‖ₑ ^ 2 := by
    intro ω
    refine lintegral_congr fun ξ => ?_
    have := CT01_fourier hN0 hcut hρ (fun x => h (Vsc χ N) x ω) ξ
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
      show (fun z => ((cut z * embed N (fun x => h (Vsc χ N) x ω) z : ℝ) : ℂ))
        = fun z => ((cut z * h (Vsc χ N) (cell N z) ω : ℝ) : ℂ) from rfl, this, ← hen]
  have hVN : Vsc χ N - Vsc χ (b 0) = 0 := by
    rw [hbj 0 (Nat.zero_le _)]; simp
  have hYZ : ∀ᵐ ω ∂P, ∀ ξ, Y ξ ω = ∑ j ∈ Finset.range (J + 1), Z j ξ ω := by
    filter_upwards [(Finset.eventually_all S).2 fun x _ => h00 x] with ω hω ξ
    simp only [hZ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    have := Finset.sum_range_sub (fun j => h (Vsc χ N - Vsc χ (b j)) x ω) (J + 1)
    rw [hbJ, hV0, sub_zero, hVN, hω x hx, sub_zero] at this
    exact this.symm
  have horth : ∀ ξ, ∫⁻ ω, ‖∑ j ∈ Finset.range (J + 1), Z j ξ ω‖ₑ ^ 2 ∂P
      = ∑ j ∈ Finset.range (J + 1), G j ξ := by
    intro ξ
    have key : ∀ α : Z4 → ℝ,
        ∫ ω, (∑ j ∈ Finset.range (J + 1), CT01_R χ N h S α (b (j + 1)) (b j) ω) ^ 2 ∂P
          = ∑ j ∈ Finset.range (J + 1),
              ∫ ω, CT01_R χ N h S α (b (j + 1)) (b j) ω ^ 2 ∂P := by
      intro α
      have i : ∀ j k, Integrable (fun ω => CT01_R χ N h S α (b (j + 1)) (b j) ω
          * CT01_R χ N h S α (b (k + 1)) (b k) ω) P := fun j k =>
        (CT01_R_memLp H S α _ _).integrable_mul (CT01_R_memLp H S α _ _)
      have o : ∀ j k, j < k → ∫ ω, CT01_R χ N h S α (b (k + 1)) (b k) ω
          * CT01_R χ N h S α (b (j + 1)) (b j) ω ∂P = 0 := by
        intro j k hjk
        rw [CT01_R_mul H]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [CT01_orth_inc h8 hχ H hN0 (hb0 _) (hbanti (Nat.le_succ k)) (hbanti hjk)
          (hbanti (Nat.le_succ j)) (hbN _), mul_zero]
      simp only [sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i j k]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum _ fun k _ => i j k]
      refine Finset.sum_eq_single_of_mem j hj fun k _ hkj => ?_
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · rw [← o k j hlt]
      · rw [← o j k hgt]
        exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
    have hn : ∀ ω, ‖∑ j ∈ Finset.range (J + 1), Z j ξ ω‖ ^ 2
        = (∑ j ∈ Finset.range (J + 1), CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).re)
              (b (j + 1)) (b j) ω) ^ 2
          + (∑ j ∈ Finset.range (J + 1), CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).im)
              (b (j + 1)) (b j) ω) ^ 2 := by
      intro ω
      have e1 : ∀ j, (Z j ξ ω).re = CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).re)
          (b (j + 1)) (b j) ω := fun j => by
        simp only [hZ, hΔ, CT01_R, Complex.re_sum, Complex.re_ofReal_mul]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      have e2 : ∀ j, (Z j ξ ω).im = CT01_R χ N h S (fun x => (CT01_coef N cut x ξ).im)
          (b (j + 1)) (b j) ω := fun j => by
        simp only [hZ, hΔ, CT01_R, Complex.im_sum, Complex.im_ofReal_mul]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
      simp only [e1, e2, sq]
    have m : ∀ α : Z4 → ℝ, Integrable (fun ω =>
        (∑ j ∈ Finset.range (J + 1), CT01_R χ N h S α (b (j + 1)) (b j) ω) ^ 2) P := fun α =>
      (memLp_finsetSum _ fun j _ => CT01_R_memLp H S α _ _).integrable_sq
    have i : Integrable (fun ω => ‖∑ j ∈ Finset.range (J + 1), Z j ξ ω‖ ^ 2) P := by
      simp only [hn]
      exact (m _).add (m _)
    have hsum : ∫ ω, ‖∑ j ∈ Finset.range (J + 1), Z j ξ ω‖ ^ 2 ∂P
        = ∑ j ∈ Finset.range (J + 1), ∫ ω, ‖Z j ξ ω‖ ^ 2 ∂P := by
      simp only [hn, hZsq]
      rw [integral_add (m _) (m _), key, key, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (integral_add (hsq _ _ _) (hsq _ _ _)).symm
    simp only [hG, hen]
    rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun ω => sq_nonneg _),
      hsum, ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun ω => sq_nonneg _]
    exact Finset.sum_congr rfl fun j _ =>
      ofReal_integral_eq_lintegral_ofReal (hZint j ξ) (Eventually.of_forall fun ω => sq_nonneg _)
  have hWY : Measurable fun q : Ω × E4 => W q.2 * ‖Y q.2 q.1‖ₑ ^ 2 :=
    (hWm.comp measurable_snd).mul ((hYm.comp measurable_swap).enorm.pow_const 2)
  refine ⟨?_, ?_⟩
  · have : E = fun ω => ∫⁻ ξ, W ξ * ‖Y ξ ω‖ₑ ^ 2 := funext hE
    rw [this]
    exact hWY.lintegral_prod_right'.aemeasurable
  -- the sum over the scales
  have hbound : ∀ j ∈ Finset.range (J + 1), ∫⁻ ξ, W ξ * G j ξ
      ≤ ENNReal.ofReal (2 * A * CV * vb.toReal * Real.exp (-(2 * j))
          + CV * K2 * Real.exp (-(r * j))) := by
    intro j hj
    have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine (lintegral_freq_split (hGm j) (hG1 j hjJ) (hG2 j hjJ) hr
      (Real.exp_pos ((j : ℝ) / 2))).trans
      (le_of_eq ?_)
    have e1 : Real.exp ((j : ℝ) / 2) ^ 4 = Real.exp (2 * j) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : (Real.exp ((j : ℝ) / 2) ^ 2) ^ (-r) = Real.exp (-(r * j)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (-(4 * (j : ℝ))) * Real.exp (2 * j) = Real.exp (-(2 * j)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, ← hvb]
    conv_lhs => rw [← ENNReal.ofReal_toReal hvbt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [← e3]
    ring
  calc ∫⁻ ω, E ω ∂P = ∫⁻ ω, ∫⁻ ξ, W ξ * ‖Y ξ ω‖ₑ ^ 2 ∂volume ∂P := lintegral_congr hE
    _ = ∫⁻ ξ, ∫⁻ ω, W ξ * ‖Y ξ ω‖ₑ ^ 2 ∂P := lintegral_lintegral_swap hWY.aemeasurable
    _ = ∫⁻ ξ, ∑ j ∈ Finset.range (J + 1), W ξ * G j ξ := by
        refine lintegral_congr fun ξ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Finset.mul_sum, ← horth]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hYZ] with ω hω
        rw [hω ξ]
    _ = ∑ j ∈ Finset.range (J + 1), ∫⁻ ξ, W ξ * G j ξ :=
        lintegral_finsetSum _ fun j _ => hWm.mul (hGm j)
    _ ≤ ∑ j ∈ Finset.range (J + 1), ENNReal.ofReal
          (2 * A * CV * vb.toReal * Real.exp (-(2 * j)) + CV * K2 * Real.exp (-(r * j))) :=
        Finset.sum_le_sum hbound
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (J + 1),
          (2 * A * CV * vb.toReal * Real.exp (-(2 * j)) + CV * K2 * Real.exp (-(r * j)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ (Ctot.toNNReal : ℝ≥0∞) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hCtot]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (CT01_geom two_pos _) (by positivity))
          (mul_le_mul_of_nonneg_left (CT01_geom hr _) (mul_nonneg hCV0 hK20))

end D4

#print axioms D4.CT01_scaleEnergy_holds
