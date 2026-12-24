-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The assembly of the limit of the block measures (l.1109-1121).

The error is split at a fixed scale `k`: the distance from the pairing to its
conditional mean (C25), the distance from the conditional mean to the pairing of
the approximate measure at scale `k` (C23), and the distance from that measure to
its limit (the `L²` convergence of the barrier measure).  One lets the lattice
scale go to infinity first and `k` afterwards.  C25 is stated for nonnegative
tests, so a test is split into its positive and negative parts there.
-/
import D4.Pieces.Charge
import D4.Pieces.Heat

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

namespace C26

variable {Ω : Type} [MeasurableSpace Ω]

private lemma measurableSet_below (n b : ℝ) (g : ℝ → Z4 → Ω → ℝ) (y : Z4)
    (hm : ∀ s, Measurable (g s y)) (hc : ∀ ω, Continuous fun s => g s y ω) :
    MeasurableSet {ω | Below n b g ω y} := by
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : {ω | Below n b g ω y} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω s hs => ?_
      rw [Set.Icc_eq_empty (not_le.2 hn)] at hs
      exact absurd hs (Set.notMem_empty s)
    rw [h0]
    exact MeasurableSet.univ
  have : Nonempty (Set.Icc (0 : ℝ) n) := ⟨⟨0, le_rfl, hn⟩⟩
  set u := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) n) with hu
  have h1 : {ω | Below n b g ω y} =
      ⋂ k : ℕ, {ω | g (u k) y ω - slope n * (u k : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h k => h _ (u k).2, fun h s hs => ?_⟩
    have h2 : IsClosed {t : Set.Icc (0 : ℝ) n | g t y ω - slope n * (t : ℝ) ≤ b} :=
      isClosed_le (((hc ω).comp continuous_subtype_val).sub
        (continuous_const.mul continuous_subtype_val)) continuous_const
    exact (TopologicalSpace.denseRange_denseSeq (Set.Icc (0 : ℝ) n)).induction_on
      (p := fun t : Set.Icc (0 : ℝ) n => g t y ω - slope n * (t : ℝ) ≤ b) ⟨s, hs⟩ h2 h
  rw [h1]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le ((hm _).sub measurable_const) measurable_const

private lemma measurable_payoff (n b d : ℝ) (g : ℝ → Z4 → Ω → ℝ)
    (hm : ∀ s y, Measurable (g s y)) (hc : ∀ y ω, Continuous fun s => g s y ω) :
    Measurable fun ω => payoff n b d g ω := by
  refine Measurable.of_eval fun y => ?_
  unfold payoff
  exact Measurable.ite (measurableSet_below n b g y (hm · y) (hc y))
    ((((hm n y).sub measurable_const).add measurable_const).max measurable_const)
    measurable_const

omit [MeasurableSpace Ω] in
private lemma payoff_abs_le (n b d : ℝ) (g : ℝ → Z4 → Ω → ℝ) (ω : Ω) (y : Z4) :
    max (payoff n b d g ω y) 0 ≤ |g n y ω| + |mlat n| + |d| := by
  have h1 := le_abs_self (g n y ω)
  have h2 := neg_abs_le (mlat n)
  have h3 := le_abs_self d
  have h4 : 0 ≤ |g n y ω| + |mlat n| + |d| := by positivity
  unfold payoff
  split_ifs
  · exact max_le (max_le (by linarith) h4) h4
  · exact max_le h4 h4

private lemma mem_cubeOf {M : ℕ} (hM : 1 ≤ M) (x : Z4) : x ∈ cubeOf M x := by
  have hM0 : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
  have h1 := Int.mul_ediv_add_emod (x i) (M : ℤ)
  have h2 := Int.emod_nonneg (x i) hM0.ne'
  have h3 := Int.emod_lt_of_pos (x i) hM0
  dsimp only
  constructor <;> omega

/-- The sites where a compactly supported test does not vanish form a finite set. -/
private lemma exists_sites {N : ℝ} (hN : 0 < N) (φ : E4 → ℝ) (hφ : HasCompactSupport φ) :
    ∃ S : Finset Z4, ∀ x ∉ S, φ (N⁻¹ • toE x) = 0 := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  obtain ⟨K, hK⟩ := exists_nat_ge (N * R)
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K, fun x hx => ?_⟩
  by_contra h
  refine hx (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_)
  have h1 : ‖N⁻¹ • toE x‖ ≤ R := by
    have := hR (subset_tsupport φ h)
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have h2 : ‖toE x‖ ≤ N * R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le)] at h1
    rwa [inv_mul_le_iff₀ hN] at h1
  have h3 : |(x i : ℝ)| ≤ (K : ℝ) := by
    have := PiLp.norm_apply_le (toE x) i
    rw [Real.norm_eq_abs] at this
    exact this.trans (h2.trans hK)
  have h4 : |x i| ≤ (K : ℤ) := by exact_mod_cast h3
  exact abs_le.1 h4

private lemma integrable_pairing {χ : ℝ → ℝ} {N : ℝ} (_hN : 0 < N) {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hl : IsLatticeInput χ N P h Fl) (h3 : C02_bounds) (n b d : ℝ) {M : ℕ} (hM : 1 ≤ M)
    (φ : E4 → ℝ) (S : Finset Z4) (hS : ∀ x ∉ S, φ (N⁻¹ • toE x) = 0) :
    Integrable (fun ω => blockPairing N M (payoff n b d h ω) φ) P := by
  have hsum : (fun ω => blockPairing N M (payoff n b d h ω) φ) = fun ω =>
      (N ^ 2)⁻¹ * ∑ x ∈ S, charge (cubeOf M x) (payoff n b d h ω) x * φ (N⁻¹ • toE x) := by
    funext ω
    unfold blockPairing
    rw [tsum_eq_sum (s := S) fun x hx => by rw [hS x hx, mul_zero]]
  rw [hsum]
  refine (integrable_finsetSum S fun x _ => Integrable.mul_const ?_ _).const_mul _
  have hmeas : Measurable fun ω => charge (cubeOf M x) (payoff n b d h ω) x :=
    (measurable_pi_apply x).comp ((h3 (cubeOf M x)).2.2.comp
      (measurable_payoff n b d h hl.measurable_h hl.continuous))
  have hg : Integrable (h n x) P := (hl.gaussian.hasGaussianLaw_eval (Sum.inl (n, x))).integrable
  refine Integrable.mono' (g := fun ω => |h n x ω| + |mlat n| + |d|)
    ((hg.abs.add (integrable_const _)).add (integrable_const _)) hmeas.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  have hb := (h3 (cubeOf M x)).1 (payoff n b d h ω) x (mem_cubeOf hM x)
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2.trans (payoff_abs_le n b d h ω x)

private lemma pairing_sub (N : ℝ) (M : ℕ) (H : Z4 → ℝ) (φ φ₁ φ₂ : E4 → ℝ) (S : Finset Z4)
    (hS : ∀ x ∉ S, φ (N⁻¹ • toE x) = 0) (hS₁ : ∀ x ∉ S, φ₁ (N⁻¹ • toE x) = 0)
    (hS₂ : ∀ x ∉ S, φ₂ (N⁻¹ • toE x) = 0) (h : ∀ z, φ z = φ₁ z - φ₂ z) :
    blockPairing N M H φ = blockPairing N M H φ₁ - blockPairing N M H φ₂ := by
  unfold blockPairing
  rw [tsum_eq_sum (s := S) fun x hx => by rw [hS x hx, mul_zero],
    tsum_eq_sum (s := S) fun x hx => by rw [hS₁ x hx, mul_zero],
    tsum_eq_sum (s := S) fun x hx => by rw [hS₂ x hx, mul_zero], ← mul_sub,
    ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [h, mul_sub])

/-- The `L¹` norm of an error is at most the square root of a bound on its second moment. -/
private lemma eLpNorm_one_le_sqrt {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf : MemLp f 2 P) {a : ℝ} (ha : ∫ ω, f ω ^ 2 ∂P ≤ a) :
    eLpNorm f 1 P ≤ ENNReal.ofReal (Real.sqrt a) := by
  refine (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (2 : ℝ≥0∞).toReal = 2 := ENNReal.toReal_ofNat 2
  rw [h2, Real.sqrt_eq_rpow, one_div]
  refine Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) ?_ (by norm_num)
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_)) ha
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma tendsto_sqrt_exp (C : ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (Real.sqrt (C * Real.exp (-2 * (k : ℝ))))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => Real.exp (-2 * (k : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have h2 := ENNReal.tendsto_ofReal ((h1.const_mul C).sqrt)
  simpa using h2

end C26

open C26 in
theorem C26_chargeLimit_holds (h1 : C23_coarseLimit) (h2 : C25_variance) (h3 : C02_bounds) :
    C26_chargeLimit := by
  intro χ hχ J Jlim hJ Ω _ P _ Nk h Fl X F Xlim hc b hb D hD M hM d φ hφ hφs
  set G : ℝ := Real.exp (2 * d) * J M (b + d) with hG
  set Λ : (E4 → ℝ) → ℕ → Ω → ℝ := fun ψ j ω =>
    blockPairing (Nk j) M (payoff (Vsc χ (Nk j)) b d (h j) ω) ψ with hΛ
  have hN : ∀ j, 0 < Nk j := fun j => lt_of_lt_of_le one_pos (hc.one_le j)
  have hDl := hD.l2 φ hφ hφs
  have hDint : Integrable (fun ω => G * ∫ x, φ x ∂D ω) P :=
    (hDl.1.integrable one_le_two).const_mul _
  set φp : E4 → ℝ := fun z => max (φ z) 0 with hφp
  set φm : E4 → ℝ := fun z => max (-φ z) 0 with hφm
  have hpc : Continuous φp := hφ.max continuous_const
  have hmc : Continuous φm := hφ.neg.max continuous_const
  have hps : HasCompactSupport φp := hφs.comp_left (g := fun t : ℝ => max t 0) (by simp)
  have hms : HasCompactSupport φm := hφs.comp_left (g := fun t : ℝ => max (-t) 0) (by simp)
  have hsplit : ∀ z, φ z = φp z - φm z := by
    intro z
    rcases le_total 0 (φ z) with hz | hz <;> simp [hφp, hφm, hz]
  have hS : ∀ j, ∃ S : Finset Z4, (∀ x ∉ S, φ ((Nk j)⁻¹ • toE x) = 0) ∧
      (∀ x ∉ S, φp ((Nk j)⁻¹ • toE x) = 0) ∧ (∀ x ∉ S, φm ((Nk j)⁻¹ • toE x) = 0) := by
    intro j
    obtain ⟨S, hS⟩ := exists_sites (hN j) φ hφs
    exact ⟨S, hS, fun x hx => by simp [hφp, hS x hx], fun x hx => by simp [hφm, hS x hx]⟩
  have hint : ∀ j, Integrable (Λ φ j) P ∧ Integrable (Λ φp j) P ∧ Integrable (Λ φm j) P := by
    intro j
    obtain ⟨S, s0, sp, sm⟩ := hS j
    exact ⟨integrable_pairing (hN j) (hc.lattice j) h3 _ _ _ hM φ S s0,
      integrable_pairing (hN j) (hc.lattice j) h3 _ _ _ hM φp S sp,
      integrable_pairing (hN j) (hc.lattice j) h3 _ _ _ hM φm S sm⟩
  have hsub : ∀ j, Λ φ j = Λ φp j - Λ φm j := by
    intro j
    obtain ⟨S, s0, sp, sm⟩ := hS j
    funext ω
    exact pairing_sub _ _ _ _ _ _ S s0 sp sm hsplit
  have hcoarse := h1 χ hχ J Jlim hJ Ω P Nk h Fl X F Xlim hc b hb M hM d φ hφ hφs
  refine ⟨fun j => (hint j).1, hDint, ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨C1, hC1⟩ := h2 χ hχ M hM b d (by exact_mod_cast hb) φp hpc hps
    (fun z => le_max_right _ _)
  obtain ⟨C2, hC2⟩ := h2 χ hχ M hM b d (by exact_mod_cast hb) φm hmc hms
    (fun z => le_max_right _ _)
  have hu : Tendsto (fun k : ℕ => ENNReal.ofReal (Real.sqrt (C1 * Real.exp (-2 * (k : ℝ))))
      + ENNReal.ofReal (Real.sqrt (C2 * Real.exp (-2 * (k : ℝ))))
      + ‖G‖ₑ * eLpNorm
        (fun ω => (∫ x, φ x ∂approxMeasure X b k ω) - ∫ x, φ x ∂D ω) 2 P) atTop (𝓝 0) := by
    have h4 := ((tendsto_sqrt_exp C1).add (tendsto_sqrt_exp C2)).add
      (ENNReal.Tendsto.const_mul (a := ‖G‖ₑ) hDl.2 (Or.inr enorm_ne_top))
    simpa using h4
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨k, hk⟩ := (hu.eventually_le_const hε2).exists
  have hck := hcoarse k
  have ha := hck.2.2.eventually_le_const hε2
  have hv1 := hc.large.eventually (hC1 k)
  have hv2 := hc.large.eventually (hC2 k)
  rw [← eventually_atTop]
  filter_upwards [ha, hv1, hv2] with j haj hj1 hj2
  obtain ⟨m1, i1⟩ := hj1 Ω P (h j) (Fl j) (hc.lattice j)
  obtain ⟨m2, i2⟩ := hj2 Ω P (h j) (Fl j) (hc.lattice j)
  set E : Ω → ℝ := P[Λ φ j|coarseSigma (h j) k] with hE
  set Dk : Ω → ℝ := fun ω => ∫ x, φ x ∂approxMeasure X b k ω with hDk
  set D0 : Ω → ℝ := fun ω => ∫ x, φ x ∂D ω with hD0
  have hsplitE : (fun ω => Λ φ j ω - E ω) =ᵐ[P]
      (fun ω => Λ φp j ω - (P[Λ φp j|coarseSigma (h j) k]) ω) - fun ω =>
          Λ φm j ω - (P[Λ φm j|coarseSigma (h j) k]) ω := by
    have h5 := condExp_sub (hint j).2.1 (hint j).2.2 (coarseSigma (h j) k)
    rw [← hsub j] at h5
    filter_upwards [h5] with ω hω
    simp only [hE, Pi.sub_apply] at hω ⊢
    rw [hω, hsub j, Pi.sub_apply]
    ring
  have t1 : eLpNorm (fun ω => Λ φ j ω - E ω) 1 P ≤
      ENNReal.ofReal (Real.sqrt (C1 * Real.exp (-2 * (k : ℝ))))
      + ENNReal.ofReal (Real.sqrt (C2 * Real.exp (-2 * (k : ℝ)))) := by
    rw [eLpNorm_congr_ae hsplitE]
    refine (eLpNorm_sub_le le_rfl).trans (add_le_add ?_ ?_)
    · exact eLpNorm_one_le_sqrt _ (m1.sub (m1.condExp one_le_two)) i1
    · exact eLpNorm_one_le_sqrt _ (m2.sub (m2.condExp one_le_two)) i2
  have t3 : eLpNorm (fun ω => G * Dk ω - G * D0 ω) 1 P ≤
      ‖G‖ₑ * eLpNorm (fun ω => Dk ω - D0 ω) 2 P := by
    have h6 : (fun ω => G * Dk ω - G * D0 ω) = G • fun ω => Dk ω - D0 ω := by
      funext ω
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [h6, eLpNorm_const_smul]
    exact mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le one_le_two) _
  have hsum : (fun ω => Λ φ j ω - G * D0 ω) =
      ((fun ω => Λ φ j ω - E ω) + fun ω => E ω - G * Dk ω) + fun ω => G * Dk ω - G * D0 ω := by
    funext ω
    simp only [Pi.add_apply]
    ring
  show eLpNorm (fun ω => Λ φ j ω - G * D0 ω) 1 P ≤ ε
  rw [hsum]
  refine (eLpNorm_add_le le_rfl).trans ?_
  refine (add_le_add (eLpNorm_add_le le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add t1 haj) t3).trans ?_
  rw [add_right_comm]
  exact (add_le_add hk le_rfl).trans_eq (ENNReal.add_halves ε)


end D4
