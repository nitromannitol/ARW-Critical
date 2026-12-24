/-
The variance bound in finite volume (l.705-714): the covariance of the number of sleepers in the
cube with the test is bounded below, its variance above, and Cauchy--Schwarz gives the bound.
-/
import Hyperuniformity.ForcedIdentity
import Hyperuniformity.ScoreBit

open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

open ArwMonotonicity ArwDensity ArwStacks

namespace ArwLower

private lemma integrable_of_bits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] {μ : Measure α} [IsFiniteMeasure μ] (F : β → ℝ)
    {X : α → β} (hX : Measurable X) : Integrable (fun ω => F (X ω)) μ :=
  (Integrable.of_finite (μ := μ.map X) (f := F)).comp_measurable hX

/-- Cauchy--Schwarz for real functions. -/
private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {Z W : α → ℝ}
    (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) :
    (∫ ω, Z ω * W ω ∂μ) ^ 2 ≤ (∫ ω, Z ω ^ 2 ∂μ) * ∫ ω, W ω ^ 2 ∂μ := by
  have hZW : Integrable (fun ω => Z ω * W ω) μ := hZ.integrable_mul hW
  have h : ∀ t : ℝ, 0 ≤ (∫ ω, Z ω ^ 2 ∂μ) * (t * t)
      + (-2 * ∫ ω, Z ω * W ω ∂μ) * t + ∫ ω, W ω ^ 2 ∂μ := by
    intro t
    have e : ∫ ω, (t * Z ω - W ω) ^ 2 ∂μ = (∫ ω, Z ω ^ 2 ∂μ) * (t * t)
        + (-2 * ∫ ω, Z ω * W ω ∂μ) * t + ∫ ω, W ω ^ 2 ∂μ := by
      have h1 : Integrable (fun ω => t * t * Z ω ^ 2) μ := hZ.integrable_sq.const_mul _
      have h2 : Integrable (fun ω => -2 * t * (Z ω * W ω)) μ := hZW.const_mul _
      have h12 : Integrable (fun ω => t * t * Z ω ^ 2 + -2 * t * (Z ω * W ω)) μ := h1.add h2
      rw [integral_congr_ae (g := fun ω => t * t * Z ω ^ 2 + -2 * t * (Z ω * W ω) + W ω ^ 2)
        (ae_of_all _ fun ω => by ring), integral_add h12 hW.integrable_sq,
        integral_add h1 h2, integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun ω => sq_nonneg _
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

namespace Sys

variable (S : Sys)

private lemma final_arrivals_nonneg (t : S.V → ℕ) : ∀ᵐ ω ∂S.law, 0 ≤ S.arrivals t ω := by
  filter_upwards [S.ae_least t, ae_cond_mem (AllMeasurable_holds S.net).2.1] with ω h hG
  obtain ⟨z, hz⟩ := h
  rw [show S.arrivals t ω = z from S.least_eq hz]
  exact (LeastMonotone_holds S.net ω 0 (S.int t) 0 z fun k => Int.natCast_nonneg _).2.2
    (ZeroAtZero_holds S.net ω hG) hz

end Sys

theorem pH_holds : PieceFinal := by
  intro _ re tz _ lc lm rs rb d _ hd lam hlam
  obtain ⟨c0, hc0, K, hK, hrs⟩ := rs d hd lam hlam
  obtain ⟨Ce, C', -, hC', hlm⟩ := lm d hd lam hlam (c0 / 4) (by positivity)
  have hs : 0 < sleep lam := div_pos hlam (by linarith)
  have hs1 : sleep lam < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h1s : 0 < 1 - sleep lam := sub_pos.2 hs1
  refine ⟨(1 - sleep lam) * c0 ^ 2 / (16 * sleep lam * C'), by positivity, K, hK,
    fun L hL => ?_⟩
  obtain ⟨V1, h1⟩ := hrs L hL
  obtain ⟨V2, h2⟩ := hlm L hL
  obtain ⟨V3, h3⟩ := rb d hd lam hlam K hK L hL
  refine ⟨V1 ∪ V2 ∪ V3 ∪ cube d L, fun V hV => ?_⟩
  have hV1 : V1 ⊆ V := fun x hx => hV (by simp [hx])
  have hV2 : V2 ⊆ V := fun x hx => hV (by simp [hx])
  have hV3 : V3 ⊆ V := fun x hx => hV (by simp [hx])
  have hVc : cube d L ⊆ V := fun x hx => hV (Finset.mem_union_right _ hx)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hLd : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL0 d
  have hloss : 0 < loss d L := by
    unfold loss
    split_ifs
    · exact hL0
    · refine Real.log_pos ?_
      have : (2 : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    · exact one_pos
  set S := gridSys d V lam hlam with hSdef
  have : IsProbabilityMeasure S.law := S.law_prob
  set k : ℕ := ⌈Ce * (L : ℝ) ^ (d - 2) * loss d L⌉₊ with hk
  set h : S.V → ℕ := fun j : V => if (j : Site d) = far d L then k else 0 with hh
  have hint : S.int h = drive d L V k := by
    funext j
    change ((h j : ℕ) : ℤ) = drive d L V k j
    rw [hh]
    unfold drive
    dsimp only
    split <;> simp
  have hmU : Measurable (S.after h) := S.score_measurable_after h
  have hU : Measure.map (S.after h) S.law = S.law :=
    (re S (iidBits S.s)).2.2.2.1 S.iidStationary S.transient (S.int h)
  set fv : (S.V → Bool) → ℝ := fun η => fV d K L V η with hfv
  have hfin : Measurable (S.finalBits h) := S.measurable_finalBits h
  set m : ℝ := ∫ ω, fv (S.finalBits h ω) ∂S.law with hm
  set f : (S.V → Bool) → ℝ := fun η => fv η - m with hf
  obtain ⟨hZ2, -, hZsq, hZf⟩ := lc S h (Finset.univ.filter fun i : V => (i : Site d) ∈ cube d L) f
  set Z : Env S.A → ℝ := fun ω =>
    ∑ i ∈ Finset.univ.filter (fun i : V => (i : Site d) ∈ cube d L),
      ∑ n ∈ Finset.range (S.arrivals h ω i).toNat,
        (Sys.num (ω.2 i ((n : ℤ) + 1)) - S.s i) with hZdef
  have hcard : (Finset.univ.filter fun i : V => (i : Site d) ∈ cube d L).card = L ^ d := by
    have hc : (cube d L).card = L ^ d := by
      unfold cube
      rw [Pi.card_Icc]
      simp
    rw [← hc]
    refine Finset.card_bij (fun j _ => (j : Site d)) (fun j hj => (Finset.mem_filter.1 hj).2)
      (fun a _ b _ hab => Subtype.ext hab) fun z hz => ?_
    exact ⟨⟨z, hVc hz⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩
  -- the mean change after the drive, at a site of the cube which receives a particle
  have hsite : ∀ i ∈ Finset.univ.filter (fun i : V => (i : Site d) ∈ cube d L),
      c0 / 4 ≤ ∫ ω, (if 0 < S.arrivals h ω i then
        f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) else 0) ∂S.law := by
    intro i hi
    have hiB : (i : Site d) ∈ cube d L := (Finset.mem_filter.1 hi).2
    set g : Env S.A → ℝ := fun ω => fv (bits0 ω) - fv (S.forcedBits i ω) with hg
    have hmF : Measurable (S.forcedBits i) := S.score_measurable_forcedBits i
    have hgm : Measurable g :=
      ((measurable_of_finite fv).comp S.measurable_bits0).sub
        ((measurable_of_finite fv).comp hmF)
    have hgU : Integrable (fun ω => g (S.after h ω)) S.law :=
      (integrable_of_bits fv (S.measurable_bits0.comp hmU)).sub
        (integrable_of_bits fv (hmF.comp hmU))
    have hmean : c0 / 2 ≤ ∫ ω, g (S.after h ω) ∂S.law := by
      rw [← integral_map hmU.aemeasurable (hgm.aestronglyMeasurable), hU]
      exact h1 V hV1 i hiB
    have hn : Measurable fun ω => S.arrivals h ω i :=
      (measurable_pi_apply i).comp ((AllMeasurable_holds S.net).2.2.2.1 (S.int h))
    have hA : MeasurableSet {ω | S.arrivals h ω i = 0} :=
      (measurableSet_singleton (0 : ℤ)).preimage hn
    have hset : {ω : Env S.A | (gridNet d V).zL ω (drive d L V k) i = 0}
        = {ω | S.arrivals h ω i = 0} := by
      rw [← hint]
      rfl
    have hzero : ∫ ω in {ω | S.arrivals h ω i = 0}, g (S.after h ω) ∂S.law ≤ c0 / 4 := by
      set t : Site d → Env S.A → ℝ := fun y ω =>
        fShift d K L V y (bits0 (S.after h ω))
          - fShift d K L V y (S.forcedBits i (S.after h ω)) with ht
      have htI : ∀ y, Integrable (t y) S.law := fun y =>
        (integrable_of_bits (β := S.V → Bool) (fShift d K L V y) (S.measurable_bits0.comp hmU)).sub
          (integrable_of_bits (β := S.V → Bool) (fShift d K L V y) (hmF.comp hmU))
      have hsum : ∀ η : S.V → Bool, fv η
          = (∑ y ∈ cube d L, fShift d K L V y η) / (L : ℝ) ^ d := by
        intro η
        change ∑ j : V, testWeight d K L j * Sys.num (η j)
          = (∑ y ∈ cube d L, ∑ j : V, phi d K L ((j : Site d) - y) * Sys.num (η j))
            / (L : ℝ) ^ d
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold testWeight
        rw [div_mul_eq_mul_div, Finset.sum_mul]
      have hgt : (fun ω => g (S.after h ω))
          = fun ω => (∑ y ∈ cube d L, t y ω) / (L : ℝ) ^ d := by
        funext ω
        rw [hg, ht]
        dsimp only
        rw [hsum, hsum, Finset.sum_sub_distrib, sub_div]
        rfl
      have hy : ∀ y ∈ cube d L, ∫ ω in {ω | S.arrivals h ω i = 0}, t y ω ∂S.law ≤ c0 / 4 := by
        intro y hy
        have hb := h3 V hV3 i hiB y hy k
        have hr := (h2 V hV2 i hiB).1 y hy
        rw [← hint] at hb hr
        exact hb.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hr)
      rw [hgt, integral_div, integral_finsetSum _ fun y _ => (htI y).integrableOn,
        div_le_iff₀ hLd]
      refine (Finset.sum_le_card_nsmul _ _ _ hy).trans (le_of_eq ?_)
      have hc : (cube d L).card = L ^ d := by
        unfold cube
        rw [Pi.card_Icc]
        simp
      rw [hc, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hsplit : ∫ ω, (if 0 < S.arrivals h ω i then
          f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) else 0) ∂S.law
        = (∫ ω, g (S.after h ω) ∂S.law)
          - ∫ ω in {ω | S.arrivals h ω i = 0}, g (S.after h ω) ∂S.law := by
      rw [← integral_indicator hA, ← integral_sub hgU (hgU.indicator hA)]
      refine integral_congr_ae ((S.final_arrivals_nonneg h).mono fun ω h0 => ?_)
      have h0i : 0 ≤ S.arrivals h ω i := h0 i
      have hgω : f (S.finalBits h ω) - f (S.forcedBits i (S.after h ω)) = g (S.after h ω) := by
        rw [hf, hg]
        dsimp only
        rw [S.score_bits0_after, sub_sub_sub_cancel_right]
      dsimp only
      rw [hgω]
      by_cases hz : S.arrivals h ω i = 0
      · rw [Set.indicator_of_mem (s := {ω | S.arrivals h ω i = 0}) hz,
          ite_eq_right (by omega), sub_self]
      · rw [Set.indicator_of_notMem (s := {ω | S.arrivals h ω i = 0}) hz,
          ite_eq_left (by omega), sub_zero]
    rw [hsplit]
    linarith
  -- the second moment of the number of sleepers
  have hG : S.net.green = greenMat d V := by
    have hP : S.net.P = walk d V := GridNetWalk_holds d V
    unfold Net.green greenMat
    rw [hP]
    congr!
  have hdrive : ∀ i : V, ∑ x : V, (h x : ℝ) * greenMat d V x i
      = k * greenAt d V (far d L) i := by
    intro i
    by_cases hfar : far d L ∈ V
    · rw [Finset.sum_eq_single (⟨far d L, hfar⟩ : V)]
      · have hab : far d L ∈ V ∧ (i : Site d) ∈ V := ⟨hfar, i.2⟩
        have e : h ⟨far d L, hfar⟩ = k := ite_eq_left rfl
        unfold greenAt
        rw [dite_eq_left hab, e]
      · intro x _ hx
        have e : h x = 0 := ite_eq_right fun hxf => hx (Subtype.ext hxf)
        rw [e, Nat.cast_zero, zero_mul]
      · exact fun hn => absurd (Finset.mem_univ _) hn
    · have e : greenAt d V (far d L) i = 0 := dite_eq_right fun hab => hfar hab.1
      rw [e, mul_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      have ex : h x = 0 := ite_eq_right fun hxf : (x : Site d) = far d L => hfar (hxf ▸ x.2)
      rw [ex, Nat.cast_zero, zero_mul]
  have hsq : ∫ ω, Z ω ^ 2 ∂S.law
      ≤ (L : ℝ) ^ d * (sleep lam * (1 - sleep lam) * (C' * loss d L)) := by
    refine (le_of_eq hZsq).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (sleep lam * (1 - sleep lam) * (C' * loss d L))
      fun i hi => ?_).trans (le_of_eq ?_)
    · have hi' := (h2 V hV2 i (Finset.mem_filter.1 hi).2).2.2
      rw [hG]
      change sleep lam * (1 - sleep lam) * (∑ x : V, (h x : ℝ) * greenMat d V x i) ≤ _
      exact mul_le_mul_of_nonneg_left ((hdrive i).le.trans hi') (mul_nonneg hs.le h1s.le)
    · exact (congrArg (fun n : ℕ => n • (sleep lam * (1 - sleep lam) * (C' * loss d L)))
        hcard).trans (by rw [nsmul_eq_mul, Nat.cast_pow])
  have hcov : (1 - sleep lam) * (L : ℝ) ^ d * (c0 / 4)
      ≤ ∫ ω, Z ω * f (S.finalBits h ω) ∂S.law := by
    refine le_of_le_of_eq ?_ hZf.symm
    refine le_of_eq_of_le ?_ (Finset.card_nsmul_le_sum _ _ ((1 - sleep lam) * (c0 / 4))
      fun i hi => mul_le_mul_of_nonneg_left (hsite i hi) h1s.le)
    refine Eq.trans ?_ (congrArg (fun n : ℕ => n • ((1 - sleep lam) * (c0 / 4))) hcard).symm
    rw [nsmul_eq_mul, Nat.cast_pow]
    ring
  -- the variance
  have hXm : Measurable fun ω => fv (S.finalBits h ω) := (measurable_of_finite fv).comp hfin
  have hvar : variance (fV d K L V) ((gridNet d V).stat (iidBits fun _ => sleep lam))
      = ∫ ω, f (S.finalBits h ω) ^ 2 ∂S.law := by
    have hst : (gridNet d V).stat (iidBits fun _ => sleep lam) = Measure.map bits0 S.law :=
      (tz S).symm
    have hb : Measurable fun ω : Env S.A => fv (bits0 ω) :=
      (measurable_of_finite fv).comp S.measurable_bits0
    have e : (fun ω => fv (bits0 ω)) ∘ S.after h = fun ω => fv (S.finalBits h ω) := by
      funext ω
      exact congrArg fv (S.score_bits0_after h ω)
    rw [hst]
    refine (variance_map (measurable_of_finite fv).aemeasurable
      S.measurable_bits0.aemeasurable).trans ?_
    change variance (fun ω => fv (bits0 ω)) S.law = _
    conv_lhs => rw [← hU]
    rw [variance_map hb.aestronglyMeasurable.aemeasurable hmU.aemeasurable, e,
      variance_eq_integral hXm.aemeasurable]
  have hW : MemLp (fun ω => f (S.finalBits h ω)) 2 S.law := by
    refine MemLp.of_bound ((measurable_of_finite f).comp hfin).aestronglyMeasurable
      (∑ x, |f x|) (ae_of_all _ fun ω => ?_)
    exact Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (S.finalBits h ω))
  have hCS := sq_integral_mul_le hZ2 hW
  rw [hvar, div_le_iff₀ hloss]
  set v : ℝ := ∫ ω, f (S.finalBits h ω) ^ 2 ∂S.law with hv
  have hv0 : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
  have hP0 : 0 ≤ (1 - sleep lam) * (L : ℝ) ^ d * (c0 / 4) := by positivity
  have hmain : ((1 - sleep lam) * (L : ℝ) ^ d * (c0 / 4)) ^ 2
      ≤ ((L : ℝ) ^ d * (sleep lam * (1 - sleep lam) * (C' * loss d L))) * v :=
    (pow_le_pow_left₀ hP0 hcov 2).trans (hCS.trans (mul_le_mul_of_nonneg_right hsq hv0))
  refine le_of_mul_le_mul_left ?_
    (show 0 < (L : ℝ) ^ d * (sleep lam * (1 - sleep lam) * C') by positivity)
  refine le_of_eq_of_le ?_ (hmain.trans_eq (by ring))
  field_simp
  ring

end ArwLower
