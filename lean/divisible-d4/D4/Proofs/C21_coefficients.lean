-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C21 (l.1071-1076): the properties of the coefficients `J_M` and their dyadic limit.
Monotonicity and vanishing come from the scalar formula at finite `L` (C15).  The mean
of the total charge (C19), read along the inputs of an age family, passes the Lipschitz
bound in `d` (C20) and the subadditivity over 16 subcubes (C04) to the limit.  Dini's
theorem gives the uniform convergence.
-/
import D4.Pieces.Charge
import D4.Pieces.Scales
import D4.Proofs.Shared.ChargeTotal
import Mathlib.Topology.UniformSpace.Dini

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- A Lipschitz bound for `e^{2d} F(1+d)` on every bounded range gives continuity. -/
private lemma C21_coefficients_continuous (F : ℝ → ℝ)
    (h : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ d ∈ Set.Icc (-R) R, ∀ d' ∈ Set.Icc (-R) R,
      |Real.exp (2 * d) * F (1 + d) - Real.exp (2 * d') * F (1 + d')| ≤ C * |d - d'|) :
    Continuous F := by
  set G : ℝ → ℝ := fun d => Real.exp (2 * d) * F (1 + d) with hG
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.2 fun d0 => ?_
    have hR : 0 < |d0| + 1 := by positivity
    obtain ⟨C, hC⟩ := h _ hR
    have hlip : LipschitzOnWith C.toNNReal G (Set.Icc (-(|d0| + 1)) (|d0| + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun d hd d' hd' => ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact (hC d hd d' hd').trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (abs_nonneg _))
    refine hlip.continuousOn.continuousAt (Icc_mem_nhds ?_ ?_)
    · linarith [neg_abs_le d0]
    · linarith [le_abs_self d0]
  have hF : F = fun z => Real.exp (-(2 * (z - 1))) * G (z - 1) := by
    funext z
    show F z = Real.exp (-(2 * (z - 1))) * (Real.exp (2 * (z - 1)) * F (1 + (z - 1)))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      add_sub_cancel]
  rw [hF]
  exact (Real.continuous_exp.comp (by fun_prop)).mul (hGc.comp (by fun_prop))

/-- The cube of side `2M` at the origin is the union of 16 cubes of side `M`. -/
private lemma C21_coefficients_subadditive (h4 : C04_partition) (M : ℕ) (hM : 1 ≤ M)
    (H : Z4 → ℝ) :
    total (cube (2 * M) 0) H ≤
      ∑ k ∈ Fintype.piFinset (fun _ : Fin 4 => ({0, 1} : Finset ℤ)), total (cube M k) H := by
  classical
  set T := Fintype.piFinset (fun _ : Fin 4 => ({0, 1} : Finset ℤ)) with hT
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hmem : ∀ (k x : Z4), x ∈ cube M k ↔ ∀ i, x i / (M : ℤ) = k i := by
    intro k x
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico]
    refine forall_congr' fun i => ?_
    rw [Int.ediv_eq_iff_of_pos hM0, mul_comm (k i)]
  have hbig : cube (2 * M) 0 = T.biUnion fun k => cube M k := by
    ext x
    have h2 : x ∈ cube (2 * M) 0 ↔ ∀ i, 0 ≤ x i ∧ x i < 2 * (M : ℤ) := by
      simp [cube, Fintype.mem_piFinset]
    rw [h2, Finset.mem_biUnion]
    constructor
    · intro hx
      refine ⟨fun i => x i / (M : ℤ), ?_, (hmem _ x).2 fun i => rfl⟩
      rw [hT, Fintype.mem_piFinset]
      intro i
      have a1 : 0 ≤ x i / (M : ℤ) := Int.ediv_nonneg (hx i).1 hM0.le
      have a2 : x i / (M : ℤ) < 2 := Int.ediv_lt_of_lt_mul hM0 (hx i).2
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rintro ⟨k, hk, hx⟩ i
      rw [hT, Fintype.mem_piFinset] at hk
      have hki := hk i
      rw [Finset.mem_insert, Finset.mem_singleton] at hki
      simp only [cube, Fintype.mem_piFinset, Finset.mem_Ico] at hx
      obtain ⟨b1, b2⟩ := hx i
      rcases hki with e | e <;> rw [e] at b1 b2 <;> constructor <;> omega
  have hdisj : (T : Set Z4).PairwiseDisjoint fun k => cube M k := by
    intro k _ k' _ hkk'
    refine Finset.disjoint_left.2 fun x hx hx' => hkk' (funext fun i => ?_)
    rw [← (hmem k x).1 hx i, ← (hmem k' x).1 hx' i]
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat Z4
  set Q : ℕ → Finset Z4 := Function.extend f (fun k => cube M k) (fun _ => ∅) with hQ
  have hQf : ∀ k, Q (f k) = cube M k := fun k => by rw [hQ, hf.extend_apply]
  have hI : (T.image f).biUnion Q = T.biUnion fun k => cube M k := by
    rw [Finset.image_biUnion]
    exact Finset.biUnion_congr rfl fun k _ => hQf k
  have hd : ((T.image f : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := by
    intro i hi j hj hij
    rw [Finset.coe_image] at hi hj
    obtain ⟨k, hk, rfl⟩ := hi
    obtain ⟨k', hk', rfl⟩ := hj
    show Disjoint (Q (f k)) (Q (f k'))
    rw [hQf, hQf]
    exact hdisj hk hk' fun e => hij (by rw [e])
  have := h4.1 (T.image f) Q hd H
  rw [hI, ← hbig, Finset.sum_image fun a _ b _ e => hf e] at this
  exact this.trans_eq (Finset.sum_congr rfl fun k _ => by rw [hQf])

theorem C21_coefficients_holds (h3 : C03_total) (h4 : C04_partition) (h8 : S08_variance)
    (h15 : C15_scalar) (h19 : C19_mean) (h20 : C20_lipschitz) (h27 : C27_ageFamily) :
    C21_coefficients := by
  intro χ hχ
  classical
  obtain ⟨J, hlim, hmean⟩ := h19 χ hχ
  obtain ⟨Ω, mΩ, P, hP, Ψ, Fl, hfam⟩ := h27 χ hχ
  obtain ⟨-, hmono, -, -, -, htau, -⟩ := h8 χ hχ
  -- the scales of the age family are large
  have htauTop : Tendsto (tau χ) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    have hA : (0 : ℝ) ≤ max A 1 := zero_le_one.trans (le_max_right _ _)
    filter_upwards [eventually_gt_atTop (Vsc χ (max A 1)), eventually_ge_atTop (0 : ℝ)]
      with L h1 h2
    obtain ⟨t0, tV⟩ := htau L h2
    by_contra hc
    push Not at hc
    have := hmono.monotoneOn t0 hA (hc.le.trans (le_max_left _ _))
    rw [tV] at this
    exact absurd h1 (not_lt.2 this)
  have hgood : ∀ᶠ L in atTop, 0 < L ∧ 1 ≤ tau χ L :=
    (eventually_gt_atTop 0).and (htauTop.eventually_ge_atTop 1)
  -- finite L
  have hscal : ∀ M : ℕ, 1 ≤ M → ∀ᶠ L in atTop,
      (∀ z ≤ 0, JML χ M L P (Ψ L) z = 0) ∧ Monotone (JML χ M L P (Ψ L)) := by
    intro M hM
    filter_upwards [hgood] with L hL
    have k := h15 χ hχ M hM L hL.1 Ω P (Ψ L) (Fl L) (hfam L hL.1 hL.2)
    exact ⟨k.2.1, k.2.2.1⟩
  have hJ : ∀ M : ℕ, 1 ≤ M → ∀ z, Tendsto (fun L => JML χ M L P (Ψ L) z) atTop (𝓝 (J M z)) :=
    fun M hM z => hlim M hM z Ω P Ψ Fl hfam
  have hmonoJ : ∀ M : ℕ, 1 ≤ M → Monotone (J M) := fun M hM z z' hzz' =>
    le_of_tendsto_of_tendsto (hJ M hM z) (hJ M hM z') ((hscal M hM).mono fun L k => k.2 hzz')
  have hzero : ∀ M : ℕ, 1 ≤ M → ∀ z ≤ 0, J M z = 0 := fun M hM z hz =>
    tendsto_nhds_unique (hJ M hM z)
      (tendsto_const_nhds.congr' ((hscal M hM).mono fun L k => (k.1 z hz).symm))
  have hnonneg : ∀ M : ℕ, 1 ≤ M → ∀ z, 0 ≤ J M z := by
    intro M hM z
    rcases le_total z 0 with hz | hz
    · rw [hzero M hM z hz]
    · rw [← hzero M hM 0 le_rfl]
      exact hmonoJ M hM hz
  -- the mean along the age family
  set a : ℕ → ℝ → Z4 → ℝ → ℝ := fun M d q L =>
    tau χ L ^ 2 / (M : ℝ) ^ 4 *
      ∫ ω, total (cube M q) (payoff (Vsc χ (tau χ L)) 1 d (Ψ L) ω) ∂P with ha
  have haT : ∀ M : ℕ, 1 ≤ M → ∀ (d : ℝ) (q : Z4),
      Tendsto (a M d q) atTop (𝓝 (Real.exp (2 * d) * J M (1 + d))) := by
    intro M hM d q
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have k := htauTop.eventually (hmean M hM 1 d (ε / 2) one_pos (half_pos hε))
    filter_upwards [k, hgood] with L hk hL
    have := hk Ω P (Ψ L) (Fl L) (hfam L hL.1 hL.2) q
    rw [one_mul] at this
    rw [Real.dist_eq]
    exact lt_of_le_of_lt this (half_lt_self hε)
  -- Lipschitz bound, uniform in `M`
  have hLip : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      ∀ d ∈ Set.Icc (-R) R, ∀ d' ∈ Set.Icc (-R) R,
      |Real.exp (2 * d) * J M (1 + d) - Real.exp (2 * d') * J M (1 + d')| ≤ C * |d - d'| := by
    intro R hR
    obtain ⟨C, hC⟩ := h20 χ hχ 1 R one_pos hR
    refine ⟨C, fun M hM d hd d' hd' => ?_⟩
    refine le_of_tendsto ((haT M hM d 0).sub (haT M hM d' 0)).abs ?_
    filter_upwards [htauTop.eventually hC, hgood] with L hk hL
    have := hk M hM Ω P (Ψ L) (Fl L) (hfam L hL.1 hL.2) 0 d hd d' hd'
    have e : a M d 0 L - a M d' 0 L = tau χ L ^ 2 / (M : ℝ) ^ 4 *
        (∫ ω, total (cube M 0) (payoff (Vsc χ (tau χ L)) 1 d (Ψ L) ω) ∂P -
          ∫ ω, total (cube M 0) (payoff (Vsc χ (tau χ L)) 1 d' (Ψ L) ω) ∂P) := by
      simp only [ha]
      ring
    rw [e, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    exact this
  have hcont : ∀ M : ℕ, 1 ≤ M → Continuous (J M) := fun M hM =>
    C21_coefficients_continuous _ fun R hR => (hLip R hR).imp fun C hC => hC M hM
  -- doubling
  have hdouble : ∀ M : ℕ, 1 ≤ M → ∀ z, J (2 * M) z ≤ J M z := by
    intro M hM z
    set d := z - 1 with hd
    have hz : z = 1 + d := by rw [hd]; ring
    rw [hz]
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (2 * d))
    set T := Fintype.piFinset (fun _ : Fin 4 => ({0, 1} : Finset ℤ)) with hT
    have hcard : T.card = 16 := by
      rw [hT, Fintype.card_piFinset]
      simp
    have h2M : 1 ≤ 2 * M := by omega
    have hR : Tendsto (fun L => (16 : ℝ)⁻¹ * ∑ k ∈ T, a M d k L) atTop
        (𝓝 ((16 : ℝ)⁻¹ * ∑ _k ∈ T, Real.exp (2 * d) * J M (1 + d))) :=
      (tendsto_finsetSum _ fun k _ => haT M hM d k).const_mul _
    have e : (16 : ℝ)⁻¹ * ∑ _k ∈ T, Real.exp (2 * d) * J M (1 + d) =
        Real.exp (2 * d) * J M (1 + d) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring
    rw [e] at hR
    refine le_of_tendsto_of_tendsto (haT (2 * M) h2M d 0) hR ?_
    filter_upwards [hgood] with L hL
    have hh := hfam L hL.1 hL.2
    have hint : ∀ (N' : ℕ) (k : Z4), Integrable
        (fun ω => total (cube N' k) (payoff (Vsc χ (tau χ L)) 1 d (Ψ L) ω)) P :=
      fun N' k => ChargeTotal_integrable h3 hχ hh 1 d _
    have hsub : ∫ ω, total (cube (2 * M) 0) (payoff (Vsc χ (tau χ L)) 1 d (Ψ L) ω) ∂P ≤
        ∑ k ∈ T, ∫ ω, total (cube M k) (payoff (Vsc χ (tau χ L)) 1 d (Ψ L) ω) ∂P := by
      rw [← integral_finsetSum _ fun k _ => hint M k]
      exact integral_mono (hint _ _) (integrable_finsetSum _ fun k _ => hint M k)
        fun ω => C21_coefficients_subadditive h4 M hM _
    have hcoef : (0 : ℝ) ≤ tau χ L ^ 2 / ((2 * M : ℕ) : ℝ) ^ 4 :=
      div_nonneg (sq_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hsub hcoef).trans_eq ?_
    simp only [ha]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    push_cast
    ring
  -- the dyadic limit
  have hpow : ∀ k : ℕ, 1 ≤ 2 ^ k := fun k => Nat.one_le_two_pow
  have hanti : ∀ z, Antitone fun k : ℕ => J (2 ^ k) z := fun z =>
    antitone_nat_of_succ_le fun k => by
      rw [pow_succ']
      exact hdouble _ (hpow k) z
  set Jlim : ℝ → ℝ := fun z => ⨅ k : ℕ, J (2 ^ k) z with hJlim
  have htend : ∀ z, Tendsto (fun k : ℕ => J (2 ^ k) z) atTop (𝓝 (Jlim z)) := fun z =>
    tendsto_atTop_ciInf (hanti z) ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact hnonneg _ (hpow k) z⟩
  have hlimcont : Continuous Jlim := by
    refine C21_coefficients_continuous _ fun R hR => ?_
    obtain ⟨C, hC⟩ := hLip R hR
    refine ⟨C, fun d hd d' hd' => ?_⟩
    exact le_of_tendsto (((htend (1 + d)).const_mul _).sub ((htend (1 + d')).const_mul _)).abs
      (Eventually.of_forall fun k => hC _ (hpow k) d hd d' hd')
  have hlimmono : Monotone Jlim := fun z z' hzz' =>
    le_of_tendsto_of_tendsto' (htend z) (htend z') fun k => hmonoJ _ (hpow k) hzz'
  refine ⟨J, Jlim, ⟨?_, hcont, hmonoJ, hzero, hnonneg, hdouble, hlimcont, hlimmono, ?_⟩⟩
  · intro M hM z Ω' _ P' _ Ψ' Fl' hfam'
    exact hlim M hM z Ω' P' Ψ' Fl' hfam'
  · intro Z
    exact Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
      (fun k => (hcont _ (hpow k)).continuousOn) (fun z _ => hanti z) hlimcont.continuousOn
      fun z _ => htend z

end D4
