/-
The covariances of the odometer are summable and the variance of its sum over a box, divided by the
volume, tends to their sum: far away sites are almost independent, because each odometer is close to
the odometer of a box about its site.
-/
import Localization.Field
import Localization.RowClt

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical Topology

namespace ArwLocalization

private lemma abs_covariance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ lpNorm X 2 μ * lpNorm Y 2 μ := by
  have hc : ∀ Z : Ω → ℝ, MemLp Z 2 μ → MemLp (fun ω => Z ω - ∫ x, Z x ∂μ) 2 μ :=
    fun Z hZ => hZ.sub (memLp_const _)
  have hle : ∀ Z : Ω → ℝ, MemLp Z 2 μ →
      (∫ ω, ‖Z ω - ∫ x, Z x ∂μ‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ lpNorm Z 2 μ := by
    intro Z hZ
    have h1 : ∫ ω, ‖Z ω - ∫ x, Z x ∂μ‖ ^ (2 : ℝ) ∂μ = variance Z μ := by
      rw [variance_eq_integral hZ.aestronglyMeasurable.aemeasurable]
      exact integral_congr_ae (.of_forall fun ω => by simp [sq_abs])
    rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_le_left lpNorm_nonneg,
      lpNorm_two_sq hZ.aestronglyMeasurable]
    exact variance_le_expectation_sq hZ.aestronglyMeasurable
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (by rw [h2]; exact hc X hX) (by rw [h2]; exact hc Y hY)
  unfold covariance
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  exact h.trans (mul_le_mul (hle X hX) (hle Y hY) (by positivity) lpNorm_nonneg)

private lemma summable_prod_decay (d : ℕ) :
    Summable fun z : Site d => ∏ i, (1 / (((z i).natAbs : ℝ) + 1) ^ 2) := by
  set g : ℤ → ℝ := fun a => 1 / ((a.natAbs : ℝ) + 1) ^ 2 with hg
  have hnat : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  have hgs : Summable g := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa only [hg, Int.natAbs_natCast] using hnat
    · simpa only [hg, Int.natAbs_neg, Int.natAbs_natCast] using hnat
  have hg0 : ∀ a, 0 ≤ g a := fun a => by positivity
  refine summable_of_sum_le (c := (∑' a, g a) ^ d)
    (fun z => Finset.prod_nonneg fun i _ => hg0 _) fun s => ?_
  set T : Fin d → Finset ℤ := fun i => s.image fun z => z i with hT
  have hsub : s ⊆ Fintype.piFinset T := fun z hz =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hz
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun z _ _ => Finset.prod_nonneg fun i _ => hg0 _).trans ?_
  change ∑ z ∈ Fintype.piFinset T, ∏ i, g (z i) ≤ _
  rw [← Finset.prod_univ_sum T fun _ a => g a]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => hg0 a)
    fun i _ => hgs.sum_le_tsum (T i) fun a _ => hg0 a).trans_eq ?_
  simp

theorem Variance_holds : Variance := by
  intro d lam p β hd hlam hβ h
  have := isProbabilityMeasure_stackMeasure hd hlam p
  obtain ⟨C, c, hc, happ⟩ := h.local_approx
  set μ := stackMeasure d lam p with hμ
  have huL : ∀ x, MemLp (fun ω => uInf d ω x) 2 μ := fun x =>
    (h.memLp4 x).mono_exponent (by norm_num)
  have hUL : ∀ R x, MemLp (fun ω => uBox d R ω x) 2 μ := fun R x =>
    (memLp_uBox h R x).mono_exponent (by norm_num)
  set N := lpNorm (fun ω => uInf d ω 0) 2 μ with hN
  have hN0 : 0 ≤ N := lpNorm_nonneg
  have huN : ∀ x, lpNorm (fun ω => uInf d ω x) 2 μ = N := by
    intro x
    refine (sq_eq_sq₀ lpNorm_nonneg hN0).1 ?_
    rw [hN, lpNorm_two_sq (huL x).aestronglyMeasurable,
      lpNorm_two_sq (huL 0).aestronglyMeasurable]
    exact integral_uInf_pow hd hlam p x 2
  have hUN : ∀ R x, lpNorm (fun ω => uBox d R ω x) 2 μ ≤ N := by
    intro R x
    refine le_of_sq_le_sq ?_ hN0
    rw [← huN x, lpNorm_two_sq (hUL R x).aestronglyMeasurable,
      lpNorm_two_sq (huL x).aestronglyMeasurable]
    refine integral_mono_ae (hUL R x).integrable_sq (huL x).integrable_sq ?_
    filter_upwards [h.finite] with ω hω
    exact pow_le_pow_left₀ (uBox_nonneg _ _ _ _) (uBox_le_uInf _ _ _ _ (hω x)) 2
  have hcovU : ∀ z, covU d lam p 0 z
      = cov[fun ω => uInf d ω 0, fun ω => uInf d ω z; μ] := fun z => rfl
  have hany : ∀ z, |covU d lam p 0 z| ≤ N * N := by
    intro z
    have h1 := abs_covariance_le (huL 0) (huL z)
    rwa [huN, huN, ← hcovU] at h1
  set m : Site d → ℕ := fun z => Finset.univ.sup fun i => (z i).natAbs with hm
  -- sites at distance at least three
  have hfar : ∀ z, 3 ≤ m z → |covU d lam p 0 z|
      ≤ 2 * N * |C| * Real.exp (-c * ((m z / 3 : ℕ) : ℝ) ^ β) := by
    intro z hz
    set l := m z / 3 with hl
    have hl1 : 1 ≤ l := by omega
    have herr : ∀ x, lpNorm (fun ω => uInf d ω x - uBox d l ω x) 2 μ
        ≤ |C| * Real.exp (-c * (l : ℝ) ^ β) := by
      intro x
      rw [← toReal_eLpNorm]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((happ x l hl1).trans ?_)
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))
    set o : Fin 2 → Site d := fun j => if j = 0 then 0 else z with ho
    have hinj : Function.Injective fun q : Fin 2 × box d l => (q.2 : Site d) + o q.1 := by
      have hne : ∀ a b : box d l, (a : Site d) ≠ (b : Site d) + z := by
        intro a b hab
        have h1 : m z ≤ 2 * l := by
          refine Finset.sup_le fun i _ => ?_
          have ha := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 a.2 i)
          have hb := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 b.2 i)
          have hi := congrFun hab i
          simp only [Pi.add_apply] at hi
          omega
        omega
      rintro ⟨j, a⟩ ⟨j', b⟩ hab
      fin_cases j <;> fin_cases j' <;> simp [ho] at hab
      · exact Prod.ext rfl hab
      · exact absurd hab (hne a b)
      · exact absurd hab.symm (hne b a)
      · exact Prod.ext rfl hab
    have hind : IndepFun (fun ω => uBox d l ω 0) (fun ω => uBox d l ω z) μ := by
      have hb := iIndep_blocks hd hlam p
        (fun q : Fin 2 × box d l => (q.2 : Site d) + o q.1) hinj
      have h01 := (hb.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp
        (measurable_boxFun d l) (measurable_boxFun d l)
      have e0 : (fun ω => uBox d l ω 0)
          = boxFun d l ∘ fun ω (w : box d l) => siteVar d ((w : Site d) + o 0) ω :=
        funext fun ω => uBox_eq_boxFun d l ω 0
      have e1 : (fun ω => uBox d l ω z)
          = boxFun d l ∘ fun ω (w : box d l) => siteVar d ((w : Site d) + o 1) ω :=
        funext fun ω => uBox_eq_boxFun d l ω z
      rw [e0, e1]
      exact h01
    have hD0 : MemLp (fun ω => uInf d ω 0 - uBox d l ω 0) 2 μ := (huL 0).sub (hUL l 0)
    have hDz : MemLp (fun ω => uInf d ω z - uBox d l ω z) 2 μ := (huL z).sub (hUL l z)
    have hsplit : covU d lam p 0 z
        = cov[fun ω => uInf d ω 0 - uBox d l ω 0, fun ω => uInf d ω z; μ]
          + cov[fun ω => uBox d l ω 0, fun ω => uInf d ω z - uBox d l ω z; μ] := by
      have e1 : (fun ω => uInf d ω 0)
          = (fun ω => uInf d ω 0 - uBox d l ω 0) + fun ω => uBox d l ω 0 := by
        funext ω
        simp
      have e2 : (fun ω => uInf d ω z)
          = (fun ω => uInf d ω z - uBox d l ω z) + fun ω => uBox d l ω z := by
        funext ω
        simp
      have h3 : cov[fun ω => uBox d l ω 0, fun ω => uInf d ω z; μ]
          = cov[fun ω => uBox d l ω 0, fun ω => uInf d ω z - uBox d l ω z; μ] := by
        conv_lhs => rw [e2]
        rw [covariance_add_right (hUL l 0) hDz (hUL l z),
          hind.covariance_eq_zero (hUL l 0) (hUL l z), add_zero]
      rw [hcovU, ← h3]
      conv_lhs => rw [e1]
      rw [covariance_add_left hD0 (hUL l 0) (huL z)]
    have b1 := (abs_covariance_le hD0 (huL z)).trans
      (mul_le_mul (herr 0) (huN z).le lpNorm_nonneg (by positivity))
    have b2 := (abs_covariance_le (hUL l 0) hDz).trans
      (mul_le_mul (hUN l 0) (herr z) lpNorm_nonneg hN0)
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
    ring
  -- summability
  have hsum : Summable fun z : Site d => |covU d lam p 0 z| := by
    have hdecay : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * d) * Real.exp (-c * (n : ℝ) ^ β))
        Filter.atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * d / β) c hc).comp
        ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hβ.ne',
        show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    obtain ⟨M, hM⟩ := hdecay.bddAbove_range
    have hM' : ∀ n : ℕ, (n : ℝ) ^ (2 * d) * Real.exp (-c * (n : ℝ) ^ β) ≤ M := fun n =>
      hM ⟨n, rfl⟩
    have hM0 : 0 ≤ M := le_trans (by positivity) (hM' 0)
    set A := N * N * 3 ^ (2 * d) + 2 * N * |C| * (6 ^ (2 * d) * M) with hA
    refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_)
      ((summable_prod_decay d).mul_left A)
    have hP : ∏ i, (((z i).natAbs : ℝ) + 1) ^ 2 ≤ ((m z : ℝ) + 1) ^ (2 * d) := by
      have h1 : ∀ i ∈ Finset.univ, (((z i).natAbs : ℝ) + 1) ^ 2 ≤ ((m z : ℝ) + 1) ^ 2 := by
        intro i _
        have : (z i).natAbs ≤ m z :=
          Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ this) 2
      refine (Finset.prod_le_prod₀ (fun i _ => by positivity) h1).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hkey : |covU d lam p 0 z| * ((m z : ℝ) + 1) ^ (2 * d) ≤ A := by
      have hA1 : 0 ≤ N * N * 3 ^ (2 * d) := by positivity
      have hA2 : 0 ≤ 2 * N * |C| * (6 ^ (2 * d) * M) := by positivity
      by_cases hz : 3 ≤ m z
      · set l := m z / 3 with hl
        have h6 : (m z : ℝ) + 1 ≤ 6 * l := by
          have : m z + 1 ≤ 6 * l := by omega
          exact_mod_cast this
        have h7 : Real.exp (-c * (l : ℝ) ^ β) * ((m z : ℝ) + 1) ^ (2 * d)
            ≤ 6 ^ (2 * d) * M := by
          refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h6 _)
            (Real.exp_nonneg _)).trans ?_
          rw [mul_pow, mul_left_comm, mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_left (hM' l) (by positivity)
        refine (mul_le_mul_of_nonneg_right (hfar z hz) (by positivity)).trans ?_
        rw [mul_assoc]
        refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
        rw [hA]
        exact le_add_of_nonneg_left hA1
      · have h3 : (m z : ℝ) + 1 ≤ 3 := by
          have : m z + 1 ≤ 3 := by omega
          exact_mod_cast this
        refine (mul_le_mul (hany z) (pow_le_pow_left₀ (by positivity) h3 (2 * d))
          (by positivity) (by positivity)).trans ?_
        rw [hA]
        exact le_add_of_nonneg_right hA2
    have hpos : 0 < ∏ i, (((z i).natAbs : ℝ) + 1) ^ 2 :=
      Finset.prod_pos fun i _ => by positivity
    have e : ∏ i, (1 / (((z i).natAbs : ℝ) + 1) ^ 2)
        = 1 / ∏ i, (((z i).natAbs : ℝ) + 1) ^ 2 := by
      simp only [one_div, Finset.prod_inv_distrib]
    rw [e, mul_one_div, le_div_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left hP (abs_nonneg _)).trans hkey
  refine ⟨hsum, ?_⟩
  -- the variance of the sum over a box
  set n : ℕ → Site d → ℕ := fun R z => ((box d R).filter fun x => x + z ∈ box d R).card with hn
  have hcard : ∀ R, ((box d R).card : ℝ) = (2 * (R : ℝ) + 1) ^ d := by
    intro R
    have : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by
      rw [Int.card_Icc]
      omega
    simp [box, this]
  have hvar : ∀ R, variance (fun ω => ∑ x ∈ box d R, uInf d ω x) μ / (box d R).card
      = ∑' z, covU d lam p 0 z * ((n R z : ℝ) / (box d R).card) := by
    intro R
    have h1 : ∀ x : Site d, HasSum (fun z => if x + z ∈ box d R then covU d lam p 0 z else 0)
        (∑ y ∈ box d R, covU d lam p 0 (y - x)) := by
      intro x
      have h2 : ∑ z ∈ (box d R).image (fun y => y - x),
            (if x + z ∈ box d R then covU d lam p 0 z else 0)
          = ∑ y ∈ box d R, covU d lam p 0 (y - x) := by
        rw [Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
        exact Finset.sum_congr rfl fun y hy => by rw [add_sub_cancel, ite_eq_left hy]
      rw [← h2]
      refine hasSum_sum_of_ne_finset_zero fun z hz => ite_eq_right fun hxz => hz ?_
      exact Finset.mem_image.2 ⟨x + z, hxz, add_sub_cancel_left x z⟩
    have h3 := hasSum_sum (s := box d R) fun x _ => h1 x
    have h4 : (fun z => ∑ x ∈ box d R, if x + z ∈ box d R then covU d lam p 0 z else 0)
        = fun z => covU d lam p 0 z * (n R z : ℝ) := by
      funext z
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h4] at h3
    rw [variance_sum_uInf hd hlam h, ← h3.tsum_eq, ← tsum_div_const]
    exact tsum_congr fun z => mul_div_assoc _ _ _
  have hfrac : ∀ z, Filter.Tendsto (fun R => (n R z : ℝ) / (box d R).card) Filter.atTop (𝓝 1) := by
    intro z
    have hlow : Filter.Tendsto (fun R : ℕ => (1 - 2 * (m z : ℝ) / (2 * R + 1)) ^ d)
        Filter.atTop (𝓝 1) := by
      have h1 : Filter.Tendsto (fun R : ℕ => (2 * (R : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      simpa using ((h1.const_div_atTop (2 * (m z : ℝ))).const_sub 1).pow d
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (m z)] with R hR
      have hsub : box d (R - m z) ⊆ (box d R).filter fun x => x + z ∈ box d R := by
        intro x hx
        have hx' := fun i => Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
        have hz : ∀ i, (z i).natAbs ≤ m z := fun i =>
          Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
        refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_,
          Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_⟩
        · have := hx' i
          omega
        · have := hx' i
          have := hz i
          simp only [Pi.add_apply]
          omega
      have h1 : ((box d (R - m z)).card : ℝ) ≤ n R z := by
        exact_mod_cast Finset.card_le_card hsub
      have e : 1 - 2 * (m z : ℝ) / (2 * R + 1)
          = (2 * ((R - m z : ℕ) : ℝ) + 1) / (2 * R + 1) := by
        rw [Nat.cast_sub hR]
        field_simp
        ring
      rw [e, div_pow, ← hcard, ← hcard]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    · refine .of_forall fun R => div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_filter_le _ _
  simp only [hvar]
  refine tendsto_tsum_of_dominated_convergence (bound := fun z => |covU d lam p 0 z|) hsum
    (fun z => by simpa using (hfrac z).const_mul (covU d lam p 0 z)) (.of_forall fun R z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_of_nonneg (by positivity)]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_filter_le _ _

end ArwLocalization
