/-
The spatial limit: from the convergence of `(S_n, B_n)` to the convergence of the rescaled
odometer, by the continuous map `(f, g) ↦ 2 P (f - ∫_0^· g)` and the smallness of the corrections.
-/
import ArwInterface.PairLaw
import ArwInterface.InterpBasic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

/-! ### Two maps of the little Hölder space -/

private noncomputable def idI : C(I, ℝ) := ⟨fun x => (x : ℝ), continuous_subtype_val⟩

private lemma isLittleHolder_lip {γ K : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hK : 0 ≤ K) (f : C(I, ℝ))
    (hf : ∀ x y : I, |f x - f y| ≤ K * |(x : ℝ) - y|) : IsLittleHolder γ f :=
  isLittleHolder_of_holder hγ hγ1 hK f fun x y => by
    rw [Real.rpow_one]
    exact hf x y

private lemma littleHolder_ext {γ : ℝ} {a b : LittleHolder γ} (h : a.1.1 = b.1.1) : a = b := by
  rw [← toLittleHolder_val a, ← toLittleHolder_val b, h]

private lemma integrable_ext (f : C(I, ℝ)) (a b : ℝ) :
    IntervalIntegrable (Set.IccExtend zero_le_one f) volume a b :=
  (f.continuous.comp continuous_projIcc).intervalIntegrable _ _

private lemma abs_primitive_sub_le (f : C(I, ℝ)) (x y : I) :
    |primitive f x - primitive f y| ≤ ‖f‖ * |(x : ℝ) - y| := by
  change |(∫ t in (0 : ℝ)..(x : ℝ), Set.IccExtend zero_le_one f t)
      - ∫ t in (0 : ℝ)..(y : ℝ), Set.IccExtend zero_le_one f t| ≤ _
  rw [intervalIntegral.integral_interval_sub_left (integrable_ext f _ _) (integrable_ext f _ _),
    ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => f.norm_coe_le_norm _

private lemma abs_primitive_le (f : C(I, ℝ)) (x : I) : |primitive f x| ≤ ‖f‖ := by
  have h := abs_primitive_sub_le f x 0
  have h0 : primitive f 0 = 0 := by
    change (∫ t in (0 : ℝ)..((0 : I) : ℝ), Set.IccExtend zero_le_one f t) = 0
    rw [Set.Icc.coe_zero, intervalIntegral.integral_same]
  rw [h0, sub_zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg x.2.1] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) x.2.2)

private lemma isLittleHolder_primitive {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (f : C(I, ℝ)) :
    IsLittleHolder γ (primitive f) :=
  isLittleHolder_lip hγ hγ1 (norm_nonneg f) _ (abs_primitive_sub_le f)

private lemma primitive_add (f g : C(I, ℝ)) : primitive (f + g) = primitive f + primitive g := by
  ext x
  exact intervalIntegral.integral_add (integrable_ext f _ _) (integrable_ext g _ _)

private lemma primitive_smul (c : ℝ) (f : C(I, ℝ)) : primitive (c • f) = c • primitive f := by
  ext x
  exact intervalIntegral.integral_smul c (Set.IccExtend zero_le_one f)

/-- `f ↦ ∫_0^· f` on the little Hölder space. -/
private noncomputable def primL (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    LittleHolder γ →L[ℝ] LittleHolder γ :=
  have hv : ∀ h : LittleHolder γ, (toLittleHolder γ (primitive h.1.1)).1.1 = primitive h.1.1 :=
    fun h => val_toLittleHolder (isLittleHolder_primitive hγ hγ1 _)
  LinearMap.mkContinuous
    { toFun := fun h => toLittleHolder γ (primitive h.1.1)
      map_add' := fun a b => littleHolder_ext (by
        change _ = (toLittleHolder γ (primitive a.1.1)).1.1
          + (toLittleHolder γ (primitive b.1.1)).1.1
        rw [hv, hv, hv]
        exact primitive_add _ _)
      map_smul' := fun c a => littleHolder_ext (by
        change _ = c • (toLittleHolder γ (primitive a.1.1)).1.1
        rw [hv, hv]
        exact primitive_smul _ _) }
    1 fun h => by
      have hh : ‖h.1.1‖ ≤ ‖h‖ := le_max_left ‖h.1.1‖ ‖h.1.2‖
      rw [one_mul]
      refine le_trans ?_ hh
      change max ‖(toLittleHolder γ (primitive h.1.1)).1.1‖
        ‖(toLittleHolder γ (primitive h.1.1)).1.2‖ ≤ ‖h.1.1‖
      refine max_le ?_ ?_
      · rw [hv]
        exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => abs_primitive_le _ x
      · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z => ?_
        rw [(toLittleHolder γ (primitive h.1.1)).2 z, hv]
        rw [holderQuot, Real.norm_eq_abs, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        refine div_le_of_le_mul₀ (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _) ?_
        refine (abs_primitive_sub_le _ _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        refine Real.self_le_rpow_of_le_one (abs_nonneg _) ?_ hγ1.le
        rw [abs_le]
        constructor <;> linarith [z.1.2.1, z.1.2.2, z.2.2.1, z.2.2.2]

private lemma primL_val {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (h : LittleHolder γ) :
    (primL γ hγ hγ1 h).1.1 = primitive h.1.1 :=
  val_toLittleHolder (isLittleHolder_primitive hγ hγ1 _)

/-- `f ↦ (x ↦ f x - x f 1)` on the little Hölder space. -/
private noncomputable def pinL (γ : ℝ) : LittleHolder γ →L[ℝ] LittleHolder γ :=
  ContinuousLinearMap.id ℝ _ -
    ((ContinuousMap.evalCLM ℝ (1 : I)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (littleHolder γ).subtypeL)).smulRight
        (toLittleHolder γ idI)

private lemma pinL_val {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (h : LittleHolder γ) :
    (pinL γ h).1.1 = pinEnd h.1.1 := by
  have hid : IsLittleHolder γ idI :=
    isLittleHolder_lip hγ hγ1 zero_le_one _ fun x y => (one_mul _).ge
  have e : (pinL γ h).1.1 = h.1.1 - h.1.1 1 • (toLittleHolder γ idI).1.1 := rfl
  rw [e, val_toLittleHolder hid]
  ext x
  change h.1.1 x - h.1.1 1 * (x : ℝ) = h.1.1 x - (x : ℝ) * h.1.1 1
  ring

/-- `(f, g) ↦ 2 P (f - ∫_0^· g)`. -/
private noncomputable def mapT (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    LittleHolder γ × LittleHolder γ →L[ℝ] LittleHolder γ :=
  (2 : ℝ) • (pinL γ).comp (ContinuousLinearMap.fst ℝ _ _ -
    (primL γ hγ hγ1).comp (ContinuousLinearMap.snd ℝ _ _))

private lemma mapT_val {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (a b : LittleHolder γ) :
    (mapT γ hγ hγ1 (a, b)).1.1 = (2 : ℝ) • pinEnd (a.1.1 - primitive b.1.1) := by
  have e : (mapT γ hγ hγ1 (a, b)).1.1 = (2 : ℝ) • (pinL γ (a - primL γ hγ hγ1 b)).1.1 := rfl
  have e' : (a - primL γ hγ hγ1 b).1.1 = a.1.1 - (primL γ hγ hγ1 b).1.1 := rfl
  rw [e, pinL_val hγ hγ1, e', primL_val]

/-! ### The assembly -/

private lemma measurable_Yproc {Φ : Process} (hΦ : Basic Φ) (n : ℕ) :
    Measurable fun ω => Yproc n (Φ.uR n ω) := by
  refine measurable_interp n (fun i ω => scaled n (Φ.uR n ω) i) fun i => ?_
  by_cases h : 1 ≤ i ∧ i ≤ n
  · simp only [scaled, ite_eq_left h]
    exact (((measurable_from_top (f := fun z : ℕ => (z : ℝ))).comp
      ((hΦ n).2.1 i).1).sub_const _).div_const _
  · simp only [scaled, ite_eq_right h]
    exact measurable_const

theorem spatialAssembly_holds : SpatialAssembly := by
  intro slutsky ids Φ _ hΦ hP hE hI
  have hlh : InterpLittleHolder := interp_basic_holds.2.1
  have key : ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∀ D : Driver,
      (∀ᵐ ω ∂D.P, IsLittleHolder γ (D.limit ω)) ∧
      TendstoInDistribution (fun n ω => toLittleHolder γ (Yproc n (Φ.uR n ω))) atTop
        (fun ω => toLittleHolder γ (D.limit ω)) Φ.P D.P := by
    intro γ hγ hγh D
    have hγ1 : γ < 1 := by linarith
    obtain ⟨hae, hconv⟩ := hP γ hγ hγh D
    set T := mapT γ hγ hγ1 with hT
    have hlim : ∀ᵐ ω ∂D.P, IsLittleHolder γ (D.limit ω) ∧
        T (toLittleHolder γ (D.gPath ω), toLittleHolder γ (D.bPath ω))
          = toLittleHolder γ (D.limit ω) := by
      filter_upwards [hae] with ω hω
      have e : (T (toLittleHolder γ (D.gPath ω), toLittleHolder γ (D.bPath ω))).1.1
          = D.limit ω := by
        rw [hT, mapT_val, val_toLittleHolder hω.1, val_toLittleHolder hω.2]
        unfold Driver.limit
        congr 2
        ext x
        change D.gPath ω x - primitive (D.bPath ω) x
          = D.W₁ (clock x) ω - ∫ t in (0 : ℝ)..(x : ℝ), D.bridge t ω
        congr 1
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le x.2.1] at ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.2.2⟩
        rw [Set.IccExtend_of_mem _ _ ht']
        rfl
      have h : IsLittleHolder γ (D.limit ω) := e ▸ isLittleHolder_val _
      exact ⟨h, littleHolder_ext (e.trans (val_toLittleHolder h).symm)⟩
    refine ⟨hlim.mono fun ω h => h.1, ?_⟩
    have hT' : TendstoInDistribution
        (fun n ω => T (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω))) atTop
        (fun ω => toLittleHolder γ (D.limit ω)) Φ.P D.P :=
      (hconv.continuous_comp (g := T) T.continuous).congr (fun _ => Filter.EventuallyEq.rfl)
        (hlim.mono fun ω h => h.2)
    have hm : ∀ n, Measurable fun ω => toLittleHolder γ (Yproc n (Φ.uR n ω)) := fun n =>
      (measurable_toLittleHolder littleHolderClosed_holds hγ).comp (measurable_Yproc hΦ n)
    refine slutsky (LittleHolder γ) Φ.Ω Φ.P D.Ω D.P _ _ _ hT' (fun n => (hm n).aemeasurable)
      fun ε hε => ?_
    obtain ⟨⟨hM, hMs⟩, hR, hRs⟩ := hE γ hγ hγh
    obtain ⟨hJ, hJs⟩ := hI γ hγ hγh
    -- the error
    have hsm : ∀ (c : ℝ) (x : LittleHolder γ), ‖c • x‖ = ‖c‖ * ‖x‖ := by
      intro c x
      have a : ‖c • x.1.1‖ = ‖c‖ * ‖x.1.1‖ := norm_smul c x.1.1
      have b : ‖c • x.1.2‖ = ‖c‖ * ‖x.1.2‖ := norm_smul c x.1.2
      change max ‖c • x.1.1‖ ‖c • x.1.2‖ = ‖c‖ * max ‖x.1.1‖ ‖x.1.2‖
      rw [a, b, mul_max_of_nonneg _ _ (norm_nonneg c)]
    set N := ‖toLittleHolder γ idI‖ with hN
    have hpin : ∀ h : LittleHolder γ, ‖pinL γ h‖ ≤ (1 + N) * ‖h‖ := by
      intro h
      have e : pinL γ h = h - h.1.1 1 • toLittleHolder γ idI := rfl
      have h1 : ‖h.1.1 1‖ ≤ ‖h‖ :=
        (h.1.1.norm_coe_le_norm 1).trans (le_max_left ‖h.1.1‖ ‖h.1.2‖)
      rw [e, add_mul, one_mul, mul_comm N, hN]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      exact (le_of_eq (hsm _ _)).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    set C := 2 * (1 + N) with hC
    have hC0 : 0 ≤ C := mul_nonneg zero_le_two (add_nonneg zero_le_one (norm_nonneg _))
    have hC1 : 0 < 3 * (C + 1) := by linarith
    have hbound : ∀ n, 1 ≤ n → ∀ ω,
        ‖toLittleHolder γ (Yproc n (Φ.uR n ω))
            - T (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω))‖
          ≤ C * ‖toLittleHolder γ (iPath Φ n ω - primitive (bPath Φ n ω))‖
            + ‖toLittleHolder γ (mErr Φ n ω)‖ + ‖toLittleHolder γ (rErr Φ n ω)‖ := by
      intro n hn ω
      have hs : IsLittleHolder γ (sPath Φ n ω) := hlh γ hγ hγ1 n _
      have hb : IsLittleHolder γ (bPath Φ n ω) := hlh γ hγ hγ1 n _
      have hi : IsLittleHolder γ (iPath Φ n ω) := hlh γ hγ hγ1 n _
      have hy : IsLittleHolder γ (Yproc n (Φ.uR n ω)) := hlh γ hγ hγ1 n _
      set eJ := toLittleHolder γ (iPath Φ n ω - primitive (bPath Φ n ω)) with heJ
      set eM := toLittleHolder γ (mErr Φ n ω) with heM
      set eR := toLittleHolder γ (rErr Φ n ω) with heR
      have e : toLittleHolder γ (Yproc n (Φ.uR n ω))
          - T (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω))
          = -((2 : ℝ) • pinL γ eJ) - eM + eR := by
        refine littleHolder_ext ?_
        have r : (-((2 : ℝ) • pinL γ eJ) - eM + eR).1.1
            = -((2 : ℝ) • (pinL γ eJ).1.1) - eM.1.1 + eR.1.1 := rfl
        have l : (toLittleHolder γ (Yproc n (Φ.uR n ω))
              - T (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω))).1.1
            = (toLittleHolder γ (Yproc n (Φ.uR n ω))).1.1
              - (T (toLittleHolder γ (sPath Φ n ω), toLittleHolder γ (bPath Φ n ω))).1.1 := rfl
        rw [l, r, hT, mapT_val, pinL_val hγ hγ1, val_toLittleHolder hy, val_toLittleHolder hs,
          val_toLittleHolder hb, heJ, heM, heR, val_toLittleHolder (hJ n ω),
          val_toLittleHolder (hM n ω), val_toLittleHolder (hR n ω), ids Φ n hn ω]
        ext x
        simp only [pinEnd, ContinuousMap.coe_mk, ContinuousMap.sub_apply, ContinuousMap.add_apply,
          ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ?_ le_rfl)) le_rfl)
      rw [norm_neg]
      refine (le_of_eq (hsm _ _)).trans ?_
      rw [Real.norm_two, hC, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpin eJ) zero_le_two
    have h1 := hJs (ε / (3 * (C + 1))) (div_pos hε hC1)
    have h2 := hMs (ε / 3) (by linarith)
    have h3 := hRs (ε / 3) (by linarith)
    have hsum := (h1.add h2).add h3
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have h := (le_trans hω (hbound n hn ω))
    have c4 : C * ‖toLittleHolder γ (iPath Φ n ω - primitive (bPath Φ n ω))‖ ≤ ε / 3 := by
      refine (mul_le_mul_of_nonneg_left c1.le hC0).trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hC1 three_pos]
      nlinarith
    linarith
  refine ⟨fun D => ?_, fun γ hγ hγh D => key γ hγ hγh D⟩
  have hγ : (0 : ℝ) < 1 / 4 := by norm_num
  have hγh : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hae, hconv⟩ := key _ hγ hγh D
  have hval : Continuous fun h : LittleHolder (1 / 4) => h.1.1 :=
    continuous_fst.comp continuous_subtype_val
  refine (hconv.continuous_comp (g := fun h : LittleHolder (1 / 4) => h.1.1) hval).congr
    (fun n => Eventually.of_forall fun ω => ?_) (hae.mono fun ω h => val_toLittleHolder h)
  exact val_toLittleHolder (hlh _ hγ (by norm_num) n _)

end ArwInterface
