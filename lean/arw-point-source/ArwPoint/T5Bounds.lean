/-
Estimates for condition (T5): the terminal law on a translated cube, an event of the field on a
cube, the size of the small cubes and the number of their inputs.
-/
import ArwPoint.PiecesB
import ArwStacks.ThermoMoved
import ArwStacks.StatRelabel
import ArwStacks.GridTranslate

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped ENNReal NNReal Topology

namespace ArwPoint

variable {d : ℕ}

lemma card_shift_cube (z : Site d) (s : ℕ) :
    (ArwDensity.shift d z (cube d s)).card = s ^ d := by
  simp [ArwDensity.shift, cube]

/-- Concentration of the terminal density on a translate of the cube. -/
lemma conc_shift [NeZero d] (q ρ γ c : ℝ) (s : ℕ) (z : Site d)
    (h : (gridNet d (cube d s)).stat (iidBits fun _ => q)
        {η | γ < |(∑ x, bitReal (η x)) / (s : ℝ) ^ d - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ) ^ d))) :
    (gridNet d (ArwDensity.shift d z (cube d s))).stat (iidBits fun _ => q)
        {η | γ < |(∑ x, bitReal (η x)) / (ArwDensity.shift d z (cube d s)).card - ρ|}
      ≤ ENNReal.ofReal (Real.exp (-c * (s : ℝ) ^ d)) := by
  obtain ⟨e, _, hlaw⟩ :=
    Th.Moved_of StatRelabel_holds GridTranslate_holds d (some q) (cube d s) z
  change (gridNet d (ArwDensity.shift d z (cube d s))).stat (iidBits fun _ => q)
    = Measure.map (relabel e) ((gridNet d (cube d s)).stat (iidBits fun _ => q)) at hlaw
  rw [hlaw, Measure.map_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  refine le_trans (measure_mono fun η hη => ?_) h
  have e1 : ∑ x, bitReal (relabel e η x) = ∑ x, bitReal (η x) :=
    Equiv.sum_comp e.symm fun x => bitReal (η x)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, e1, card_shift_cube, Nat.cast_pow] at hη ⊢
  exact hη

/-- An event of the field on `Q` and of an independent variable is bounded by the largest of its
sections. No measurability of the sections is needed. -/
lemma prod_field_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (Site d → ℕ))
    [IsProbabilityMeasure μ] (ν : Measure Ω) [SFinite ν] (Q : Finset (Site d))
    (E : (Site d → ℕ) → Set Ω) (hE : ∀ h h', (∀ x ∈ Q, h x = h' x) → E h = E h')
    (b : ℝ≥0∞) (hb : ∀ h, ν (E h) ≤ b) :
    μ.prod ν {x | x.2 ∈ E x.1} ≤ b := by
  let ext (g : Q → ℕ) (y : Site d) : ℕ := if h : y ∈ Q then g ⟨y, h⟩ else 0
  let A (g : Q → ℕ) : Set (Site d → ℕ) := (fun h (x : Q) => h x) ⁻¹' {g}
  have hsub : {x : (Site d → ℕ) × Ω | x.2 ∈ E x.1} ⊆ ⋃ g, A g ×ˢ E (ext g) := by
    intro x hx
    refine Set.mem_iUnion.2 ⟨fun y => x.1 y, rfl, ?_⟩
    have e : E x.1 = E (ext fun y => x.1 y) := hE _ _ fun y hy => by simp [ext, hy]
    exact e ▸ hx
  have hm : ∀ g, MeasurableSet (A g) := fun g =>
    (Measurable.of_eval fun x : Q => measurable_pi_apply (x : Site d))
      (measurableSet_singleton g)
  have hdis : Pairwise (Function.onFun Disjoint A) := fun g g' hg =>
    Set.disjoint_left.2 fun h hh hh' => hg (hh.symm.trans hh')
  have htot : ∑' g, μ (A g) = 1 := by
    rw [← measure_iUnion hdis hm,
      show ⋃ g, A g = Set.univ from Set.eq_univ_of_forall fun h => Set.mem_iUnion.2 ⟨_, rfl⟩,
      measure_univ]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine (ENNReal.tsum_le_tsum fun g => ?_).trans
    (by rw [ENNReal.tsum_mul_right, htot, one_mul] : ∑' g, μ (A g) * b ≤ b)
  rw [Measure.prod_prod]
  exact mul_le_mul_right (hb _) _

lemma log_sq_le (C r ε : ℝ) (hC : 0 < C) (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, Real.log (C * (R : ℝ) ^ 2) ≤ ε * (R : ℝ) ^ r := by
  have h1 := (isLittleO_log_rpow_atTop hr).def (show (0 : ℝ) < ε / 4 by positivity)
  have h2 := (tendsto_rpow_atTop hr).eventually_ge_atTop (2 * |Real.log C| / ε)
  refine (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (p := fun x : ℝ => Real.log (C * x ^ 2) ≤ ε * x ^ r) ?_
  filter_upwards [h1, h2, eventually_gt_atTop (0 : ℝ)] with x hx hx2 hx0
  have hxr : 0 ≤ x ^ r := (Real.rpow_pos_of_pos hx0 r).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hxr] at hx
  rw [div_le_iff₀ hε] at hx2
  rw [Real.log_mul hC.ne' (pow_ne_zero 2 hx0.ne'), Real.log_pow]
  push_cast
  linarith [le_abs_self (Real.log x), le_abs_self (Real.log C)]

lemma expSmall_of_eventually {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ R : ℕ in atTop, P (E R) ≤ ENNReal.ofReal (Real.exp (-c * R))) : ExpSmall P E := by
  obtain ⟨R0, h0⟩ := eventually_atTop.1 h
  refine ⟨c, hc, Real.exp (c * R0), fun R _ => ?_⟩
  rw [← Real.exp_add]
  rcases le_or_gt R0 R with hR | hR
  · refine (h0 R hR).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith [show (0 : ℝ) ≤ c * R0 by positivity]
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    have : (R : ℝ) ≤ R0 := by exact_mod_cast hR.le
    nlinarith

/-- The sizes of the side `s = ⌊(α R) ^ (1 / d)⌋` for large `R`. -/
lemma side_bounds (hd : 2 ≤ d) {α R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) {s : ℕ} (hs1 : 1 ≤ s)
    (hs : s = ⌊(α * R) ^ (d : ℝ)⁻¹⌋₊) :
    (s : ℝ) ^ d ≤ α * R ∧ α * R ≤ 2 ^ d * (s : ℝ) ^ d ∧ (s : ℝ) ^ 2 ≤ α * R ∧
      (α * R) ^ (d : ℝ)⁻¹ ≤ 2 * s := by
  have hd0 : d ≠ 0 := by omega
  have hαR : 0 ≤ α * R := by positivity
  have hroot : ((α * R) ^ (d : ℝ)⁻¹) ^ d = α * R := Real.rpow_inv_natCast_pow hαR hd0
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsle : (s : ℝ) ≤ (α * R) ^ (d : ℝ)⁻¹ := hs ▸ Nat.floor_le (Real.rpow_nonneg hαR _)
  have hslt : (α * R) ^ (d : ℝ)⁻¹ ≤ 2 * s := by
    have := Nat.lt_floor_add_one ((α * R) ^ (d : ℝ)⁻¹)
    rw [← hs] at this
    linarith
  have hsd : (s : ℝ) ^ d ≤ α * R :=
    (pow_le_pow_left₀ (Nat.cast_nonneg s) hsle d).trans_eq hroot
  refine ⟨hsd, ?_, (pow_le_pow_right₀ hs1' hd).trans hsd, hslt⟩
  rw [← mul_pow]
  exact hroot.symm.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg hαR _) hslt d)

/-- The number of jumps `b R²` is large enough for `high`, and the error term of `high` is
exponentially small in `R`. -/
lemma jumps_bounds {α b c C4 R s k : ℝ} {d : ℕ} (hα : 0 < α) (hb : 0 < b) (hc : 0 < c)
    (hR : 1 ≤ R) (hs1 : 1 ≤ s) (hsd : s ^ d ≤ α * R) (hs2 : s ^ 2 ≤ α * R)
    (hR4 : (|C4| * α * (1 + 2 * √α) / b) ^ 2 ≤ R) (hbk : b * R ^ 2 ≤ k) :
    C4 * (s ^ 2 + Real.log (2 * s) * s ^ d) ≤ k ∧
      c * b / (2 * √α) * R ≤ c * k / Real.log (2 * s) := by
  have hR0 : 0 < R := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hsR : √R * √R = R := Real.mul_self_sqrt hR0.le
  have hsqR : 1 ≤ √R := Real.one_le_sqrt.2 hR
  have hαR : 0 ≤ α * R := by positivity
  have hssq : s ≤ √α * √R := by
    rw [← Real.sqrt_mul hα.le]
    exact Real.le_sqrt_of_sq_le hs2
  have hlog0 : 0 < Real.log (2 * s) := Real.log_pos (by linarith)
  have hlog : Real.log (2 * s) ≤ 2 * (√α * √R) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * s by linarith)
    linarith
  constructor
  · have h1 : |C4| * α * (1 + 2 * √α) / b ≤ √R := Real.le_sqrt_of_sq_le hR4
    rw [div_le_iff₀ hb] at h1
    have h2 : s ^ 2 + Real.log (2 * s) * s ^ d ≤ α * (1 + 2 * √α) * (R * √R) := by
      have h3 : Real.log (2 * s) * s ^ d ≤ 2 * (√α * √R) * (α * R) :=
        mul_le_mul hlog hsd (pow_nonneg hs0 d) (by positivity)
      have h4 : α * R ≤ α * R * √R := le_mul_of_one_le_right hαR hsqR
      have e : α * (1 + 2 * √α) * (R * √R) = α * R * √R + 2 * (√α * √R) * (α * R) := by ring
      rw [e]
      exact add_le_add (hs2.trans h4) h3
    have h0 : 0 ≤ s ^ 2 + Real.log (2 * s) * s ^ d :=
      add_nonneg (sq_nonneg s) (mul_nonneg hlog0.le (pow_nonneg hs0 d))
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self C4) h0) ?_
    refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (le_trans ?_ hbk)
    have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ R * √R by positivity)
    have h6 : √R * b * (R * √R) = b * R ^ 2 := by linear_combination (b * R) * hsR
    have e : |C4| * (α * (1 + 2 * √α) * (R * √R)) = |C4| * α * (1 + 2 * √α) * (R * √R) := by
      ring
    rw [e, ← h6]
    exact h5
  · rw [le_div_iff₀ hlog0]
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
    have e : c * b / (2 * √α) * R * (2 * (√α * √R)) = c * (b * (R * √R)) := by
      have : √α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ hb.le) hbk) hc.le
    have : √R ≤ R := by
      have := le_mul_of_one_le_right (Real.sqrt_nonneg R) hsqR
      rwa [hsR] at this
    rw [sq]
    exact mul_le_mul_of_nonneg_left this hR0.le

lemma pow_le_exp {x y L : ℝ} {n : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : (n : ℝ) * Real.log y ≤ L) : x ^ n ≤ Real.exp L := by
  refine (pow_le_pow_left₀ hx.le hxy n).trans ?_
  rw [← Real.exp_log (hx.trans_le hxy), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 h

/-- The number of values of the inputs of one cube. -/
lemma count_inputs {d s K : ℕ} (hd : 2 ≤ d) {α M R κ ε : ℝ} (hα : 0 < α)
    (hR : 1 ≤ R) (hκ : 0 < κ) (hε : ε = κ / 8 * α ^ (d : ℝ)⁻¹ / (4 * d * α)) (hs1 : 1 ≤ s)
    (hsd : (s : ℝ) ^ d ≤ α * R) (hslt : (α * R) ^ (d : ℝ)⁻¹ ≤ 2 * s)
    (hK : (K : ℝ) ≤ M * R ^ 2)
    (hls : Real.log ((α + 1) * R ^ 2) ≤ κ / 8 / (2 * d) * R)
    (hlK : Real.log ((2 * d * M + 3) * R ^ 2) ≤ ε * R ^ (d : ℝ)⁻¹) :
    (((s + 1) ^ (2 * d) * (2 * d * K + 3) ^ (2 * d * s ^ (d - 1)) : ℕ) : ℝ)
      ≤ Real.exp (κ / 8 * R) * Real.exp (κ / 8 * R) := by
  have hR0 : 0 < R := by linarith
  have hd1 : (0 : ℝ) < d := by
    have : 0 < d := by omega
    exact_mod_cast this
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have hε0 : 0 < ε := by
    have := Real.rpow_pos_of_pos hα (d : ℝ)⁻¹
    rw [hε]
    positivity
  have hcs : ((s : ℝ) + 1) ^ (2 * d) ≤ Real.exp (κ / 8 * R) := by
    refine pow_le_exp (y := (α + 1) * R ^ 2) (by positivity) ?_ ?_
    · have h1 : (s : ℝ) ≤ α * R := (le_self_pow₀ hs1' (by omega : d ≠ 0)).trans hsd
      have h2 := mul_le_mul_of_nonneg_left hR2 (show 0 ≤ α + 1 by positivity)
      linarith
    · have := mul_le_mul_of_nonneg_left hls (show (0 : ℝ) ≤ 2 * d by positivity)
      push_cast
      refine this.trans (le_of_eq ?_)
      field_simp
  have hcK : (2 * d * (K : ℝ) + 3) ^ (2 * d * s ^ (d - 1)) ≤ Real.exp (κ / 8 * R) := by
    refine pow_le_exp (y := (2 * d * M + 3) * R ^ 2) (by positivity) ?_ ?_
    · have h2 := mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ 2 * d by positivity)
      have h3 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
      have e : (2 * d * M + 3) * R ^ 2 = 2 * d * (M * R ^ 2) + 3 * R ^ 2 := by ring
      rw [e]
      exact add_le_add h2 (by linarith)
    · have hαr : α ^ (d : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
      have hRr : R ^ (d : ℝ)⁻¹ ≤ 2 * s / α ^ (d : ℝ)⁻¹ := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hα _), mul_comm, ← Real.mul_rpow hα.le hR0.le]
        exact hslt
      have h1 := hlK.trans (mul_le_mul_of_nonneg_left hRr hε0.le)
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ 2 * d * (s : ℝ) ^ (d - 1) by positivity)
      push_cast
      refine h2.trans ?_
      have e : 2 * d * (s : ℝ) ^ (d - 1) * (ε * (2 * s / α ^ (d : ℝ)⁻¹))
          = κ / 8 * ((s : ℝ) ^ d / α) := by
        have hpow : (s : ℝ) ^ d = (s : ℝ) ^ (d - 1) * s := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
        rw [hε, hpow]
        field_simp
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hα, mul_comm]
      exact hsd
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  push_cast
  exact mul_le_mul hcs hcK (by positivity) (Real.exp_pos _).le

end ArwPoint
