/-
Survival in the truncated tree above `r_h`.

The projected equation at `z = 0` gives the survival probability `q_t = v V_t + o(v)` with
`s u v = (γ - 1) (1 + o(1))`, and `(γ - 1) / ε → 1`. The model visits infinitely many vertices
exactly when the tree of states is infinite.
-/
import HighDimSeeded.Proofs.BranchLaplace
import HighDimSeeded.UpperPieces

set_option autoImplicit false

open Filter Matrix MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped Topology ENNReal

namespace ArwHighDim.Seeded

open BranchLaplace

/-- A tree of states is infinite exactly when no generation is empty. -/
private lemma BranchSurvival_size {m : ℕ} (t : State m) (ξ : ℕ → State m → Off (State m)) :
    (∀ n, 0 < genSum t ξ (fun _ => 1) n) ↔ size (gwType t ξ) = ⊤ := by
  have hcard : ∀ n, ∃ c : ℕ, genSum t ξ (fun _ => 1) n = c := by
    intro n
    refine ⟨∑ k ∈ genSet n, if (gwType t ξ k).isSome = true then 1 else 0, ?_⟩
    unfold genSum
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases gwType t ξ k <;> simp
  constructor
  · intro hpos
    have h1 : ∀ n, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (genSum t ξ (fun _ => 1) n) := by
      intro n
      obtain ⟨c, hc⟩ := hcard n
      have h2 := hpos n
      rw [hc] at h2 ⊢
      have h3 : 0 < c := by exact_mod_cast h2
      rw [ENNReal.ofReal_natCast]
      exact_mod_cast h3
    rw [← tsum_genSum, eq_top_iff]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.le.trans
      (ENNReal.tsum_le_tsum h1)
  · intro htop n
    by_contra hn
    have hzero : genSum t ξ (fun _ => 1) n = 0 := by
      obtain ⟨c, hc⟩ := hcard n
      rw [hc] at hn ⊢
      have : c = 0 := by
        by_contra h0
        exact hn (by exact_mod_cast Nat.pos_of_ne_zero h0)
      simp [this]
    have hgen : ∀ k ∈ genSet n, gwType t ξ k = none := by
      intro k hk
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
        cases gwType t ξ j <;> simp).1 hzero k hk
      cases e : gwType t ξ k with
      | none => rfl
      | some a => simp [e] at h0
    have hnone : ∀ k, 2 ^ n - 1 ≤ k → gwType t ξ k = none := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        by_cases hk' : k < 2 ^ (n + 1) - 1
        · exact hgen k (Finset.mem_Ico.2 ⟨hk, hk'⟩)
        have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
        have h3 : 0 < 2 ^ n := Nat.two_pow_pos n
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hp : parent (j + 1) < j + 1 := by unfold parent; omega
        have hp' : 2 ^ n - 1 ≤ parent (j + 1) := by unfold parent; omega
        rw [gwType, ih _ hp hp']
        rfl
    have hfin : size (gwType t ξ) ≠ ⊤ := by
      unfold size
      rw [tsum_eq_sum (s := Finset.range (2 ^ n - 1)) fun k hk => by
        rw [hnone k (by simpa using hk)]
        simp]
      exact ENNReal.sum_ne_top.2 fun k _ => by split <;> simp
    exact hfin htop

theorem BranchSurvivalStmt_holds : BranchSurvivalStmt := by
  classical
  intro hProj hP hRh hST hR lam hlam h hh ε hε0 hεpos
  have hh1 : 1 ≤ h := by omega
  set s := sOf lam with hs
  set u := uOf lam with hu
  have hs0 : 0 < s := by rw [hs]; unfold sOf; positivity
  have hs1 : s < 1 := by
    rw [hs]
    unfold sOf
    rw [div_lt_one (by positivity)]
    linarith
  have hus : u + s = 1 := by rw [hu, hs]; unfold uOf; ring
  have hu0 : 0 < u := by linarith
  have hsu : 0 < s * u := mul_pos hs0 hu0
  obtain ⟨hrhs, -, hrhd⟩ := hRh lam hlam h hh
  obtain ⟨ρ, d₀, hρ, γ, V, hdata, -, hconv⟩ := hP lam hlam h hh
  set r : ℕ → ℝ := fun d => rh d lam h + ε d with hr
  have hrs : Tendsto r atTop (𝓝 s) := by
    have := hrhs.add hε0
    rwa [add_zero] at this
  have hnear : ∀ᶠ d in atTop, PerronData lam h d (r d) (γ d (r d)) (V d (r d)) := by
    filter_upwards [Metric.tendsto_nhds.1 hrs ρ hρ, eventually_ge_atTop d₀] with d h2 h3
    rw [Real.dist_eq] at h2
    exact hdata d h3 _ h2.le
  set g : ℕ → ℝ := fun d => γ d (r d) with hg
  set U : ℕ → State h → ℝ := fun d => V d (r d) with hU
  have hUW : ∀ t, Tendsto (fun d => U d t) atTop (𝓝 (stateWidth t)) := (hconv r hrs).2
  have hgε : Tendsto (fun d => (g d - 1) / ε d) atTop (𝓝 1) := by
    refine hrhd ε g U hε0 ?_
    filter_upwards [hεpos, hnear] with d h1 h2
    exact ⟨h1.ne', h2⟩
  -- the projected equation at `z = 0`
  have hPr := hProj lam hlam h hh r g U (fun _ => 0) hrs tendsto_const_nhds (fun _ => le_rfl)
    hnear hUW
  have hmt : ∀ t : State h, Measurable fun ξ : ℕ → State h → Off (State h) => gwType t ξ :=
    fun t => Measurable.of_eval fun k => measurable_gwType t k
  have hSm : MeasurableSet {x : ℕ → Option (State h) | size x = ⊤} :=
    measurable_size (measurableSet_singleton _)
  have hset : ∀ t : State h,
      {ξ : ℕ → State h → Off (State h) | ∀ n, 0 < genSum t ξ (fun _ => 1) n}
        = (fun ξ => gwType t ξ) ⁻¹' {x | size x = ⊤} :=
    fun t => Set.ext fun ξ => BranchSurvival_size t ξ
  set q : ℕ → State h → ℝ := fun d t => (gwLaw (offAt lam h (r d) 1 (tauOf d))).real
    {ξ | ∀ n, 0 < genSum t ξ (fun _ => 1) n} with hq
  have hqint : ∀ d t, ∫ ξ, 1 - expNeg 0 (∑' n : ℕ, ENNReal.ofReal (genSum t ξ (fun _ => 1) n))
      ∂gwLaw (offAt lam h (r d) 1 (tauOf d)) = q d t := by
    intro d t
    simp only [hq, hset]
    rw [← integral_indicator_one ((hmt t) hSm)]
    congr 1
    funext ξ
    rw [tsum_genSum]
    by_cases htop : size (gwType t ξ) = ⊤
    · rw [Set.indicator_of_mem (by exact htop)]
      simp [expNeg, htop]
    · rw [Set.indicator_of_notMem (by exact htop)]
      simp [expNeg, htop]
  simp only [hqint] at hPr
  obtain ⟨-, v, -, -, hqv, hveq, hvpos⟩ := hPr
  have hg1 : ∀ᶠ d in atTop, 1 < g d := by
    filter_upwards [hgε.eventually_const_lt one_half_lt_one, hεpos] with d h1 h2
    have := (lt_div_iff₀ h2).1 h1
    linarith
  have hv : ∀ᶠ d in atTop, 0 < v d := by
    filter_upwards [hvpos, hg1] with d h1 h2
    exact h1 trivial h2
  have hratio : Tendsto (fun d => (g d - 1) / v d) atTop (𝓝 (s * u)) := by
    refine Metric.tendsto_nhds.2 fun e he => ?_
    filter_upwards [hveq (e / 2) (half_pos he), hv] with d h1 h2
    have h3 : s * u * v d ^ 2 - 0 - (g d - 1) * v d
        = (s * u - (g d - 1) / v d) * v d ^ 2 := by
      field_simp
      ring
    rw [h3, zero_add, abs_mul, abs_of_pos (pow_pos h2 2)] at h1
    have h4 := le_of_mul_le_mul_right h1 (pow_pos h2 2)
    rw [Real.dist_eq, abs_sub_comm]
    linarith
  have hvε : Tendsto (fun d => v d / ε d) atTop (𝓝 (s * u)⁻¹) := by
    have h1 := (hratio.inv₀ hsu.ne').mul hgε
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hg1, hεpos] with d h2 h3
    have h4 : g d - 1 ≠ 0 := by linarith
    rw [inv_div]
    field_simp
  have hqε : ∀ t, Tendsto (fun d => q d t / ε d) atTop (𝓝 (stateWidth t / (s * u))) := by
    intro t
    have h1 : Tendsto (fun d => q d t / ε d - v d / ε d * U d t) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun e he => ?_
      set B : ℝ := (s * u)⁻¹ + 1 with hB
      have hB0 : 0 < B := by positivity
      set η : ℝ := e / (2 * B) with hη
      have hη0 : 0 < η := by positivity
      filter_upwards [hqv η hη0, hvε.eventually_lt_const (lt_add_one _), hv, hεpos]
        with d h2 h3 h4 h5
      have h6 := h2 t
      rw [mul_zero, add_zero] at h6
      have h7 : q d t / ε d - v d / ε d * U d t = (q d t - v d * U d t) / ε d := by
        field_simp
      have h8 : η * v d / ε d = η * (v d / ε d) := by ring
      have h9 : η * (v d / ε d) ≤ η * B := mul_le_mul_of_nonneg_left h3.le hη0.le
      have h10 : η * B = e / 2 := by rw [hη]; field_simp
      rw [Real.dist_eq, sub_zero, h7, abs_div, abs_of_pos h5]
      refine (div_le_div_of_nonneg_right h6 h5.le).trans_lt ?_
      rw [h8]
      linarith
    have h2 := h1.add (hvε.mul (hUW t))
    rw [zero_add] at h2
    have h3 : (s * u)⁻¹ * stateWidth t = stateWidth t / (s * u) := by
      rw [div_eq_inv_mul]
    rw [h3] at h2
    exact h2.congr fun d => by ring
  refine ⟨?_, hqε⟩
  -- the initial law
  set ν : ℕ → State h → ℝ := fun d => initAt lam h true (r d) 1 (tauOf d) with hν
  have hνlim : ∀ t, Tendsto (fun d => ν d t) atTop (𝓝 (initAt lam h true s 1 0 t)) :=
    tendsto_initAt h hrs
  have hνW : ∑ t, initAt lam h true s 1 0 t * stateWidth t = u := by
    obtain ⟨-, -, -, h4, -⟩ := hR lam hlam h hh1 s 1
    rw [← hu, hus, mul_one, one_pow, mul_one, one_mul] at h4
    exact h4
  have hrI : ∀ᶠ d in atTop, r d ∈ Set.Icc (0 : ℝ) 1 :=
    hrs.eventually (Icc_mem_nhds hs0 hs1)
  -- the tree of the model
  have hE : ∀ᶠ d in atTop, (marksLaw d lam (r d) 1).real {ω | jumpTotal true h ω = ⊤}
      = ∑ t, ν d t * q d t := by
    filter_upwards [hrI, eventually_ge_atTop (2 ^ (h + 1))] with d hrd hd
    obtain ⟨hoff, -, hmap⟩ := hST lam hlam h hh1 d hd (r d) hrd 1 ⟨zero_le_one, le_rfl⟩ true
    set μ := marksLaw d lam (r d) 1 with hμ
    set off := offAt lam h (r d) 1 (tauOf d) with hoffd
    have : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
    have := isProbabilityMeasure_gwLaw hoff
    set Φ : Marks d → ℕ → Option (State h) := fun ω k => vstate true h ω k with hΦ
    have hνnn : ∀ t, 0 ≤ ν d t := fun t => initAt_seed_nonneg hlam hd hrd true t
    have hΦm : AEMeasurable Φ μ :=
      (Measurable.of_eval fun k => measurable_vstate true h d k).aemeasurable
    have hsize : ∀ᵐ ω ∂μ, size (Φ ω) = 1 + jumpTotal true h ω :=
      ae_size_vstate d lam (r d) h hh1 hd
    have hae : {ω | jumpTotal true h ω = ⊤} =ᵐ[μ] Φ ⁻¹' {x | size x = ⊤} := by
      filter_upwards [hsize] with ω hω
      refine propext ?_
      show jumpTotal true h ω = ⊤ ↔ size (Φ ω) = ⊤
      rw [hω, ENNReal.add_eq_top]
      simp
    have hlaw : μ {ω | jumpTotal true h ω = ⊤}
        = ∑ t, ENNReal.ofReal (ν d t) * (gwLaw off) ((fun ξ => gwType t ξ) ⁻¹' {x | size x = ⊤}) := by
      rw [measure_congr hae, ← Measure.map_apply_of_aemeasurable hΦm hSm, hmap,
        Measure.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Measure.smul_apply, Measure.map_apply (hmt t) hSm, smul_eq_mul]
    unfold Measure.real
    rw [hlaw, ENNReal.toReal_sum fun t _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hνnn t)]
    simp only [hq, hset]
    rfl
  have hlim : Tendsto (fun d => ∑ t, ν d t * (q d t / ε d)) atTop
      (𝓝 (∑ t, initAt lam h true s 1 0 t * (stateWidth t / (s * u)))) :=
    tendsto_finsetSum _ fun t _ => (hνlim t).mul (hqε t)
  have hval : ∑ t, initAt lam h true s 1 0 t * (stateWidth t / (s * u)) = 1 / s := by
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, hνW]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hE] with d hd
  rw [hd, Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ => by ring

end ArwHighDim.Seeded
