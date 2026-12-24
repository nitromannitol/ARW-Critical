/-
The singular equation for the limit of the rescaled odometers of the stabilizations in boxes: sum by
parts at finite scale, write the sums as integrals of step functions, pass to the limit, and control
the source by the bounds of the Green function.
-/
import ArwPoint.KilledEqSum

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks InnerProductSpace
open scoped ENNReal Topology

namespace ArwPoint

open KilledEqAux

variable {d : ℕ}

private lemma support_inner [NeZero d] (K : ℕ) (hK : 1 ≤ K) (φ : E d → ℝ) (hφ : IsTest K φ) :
    ∀ᶠ R : ℕ in atTop, 2 ≤ K * R ∧ ∀ y ∉ nbox (0 : Site d) (K * R - 2), φ (scaled R y) = 0 := by
  have h2K : ∀ R : ℕ, 2 ≤ R → 2 ≤ K * R := fun R hR => hR.trans (Nat.le_mul_of_pos_left R hK)
  rcases (tsupport φ).eq_empty_or_nonempty with h | h
  · filter_upwards [eventually_ge_atTop 2] with R hR
    refine ⟨h2K R hR, fun y _ => image_eq_zero_of_notMem_tsupport ?_⟩
    rw [h]
    exact Set.notMem_empty _
  obtain ⟨x1, hx1, hmax⟩ := hφ.2.1.exists_isMaxOn h (f := fun x : E d => ‖WithLp.ofLp x‖)
    (PiLp.continuous_ofLp 2 _).norm.continuousOn
  have hlt : ‖WithLp.ofLp x1‖ < K := by
    refine (pi_norm_lt_iff (by exact_mod_cast hK)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact hφ.2.2 hx1 i
  have hev : ∀ᶠ R : ℕ in atTop, 2 ≤ ((K : ℝ) - ‖WithLp.ofLp x1‖) * R :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hlt)).eventually_ge_atTop 2
  filter_upwards [hev, eventually_ge_atTop 2] with R h2 hR
  refine ⟨h2K R hR, fun y hy => by_contra fun hne => hy ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hle : ‖WithLp.ofLp (scaled R y)‖ ≤ ‖WithLp.ofLp x1‖ :=
    hmax (subset_tsupport φ (Function.mem_support.2 hne))
  rw [mem_nbox_zero]
  intro i
  have hi : ‖(y i : ℝ) / R‖ ≤ ‖WithLp.ofLp x1‖ :=
    (norm_le_pi_norm (WithLp.ofLp (scaled R y)) i).trans hle
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at hi
  have h1 : |(y i : ℝ)| ≤ ((K * R - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (h2K R hR)]
    push_cast
    linarith
  have h3 : |y i| ≤ ((K * R - 2 : ℕ) : ℤ) := by exact_mod_cast h1
  exact abs_le.1 h3

private lemma lap_props (φ : E d → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ) :
    Continuous (Laplacian.laplacian φ) ∧ HasCompactSupport (Laplacian.laplacian φ) := by
  have hsub : tsupport (Laplacian.laplacian φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => by_contra fun h => hx ?_) (isClosed_tsupport _)
    rw [notMem_tsupport_iff_eventuallyEq] at h
    rw [(laplacian_congr_nhds h).self_of_nhds, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  refine ⟨?_, h2.of_isClosed_subset (isClosed_tsupport _) hsub⟩
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have hc : Continuous (iteratedFDeriv ℝ 2 φ) :=
    h1.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  exact continuous_finsetSum _ fun i _ => (continuous_eval_const _).comp hc

/-! ### The equation -/

theorem KilledEq_holds : KilledEq := by
  intro hip hbp _ htay hgreen htup d _ hd lam hlam K hK ρ hρ _ R n ins U ηb hR hR1 hn1 hn2 hbd D hD
    hdense hstep hlim hfin
  obtain ⟨hUc, _, _, hloc, _, _, hηt, hae⟩ := hlim
  have hR0 : ∀ k, (0 : ℝ) < R k := fun k => by exact_mod_cast hR1 k
  have hRr : Tendsto (fun k => (R k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  set u : ℕ → Site d → ℝ := fun k x => (odoK lam (K * R k) (n k) (ins k) x : ℝ) with hu
  set w : ℕ → Site d → ℝ := fun k x =>
    2 * (n k : ℝ) * greenAt d (nbox (0 : Site d) (K * R k)) 0 x + (R k : ℝ) ^ 2 with hw
  have huv : ∀ k, ∀ x ∉ nbox (0 : Site d) (K * R k), u k x = 0 := by
    intro k x hx
    have hcap : ∀ y ∈ nbox (0 : Site d) (K * R k + 1),
        (odoK lam (K * R k) (n k) (ins k) y : ℝ)
          ≤ (∑ z ∈ nbox (0 : Site d) (K * R k + 1),
              (odoK lam (K * R k) (n k) (ins k) z : ℝ)) * ((1 : ℕ) : ℝ) ^ 2 := by
      intro y hy
      rw [Nat.cast_one, one_pow, mul_one]
      exact Finset.single_le_sum (f := fun z => (odoK lam (K * R k) (n k) (ins k) z : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hy
    have ht := htup d (by omega) lam hlam _ (nbox_isCube (K * R k)) _ _ (hfin k) (K * R k) 1 _ hcap
    have h0 : odoK lam (K * R k) (n k) (ins k) x = 0 := ht.vanish x (by simpa using hx)
    simp only [hu, h0, Nat.cast_zero]
  have huw : ∀ᶠ k in atTop, ∀ x ∈ nbox (0 : Site d) (K * R k), u k x ≤ w k x := by
    filter_upwards [hbd] with k hk x hx
    have h1 : odoK lam (K * R k) (n k) (ins k) x ≤ ⌊w k x⌋₊ := ENat.toNat_le_of_le_natCast (hk x hx)
    have h2 : 0 ≤ w k x := add_nonneg
      (mul_nonneg (by positivity) (by rw [nbox_eq_box]; exact greenAt_nonneg_box ArwStacks.GreenBasic_holds hd _ _ _)) (sq_nonneg _)
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le h2)
  obtain ⟨⟨C1, hC1⟩, hg2, hg3⟩ := hgreen d hd K hK
  have hlimU : ∀ x : E d, x ≠ 0 →
      Tendsto (fun k => u k (cell (R k) x) / (R k : ℝ) ^ 2) atTop (𝓝 (U x)) := by
    intro x hx
    have hz := tendsto_cell R hR hR1 x
    have hz' : Tendsto (fun k => scaled (R k) (cell (R k) x)) atTop (𝓝[{0}ᶜ] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually_ne hx⟩
    have h := tendsto_comp_of_locally_uniform_limit_within (hUc x hx) hz'
      fun s hs => hloc s hs x hx
    refine h.congr fun k => ?_
    exact congrArg (fun t => t / (R k : ℝ) ^ 2) ((hip d (u k) (R k) (hR1 k)).2.1 _)
  obtain ⟨hUint, hsum⟩ := sum_limit K R hR hR1 u w U (fun _ _ => Nat.cast_nonneg _) huv huw C1
    (fun k => hC1 (R k) (n k) (hR1 k) (hn2 k))
    (fun b hb => by
      obtain ⟨C, hC⟩ := hg2 b hb
      exact ⟨C, fun k => hC (R k) (n k) (hR1 k) (hn2 k)⟩)
    (fun ε hε => by
      obtain ⟨b, hb, h⟩ := hg3 ε hε
      exact ⟨b, hb, (hR.eventually h).mono fun k hk => hk (n k) (hn2 k)⟩)
    hlimU
  refine ⟨hUint.integrableOn, ?_⟩
  set χ : E d → ℝ := fun x => if 0 < U x then ρ else 0 with hχ
  have hD_eq : ∀ φ ∈ D, -(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x
      = φ 0 - ∫ x, χ x * φ x := by
    intro φ hφD
    have hφ := hD φ hφD
    obtain ⟨hLc, hLs⟩ := lap_props φ hφ.1 hφ.2.1
    set A : ℕ → ℝ := fun k => (∑ x ∈ nbox (0 : Site d) (K * R k),
      u k x * lapR (fun y => φ (scaled (R k) y)) x) / (R k : ℝ) ^ d with hA
    have hAlim : Tendsto A atTop
        (𝓝 (-(1 / (2 * d)) * ∫ x, U x * Laplacian.laplacian φ x)) := by
      obtain ⟨CT, hT⟩ := htay d (by omega) φ hφ.1 hφ.2.1
      have hmain := (hsum _ hLc hLs).const_mul (-(1 / (2 * (d : ℝ))))
      have herr : Tendsto (fun k => A k - -(1 / (2 * (d : ℝ))) *
          ((∑ y ∈ nbox (0 : Site d) (K * R k),
            u k y * Laplacian.laplacian φ (scaled (R k) y)) / (R k : ℝ) ^ (d + 2)))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun k => CT * C1 * (R k : ℝ)⁻¹) atTop (𝓝 (CT * C1 * 0)) :=
          hRr.inv_tendsto_atTop.const_mul _
        rw [mul_zero] at h0
        refine squeeze_zero_norm' (huw.mono fun k hk => ?_) h0
        have hCT : 0 ≤ CT / (R k : ℝ) ^ 3 := (abs_nonneg _).trans (hT (R k) (hR1 k) 0)
        have hCT0 : 0 ≤ CT := by
          have h := mul_nonneg hCT (pow_nonneg (hR0 k).le 3)
          rwa [div_mul_cancel₀ _ (pow_ne_zero 3 (hR0 k).ne')] at h
        have hid : A k - -(1 / (2 * (d : ℝ))) * ((∑ y ∈ nbox (0 : Site d) (K * R k),
              u k y * Laplacian.laplacian φ (scaled (R k) y)) / (R k : ℝ) ^ (d + 2))
            = (∑ y ∈ nbox (0 : Site d) (K * R k), u k y * (lapR (fun z => φ (scaled (R k) z)) y
                + Laplacian.laplacian φ (scaled (R k) y) / (2 * d * (R k : ℝ) ^ 2)))
              / (R k : ℝ) ^ d := by
          have h : ∑ y ∈ nbox (0 : Site d) (K * R k), u k y *
                (Laplacian.laplacian φ (scaled (R k) y) / (2 * d * (R k : ℝ) ^ 2))
              = (∑ y ∈ nbox (0 : Site d) (K * R k),
                  u k y * Laplacian.laplacian φ (scaled (R k) y)) / (2 * d * (R k : ℝ) ^ 2) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun y _ => by ring
          simp only [hA, mul_add, Finset.sum_add_distrib, h]
          rw [pow_add]
          ring
        have hS : ∑ y ∈ nbox (0 : Site d) (K * R k), u k y ≤ C1 * (R k : ℝ) ^ (d + 2) :=
          (Finset.sum_le_sum hk).trans (hC1 (R k) (n k) (hR1 k) (hn2 k))
        rw [hid, norm_div, Real.norm_of_nonneg (pow_nonneg (hR0 k).le d),
          div_le_iff₀ (pow_pos (hR0 k) d)]
        calc _ ≤ ∑ y ∈ nbox (0 : Site d) (K * R k), u k y * (CT / (R k : ℝ) ^ 3) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
              rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ u k y from Nat.cast_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hT (R k) (hR1 k) y) (Nat.cast_nonneg _)
          _ ≤ C1 * (R k : ℝ) ^ (d + 2) * (CT / (R k : ℝ) ^ 3) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right hS hCT
          _ = CT * C1 * (R k : ℝ)⁻¹ * (R k : ℝ) ^ d := by
              have := (hR0 k).ne'
              rw [pow_add]
              field_simp
      have h := herr.add hmain
      rw [zero_add] at h
      exact h.congr fun k => by ring
    have hsrc : Tendsto (fun k => (n k : ℝ) / (R k : ℝ) ^ d) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k => (1 + (R k : ℝ)⁻¹) ^ d) atTop (𝓝 ((1 + 0) ^ d)) :=
        (tendsto_const_nhds.add hRr.inv_tendsto_atTop).pow d
      rw [add_zero, one_pow] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => ?_)
        fun k => ?_
      · rw [le_div_iff₀ (pow_pos (hR0 k) d), one_mul]
        exact_mod_cast hn1 k
      · have h : (1 + (R k : ℝ)⁻¹) ^ d = ((R k : ℝ) + 1) ^ d / (R k : ℝ) ^ d := by
          have := (hR0 k).ne'
          rw [← div_pow]
          congr 1
          field_simp
        show (n k : ℝ) / (R k : ℝ) ^ d ≤ (1 + (R k : ℝ)⁻¹) ^ d
        rw [h]
        gcongr
        exact_mod_cast (hn2 k).le
    have hst : Tendsto (fun k => stepSum ((arwModel d lam).arrow (ins k)) (K * R k) (R k)
        (odoK lam (K * R k) (n k) (ins k)) φ) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hstep φ hφD (ε / 2) (half_pos hε)] with k hk
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt hk (half_lt_self hε)
    have hB := ((hsrc.mul_const (φ 0)).sub (hηt φ hφ.1.continuous hφ.2.1 hφ.2.2)).add hst
    have heq : ∀ᶠ k in atTop, (n k : ℝ) / (R k : ℝ) ^ d * φ 0
          - (∑ y ∈ nbox (0 : Site d) (K * R k),
              (if (arwModel d lam).occ (nbox (0 : Site d) (K * R k)) (Pi.single 0 (n k)) (ins k) y
                then (1 : ℝ) else 0) * φ (scaled (R k) y)) / (R k : ℝ) ^ d
          + stepSum ((arwModel d lam).arrow (ins k)) (K * R k) (R k)
              (odoK lam (K * R k) (n k) (ins k)) φ = A k := by
      filter_upwards [hR.eventually (support_inner K hK φ hφ)] with k hk
      have h := (discrete_eq hbp htup hd lam hlam (K * R k) (R k) (n k) hk.1 (hR1 k) (ins k)
        (hfin k) φ hk.2).2
      have h0 : scaled (R k) (0 : Site d) = 0 := by
        ext i
        simp [scaled]
      rw [h0] at h
      simp only [hA, hu]
      rw [h]
      simp only [occK]
      have := (hR0 k).ne'
      field_simp
    have h := tendsto_nhds_unique hAlim (hB.congr' heq)
    rw [h, one_mul, add_zero]
    congr 1
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    by_cases hxc : x ∈ openCube d K
    · show ηb x * φ x = χ x * φ x
      rw [hx hxc]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxc (hφ.2.2 h)
      show ηb x * φ x = χ x * φ x
      rw [h0, mul_zero, mul_zero]
  intro φ hφ
  obtain ⟨K0, hK0c, _, happ⟩ := hdense φ hφ
  have hχm : AEStronglyMeasurable χ volume :=
    ((Measurable.ite (p := fun t : ℝ => 0 < t) measurableSet_Ioi measurable_const
      measurable_const : Measurable fun t : ℝ => if 0 < t then ρ else 0).comp_aemeasurable
        hUint.1.aemeasurable).aestronglyMeasurable
  have hχb : ∀ x, ‖χ x‖ ≤ ρ := fun x => by
    simp only [hχ]
    split_ifs
    · rw [Real.norm_of_nonneg hρ.le]
    · rw [norm_zero]
      exact hρ.le
  have hint : ∀ f : E d → ℝ, IsTest K f →
      Integrable (fun x => U x * Laplacian.laplacian f x) volume ∧
        Integrable (fun x => χ x * f x) volume := by
    intro f hf
    obtain ⟨hLc, hLs⟩ := lap_props f hf.1 hf.2.1
    obtain ⟨M, hM⟩ := hLs.exists_bound_of_continuous hLc
    exact ⟨hUint.mul_bdd hLc.aestronglyMeasurable (Eventually.of_forall hM),
      (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).bdd_mul hχm
        (Eventually.of_forall hχb)⟩
  set Δ := -(1 / (2 * (d : ℝ))) * (∫ x, U x * Laplacian.laplacian φ x)
    - (φ 0 - ∫ x, χ x * φ x) with hΔ
  set C := 1 / (2 * (d : ℝ)) * (∫ x, ‖U x‖) + 1 + ρ * volume.real K0 with hC
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ ∫ x, ‖U x‖ := integral_nonneg fun x => norm_nonneg _
    have h2 : 0 ≤ volume.real K0 := measureReal_nonneg
    positivity
  have hle : ∀ ε : ℝ, 0 < ε → |Δ| ≤ ε * C := by
    intro ε hε
    obtain ⟨ψ, hψD, hψK, hφK, hclose⟩ := happ ε hε
    have h1 : |(∫ x, U x * Laplacian.laplacian φ x) - ∫ x, U x * Laplacian.laplacian ψ x|
        ≤ ε * ∫ x, ‖U x‖ := by
      rw [← integral_sub (hint φ hφ).1 (hint ψ (hD ψ hψD)).1, ← Real.norm_eq_abs,
        ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hUint.norm.const_mul ε)
        (Eventually.of_forall fun x => ?_)
      rw [← mul_sub, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hclose x).2 (norm_nonneg _)
    have h2 : |(∫ x, χ x * φ x) - ∫ x, χ x * ψ x| ≤ ρ * ε * volume.real K0 := by
      rw [← integral_sub (hint φ hφ).2 (hint ψ (hD ψ hψD)).2, ← Real.norm_eq_abs]
      have hK0i : Integrable (K0.indicator fun _ => ρ * ε) volume :=
        (integrableOn_const hK0c.measure_ne_top).integrable_indicator hK0c.isClosed.measurableSet
      refine (norm_integral_le_of_norm_le hK0i (Eventually.of_forall fun x => ?_)).trans
        (le_of_eq ?_)
      · rw [← mul_sub, norm_mul]
        by_cases hx : x ∈ K0
        · rw [Set.indicator_of_mem hx]
          exact mul_le_mul (hχb x) (hclose x).1 (norm_nonneg _) hρ.le
        · rw [Set.indicator_of_notMem hx,
            image_eq_zero_of_notMem_tsupport fun h => hx (hφK h),
            image_eq_zero_of_notMem_tsupport fun h => hx (hψK h), sub_self, norm_zero, mul_zero]
      · rw [integral_indicator_const _ hK0c.isClosed.measurableSet, smul_eq_mul]
        ring
    have h3 := (hclose 0).1
    have h4 := hD_eq ψ hψD
    have h5 : |-(1 / (2 * (d : ℝ))) * ((∫ x, U x * Laplacian.laplacian φ x)
        - ∫ x, U x * Laplacian.laplacian ψ x)| ≤ 1 / (2 * (d : ℝ)) * (ε * ∫ x, ‖U x‖) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [mul_sub] at h5
    rw [abs_le] at h2 h3 h5 ⊢
    have h6 : ε * C = 1 / (2 * (d : ℝ)) * (ε * ∫ x, ‖U x‖) + ε + ρ * ε * volume.real K0 := by
      rw [hC]
      ring
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]
  have h0 : Δ = 0 := by
    by_contra h
    have hpos : 0 < |Δ| := abs_pos.2 h
    have h1 := hle (|Δ| / (2 * (C + 1))) (by positivity)
    have h2 : |Δ| / (2 * (C + 1)) * C ≤ |Δ| / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      have := mul_nonneg hpos.le hC0
      linarith
    linarith
  exact sub_eq_zero.1 h0

end ArwPoint
