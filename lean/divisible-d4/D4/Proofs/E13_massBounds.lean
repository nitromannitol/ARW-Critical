-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Evolution
import D4.Pieces.Scales

/-!
E13 (l.1205-1222).  For each rate `c = 1/(m+1)` the mass of the weights against
`exp (-c |y|^2)` is Cauchy in `L^1`: near the origin by E02, far away by the
one-point bound P04.  Along a diagonal subsequence all these masses converge
almost surely, and boundedness of them gives both halves of `MassBounds`.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Gaussian sums over `ℤ^4` -/

private theorem E13_norm_sq (x : Z4) : ‖toE x‖ ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [toE]

/-- `Σ_{n ∈ ℤ} exp (-b |n|) ≤ 2 (1 - e^{-b})^{-1}`, for finite sums. -/
private theorem E13_sum_int {b : ℝ} (hb : 0 < b) (s : Finset ℤ) :
    ∑ n ∈ s, Real.exp (-b * |(n : ℝ)|) ≤ 2 * (1 - Real.exp (-b))⁻¹ := by
  set r := Real.exp (-b) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hg : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have e1 : (fun n : ℕ => Real.exp (-b * |((n : ℤ) : ℝ)|)) = fun n : ℕ => r ^ n := by
    funext n
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    rw [Int.cast_natCast, Nat.abs_cast, mul_comm]
  have e2 : (fun n : ℕ => Real.exp (-b * |(((-((n : ℤ) + 1)) : ℤ) : ℝ)|))
      = fun n : ℕ => r * r ^ n := by
    funext n
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring
  have hZ : HasSum (fun n : ℤ => Real.exp (-b * |(n : ℝ)|))
      ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · rw [e1]; exact hg
    · rw [e2]; exact hg.mul_left r
  refine (sum_le_hasSum s (fun _ _ => (Real.exp_pos _).le) hZ).trans ?_
  have h0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
  nlinarith

private theorem E13_sum_Z4 (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) (S : ℝ)
    (hS : ∀ t : Finset ℤ, ∑ n ∈ t, w n ≤ S) (s : Finset Z4) :
    ∑ x ∈ s, ∏ i, w (x i) ≤ S ^ 4 := by
  classical
  set t : Fin 4 → Finset ℤ := fun i => s.image fun x => x i with ht
  have hsub : s ⊆ Fintype.piFinset t := fun x hx =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hx
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => hw _).trans ?_
  rw [← Finset.prod_univ_sum t fun _ n => w n]
  refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => hw _)
    fun i _ => hS (t i)).trans ?_
  simp

/-- The Gaussian sum at mesh `1/N` costs at most `N^4`. -/
private theorem E13_gauss {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 1 ≤ N →
    Summable (fun x : Z4 => Real.exp (-c * (‖toE x‖ / N) ^ 2)) ∧
    ∑' x : Z4, Real.exp (-c * (‖toE x‖ / N) ^ 2) ≤ K * N ^ 4 := by
  refine ⟨(Real.exp (c / 4) * (2 * (1 + c⁻¹))) ^ 4, by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN
  set b := c / N with hbdef
  have hb0 : 0 < b := by positivity
  set w : ℤ → ℝ := fun n => Real.exp (-c * ((n : ℝ) / N) ^ 2) with hw
  have e : ∀ x : Z4, Real.exp (-c * (‖toE x‖ / N) ^ 2) = ∏ i, w (x i) := by
    intro x
    simp only [hw]
    rw [← Real.exp_sum, div_pow, E13_norm_sq, Finset.sum_div, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [div_pow])
  have hgeo : (1 - Real.exp (-b))⁻¹ ≤ (1 + c⁻¹) * N := by
    have h3 : Real.exp (-b) ≤ (1 + b)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp b])
    have h4 : b / (1 + b) ≤ 1 - Real.exp (-b) := by
      have : b / (1 + b) = 1 - (1 + b)⁻¹ := by field_simp; ring
      linarith
    have h5 : (1 - Real.exp (-b))⁻¹ ≤ (b / (1 + b))⁻¹ := inv_anti₀ (by positivity) h4
    have h6 : (b / (1 + b))⁻¹ = c⁻¹ * N + 1 := by
      rw [hbdef]; field_simp
    nlinarith
  have hS : ∀ t : Finset ℤ, ∑ n ∈ t, w n ≤ Real.exp (c / 4) * (2 * (1 + c⁻¹)) * N := by
    intro t
    have h1 : ∀ n : ℤ, w n ≤ Real.exp (c / 4) * Real.exp (-b * |(n : ℝ)|) := by
      intro n
      simp only [hw]
      rw [← Real.exp_add, Real.exp_le_exp]
      have e1 : ((n : ℝ) / N) ^ 2 = (|(n : ℝ)| / N) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      have e2 : -b * |(n : ℝ)| = -c * (|(n : ℝ)| / N) := by rw [hbdef]; ring
      rw [e1, e2]
      nlinarith [mul_nonneg hc.le (sq_nonneg (|(n : ℝ)| / N - 1 / 2))]
    refine (Finset.sum_le_sum fun n _ => h1 n).trans ?_
    rw [← Finset.mul_sum]
    have h2 := E13_sum_int hb0 t
    have h7 : ∑ n ∈ t, Real.exp (-b * |(n : ℝ)|) ≤ 2 * (1 + c⁻¹) * N := by
      nlinarith
    refine (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans (le_of_eq ?_)
    ring
  have hbd : ∀ s : Finset Z4, ∑ x ∈ s, Real.exp (-c * (‖toE x‖ / N) ^ 2)
      ≤ (Real.exp (c / 4) * (2 * (1 + c⁻¹))) ^ 4 * N ^ 4 := by
    intro s
    simp only [e]
    rw [← mul_pow]
    exact E13_sum_Z4 w (fun _ => (Real.exp_pos _).le) _ hS s
  have hs : Summable (fun x : Z4 => Real.exp (-c * (‖toE x‖ / N) ^ 2)) :=
    summable_of_sum_le (fun _ => (Real.exp_pos _).le) hbd
  exact ⟨hs, Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) hbd⟩

/-! ### The scales and the events -/

private theorem E13_Vsc_nonneg (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (t : ℝ) : 0 ≤ Vsc χ t := by
  have hm : ∀ j : ℕ, 0 ≤ moment χ j := fun j =>
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) =>
      mul_nonneg (pow_nonneg hs.le _) (hχ.nonneg s)
  have hK : ∀ q : ℝ, 0 ≤ Klat χ q 0 := by
    intro q
    refine mul_nonneg (by positivity) (integral_nonneg fun ξ => ?_)
    have h0 : toE (0 : Z4) = 0 := by ext i; simp [toE]
    rw [h0, inner_zero_left, Real.cos_zero, one_mul]
    refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_))
      (tsum_nonneg fun j => hχ.nonneg _)
    · exact div_nonneg (by positivity) (hm 4)
    · exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hm 2))
  exact setIntegral_nonneg measurableSet_Ioc fun q (hq : q ∈ Set.Ioc 0 t) =>
    div_nonneg (hK q) hq.1.le

variable {Ω : Type}

private theorem E13_payoff_nonneg (n b d : ℝ) (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) :
    0 ≤ payoff n b d h ω x := by
  unfold payoff
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

private theorem E13_payoff_le {n b d : ℝ} (hn : 0 ≤ n) (hbd : 0 ≤ b + d) (h : ℝ → Z4 → Ω → ℝ)
    (ω : Ω) (x : Z4) : payoff n b d h ω x ≤ b + d := by
  unfold payoff
  split_ifs with hB
  · refine max_le ?_ hbd
    have h1 := hB n ⟨hn, le_rfl⟩
    have h2 : slope n * n = mlat n := by
      rcases eq_or_lt_of_le hn with h0 | h0
      · subst h0; simp [mlat]
      · exact div_mul_cancel₀ _ h0.ne'
    linarith
  · exact hbd

private theorem E13_payoff_ev {n b d : ℝ} {h : ℝ → Z4 → Ω → ℝ} {ω : Ω} {x : Z4}
    (hne : payoff n b d h ω x ≠ 0) : Ev n b d h ω x := by
  unfold payoff at hne
  split_ifs at hne with hB
  · refine ⟨hB, ?_⟩
    by_contra h'
    exact hne (max_eq_right (by linarith [not_le.1 h']))
  · exact absurd rfl hne

private theorem E13_below_meas [MeasurableSpace Ω] (n b : ℝ) (h : ℝ → Z4 → Ω → ℝ) (x : Z4)
    (hm : ∀ s, Measurable (h s x)) (hc : ∀ ω, Continuous fun s => h s x ω) :
    MeasurableSet {ω | Below n b h ω x} := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ) n)
  have e : {ω | Below n b h ω x}
      = ⋂ s ∈ Q, {ω | h (s : ℝ) x ω - slope n * (s : ℝ) ≤ b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hB s _
      exact hB _ s.2
    · intro hQ s hs
      have hcl : IsClosed {s : Set.Icc (0 : ℝ) n | h (s : ℝ) x ω - slope n * (s : ℝ) ≤ b} :=
        isClosed_le (((hc ω).comp continuous_subtype_val).sub
          (continuous_const.mul continuous_subtype_val)) continuous_const
      have := hcl.closure_subset_iff.2 (fun s hs => hQ s hs) (hQd ⟨s, hs⟩)
      exact this
  rw [e]
  exact MeasurableSet.biInter hQc fun s _ =>
    measurableSet_le ((hm _).sub_const _) measurable_const

private theorem E13_payoff_meas [MeasurableSpace Ω] (n b d : ℝ) (h : ℝ → Z4 → Ω → ℝ) (x : Z4)
    (hm : ∀ s, Measurable (h s x)) (hc : ∀ ω, Continuous fun s => h s x ω) :
    Measurable fun ω => payoff n b d h ω x := by
  classical
  unfold payoff
  exact Measurable.ite (E13_below_meas n b h x hm hc)
    ((((hm n).sub_const _).add_const _).max measurable_const) measurable_const

private noncomputable def E13_cut (R : ℝ) (z : E4) : ℝ := max 0 (min 1 (R + 1 - ‖z‖))

/-! ### The theorem -/

theorem E13_massBounds_holds (h1 : P04_onePoint) (h2 : E02_oneSite) : E13_massBounds := by
  intro χ hχ J Jlim hJ hCL Ω _ P _ Nk h Fl X F Xlim b D Cf fN f hev L hL σ hσ
  have hcp := hev.coupling
  have hN1 : ∀ k, 1 ≤ Nk k := hcp.one_le
  have hNpos : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (hN1 k)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hev.one_le_b
  have hbL : (0 : ℝ) ≤ b + L := by linarith
  -- the weights
  set w : ℕ → Ω → Z4 → ℝ := fun k ω x =>
    ((b : ℝ) + L) * payoff (Vsc χ (Nk k)) b (L + 1) (h k) ω x with hw
  set Mw : ℝ := ((b : ℝ) + L) * (b + (L + 1)) with hMw
  have hMw0 : 0 ≤ Mw := mul_nonneg hbL (by linarith)
  have hw0 : ∀ k ω x, 0 ≤ w k ω x := fun k ω x => mul_nonneg hbL (E13_payoff_nonneg _ _ _ _ _ _)
  have hwle : ∀ k ω x, w k ω x ≤ Mw := fun k ω x =>
    mul_le_mul_of_nonneg_left
      (E13_payoff_le (E13_Vsc_nonneg χ hχ _) (by linarith) _ _ _) hbL
  have hwm : ∀ k x, Measurable fun ω => w k ω x := fun k x =>
    (E13_payoff_meas _ _ _ _ x (fun s => (hcp.lattice k).measurable_h s x)
      (fun ω => (hcp.lattice k).continuous x ω)).const_mul _
  -- the Gaussian masses
  set e : ℝ → ℕ → Z4 → ℝ := fun c k x => Real.exp (-c * (‖toE x‖ / Nk k) ^ 2) with he
  have he0 : ∀ c k x, 0 ≤ e c k x := fun c k x => (Real.exp_pos _).le
  set U : ℝ → ℕ → Ω → ℝ := fun c k ω => (Nk k ^ 2)⁻¹ * ∑' x : Z4, w k ω x * e c k x with hU
  have hes : ∀ c : ℝ, 0 < c → ∀ k, Summable (e c k) := by
    intro c hc k
    obtain ⟨K, _, hK⟩ := E13_gauss hc
    exact (hK (Nk k) (hN1 k)).1
  have hsum : ∀ c : ℝ, 0 < c → ∀ k ω, Summable fun x => w k ω x * e c k x := by
    intro c hc k ω
    exact Summable.of_nonneg_of_le (fun x => mul_nonneg (hw0 _ _ _) (he0 _ _ _))
      (fun x => mul_le_mul_of_nonneg_right (hwle _ _ _) (he0 _ _ _)) ((hes c hc k).mul_left Mw)
  have hU0 : ∀ c k ω, 0 ≤ U c k ω := fun c k ω =>
    mul_nonneg (by positivity) (tsum_nonneg fun x => mul_nonneg (hw0 _ _ _) (he0 _ _ _))
  have hUm : ∀ c : ℝ, 0 < c → ∀ k, Measurable (U c k) := by
    intro c hc k
    refine Measurable.const_mul ?_ _
    exact measurable_of_tendsto_metrizable' atTop
      (f := fun s ω => ∑ x ∈ s, w k ω x * e c k x)
      (fun s => Finset.measurable_sum s fun x _ => (hwm k x).mul_const _)
      (tendsto_pi_nhds.2 fun ω => (hsum c hc k ω).hasSum)
  have hUint : ∀ c : ℝ, 0 < c → ∀ k, Integrable (U c k) P := by
    intro c hc k
    refine Integrable.of_bound (hUm c hc k).aestronglyMeasurable
      ((Nk k ^ 2)⁻¹ * ∑' x, Mw * e c k x) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (hU0 _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (hsum c hc k ω).tsum_le_tsum
      (fun x => mul_le_mul_of_nonneg_right (hwle _ _ _) (he0 _ _ _)) ((hes c hc k).mul_left Mw)
  -- the expected masses are bounded
  have hEU : ∀ c : ℝ, 0 < c → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k in atTop, ∫ ω, U c k ω ∂P ≤ A := by
    intro c hc
    obtain ⟨c4, C4, _, h4⟩ := h1 χ hχ b (L + 1) (by linarith) (by linarith)
    obtain ⟨K, hK0, hK⟩ := E13_gauss hc
    refine ⟨Mw * max C4 0 * K, mul_nonneg (mul_nonneg hMw0 (le_max_right _ _)) hK0, ?_⟩
    filter_upwards [hcp.large.eventually h4] with k hk
    have hN2 : (0 : ℝ) < Nk k ^ 2 := pow_pos (hNpos k) 2
    have hwint : ∀ x, Integrable (fun ω => w k ω x) P := fun x =>
      Integrable.of_bound (hwm k x).aestronglyMeasurable Mw (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hw0 _ _ _)]; exact hwle _ _ _)
    have hEw : ∀ x, ∫ ω, w k ω x ∂P ≤ Mw * (max C4 0 / Nk k ^ 2) := by
      intro x
      set S : Set Ω := {ω | Ev (Vsc χ (Nk k)) b (L + 1) (h k) ω x} with hS
      have hSm : MeasurableSet S :=
        (E13_below_meas _ _ _ x (fun s => (hcp.lattice k).measurable_h s x)
          (fun ω => (hcp.lattice k).continuous x ω)).inter
          (measurableSet_le measurable_const ((hcp.lattice k).measurable_h _ x))
      have hle : ∀ ω, w k ω x ≤ S.indicator (fun _ => Mw) ω := by
        intro ω
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω]; exact hwle _ _ _
        · rw [Set.indicator_of_notMem hω]
          have : payoff (Vsc χ (Nk k)) b (L + 1) (h k) ω x = 0 := by
            by_contra h'
            exact hω (E13_payoff_ev h')
          simp [hw, this]
      refine (integral_mono (hwint x) ((integrable_const Mw).indicator hSm) hle).trans ?_
      rw [integral_indicator_const _ hSm, smul_eq_mul, mul_comm, measureReal_def]
      refine mul_le_mul_of_nonneg_left ?_ hMw0
      rw [le_div_iff₀ hN2, mul_comm]
      exact (hk Ω P (h k) (Fl k) (hcp.lattice k) x).2.1.trans (le_max_left _ _)
    have hint : ∀ x, Integrable (fun ω => w k ω x * e c k x) P := fun x =>
      (hwint x).mul_const _
    have hle : ∀ x, ∫ ω, w k ω x * e c k x ∂P ≤ Mw * (max C4 0 / Nk k ^ 2) * e c k x := by
      intro x
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hEw x) (he0 _ _ _)
    have hs1 : Summable fun x => ∫ ω, w k ω x * e c k x ∂P :=
      Summable.of_nonneg_of_le
        (fun x => integral_nonneg fun ω => mul_nonneg (hw0 _ _ _) (he0 _ _ _)) hle
        ((hes c hc k).mul_left _)
    have hs2 : Summable fun x => ∫ ω, ‖w k ω x * e c k x‖ ∂P := by
      refine hs1.congr fun x => integral_congr_ae (Eventually.of_forall fun ω => ?_)
      exact (Real.norm_of_nonneg (mul_nonneg (hw0 _ _ _) (he0 _ _ _))).symm
    have hEq : ∫ ω, U c k ω ∂P = (Nk k ^ 2)⁻¹ * ∑' x, ∫ ω, w k ω x * e c k x ∂P := by
      simp only [hU]
      rw [integral_const_mul, integral_tsum_of_summable_integral_norm hint hs2]
    rw [hEq]
    have h5 : ∑' x, ∫ ω, w k ω x * e c k x ∂P
        ≤ Mw * (max C4 0 / Nk k ^ 2) * (K * Nk k ^ 4) := by
      refine (hs1.tsum_le_tsum hle ((hes c hc k).mul_left _)).trans ?_
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hK (Nk k) (hN1 k)).2
        (mul_nonneg hMw0 (div_nonneg (le_max_right _ _) hN2.le))
    refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hN2.le)).trans (le_of_eq ?_)
    have : Nk k ≠ 0 := (hNpos k).ne'
    field_simp
  -- the masses are Cauchy in `L¹`
  have hCau : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ K0 : ℕ, ∀ k ≥ K0, ∀ l ≥ K0,
      ∫ ω, |U c k ω - U c l ω| ∂P ≤ ε := by
    intro c hc ε hε
    obtain ⟨A, hA0, hA⟩ := hEU (c / 2) (by positivity)
    obtain ⟨R, hR0, hRε⟩ : ∃ R : ℝ, 0 ≤ R ∧ Real.exp (-c * R ^ 2 / 2) * A ≤ ε / 4 := by
      have h0 : Tendsto (fun R : ℝ => Real.exp (-c * R ^ 2 / 2) * A) atTop (𝓝 (0 * A)) := by
        refine (Real.tendsto_exp_atBot.comp ?_).mul_const A
        have : Tendsto (fun R : ℝ => c / 2 * R ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
        exact (tendsto_neg_atTop_atBot.comp this).congr fun R => by
          simp only [Function.comp]; ring
      rw [zero_mul] at h0
      obtain ⟨R, hR⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        (h0.eventually_le_const (show (0 : ℝ) < ε / 4 by positivity))).exists
      exact ⟨R, hR.1, hR.2⟩
    set φ : E4 → ℝ := fun z => Real.exp (-c * ‖z‖ ^ 2) * E13_cut R z with hφ
    have hφc : Continuous φ := by
      simp only [hφ, E13_cut]; fun_prop
    have hcut0 : ∀ z, 0 ≤ E13_cut R z := fun z => le_max_left _ _
    have hcut1 : ∀ z, E13_cut R z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
    have hφs : HasCompactSupport φ := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (R + 1)) fun z hz => ?_
      rw [mem_closedBall_zero_iff, not_le] at hz
      have : E13_cut R z = 0 :=
        max_eq_left (le_trans (min_le_right _ _) (by linarith))
      simp only [hφ, this, mul_zero]
    obtain ⟨hgi, hlimi, htend⟩ := h2 χ hχ J Jlim hJ hCL Ω P Nk h Fl X F Xlim hcp b
      hev.one_le_b D hev.barrier (L + 1) φ hφc hφs
    set g : ℕ → Ω → ℝ := fun k ω =>
      omegaPair (Nk k) (payoff (Vsc χ (Nk k)) b (L + 1) (h k) ω) φ with hg
    set lim : Ω → ℝ := fun ω => greenM 0 0 * Real.exp (2 * (L + 1)) * J 1 (b + (L + 1))
      * ∫ x, φ x ∂D ω with hlim
    have htend' : Tendsto (fun k => ∫ ω, |g k ω - lim ω| ∂P) atTop (𝓝 0) := by
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
      refine h3.congr fun k => ?_
      have hmk : AEStronglyMeasurable (fun ω => g k ω - lim ω) P :=
        ((hgi k).sub hlimi).aestronglyMeasurable
      simp only [Function.comp]
      rw [eLpNorm_one_eq_lintegral_enorm hmk]
      exact (integral_norm_eq_lintegral_enorm hmk).symm
    -- the part of the mass far away
    have hsplit : ∀ k ω, 0 ≤ U c k ω - ((b : ℝ) + L) * g k ω ∧
        U c k ω - ((b : ℝ) + L) * g k ω ≤ Real.exp (-c * R ^ 2 / 2) * U (c / 2) k ω := by
      intro k ω
      have hn : ∀ x : Z4, ‖(Nk k)⁻¹ • toE x‖ = ‖toE x‖ / Nk k := by
        intro x
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hNpos k).le, div_eq_inv_mul]
      set a : Z4 → ℝ := fun x => w k ω x * e c k x * E13_cut R ((Nk k)⁻¹ • toE x) with ha
      have ha0 : ∀ x, 0 ≤ a x := fun x =>
        mul_nonneg (mul_nonneg (hw0 _ _ _) (he0 _ _ _)) (hcut0 _)
      have hale : ∀ x, a x ≤ w k ω x * e c k x := fun x =>
        mul_le_of_le_one_right (mul_nonneg (hw0 _ _ _) (he0 _ _ _)) (hcut1 _)
      have has : Summable a := Summable.of_nonneg_of_le ha0 hale (hsum c hc k ω)
      have hga : ((b : ℝ) + L) * g k ω = (Nk k ^ 2)⁻¹ * ∑' x, a x := by
        simp only [hg, omegaPair]
        rw [mul_left_comm, ← tsum_mul_left]
        refine congrArg ((Nk k ^ 2)⁻¹ * ·) (tsum_congr fun x => ?_)
        simp only [ha, hw, he, hφ, hn]
        ring
      have hUd : U c k ω - ((b : ℝ) + L) * g k ω
          = (Nk k ^ 2)⁻¹ * ∑' x, (w k ω x * e c k x - a x) := by
        rw [hga, (hsum c hc k ω).tsum_sub has, mul_sub]
      rw [hUd]
      refine ⟨mul_nonneg (by positivity) (tsum_nonneg fun x => sub_nonneg.2 (hale x)), ?_⟩
      have hpt : ∀ x, w k ω x * e c k x - a x
          ≤ Real.exp (-c * R ^ 2 / 2) * (w k ω x * e (c / 2) k x) := by
        intro x
        have hrhs : 0 ≤ Real.exp (-c * R ^ 2 / 2) * (w k ω x * e (c / 2) k x) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw0 _ _ _) (he0 _ _ _))
        by_cases hx : ‖(Nk k)⁻¹ • toE x‖ ≤ R
        · have : E13_cut R ((Nk k)⁻¹ • toE x) = 1 := by
            unfold E13_cut
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          simp only [ha, this, mul_one, sub_self]
          exact hrhs
        · rw [hn] at hx
          have hz : R ≤ ‖toE x‖ / Nk k := (not_le.1 hx).le
          have hee : e c k x ≤ Real.exp (-c * R ^ 2 / 2) * e (c / 2) k x := by
            simp only [he]
            rw [← Real.exp_add, Real.exp_le_exp]
            have hsq : R ^ 2 ≤ (‖toE x‖ / Nk k) ^ 2 := pow_le_pow_left₀ hR0 hz 2
            nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
          refine (sub_le_self _ (ha0 x)).trans ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hee (hw0 _ _ _)
      have hs3 : Summable fun x => w k ω x * e c k x - a x := (hsum c hc k ω).sub has
      have h6 := hs3.tsum_le_tsum hpt ((hsum (c / 2) (by positivity) k ω).mul_left _)
      rw [tsum_mul_left] at h6
      refine (mul_le_mul_of_nonneg_left h6
        (show (0 : ℝ) ≤ (Nk k ^ 2)⁻¹ by positivity)).trans (le_of_eq ?_)
      simp only [hU]
      ring
    have h8 := htend'.const_mul ((b : ℝ) + L)
    rw [mul_zero] at h8
    obtain ⟨K0, hK0⟩ := eventually_atTop.1
      (hA.and (h8.eventually_le_const (show (0 : ℝ) < ε / 4 by positivity)))
    refine ⟨K0, fun k hk l hl => ?_⟩
    have hfar : ∀ j ≥ K0, ∫ ω, (U c j ω - ((b : ℝ) + L) * g j ω) ∂P ≤ ε / 4 := by
      intro j hj
      have h7 := integral_mono ((hUint c hc j).sub ((hgi j).const_mul ((b : ℝ) + L)))
        ((hUint (c / 2) (by positivity) j).const_mul
          (Real.exp (-c * R ^ 2 / 2))) fun ω => (hsplit j ω).2
      rw [integral_const_mul] at h7
      exact h7.trans ((mul_le_mul_of_nonneg_left (hK0 j hj).1 (Real.exp_pos _).le).trans hRε)
    set Fk : ℕ → Ω → ℝ := fun j ω => U c j ω - ((b : ℝ) + L) * g j ω with hFk
    set Dk : ℕ → Ω → ℝ := fun j ω => ((b : ℝ) + L) * |g j ω - lim ω| with hDk
    have hFi : ∀ j, Integrable (Fk j) P := fun j =>
      (hUint c hc j).sub ((hgi j).const_mul ((b : ℝ) + L))
    have hDi : ∀ j, Integrable (Dk j) P := fun j =>
      (((hgi j).sub hlimi).abs).const_mul _
    have hDint : ∀ j ≥ K0, ∫ ω, Dk j ω ∂P ≤ ε / 4 := by
      intro j hj
      simp only [hDk]
      rw [integral_const_mul]
      exact (hK0 j hj).2
    have hpt : ∀ ω, |U c k ω - U c l ω| ≤ Dk k ω + Dk l ω + Fk k ω + Fk l ω := by
      intro ω
      have hk0 : 0 ≤ Fk k ω := (hsplit k ω).1
      have hl0 : 0 ≤ Fk l ω := (hsplit l ω).1
      have e1 : U c k ω - U c l ω = ((b : ℝ) + L) * (g k ω - lim ω)
          - ((b : ℝ) + L) * (g l ω - lim ω) + Fk k ω - Fk l ω := by
        simp only [hFk]; ring
      have e2 : ∀ j, |((b : ℝ) + L) * (g j ω - lim ω)| = Dk j ω := by
        intro j
        simp only [hDk]
        rw [abs_mul, abs_of_nonneg hbL]
      have h9 := abs_le.1 (e2 k).le
      have h10 := abs_le.1 (e2 l).le
      rw [e1, abs_le]
      constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
    have hi1 : Integrable (fun ω => Dk k ω + Dk l ω) P := (hDi k).add (hDi l)
    have hi2 : Integrable (fun ω => Dk k ω + Dk l ω + Fk k ω) P := hi1.add (hFi k)
    have hi3 : Integrable (fun ω => Dk k ω + Dk l ω + Fk k ω + Fk l ω) P := hi2.add (hFi l)
    refine (integral_mono ((hUint c hc k).sub (hUint c hc l)).abs hi3 hpt).trans ?_
    rw [integral_add hi2 (hFi l), integral_add hi1 (hFi k), integral_add (hDi k) (hDi l)]
    linarith [hDint k hk, hDint l hl, hfar k hk, hfar l hl]
  -- a diagonal subsequence
  set cm : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hcm
  have hcm0 : ∀ m, 0 < cm m := fun m => by positivity
  have hex : ∀ k : ℕ, ∃ N0 : ℕ, ∀ j ≥ N0, ∀ m ≤ k, ∀ l ≥ j,
      ∫ ω, |U (cm m) (σ l) ω - U (cm m) (σ j) ω| ∂P ≤ (1 / 2) ^ k := by
    intro k
    have hm : ∀ m ∈ Set.Iic k, ∀ᶠ j in atTop, ∀ l ≥ j,
        ∫ ω, |U (cm m) (σ l) ω - U (cm m) (σ j) ω| ∂P ≤ (1 / 2) ^ k := by
      intro m _
      obtain ⟨K0, hK0⟩ := hCau (cm m) (hcm0 m) ((1 / 2) ^ k) (by positivity)
      filter_upwards [eventually_ge_atTop K0] with j hj l hl
      exact hK0 _ ((hj.trans hl).trans hσ.le_apply) _ (hj.trans hσ.le_apply)
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((eventually_all_finite (Set.finite_Iic k)).2 hm)
    exact ⟨N0, fun j hj m hmk l hl => hN0 j hj m hmk l hl⟩
  obtain ⟨τ, hτ, hτp⟩ := Filter.extraction_forall_of_eventually' hex
  refine ⟨τ, hτ, ?_⟩
  -- the masses converge almost surely along it
  have hbdd : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ Bm : ℝ, ∀ k, U (cm m) (σ (τ k)) ω ≤ Bm := by
    intro m
    set d : ℕ → Ω → ℝ := fun k ω =>
      |U (cm m) (σ (τ (k + m + 1))) ω - U (cm m) (σ (τ (k + m))) ω| with hd
    have hdi : ∀ k, Integrable (d k) P := fun k =>
      ((hUint _ (hcm0 m) _).sub (hUint _ (hcm0 m) _)).abs
    have hdm : ∀ k, Measurable fun ω => ENNReal.ofReal (d k ω) := fun k =>
      (((hUm _ (hcm0 m) _).sub (hUm _ (hcm0 m) _)).norm).ennreal_ofReal
    have hdle : ∀ k, ∫⁻ ω, ENNReal.ofReal (d k ω) ∂P ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hdi k)
        (Eventually.of_forall fun ω => abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (hτp (k + m) m (Nat.le_add_left _ _) (τ (k + m + 1))
        (hτ.monotone (Nat.le_succ _))).trans ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
    have htot : ∫⁻ ω, ∑' k, ENNReal.ofReal (d k ω) ∂P ≠ ∞ := by
      rw [lintegral_tsum fun k => (hdm k).aemeasurable]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hdle)
      exact Summable.tsum_ofReal_ne_top summable_geometric_two
    filter_upwards [ae_lt_top (Measurable.tsum hdm) htot] with ω hω
    have hds : Summable fun k => d k ω := by
      refine (ENNReal.summable_toReal hω.ne).congr fun k => ?_
      exact ENNReal.toReal_ofReal (abs_nonneg _)
    set a : ℕ → ℝ := fun k => U (cm m) (σ (τ k)) ω with ha
    have hcau : CauchySeq fun k => a (k + m) := by
      refine cauchySeq_of_summable_dist (hds.congr fun k => ?_)
      rw [Real.dist_eq, abs_sub_comm]
      simp only [hd, ha, Nat.succ_eq_add_one]
      rw [show k + 1 + m = k + m + 1 by omega]
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
    obtain ⟨Bm, hBm⟩ := ((tendsto_add_atTop_iff_nat m).1 hy).bddAbove_range
    exact ⟨Bm, fun k => hBm ⟨k, rfl⟩⟩
  filter_upwards [ae_all_iff.2 hbdd] with ω hω
  have hw' : ∀ k x, ((b : ℝ) + L) * payoff (Vsc χ (Nk (σ (τ k)))) b (L + 1) (h (σ (τ k))) ω x
      = w (σ (τ k)) ω x := fun k x => rfl
  have hUeq : ∀ c k, (Nk (σ (τ k)) ^ 2)⁻¹ * ∑' x, w (σ (τ k)) ω x * e c (σ (τ k)) x
      = U c (σ (τ k)) ω := fun c k => rfl
  refine ⟨fun k x => hw0 _ _ _, ?_, ?_⟩
  · intro φ hφc hφs
    obtain ⟨S, hS⟩ := hφs.exists_bound_of_continuous hφc
    have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
    obtain ⟨R0, hR0⟩ := hφs.isCompact.isBounded.subset_closedBall 0
    obtain ⟨B0, hB0⟩ := hω 0
    refine ⟨S * Real.exp ((max R0 0) ^ 2) * B0, fun k => ?_⟩
    have hφle : ∀ z : E4, ‖φ z‖ ≤ S * Real.exp ((max R0 0) ^ 2) * Real.exp (-cm 0 * ‖z‖ ^ 2) := by
      intro z
      have h0 : cm 0 = 1 := by simp [hcm]
      rw [h0, mul_assoc, ← Real.exp_add]
      by_cases hz : φ z = 0
      · rw [hz, norm_zero]; exact mul_nonneg hS0 (Real.exp_pos _).le
      have hzR : ‖z‖ ≤ max R0 0 := by
        have := hR0 (subset_tsupport φ hz)
        rw [mem_closedBall_zero_iff] at this
        exact this.trans (le_max_left _ _)
      have h11 : 1 ≤ Real.exp ((max R0 0) ^ 2 + -1 * ‖z‖ ^ 2) := by
        refine Real.one_le_exp ?_
        have := pow_le_pow_left₀ (norm_nonneg z) hzR 2
        linarith
      exact (hS z).trans (le_mul_of_one_le_right hS0 h11)
    have hn : ∀ x : Z4, ‖(Nk (σ (τ k)))⁻¹ • toE x‖ = ‖toE x‖ / Nk (σ (τ k)) := by
      intro x
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hNpos _).le, div_eq_inv_mul]
    have hinv : (0 : ℝ) ≤ (Nk (σ (τ k)) ^ 2)⁻¹ := by positivity
    show |(Nk (σ (τ k)) ^ 2)⁻¹ * ∑' x : Z4, w (σ (τ k)) ω x * φ ((Nk (σ (τ k)))⁻¹ • toE x)| ≤ _
    rw [abs_mul, abs_of_nonneg hinv]
    have h12 : ‖∑' x : Z4, w (σ (τ k)) ω x * φ ((Nk (σ (τ k)))⁻¹ • toE x)‖
        ≤ S * Real.exp ((max R0 0) ^ 2) *
          ∑' x, w (σ (τ k)) ω x * e (cm 0) (σ (τ k)) x := by
      refine tsum_of_norm_bounded
        ((hsum (cm 0) (hcm0 0) (σ (τ k)) ω).hasSum.mul_left (S * Real.exp ((max R0 0) ^ 2)))
        fun x => ?_
      rw [norm_mul, Real.norm_of_nonneg (hw0 _ _ _), mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hw0 _ _ _)
      have := hφle ((Nk (σ (τ k)))⁻¹ • toE x)
      rwa [hn] at this
    rw [Real.norm_eq_abs] at h12
    refine (mul_le_mul_of_nonneg_left h12 hinv).trans ?_
    rw [mul_left_comm, hUeq]
    exact mul_le_mul_of_nonneg_left (hB0 k) (mul_nonneg hS0 (Real.exp_pos _).le)
  · intro c hc ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < c / 2 by positivity)
    have hmc : cm m ≤ c / 2 := hm.le
    obtain ⟨Bm, hBm⟩ := hω m
    have hBm0 : 0 ≤ Bm := (hU0 _ _ _).trans (hBm 0)
    obtain ⟨R, hR0, hRε⟩ : ∃ R : ℝ, 0 ≤ R ∧ Real.exp (-c * R ^ 2 / 2) * Bm ≤ ε := by
      have h0 : Tendsto (fun R : ℝ => Real.exp (-c * R ^ 2 / 2) * Bm) atTop (𝓝 (0 * Bm)) := by
        refine (Real.tendsto_exp_atBot.comp ?_).mul_const Bm
        have : Tendsto (fun R : ℝ => c / 2 * R ^ 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
        exact (tendsto_neg_atTop_atBot.comp this).congr fun R => by
          simp only [Function.comp]; ring
      rw [zero_mul] at h0
      obtain ⟨R, hR⟩ := ((eventually_ge_atTop (0 : ℝ)).and (h0.eventually_le_const hε)).exists
      exact ⟨R, hR.1, hR.2⟩
    refine ⟨R, Eventually.of_forall fun k => ?_⟩
    simp only [Function.comp_apply, hw']
    set N := Nk (σ (τ k)) with hN
    have hNp : 0 < N := hNpos _
    set f : Z4 → ℝ := fun x => w (σ (τ k)) ω x * Real.exp (-c * (‖toE x‖ / N) ^ 2) with hf
    have hfs : Summable f := hsum c hc (σ (τ k)) ω
    have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (hw0 _ _ _) (Real.exp_pos _).le
    set T : Set Z4 := {x : Z4 | R * N < ‖toE x‖} with hT
    refine ⟨hfs.indicator T, ?_⟩
    have hpt : ∀ x, T.indicator f x
        ≤ Real.exp (-c * R ^ 2 / 2) * (w (σ (τ k)) ω x * e (cm m) (σ (τ k)) x) := by
      intro x
      have hrhs : 0 ≤ Real.exp (-c * R ^ 2 / 2) * (w (σ (τ k)) ω x * e (cm m) (σ (τ k)) x) :=
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw0 _ _ _) (he0 _ _ _))
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx]
        have hz : R ≤ ‖toE x‖ / N := by
          rw [le_div_iff₀ hNp]; exact le_of_lt hx
        have hee : Real.exp (-c * (‖toE x‖ / N) ^ 2)
            ≤ Real.exp (-c * R ^ 2 / 2) * e (cm m) (σ (τ k)) x := by
          simp only [he, ← hN]
          rw [← Real.exp_add, Real.exp_le_exp]
          have hsq : R ^ 2 ≤ (‖toE x‖ / N) ^ 2 := pow_le_pow_left₀ hR0 hz 2
          nlinarith [mul_le_mul_of_nonneg_left hsq hc.le,
            mul_le_mul_of_nonneg_right hmc (sq_nonneg (‖toE x‖ / N))]
        simp only [hf]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hee (hw0 _ _ _)
      · rw [Set.indicator_of_notMem hx]; exact hrhs
    have h13 := (hfs.indicator T).tsum_le_tsum hpt
      ((hsum (cm m) (hcm0 m) (σ (τ k)) ω).mul_left _)
    rw [tsum_mul_left] at h13
    have hinv : (0 : ℝ) ≤ (N ^ 2)⁻¹ := by positivity
    refine (mul_le_mul_of_nonneg_left h13 hinv).trans ?_
    rw [mul_left_comm, hN, hUeq]
    exact (mul_le_mul_of_nonneg_left (hBm k) (Real.exp_pos _).le).trans hRε

end D4
