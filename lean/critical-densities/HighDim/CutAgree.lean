/-
The cut event `G_ℓ` determines the coefficients of the mean count up to order `ℓ` (driven.tex,
l.303-305), for every nonnegative matrix without loops on a finite set of sites.

For small `p`: the probability of `G_ℓ` given the bits at time `0` is a polynomial in `p`; it
differs from the probability of `G_V` by `O(p^(ℓ+1))`; and `meanW (p X)` is smooth in `p`.
-/
import HighDim.Pieces
import HighDim.Shared
import ArwStacks.AllMeasurable

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical ContDiff

namespace ArwHighDim

/-- The coefficients of `meanW (y X)` up to order `ℓ`, read off the cut event. -/
def CutAgree : Prop :=
  TiltIdentity → ∀ lam : ℝ, 0 < lam → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ), (∀ i j, 0 ≤ X i j) → (∀ i, X i i = 0) → ∀ ℓ n : ℕ, n ≤ ℓ →
    let s := lam / (1 + lam)
    let g : ℝ → ℝ := fun t => coef (fun y => Real.log (Phic (arwSite s) ℓ (y • X) t)) n
    DifferentiableAt ℝ g 0 ∧
    coef (fun y => meanW lam (y • X)) n
      = (if n = 0 then s * (Fintype.card V : ℝ) else 0) + deriv g 0 ∧
    g 0 = coef (fun y => Real.log (1 - y • X).det) n

namespace CutAux

/-! ### Taylor coefficients at `0` -/

lemma iteratedDeriv_flat {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) {δ C : ℝ} (hδ : 0 < δ) {n : ℕ}
    (h : ∀ p ∈ Set.Icc 0 δ, |f p| ≤ C * p ^ (n + 1)) : ∀ k ≤ n, iteratedDeriv k f 0 = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨u, hu, hfu⟩ := (hf.of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)).contDiffOn
      le_rfl (by simp)
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    set r := min δ (ε / 2) with hr
    have hr0 : 0 < r := lt_min hδ (by positivity)
    have hsub : Set.Icc 0 r ⊆ u := fun x hx => hεu <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact lt_of_le_of_lt (hx.2.trans (min_le_right _ _)) (by linarith)
    have h0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hr0.le⟩
    have hT := taylor_isLittleO (n := k) (convex_Icc 0 r) h0 (hfu.mono hsub)
    have hco : ∀ j ≤ k, iteratedDerivWithin j f (Set.Icc 0 r) 0 = iteratedDeriv j f 0 :=
      fun j hj => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr0)
        (hf.of_le (by exact_mod_cast le_top)) h0
    set d := iteratedDeriv k f 0 with hd
    have hpoly : ∀ x, taylorWithinEval f k (Set.Icc 0 r) 0 x
        = (k.factorial : ℝ)⁻¹ * d * x ^ k := by
      intro x
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, hco k le_rfl,
        sub_zero, smul_eq_mul]
      · ring
      · intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [hco j hj'.le, ih j hj' (le_trans hj'.le hk), smul_zero]
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 r] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hr0]
      exact nhdsWithin_mono _ Set.Ioc_subset_Icc_self
    have h1 : Tendsto (fun x => (f x - (k.factorial : ℝ)⁻¹ * d * x ^ k) / x ^ k) (𝓝[>] 0)
        (𝓝 0) := by
      have := (hT.mono hle).tendsto_div_nhds_zero
      simpa only [hpoly, sub_zero] using this
    have h2 : Tendsto (fun x => f x / x ^ k) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun x : ℝ => |C| * x) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun x : ℝ => |C| * x) (𝓝 0) (𝓝 (|C| * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hb
      have hm : Set.Ioc 0 (min r 1) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (lt_min hr0 one_pos)
      filter_upwards [hm] with x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2.trans (min_le_right _ _)
      have hxδ : x ≤ δ := hx.2.trans ((min_le_left _ _).trans (min_le_left _ _))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx0 k), div_le_iff₀ (pow_pos hx0 k)]
      refine (h x ⟨hx0.le, hxδ⟩).trans ?_
      have hpow : x ^ (n + 1) ≤ x ^ (k + 1) := pow_le_pow_of_le_one hx0.le hx1 (by omega)
      calc C * x ^ (n + 1) ≤ |C| * x ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * x ^ (k + 1) := mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
        _ = |C| * x * x ^ k := by ring
    have h3 : Tendsto (fun _ : ℝ => (k.factorial : ℝ)⁻¹ * d) (𝓝[>] 0) (𝓝 (0 - 0)) := by
      refine (h2.sub h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have : x ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hx)
      field_simp
      ring
    have h4 := tendsto_nhds_unique tendsto_const_nhds h3
    rw [sub_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left (inv_ne_zero (by positivity))

lemma iteratedDeriv_poly (Q : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => Q.eval x) = fun x => (Polynomial.derivative^[n] Q).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- A smooth function within `O(p^(n+1))` of a polynomial has its coefficient of order `n`. -/
lemma coef_eq_coeff {f G : ℝ → ℝ} {Q : Polynomial ℝ} {n : ℕ} {δ C : ℝ} (hδ : 0 < δ)
    (hfG : ∀ p ∈ Set.Icc 0 δ, f p = G p) (hG : ContDiffAt ℝ ∞ G 0)
    (h : ∀ p ∈ Set.Icc 0 δ, |G p - Q.eval p| ≤ C * p ^ (n + 1)) : coef f n = Q.coeff n := by
  have hQ : ContDiffAt ℝ ∞ (fun x => Q.eval x) 0 := (Q.contDiff_aeval (𝕜 := ℝ) ∞).contDiffAt
  have h1 : iteratedDerivWithin n f (Set.Ici 0) 0 = iteratedDeriv n G 0 := by
    have he : f =ᶠ[𝓝[Set.Ici 0] 0] G := by
      filter_upwards [Icc_mem_nhdsGE hδ] with x hx using hfG x hx
    rw [he.iteratedDerivWithin_eq (hfG 0 ⟨le_rfl, hδ.le⟩)]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hG.of_le (by exact_mod_cast le_top)) Set.self_mem_Ici
  have h2 := iteratedDeriv_flat (hG.sub hQ) hδ h n le_rfl
  have h3 : iteratedDeriv n (G - fun x => Q.eval x) 0
      = iteratedDeriv n G 0 - iteratedDeriv n (fun x => Q.eval x) 0 :=
    iteratedDeriv_sub (hG.of_le (by exact_mod_cast le_top))
      (hQ.of_le (by exact_mod_cast le_top))
  change iteratedDeriv n (G - fun x => Q.eval x) 0 = 0 at h2
  rw [h3, sub_eq_zero, iteratedDeriv_poly] at h2
  beta_reduce at h2
  have h4 : (Polynomial.derivative^[n] Q).eval 0 = n.factorial * Q.coeff n := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  unfold coef
  rw [h1, h2]
  rw [h4, mul_div_cancel_left₀]
  exact_mod_cast n.factorial_ne_zero

lemma poly_bound (Q : Polynomial ℝ) (h : Q.coeff 0 = 0) :
    ∃ c, 0 ≤ c ∧ ∀ p ∈ Set.Icc (0 : ℝ) 1, |Q.eval p| ≤ c * p := by
  obtain ⟨c, hc⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (Q.divX.continuous.continuousOn)
  refine ⟨max c 0, le_max_right _ _, fun p hp => ?_⟩
  have hQ : Q.eval p = p * Q.divX.eval p := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add Q, h]
    simp
  rw [hQ, abs_mul, abs_of_nonneg hp.1, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hc p hp).trans (le_max_left _ _)) hp.1

lemma hasDerivAt_coeff_mul {P Q : ℝ → Polynomial ℝ} {P' Q' : Polynomial ℝ}
    (hP : ∀ k, HasDerivAt (fun t => (P t).coeff k) (P'.coeff k) 0)
    (hQ : ∀ k, HasDerivAt (fun t => (Q t).coeff k) (Q'.coeff k) 0) (k : ℕ) :
    HasDerivAt (fun t => (P t * Q t).coeff k) ((P' * Q 0 + P 0 * Q').coeff k) 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun x _ => (hP x.1).mul (hQ x.2)

lemma hasDerivAt_coeff_pow {U : ℝ → Polynomial ℝ} {D : Polynomial ℝ}
    (hU : ∀ k, HasDerivAt (fun t => (U t).coeff k) (D.coeff k) 0) (m : ℕ) : ∀ k,
    HasDerivAt (fun t => (U t ^ (m + 1)).coeff k)
      (((m + 1 : ℕ) * U 0 ^ m * D : Polynomial ℝ).coeff k) 0 := by
  induction m with
  | zero => intro k; simpa using hU k
  | succ m ih =>
    intro k
    have h := hasDerivAt_coeff_mul (P := fun t => U t ^ (m + 1)) ih hU k
    simp only [← pow_succ] at h
    have e : ((m + 1 : ℕ) : Polynomial ℝ) * U 0 ^ m * D * U 0 + U 0 ^ (m + 1) * D
        = ((m + 1 + 1 : ℕ) : Polynomial ℝ) * U 0 ^ (m + 1) * D := by
      push_cast
      ring
    rwa [e] at h

/-! ### The window of letters and bits read by `G_ℓ` -/

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Cfg (V : Type) (ℓ : ℕ) := (V × Fin (ℓ + 1) → Letter V) × (V × Fin (ℓ + 1) → Bool)

def win (ℓ : ℕ) (om : Env fun _ : V => Letter V) : Cfg V ℓ :=
  (fun a => om.1 a.1 (-(a.2.val : ℤ)), fun a => om.2 a.1 (-(a.2.val : ℤ)))

omit [Fintype V] [DecidableEq V] in
lemma measurable_win (ℓ : ℕ) : Measurable (win (V := V) ℓ) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun a => ?_) (measurable_pi_iff.2 fun a => ?_)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply a.1).comp measurable_fst)
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply a.1).comp measurable_snd)

omit [Fintype V] [DecidableEq V] in
lemma dep_diff (b : Bits V) (w : V → ℕ) (i : V) :
    (dep b (fun i => -(w i : ℤ)) - dep b 0) i
      = -(w i : ℤ) - (if b i (-(w i : ℤ)) then 1 else 0) + (if b i 0 then 1 else 0) := by
  simp [dep, bit]

omit [DecidableEq V] in
lemma viol_win (x : Matrix V V ℝ) (ℓ : ℕ) (om om' : Env fun _ : V => Letter V)
    (h : win ℓ om = win ℓ om') (w : V → ℕ) (hw : ∑ i, w i ≤ ℓ) : Viol x om w → Viol x om' w := by
  have hwi : ∀ i, w i ≤ ℓ := fun i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hw
  have hletter : ∀ i (k : ℤ), -(ℓ : ℤ) ≤ k → k ≤ 0 →
      om.1 i k = om'.1 i k ∧ om.2 i k = om'.2 i k := by
    intro i k h1 h2
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    have hm : m < ℓ + 1 := by omega
    exact ⟨congrFun (congrArg Prod.fst h) (i, ⟨m, hm⟩),
      congrFun (congrArg Prod.snd h) (i, ⟨m, hm⟩)⟩
  have hy : dep om.2 (fun i => -(w i : ℤ)) - dep om.2 0
      = dep om'.2 (fun i => -(w i : ℤ)) - dep om'.2 0 := by
    funext i
    have := hwi i
    rw [dep_diff, dep_diff, (hletter i (-(w i : ℤ)) (by omega) (by omega)).2,
      (hletter i 0 (by omega) le_rfl).2]
  have harr : ∀ j, (net x).arr om.1 (dep om.2 (fun i => -(w i : ℤ)) - dep om.2 0) j
      = (net x).arr om'.1 (dep om'.2 (fun i => -(w i : ℤ)) - dep om'.2 0) j := by
    intro j
    rw [← hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    set y := (dep om.2 (fun i => -(w i : ℤ)) - dep om.2 0) i with hyi
    have hlo : -(ℓ : ℤ) - 1 ≤ y ∧ y ≤ 0 := by
      have hi := hwi i
      rw [hyi, dep_diff]
      by_cases h0 : w i = 0
      · simp [h0]
      · constructor <;> split_ifs <;> omega
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (not_lt.2 hlo.2), Finset.sum_empty, Finset.sum_empty]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Ioc.1 hk
    rw [(hletter i k (by omega) hk'.2).1]
  intro hv j
  rw [← harr j]
  exact hv j

/-- The configurations of the window which lie in `G_ℓ`. -/
noncomputable def good (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) : Finset (Cfg V ℓ) :=
  Finset.univ.filter fun c => ∃ om ∈ Gcut (0 : Matrix V V ℝ) ℓ, win ℓ om = c

lemma mem_Gcut_iff (x : Matrix V V ℝ) (ℓ : ℕ) (om : Env fun _ : V => Letter V) :
    om ∈ Gcut x ℓ ↔ win ℓ om ∈ good V ℓ := by
  have h0 : Gcut x ℓ = Gcut (0 : Matrix V V ℝ) ℓ := rfl
  rw [h0]
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨om, h, rfl⟩, fun ⟨om', h', e⟩ w hw hs hv => ?_⟩
  exact h' w hw hs (viol_win 0 ℓ om om' e.symm w hs hv)

/-! ### Fixing the bits at time `0` -/

def upd (a : Bool) (f : ℤ → Bool) : ℤ → Bool := fun k => if k = 0 then a else f k

def ovr (σ : V → Bool) (b : Bits V) : Bits V := fun i => upd (σ i) (b i)

lemma measurable_upd (a : Bool) : Measurable (upd a) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hk : k = 0
  · simp [upd, hk]
  · simpa [upd, hk] using measurable_pi_apply k

omit [Fintype V] [DecidableEq V] in
lemma measurable_ovr (σ : V → Bool) : Measurable (ovr σ) :=
  measurable_pi_iff.2 fun i => (measurable_upd _).comp (measurable_pi_apply i)

lemma coin_singleton {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (a : Bool) :
    (coin b).toMeasure {a} = ENNReal.ofReal (if a then b else 1 - b) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have h : min (ENNReal.ofReal b) 1 = ENNReal.ofReal b :=
    min_eq_left (ENNReal.ofReal_le_one.2 h1)
  cases a <;> simp [coin, h, ENNReal.ofReal_sub _ h0]

lemma site_mix (s t : ℝ) :
    arwSite s t = ∑ a : Bool, (coin (tilt s t)).toMeasure {a} • (arwSite s 0).map (upd a) := by
  symm
  refine Measure.eq_infinitePi _ fun F T hT => ?_
  have hbox : MeasurableSet (Set.pi (F : Set ℤ) T) :=
    MeasurableSet.pi F.countable_toSet fun k _ => hT k
  have h0 : ∀ a, (arwSite s 0).map (upd a) (Set.pi (F : Set ℤ) T)
      = (if (0 : ℤ) ∈ F → a ∈ T 0 then 1 else 0)
        * ∏ k ∈ F.erase 0, (coin s).toMeasure (T k) := by
    intro a
    rw [Measure.map_apply (measurable_upd a) hbox]
    by_cases ha : (0 : ℤ) ∈ F → a ∈ T 0
    · have : upd a ⁻¹' Set.pi (F : Set ℤ) T = Set.pi ((F.erase 0 : Finset ℤ) : Set ℤ) T := by
        ext f
        simp only [Set.mem_preimage, Set.mem_pi, Finset.coe_erase, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff, upd]
        constructor
        · intro h k hk
          simpa [hk.2] using h k hk.1
        · intro h k hk
          by_cases hk0 : k = 0
          · subst hk0
            simpa using ha hk
          · simpa [hk0] using h k ⟨hk, hk0⟩
      rw [this, ite_eq_left ha, one_mul, arwSite, Measure.infinitePi_pi _ fun k _ => hT k]
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
    · have : upd a ⁻¹' Set.pi (F : Set ℤ) T = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun f hf => ha fun hF => ?_
        simpa [upd] using hf 0 hF
      rw [this, measure_empty, ite_eq_right ha, zero_mul]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul, h0,
    ← mul_assoc]
  rw [← Finset.sum_mul]
  have h1 : ∀ k ∈ F.erase 0, (coin (if k = 0 then tilt s t else s)).toMeasure (T k)
      = (coin s).toMeasure (T k) := fun k hk => by rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  by_cases hF : (0 : ℤ) ∈ F
  · rw [← Finset.mul_prod_erase F _ hF, Finset.prod_congr rfl h1, ite_eq_left rfl]
    congr 1
    have h2 := sum_measure_singleton (μ := (coin (tilt s t)).toMeasure)
      (s := Finset.univ.filter fun a => a ∈ T 0)
    rw [Finset.coe_filter] at h2
    simp only [Finset.mem_univ, true_and, Set.ofPred_mem_eq] at h2
    rw [← h2, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by simp [hF]
  · have : F.erase 0 = F := Finset.erase_eq_of_notMem hF
    have h3 : ∑ a : Bool, (coin (tilt s t)).toMeasure {a} = 1 := by
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    simp only [hF, false_implies, ite_true, mul_one, h3, one_mul]
    rw [this] at h1 ⊢
    exact (Finset.prod_congr rfl h1).symm

lemma bits_mix (s t : ℝ) :
    bitsT (V := V) (arwSite s) t = ∑ σ : V → Bool,
      (∏ i, (coin (tilt s t)).toMeasure {σ i}) • (bitsT (arwSite s) 0).map (ovr σ) := by
  have h0 : ∀ σ : V → Bool, (bitsT (arwSite s) 0).map (ovr σ)
      = Measure.pi fun i => (arwSite s 0).map (upd (σ i)) := by
    intro σ
    have : ∀ i, IsProbabilityMeasure ((arwSite s 0).map (upd (σ i))) := fun i => inferInstance
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_pi (fun _ : V => arwSite s 0) fun i => measurable_upd (σ i)
  unfold bitsT at h0 ⊢
  rw [Measure.infinitePi_eq_pi]
  refine Measure.pi_eq fun A hA => ?_
  have : ∀ a, IsProbabilityMeasure ((arwSite s 0).map (upd a)) := fun a => inferInstance
  simp only [h0, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.pi_pi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : V) (a : Bool) =>
    (coin (tilt s t)).toMeasure {a} * (arwSite s 0).map (upd a) (A i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_rhs => rw [site_mix]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]

/-- The weight of the bits `σ` at time `0` under the tilt `t`. -/
noncomputable def wt (s : ℝ) (σ : V → Bool) (t : ℝ) : ℝ :=
  ∏ i, (if σ i then s * Real.exp t else 1 - s) / (1 - s + s * Real.exp t)

/-- The law of letters and bits with the bits at time `0` fixed. -/
noncomputable def muS (x : Matrix V V ℝ) (s : ℝ) (σ : V → Bool) :
    Measure (Env fun _ : V => Letter V) :=
  (net x).dirLaw.prod ((bitsT (arwSite s) 0).map (ovr σ))

instance (x : Matrix V V ℝ) : IsProbabilityMeasure (net x).dirLaw := by
  unfold Net.dirLaw
  infer_instance

instance (s t : ℝ) : IsProbabilityMeasure (bitsT (V := V) (arwSite s) t) := by
  unfold bitsT
  infer_instance

instance (x : Matrix V V ℝ) (s : ℝ) (σ : V → Bool) : IsProbabilityMeasure (muS x s σ) := by
  have : IsProbabilityMeasure ((bitsT (arwSite s) 0).map (ovr σ)) := inferInstance
  unfold muS
  infer_instance

lemma mu_mix (x : Matrix V V ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (t : ℝ)
    {E : Set (Env fun _ : V => Letter V)} (hE : MeasurableSet E) :
    (mu (arwSite s) x t E).toReal = ∑ σ : V → Bool, wt s σ t * (muS x s σ E).toReal := by
  have hZ : 0 < 1 - s + s * Real.exp t := by
    have := mul_pos hs0 (Real.exp_pos t)
    linarith
  have htilt : tilt s t = s * Real.exp t / (1 - s + s * Real.exp t) := rfl
  have ht0 : 0 ≤ tilt s t := by
    rw [htilt]
    exact div_nonneg (mul_pos hs0 (Real.exp_pos t)).le hZ.le
  have ht1 : tilt s t ≤ 1 := by
    rw [htilt, div_le_one hZ]
    linarith
  have h1 : mu (arwSite s) x t E
      = ∑ σ : V → Bool, (∏ i, (coin (tilt s t)).toMeasure {σ i}) * muS x s σ E := by
    unfold mu Net.law muS
    rw [Measure.prod_apply hE]
    conv_lhs => rw [bits_mix]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have : IsProbabilityMeasure ((bitsT (arwSite s) 0).map (ovr σ)) := inferInstance
      rw [lintegral_const_mul _ (measurable_measure_prodMk_left hE), Measure.prod_apply hE]
    · intro σ _
      have : IsProbabilityMeasure ((bitsT (arwSite s) 0).map (ovr σ)) := inferInstance
      exact (measurable_measure_prodMk_left hE).const_mul _
  have h2 : ∀ σ : V → Bool, ∏ i, (coin (tilt s t)).toMeasure {σ i}
      = ENNReal.ofReal (wt s σ t) := by
    intro σ
    have h3 : ∀ i, (coin (tilt s t)).toMeasure {σ i} = ENNReal.ofReal
        ((if σ i then s * Real.exp t else 1 - s) / (1 - s + s * Real.exp t)) := by
      intro i
      rw [coin_singleton ht0 ht1, htilt]
      congr 1
      split_ifs
      · rfl
      · field_simp
        ring
    rw [wt, ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl fun i _ => h3 i
    · intro i _
      refine div_nonneg ?_ hZ.le
      split_ifs
      · exact (mul_pos hs0 (Real.exp_pos t)).le
      · linarith
  have hw : ∀ σ : V → Bool, 0 ≤ wt s σ t := by
    intro σ
    refine Finset.prod_nonneg fun i _ => div_nonneg ?_ hZ.le
    split_ifs
    · exact (mul_pos hs0 (Real.exp_pos t)).le
    · linarith
  rw [h1, ENNReal.toReal_sum fun σ _ => ?_]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ENNReal.toReal_mul, h2, ENNReal.toReal_ofReal (hw σ)]
  · rw [h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-! ### The weights -/

noncomputable def pw (s : ℝ) (σ : V → Bool) : ℝ := ∏ i, if σ i then s else 1 - s

noncomputable def nb (σ : V → Bool) : ℝ := ∑ i, if σ i then 1 else 0

omit [DecidableEq V] in
lemma pw_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (σ : V → Bool) : 0 < pw s σ :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith

omit [DecidableEq V] in
lemma nb_nonneg (σ : V → Bool) : 0 ≤ nb σ :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

omit [DecidableEq V] in
lemma nb_le (σ : V → Bool) : nb σ ≤ Fintype.card V := by
  unfold nb
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num

omit [DecidableEq V] in
lemma wt_eq (s : ℝ) (σ : V → Bool) (t : ℝ) :
    wt s σ t = pw s σ * Real.exp (t * nb σ) / (1 - s + s * Real.exp t) ^ Fintype.card V := by
  unfold wt pw nb
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Finset.mul_sum,
    Real.exp_sum, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp

omit [DecidableEq V] in
lemma wt_zero (s : ℝ) (σ : V → Bool) : wt s σ 0 = pw s σ := by
  rw [wt_eq]
  simp

lemma sum_wt {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (t : ℝ) : ∑ σ : V → Bool, wt s σ t = 1 := by
  have hZ : 0 < 1 - s + s * Real.exp t := by
    have := mul_pos hs0 (Real.exp_pos t)
    linarith
  unfold wt
  rw [← Fintype.prod_sum fun (_ : V) (a : Bool) =>
    (if a then s * Real.exp t else 1 - s) / (1 - s + s * Real.exp t)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ← add_div, add_comm,
    div_self hZ.ne']

omit [DecidableEq V] in
lemma hasDerivAt_wt (s : ℝ) (σ : V → Bool) :
    HasDerivAt (wt s σ) (pw s σ * (nb σ - Fintype.card V * s)) 0 := by
  have h1 : HasDerivAt (fun t => pw s σ * Real.exp (t * nb σ)) (pw s σ * nb σ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (nb σ)).exp.const_mul (pw s σ)
    simpa using this
  have h2 : HasDerivAt (fun t => (1 - s + s * Real.exp t) ^ Fintype.card V)
      (Fintype.card V * s) 0 := by
    have := (((Real.hasDerivAt_exp 0).const_mul s).const_add (1 - s)).pow (Fintype.card V)
    refine this.congr_deriv ?_
    simp
  have h3 := h1.div h2 (by simp)
  have e : wt s σ = fun t => pw s σ * Real.exp (t * nb σ)
      / (1 - s + s * Real.exp t) ^ Fintype.card V := funext (wt_eq s σ)
  rw [e]
  refine h3.congr_deriv ?_
  simp
  ring

/-! ### The probability of `G_ℓ` is a polynomial in `p` -/

noncomputable def q (X : Matrix V V ℝ) (i : V) (l : Option V) : Polynomial ℝ :=
  l.elim (1 - Polynomial.C (∑ j, X i j) * Polynomial.X) fun j =>
    Polynomial.C (X i j) * Polynomial.X

def ovw (ℓ : ℕ) (σ : V → Bool) (τ : V × Fin (ℓ + 1) → Bool) : V × Fin (ℓ + 1) → Bool :=
  fun a => if a.2 = 0 then σ a.1 else τ a

noncomputable def R (X : Matrix V V ℝ) (s : ℝ) (ℓ : ℕ) (σ : V → Bool) : Polynomial ℝ :=
  ∑ c : Cfg V ℓ, if (c.1, ovw ℓ σ c.2) ∈ good V ℓ then
    (∏ a, q X a.1 (c.1 a)) * Polynomial.C (∏ a, if c.2 a then s else 1 - s) else 0

lemma cyl {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] (ρ : ℤ → Measure E)
    [∀ k, IsProbabilityMeasure (ρ k)] {n : ℕ} (v : Fin n → E) :
    Measure.infinitePi ρ {f | ∀ k : Fin n, f (-(k.val : ℤ)) = v k}
      = ∏ k : Fin n, ρ (-(k.val : ℤ)) {v k} := by
  set g : Fin n → ℤ := fun k => -(k.val : ℤ) with hg
  have hinj : Function.Injective g := fun a b h => Fin.ext (by simp [hg] at h; omega)
  set T : ℤ → Set E := fun z => {e | ∀ k, g k = z → e = v k} with hT
  have hTg : ∀ k, T (g k) = {v k} := fun k => by
    ext e
    simp only [hT, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => h k rfl, fun h k' hk' => by rw [hinj hk', h]⟩
  have hset : {f : ℤ → E | ∀ k : Fin n, f (-(k.val : ℤ)) = v k}
      = Set.pi ((Finset.univ.image g : Finset ℤ) : Set ℤ) T := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.forall_mem_range, hTg, Set.mem_singleton_iff]
    rfl
  rw [hset, Measure.infinitePi_pi, Finset.prod_image fun a _ b _ h => hinj h]
  · exact Finset.prod_congr rfl fun k _ => by rw [hTg]
  · intro z hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
    rw [hTg]
    exact measurableSet_singleton _

omit [DecidableEq V] in
lemma cyl2 {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] (ρ : V → ℤ → Measure E)
    [∀ i k, IsProbabilityMeasure (ρ i k)] {n : ℕ} (v : V × Fin n → E) :
    (Measure.infinitePi fun i => Measure.infinitePi (ρ i))
        {f | ∀ a : V × Fin n, f a.1 (-(a.2.val : ℤ)) = v a}
      = ∏ a : V × Fin n, ρ a.1 (-(a.2.val : ℤ)) {v a} := by
  have hset : {f : V → ℤ → E | ∀ a : V × Fin n, f a.1 (-(a.2.val : ℤ)) = v a}
      = Set.univ.pi fun i => {g | ∀ k : Fin n, g (-(k.val : ℤ)) = v (i, k)} := by
    ext f
    simp [Prod.forall]
  rw [hset, Measure.infinitePi_eq_pi, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => cyl (ρ i) fun k => v (i, k)

omit [DecidableEq V] in
lemma rowPMF_apply (v : V → ℝ) (h : (∀ j, 0 ≤ v j) ∧ ∑ j, v j ≤ 1) (l : Letter V) :
    rowPMF v l = Option.elim (α := V) l (ENNReal.ofReal (1 - ∑ j, v j))
      fun j => ENNReal.ofReal (v j) := by
  refine (congrArg (fun P : PMF (Letter V) => P l) (dite_eq_left h)).trans ?_
  rfl

omit [DecidableEq V] in
lemma q_eval (X : Matrix V V ℝ) (hX : ∀ i j, 0 ≤ X i j) {p : ℝ} (hp : 0 ≤ p)
    (hsub : ∀ i, ∑ j, (p • X) i j ≤ 1) (i : V) (l : Letter V) :
    (rowPMF ((p • X) i)).toMeasure {l} = ENNReal.ofReal ((q X i l).eval p) ∧
      0 ≤ (q X i l).eval p := by
  have h : (∀ j, 0 ≤ (p • X) i j) ∧ ∑ j, (p • X) i j ≤ 1 :=
    ⟨fun j => by simpa using mul_nonneg hp (hX i j), hsub i⟩
  have hsum : ∑ j, (p • X) i j = (∑ j, X i j) * p := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, mul_comm]
  have e : (q X i l).eval p = Option.elim (α := V) l (1 - ∑ j, (p • X) i j)
      fun j => (p • X) i j := by
    rw [hsum]
    cases l with
    | none =>
      simp only [q, Option.elim_none, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    | some j =>
      simp only [q, Option.elim_some, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Matrix.smul_apply, smul_eq_mul]
      exact mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), e]
    refine (rowPMF_apply _ h l).trans ?_
    cases l <;> rfl
  · rw [e]
    cases l with
    | none => exact sub_nonneg.2 h.2
    | some j => exact h.1 j

lemma muS_Gcut (X : Matrix V V ℝ) (hX : ∀ i j, 0 ≤ X i j) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ℓ : ℕ) (σ : V → Bool) {p : ℝ} (hp : 0 ≤ p) (hsub : ∀ i, ∑ j, (p • X) i j ≤ 1) :
    (muS (p • X) s σ (Gcut (p • X) ℓ)).toReal = (R X s ℓ σ).eval p := by
  set x := p • X with hx
  set ν := (net x).dirLaw.prod (bitsT (V := V) (arwSite s) 0) with hν
  set S : Finset (Cfg V ℓ) := Finset.univ.filter fun c => (c.1, ovw ℓ σ c.2) ∈ good V ℓ with hS
  have hG : MeasurableSet (Gcut x ℓ) := by
    have : Gcut x ℓ = win ℓ ⁻¹' (good V ℓ : Set (Cfg V ℓ)) := by
      ext om
      exact mem_Gcut_iff x ℓ om
    rw [this]
    exact measurable_win ℓ (good V ℓ).finite_toSet.measurableSet
  have hmap : muS x s σ = ν.map (Prod.map id (ovr σ)) := by
    rw [muS, hν, ← Measure.map_prod_map _ _ measurable_id (measurable_ovr σ), Measure.map_id]
  have hpre : Prod.map id (ovr σ) ⁻¹' Gcut x ℓ = win ℓ ⁻¹' (S : Set (Cfg V ℓ)) := by
    ext om
    have hw : win ℓ (Prod.map id (ovr σ) om) = ((win ℓ om).1, ovw ℓ σ (win ℓ om).2) := by
      refine Prod.ext rfl (funext fun a => ?_)
      have : (-(a.2.val : ℤ) = 0) ↔ a.2 = 0 := by
        rw [neg_eq_zero, Int.natCast_eq_zero, Fin.val_eq_zero_iff]
      simp only [win, Prod.map, ovr, upd, ovw, this]
    rw [Set.mem_preimage, mem_Gcut_iff, hw, Set.mem_preimage, hS, Finset.coe_filter]
    simp
  have hpt : ∀ c : Cfg V ℓ, ν (win ℓ ⁻¹' {c})
      = ENNReal.ofReal ((∏ a, q X a.1 (c.1 a)).eval p)
        * ENNReal.ofReal (∏ a, if c.2 a then s else 1 - s) := by
    intro c
    have : win ℓ ⁻¹' {c}
        = {e : Dirs fun _ : V => Letter V | ∀ a : V × Fin (ℓ + 1), e a.1 (-(a.2.val : ℤ)) = c.1 a}
          ×ˢ {b : Bits V | ∀ a : V × Fin (ℓ + 1), b a.1 (-(a.2.val : ℤ)) = c.2 a} := by
      ext om
      simp only [win, Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff, funext_iff,
        Set.mem_prod, Set.mem_ofPred_eq]
    rw [this, hν, Measure.prod_prod]
    congr 1
    · have := cyl2 (V := V) (E := Letter V) (fun i _ => (rowPMF (x i)).toMeasure) c.1
      refine this.trans ?_
      rw [Polynomial.eval_prod, ENNReal.ofReal_prod_of_nonneg]
      · exact Finset.prod_congr rfl fun a _ => (q_eval X hX hp hsub a.1 (c.1 a)).1
      · exact fun a _ => (q_eval X hX hp hsub a.1 (c.1 a)).2
    · have := cyl2 (V := V) (E := Bool)
        (fun _ k => (coin (if k = 0 then tilt s 0 else s)).toMeasure) c.2
      refine this.trans ?_
      rw [ENNReal.ofReal_prod_of_nonneg]
      · refine Finset.prod_congr rfl fun a _ => ?_
        rw [tilt_zero, ite_self, coin_singleton hs0.le hs1.le]
      · exact fun a _ => by split_ifs <;> linarith
  have h1 : muS x s σ (Gcut x ℓ) = ∑ c ∈ S, ν (win ℓ ⁻¹' {c}) := by
    rw [hmap, Measure.map_apply (measurable_id.prodMap (measurable_ovr σ)) hG, hpre,
      sum_measure_preimage_singleton]
    exact fun c _ => measurable_win ℓ (measurableSet_singleton c)
  rw [h1, ENNReal.toReal_sum fun c _ => ?_]
  · rw [R, Polynomial.eval_finsetSum, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [hpt, ENNReal.toReal_mul, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal,
        Polynomial.eval_mul, Polynomial.eval_C]
      · exact Finset.prod_nonneg fun a _ => by split_ifs <;> linarith
      · rw [Polynomial.eval_prod]
        exact Finset.prod_nonneg fun a _ => (q_eval X hX hp hsub a.1 (c.1 a)).2
    · simp
  · rw [hpt]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-! ### `G_ℓ` and `G_V` differ by `O(p^(ℓ+1))` -/

/-- Letters at the listed places are not the sink. -/
lemma dir_ne_none (x : Matrix V V ℝ) {r : ℝ≥0∞}
    (hr : ∀ i, (rowPMF (x i)).toMeasure {l : Letter V | l ≠ (none : Option V)} ≤ r)
    (U : Finset (V × ℤ)) :
    (net x).dirLaw {e | ∀ a ∈ U, e a.1 a.2 ≠ (none : Option V)} ≤ r ^ U.card := by
  set Ui : V → Finset ℤ := fun i => (U.filter fun a => a.1 = i).image Prod.snd with hUi
  set N : Set (Letter V) := {l | l ≠ (none : Option V)} with hN
  have hm : MeasurableSet N := N.toFinite.measurableSet
  have hmem : ∀ i k, k ∈ Ui i ↔ (i, k) ∈ U := by
    intro i k
    simp only [hUi, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, h1⟩, h2⟩
      have : a = (i, k) := Prod.ext h1 h2
      rwa [this] at ha
    · exact fun h => ⟨(i, k), ⟨h, rfl⟩, rfl⟩
  have hset : {e : Dirs fun _ : V => Letter V | ∀ a ∈ U, e a.1 a.2 ≠ (none : Option V)}
      = Set.univ.pi fun i => Set.pi (Ui i : Set ℤ) fun _ => N := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, hmem, hN,
      Prod.forall]
    exact ⟨fun h i _ k hk => h i k hk, fun h a b hab => h a (Set.mem_univ _) b hab⟩
  have hcard : ∑ i, (Ui i).card = U.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injOn fun a ha b hb h => ?_
    exact Prod.ext ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm) h
  unfold Net.dirLaw
  rw [hset, Measure.infinitePi_eq_pi, Measure.pi_pi, ← hcard, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [Measure.infinitePi_pi _ fun _ _ => hm, Finset.prod_const]
  exact pow_le_pow_left' (hr i) _

/-- The places which a violating `w` reads. -/
def places (w : V → ℕ) : Finset (V × ℤ) :=
  Finset.univ.biUnion fun i => (Finset.Icc (-(w i : ℤ)) 0).image fun k => (i, k)

lemma card_places (w : V → ℕ) : (places w).card ≤ ∑ i, w i + Fintype.card V := by
  refine Finset.card_biUnion_le.trans ?_
  rw [Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

lemma viol_many (x : Matrix V V ℝ) (om : Env fun _ : V => Letter V) (w : V → ℕ)
    (h : Viol x om w) : ∃ U ∈ (places w).powersetCard (∑ i, w i),
      ∀ a ∈ U, om.1 a.1 a.2 ≠ (none : Option V) := by
  set F := (places w).filter fun a => om.1 a.1 a.2 ≠ (none : Option V) with hF
  suffices hc : ∑ i, w i ≤ F.card by
    obtain ⟨U, hU, hc'⟩ := Finset.exists_subset_card_eq hc
    refine ⟨U, Finset.mem_powersetCard.2 ⟨hU.trans (Finset.filter_subset _ _), hc'⟩, fun a ha => ?_⟩
    exact (Finset.mem_filter.1 (hU ha)).2
  set y := dep om.2 (fun i => -(w i : ℤ)) - dep om.2 0 with hy
  have hlo : ∀ i, -(w i : ℤ) - 1 ≤ y i ∧ y i ≤ 0 := by
    intro i
    rw [hy, dep_diff]
    by_cases h0 : w i = 0
    · simp [h0]
    · constructor <;> split_ifs <;> omega
  have harr : ∀ j, -(net x).arr om.1 y j = ∑ i, ∑ k ∈ Finset.Ioc (y i) 0,
      if om.1 i k = (some j : Option V) then (1 : ℤ) else 0 := by
    intro j
    unfold Net.arr
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ArwStacks.count
    rw [Finset.Ioc_eq_empty (not_lt.2 (hlo i).2), Finset.sum_empty, zero_sub, neg_neg]
    rfl
  have h1 : ((∑ i, w i : ℕ) : ℤ) ≤ ∑ j, -(net x).arr om.1 y j := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ => h j
  have h2 : ∑ j, -(net x).arr om.1 y j ≤ (F.card : ℤ) := by
    simp only [harr]
    rw [Finset.sum_comm]
    have hFi : F.card = ∑ i, (F.filter fun a => a.1 = i).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _
    rw [hFi, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm]
    have h3 : ∀ k, ∑ j : V, (if om.1 i k = (some j : Option V) then (1 : ℤ) else 0)
        = if om.1 i k ≠ (none : Option V) then 1 else 0 := by
      intro k
      have key : ∀ l : Option V, ∑ j : V, (if l = some j then (1 : ℤ) else 0)
          = if l ≠ none then 1 else 0 := by
        intro l
        cases l <;> simp
      convert key (om.1 i k)
      all_goals exact Iff.rfl
    simp only [h3]
    rw [Finset.sum_boole]
    have hsub : ((Finset.Ioc (y i) 0).filter fun k => om.1 i k ≠ (none : Option V)).image
        (fun k => (i, k)) ⊆ F.filter fun a => a.1 = i := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      have hk3 := Finset.mem_Ioc.1 hk1
      have := (hlo i).1
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, hk2⟩, rfl⟩
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2
        ⟨k, Finset.mem_Icc.2 ⟨by omega, hk3.2⟩, rfl⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ fun a b e => (Prod.ext_iff.1 e).2] at this
    exact_mod_cast this
  exact_mod_cast h1.trans h2

/-- The union bound of l.303. -/
lemma diff_bound (V : Type) [Fintype V] [DecidableEq V] (ℓ : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    ∃ K, 0 ≤ K ∧ ∀ (x : Matrix V V ℝ) (s : ℝ) (σ : V → Bool) (p : ℝ), 0 ≤ p → p * S ≤ 1 / 4 →
      (∀ i, (rowPMF (x i)).toMeasure {l : Letter V | l ≠ (none : Option V)}
        ≤ ENNReal.ofReal (p * S)) →
      (muS x s σ (Gcut x ℓ \ (net x).Gev)).toReal ≤ K * p ^ (ℓ + 1) := by
  set N := Fintype.card V with hN
  set a : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ N * (1 / 2) ^ m with ha
  have hsum : Summable a := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N (r := 1 / 2)
      (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    have h2 := ((summable_nat_add_iff 1).2 h1).mul_left 2
    refine h2.congr fun m => ?_
    simp only [ha, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have ha0 : ∀ m, 0 ≤ a m := fun m => by positivity
  set c : ℝ := 2 ^ N * ((ℓ : ℝ) + 2) ^ N * (2 * S) ^ (ℓ + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨c * ∑' m, a m, mul_nonneg hc0 (tsum_nonneg ha0), fun x s σ p hp hpS hr => ?_⟩
  set W : ℕ → Finset (V → ℕ) := fun m =>
    (Fintype.piFinset fun _ => Finset.range (m + 1)).filter fun w => ∑ i, w i = m with hW
  set E : ℕ → Set (Dirs fun _ : V => Letter V) := fun m =>
    ⋃ w ∈ W m, ⋃ U ∈ (places w).powersetCard m,
      {e | ∀ b ∈ U, e b.1 b.2 ≠ (none : Option V)} with hE
  have hcover : Gcut x ℓ \ (net x).Gev
      ⊆ (⋃ m, E (m + (ℓ + 1))) ×ˢ (Set.univ : Set (Bits V)) := by
    rintro om ⟨h1, h2⟩
    simp only [Net.Gev, Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at h2
    obtain ⟨w, hw, hv⟩ := h2
    have hv' : Viol x om w := hv
    have hm : ℓ < ∑ i, w i := by
      by_contra h
      exact h1 w hw (not_lt.1 h) hv'
    obtain ⟨U, hU, hne⟩ := viol_many x om w hv'
    refine ⟨Set.mem_iUnion.2 ⟨∑ i, w i - (ℓ + 1), ?_⟩, Set.mem_univ _⟩
    have e : ∑ i, w i - (ℓ + 1) + (ℓ + 1) = ∑ i, w i := by omega
    rw [e]
    refine Set.mem_iUnion₂.2 ⟨w, ?_, Set.mem_iUnion₂.2 ⟨U, hU, hne⟩⟩
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_, rfl⟩
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hEm : ∀ n, (net x).dirLaw (E n)
      ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ N * 2 ^ (n + N) * (p * S) ^ n) := by
    intro n
    have hW' : (W n).card ≤ (n + 1) ^ N := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [hN]
    have h1 : ∀ w ∈ W n, (net x).dirLaw (⋃ U ∈ (places w).powersetCard n,
        {e | ∀ b ∈ U, e b.1 b.2 ≠ (none : Option V)})
        ≤ (2 ^ (n + N) : ℕ) * ENNReal.ofReal (p * S) ^ n := by
      intro w hw
      have hwn : ∑ i, w i = n := (Finset.mem_filter.1 hw).2
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h2 : ∀ U ∈ (places w).powersetCard n, (net x).dirLaw
          {e | ∀ b ∈ U, e b.1 b.2 ≠ (none : Option V)} ≤ ENNReal.ofReal (p * S) ^ n := by
        intro U hU
        have := dir_ne_none x hr U
        rwa [(Finset.mem_powersetCard.1 hU).2] at this
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
      rw [nsmul_eq_mul, Finset.card_powersetCard]
      refine mul_le_mul_left (Nat.cast_le.2 ?_) _
      refine (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos ?_)
      have := card_places w
      omega
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h1).trans ?_)
    rw [nsmul_eq_mul]
    have hpS0 : 0 ≤ p * S := mul_nonneg hp hS
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ N * 2 ^ (n + N) by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ N by positivity),
      ENNReal.ofReal_pow hpS0, mul_assoc]
    refine mul_le_mul' ?_ (mul_le_mul' (le_of_eq ?_) le_rfl)
    · have e : ENNReal.ofReal (((n : ℝ) + 1) ^ N) = (((n + 1) ^ N : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [e]
      exact Nat.cast_le.2 hW'
    · have e : ENNReal.ofReal (2 ^ (n + N)) = ((2 ^ (n + N) : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
      rw [e]
  have hterm : ∀ m : ℕ, (((m + (ℓ + 1) : ℕ) : ℝ) + 1) ^ N * 2 ^ (m + (ℓ + 1) + N)
      * (p * S) ^ (m + (ℓ + 1)) ≤ c * p ^ (ℓ + 1) * a m := by
    intro m
    have hpS0 : 0 ≤ p * S := mul_nonneg hp hS
    have h1 : (((m + (ℓ + 1) : ℕ) : ℝ) + 1) ^ N ≤ (((ℓ : ℝ) + 2) * ((m : ℝ) + 1)) ^ N := by
      refine pow_le_pow_left₀ (by positivity) ?_ N
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) ℓ),
        Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) ℓ]
    have h2 : (2 * (p * S)) ^ m ≤ (1 / 2) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    have e : (2 : ℝ) ^ (m + (ℓ + 1) + N) * (p * S) ^ (m + (ℓ + 1))
        = 2 ^ N * (2 * S) ^ (ℓ + 1) * p ^ (ℓ + 1) * (2 * (p * S)) ^ m := by
      simp only [pow_add, mul_pow]
      ring
    rw [mul_assoc, e]
    calc _ ≤ (((ℓ : ℝ) + 2) * ((m : ℝ) + 1)) ^ N
          * (2 ^ N * (2 * S) ^ (ℓ + 1) * p ^ (ℓ + 1) * (1 / 2) ^ m) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            (by positivity)
      _ = c * p ^ (ℓ + 1) * a m := by
          simp only [hc, ha, mul_pow]
          ring
  have hle : muS x s σ (Gcut x ℓ \ (net x).Gev)
      ≤ ENNReal.ofReal (c * p ^ (ℓ + 1) * ∑' m, a m) := by
    have : IsProbabilityMeasure ((bitsT (V := V) (arwSite s) 0).map (ovr σ)) := inferInstance
    refine (measure_mono hcover).trans ?_
    rw [muS, Measure.prod_prod, measure_univ, mul_one]
    refine (measure_iUnion_le _).trans ?_
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (mul_nonneg hc0 (pow_nonneg hp _)) (ha0 m)) (hsum.mul_left _)]
    exact ENNReal.tsum_le_tsum fun m => (hEm _).trans (ENNReal.ofReal_le_ofReal (hterm m))
  refine (ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg hc0 (pow_nonneg hp _)) (tsum_nonneg ha0)) hle).trans (le_of_eq ?_)
  ring

/-! ### `meanW (p X)` is smooth in `p` -/

lemma det_smooth {m : Type*} [Fintype m] [DecidableEq m] {A : ℝ → Matrix m m ℝ}
    (h : ∀ i j, ContDiff ℝ ∞ fun p => A p i j) : ContDiff ℝ ∞ fun p => (A p).det := by
  simp_rw [Matrix.det_apply]
  exact ContDiff.sum fun σ _ => (contDiff_prod fun i _ => h _ _).const_smul _

lemma law_smooth (X : Matrix V V ℝ) (lam : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadm : ∀ p ∈ Set.Icc 0 δ, Admissible (⟨p • X, fun _ => lam⟩ : Data V)) (y : V → Bool) :
    ∃ H : ℝ → ℝ, ContDiffAt ℝ ∞ H 0 ∧ ∀ p ∈ Set.Icc 0 δ,
      ArwMonotonicity.law ⟨p • X, fun _ => lam⟩ (fun _ => 1) y = H p := by
  set n := Fintype.card V with hn
  set Sf : Finset (Conf V) := (finite_mass_le (V := V) n).toFinset with hSf
  have memS : ∀ ζ, ζ ∈ Sf ↔ mass ζ ≤ n := fun ζ => by simp [hSf]
  set Np : ℝ → Data V := fun p => ⟨p • X, fun _ => lam⟩ with hNp
  set δf : Conf V → Conf V → ℝ := fun ζ ξ => if ξ = ζ then 1 else 0 with hδf
  set M : ℝ → Matrix Sf Sf ℝ := fun p => Matrix.of fun η ζ =>
    (if η = ζ then 1 else 0) - (if Stable η.1 then 0 else step (Np p) (δf ζ.1) η.1) with hM
  set b : Sf → ℝ := fun η => if Stable η.1 then patInd y η.1 else 0 with hb
  -- one step from a state of `Sf` is a matrix
  have hlin : ∀ p ∈ Set.Icc 0 δ, ∀ (f : Conf V → ℝ) (η : Conf V), mass η ≤ n →
      step (Np p) f η = ∑ ζ : Sf, step (Np p) (δf ζ.1) η * f ζ.1 := by
    intro p hp f η hη
    have hN : Admissible (Np p) := hadm p hp
    set f' : Conf V → ℝ := fun ξ => ∑ ζ : Sf, f ζ.1 * δf ζ.1 ξ with hf'
    have hff : ∀ ξ, mass ξ ≤ n → f ξ = f' ξ := by
      intro ξ hξ
      simp only [hf', hδf]
      rw [Finset.sum_eq_single (⟨ξ, (memS ξ).2 hξ⟩ : Sf)]
      · simp
      · intro ζ _ h
        rw [ite_eq_right fun e => h (Subtype.ext e.symm), mul_zero]
      · simp
    have h1 : step (Np p) f η = step (Np p) f' η :=
      le_antisymm (step_mono_on hN (fun ξ hξ => (hff ξ hξ).le) hη)
        (step_mono_on hN (fun ξ hξ => (hff ξ hξ).ge) hη)
    have h2 := iterate_sum (N := Np p) Finset.univ (fun (ζ : Sf) ξ => f ζ.1 * δf ζ.1 ξ) 1 η hN
    simp only [Function.iterate_one] at h2
    rw [h1, hf', h2]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [step_smul, mul_comm]
  have hMv : ∀ p (v : Sf → ℝ) (η : Sf), (M p).mulVec v η
      = v η - (if Stable η.1 then 0 else ∑ ζ : Sf, step (Np p) (δf ζ.1) η.1 * v ζ) := by
    intro p v η
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    split_ifs
    · simp
    · rfl
  have hdet : ∀ p ∈ Set.Icc 0 δ, (M p).det ≠ 0 := by
    intro p hp h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv0 (funext fun η => ?_)
    have hN : Admissible (Np p) := hadm p hp
    set vf : Conf V → ℝ := fun ξ => if h : ξ ∈ Sf then v ⟨ξ, h⟩ else 0 with hvf
    have hvfS : ∀ ζ : Sf, vf ζ.1 = v ζ := fun ζ => by simp [hvf, ζ.2]
    have hfix : ∀ ξ, mass ξ ≤ n → vf ξ = step (Np p) vf ξ := by
      intro ξ hξ
      by_cases hs : Stable ξ
      · rw [step_of_stable hs]
      have := congrFun hv ⟨ξ, (memS ξ).2 hξ⟩
      rw [hMv, ite_eq_right hs, Pi.zero_apply, sub_eq_zero] at this
      rw [hlin p hp vf ξ hξ, hvfS ⟨ξ, (memS ξ).2 hξ⟩, this]
      simp only [hvfS]
    have hit : ∀ k ξ, mass ξ ≤ n → (step (Np p))^[k] vf ξ = vf ξ := by
      intro k
      induction k with
      | zero => intro ξ _; rfl
      | succ k ih =>
        intro ξ hξ
        rw [Function.iterate_succ_apply, ← ih ξ hξ]
        exact le_antisymm
          (iterate_mono_on hN (fun ζ hζ => (hfix ζ hζ).ge) k ξ hξ)
          (iterate_mono_on hN (fun ζ hζ => (hfix ζ hζ).le) k ξ hξ)
    set c := ∑ ζ : Sf, |v ζ| with hc
    have hbound : ∀ e : ℝ, |e| = 1 → ∀ ξ, mass ξ ≤ n → e * vf ξ ≤ c + -c * stableInd ξ := by
      intro e he ξ hξ
      by_cases hs : Stable ξ
      · have h1 : vf ξ = 0 := by
          have := congrFun hv ⟨ξ, (memS ξ).2 hξ⟩
          rw [hMv, ite_eq_left hs, sub_zero] at this
          rw [hvfS ⟨ξ, (memS ξ).2 hξ⟩, this]
          rfl
        simp [h1, stableInd, hs]
      · rw [stableInd_of_unstable ξ hs, mul_zero, add_zero, hvfS ⟨ξ, (memS ξ).2 hξ⟩]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, he, one_mul]
        exact Finset.single_le_sum (f := fun ζ => |v ζ|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ _)
    have hlim : ∀ e : ℝ, |e| = 1 → e * v η ≤ 0 := by
      intro e he
      have hη : mass η.1 ≤ n := (memS _).1 η.2
      have h1 : ∀ k, e * v η ≤ c + -c * (step (Np p))^[k] stableInd η.1 := by
        intro k
        have h2 := iterate_mono_on hN (hbound e he) k η.1 hη
        rw [iterate_smul, iterate_add, iterate_const hN, iterate_smul] at h2
        simpa only [hit k η.1 hη, hvfS] using h2
      have h3 : Tendsto (fun k => c + -c * (step (Np p))^[k] stableInd η.1) atTop
          (𝓝 (c + -c * 1)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_stable hN η.1))
      have := ge_of_tendsto' h3 h1
      linarith
    have h1 := hlim 1 (by simp)
    have h2 := hlim (-1) (by simp)
    show v η = 0
    linarith
  have hu : ∀ p ∈ Set.Icc 0 δ, (M p).mulVec (fun η => lawFrom (Np p) η.1 y) = b := by
    intro p hp
    have hN : Admissible (Np p) := hadm p hp
    funext η
    rw [hMv]
    by_cases hs : Stable η.1
    · have h1 := tendsto_lawFrom hN η.1 y
      simp only [iterate_of_stable hs] at h1
      rw [ite_eq_left hs, sub_zero]
      simp only [hb, ite_eq_left hs]
      exact (tendsto_nhds_unique h1 tendsto_const_nhds)
    · have hη : mass η.1 ≤ n := (memS _).1 η.2
      have h1 := (tendsto_lawFrom hN η.1 y).comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun k => ∑ ζ : Sf, step (Np p) (δf ζ.1) η.1
          * (step (Np p))^[k] (patInd y) ζ.1) atTop
          (𝓝 (∑ ζ : Sf, step (Np p) (δf ζ.1) η.1 * lawFrom (Np p) ζ.1 y)) :=
        tendsto_finsetSum _ fun ζ _ => tendsto_const_nhds.mul (tendsto_lawFrom hN ζ.1 y)
      have h3 : ((fun k => (step (Np p))^[k] (patInd y) η.1) ∘ fun k => k + 1)
          = fun k => ∑ ζ : Sf, step (Np p) (δf ζ.1) η.1 * (step (Np p))^[k] (patInd y) ζ.1 := by
        funext k
        rw [Function.comp_apply, Function.iterate_succ_apply', hlin p hp _ _ hη]
      rw [h3] at h1
      rw [ite_eq_right hs, tendsto_nhds_unique h1 h2]
      simp only [hb, ite_eq_right hs, sub_self]
  have hMs : ∀ η ζ, ContDiff ℝ ∞ fun p => M p η ζ := by
    intro η ζ
    simp only [hM, Matrix.of_apply]
    refine contDiff_const.sub ?_
    by_cases hs : Stable η.1
    · simp only [ite_eq_left hs]
      exact contDiff_const
    simp only [ite_eq_right hs, step, rate, hNp, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hdets : ContDiff ℝ ∞ fun p => (M p).det := det_smooth hMs
  have hadj : ∀ i j, ContDiff ℝ ∞ fun p => (M p).adjugate i j := by
    intro i j
    simp_rw [Matrix.adjugate_apply]
    refine det_smooth fun k l => ?_
    simp only [Matrix.updateRow_apply]
    by_cases h : k = j
    · simp only [ite_eq_left h]
      exact contDiff_const
    · simp only [ite_eq_right h]
      exact hMs k l
  have h1S : (fun _ : V => (some 1 : Option ℕ)) ∈ Sf := by
    rw [memS]
    simp [mass, ArwMonotonicity.count, hn]
  set η0 : Sf := ⟨_, h1S⟩ with hη0
  have h00 : (0 : ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl, hδ⟩
  refine ⟨fun p => ((M p).det)⁻¹ * (M p).adjugate.mulVec b η0, ?_, fun p hp => ?_⟩
  · refine (hdets.contDiffAt.inv (hdet 0 h00)).mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact (ContDiff.sum fun j _ => (hadj η0 j).mul contDiff_const).contDiffAt
  · have h2 := congrArg (M p).adjugate.mulVec (hu p hp)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have h3 := congrFun h2 η0
    rw [Pi.smul_apply, smul_eq_mul] at h3
    show lawFrom (Np p) η0.1 y = ((M p).det)⁻¹ * (M p).adjugate.mulVec b η0
    rw [← h3, ← mul_assoc, inv_mul_cancel₀ (hdet p hp), one_mul]

/-! ### The matrices `p X` for small `p` -/

lemma good_small (X : Matrix V V ℝ) (hX : ∀ i j, 0 ≤ X i j) (hdiag : ∀ i, X i i = 0) {p q' : ℝ}
    (hp : 0 ≤ p) (hq : q' < 1) (h : ∀ i, ∑ j, (p • X) i j ≤ q') (hq0 : 0 ≤ q') :
    Good (p • X) := by
  have h0 : ∀ i j, 0 ≤ (p • X) i j := fun i j => by simpa using mul_nonneg hp (hX i j)
  have hpow : ∀ (m : ℕ) i j, 0 ≤ ((p • X) ^ m) i j := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h0 k j)
  have hrow : ∀ (m : ℕ) i, ∑ j, ((p • X) ^ m) i j ≤ q' ^ m := by
    intro m
    induction m with
    | zero => intro i; simp [Matrix.one_apply]
    | succ m ih =>
      intro i
      simp only [pow_succ (p • X), Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      calc ∑ k, ((p • X) ^ m) i k * ∑ j, (p • X) k j
          ≤ ∑ k, ((p • X) ^ m) i k * q' :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hpow m i k)
        _ ≤ q' ^ (m + 1) := by
            rw [← Finset.sum_mul, pow_succ]
            exact mul_le_mul_of_nonneg_right (ih i) hq0
  refine ⟨⟨h0, fun i => (h i).trans hq.le⟩, fun i => by simp [hdiag i], ?_⟩
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine squeeze_zero (fun m => hpow m i j) (fun m => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq)
  exact (Finset.single_le_sum (fun k _ => hpow m i k) (Finset.mem_univ j)).trans (hrow m i)

end CutAux

open CutAux in
theorem cutAgree_holds : CutAgree := by
  intro hT lam hlam V _ _ X hX hdiag ℓ n hn s g
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    show lam / (1 + lam) < 1
    rw [div_lt_one (by positivity)]
    linarith
  set N := Fintype.card V with hN
  set S := ∑ i, ∑ j, X i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hX i j
  set p0 := 1 / (4 * (1 + S)) with hp0
  have hp00 : 0 < p0 := by positivity
  have hpS : ∀ p ∈ Set.Icc 0 p0, p * S ≤ 1 / 4 := by
    intro p hp
    refine (mul_le_mul_of_nonneg_right hp.2 hS0).trans ?_
    rw [hp0, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hrow : ∀ p ∈ Set.Icc 0 p0, ∀ i, ∑ j, (p • X) i j ≤ p * S := by
    intro p hp i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hp.1
    exact Finset.single_le_sum (f := fun i => ∑ j, X i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hX i j) (Finset.mem_univ i)
  have hsub : ∀ p ∈ Set.Icc 0 p0, ∀ i, ∑ j, (p • X) i j ≤ 1 := fun p hp i =>
    (hrow p hp i).trans ((hpS p hp).trans (by norm_num))
  have hgood : ∀ p ∈ Set.Icc 0 p0, Good (p • X) := fun p hp =>
    good_small X hX hdiag hp.1 (q' := 1 / 4) (by norm_num)
      (fun i => (hrow p hp i).trans (hpS p hp)) (by norm_num)
  have hadm : ∀ p ∈ Set.Icc 0 p0, Admissible (⟨p • X, fun _ => lam⟩ : Data V) := fun p hp =>
    ⟨(hgood p hp).1.1, (hgood p hp).1.2, (hgood p hp).2.1, (hgood p hp).2.2, fun _ => hlam⟩
  have h00 : (0 : ℝ) ∈ Set.Icc 0 p0 := ⟨le_rfl, hp00.le⟩
  -- the two probabilities given the bits at time `0`
  set F : (V → Bool) → ℝ → ℝ := fun σ p => (muS (p • X) s σ (net (p • X)).Gev).toReal with hF
  obtain ⟨K, hK0, hK⟩ := diff_bound V ℓ hS0
  have hGm : ∀ x : Matrix V V ℝ, MeasurableSet (net x).Gev := fun x => AllMeas.measurableSet_Gev _
  have hGcm : ∀ x : Matrix V V ℝ, MeasurableSet (Gcut x ℓ) := by
    intro x
    have : Gcut x ℓ = win ℓ ⁻¹' (good V ℓ : Set (Cfg V ℓ)) := by
      ext om
      exact mem_Gcut_iff x ℓ om
    rw [this]
    exact measurable_win ℓ (good V ℓ).finite_toSet.measurableSet
  have hRF : ∀ σ, ∀ p ∈ Set.Icc 0 p0, |(R X s ℓ σ).eval p - F σ p| ≤ K * p ^ (ℓ + 1) := by
    intro σ p hp
    have h1 := muS_Gcut X hX hs0 hs1 ℓ σ hp.1 (hsub p hp)
    have hle : (net (p • X)).Gev ⊆ Gcut (p • X) ℓ := by
      intro om hom w hw _ hv
      obtain ⟨j, hj⟩ := hom w hw
      exact absurd (hv j) (not_le.2 hj)
    have h2 := measureReal_sdiff (μ := muS (p • X) s σ) hle (hGm _)
    have h3 := measureReal_mono (μ := muS (p • X) s σ) hle
    simp only [measureReal_def] at h2 h3
    rw [← h1]
    simp only [hF]
    rw [abs_of_nonneg (sub_nonneg.2 h3), ← h2]
    refine hK _ s σ p hp.1 (hpS p hp) fun i => ?_
    obtain ⟨o, ho⟩ : ∃ o : Letter V, o = (Option.none : Letter V) := ⟨_, rfl⟩
    have h4 : {l : Letter V | l ≠ (none : Option V)} = ({o} : Set (Letter V))ᶜ := by
      rw [ho]
      rfl
    have h5 := q_eval X hX hp.1 (hsub p hp) i o
    have h6 : (q X i o).eval p = 1 - ∑ j, (p • X) i j := by
      rw [ho]
      simp only [q, Option.elim_none, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, mul_comm]
    have h7 := hrow p hp i
    generalize rowPMF ((p • X) i) = P at h5 ⊢
    rw [h4, prob_compl_eq_one_sub (measurableSet_singleton _), h5.1,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h5.2, h6]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the tilt identity, at `t = 0` and differentiated there
  have hid : ∀ p ∈ Set.Icc 0 p0,
      (∑ σ, pw s σ * F σ p = (1 - p • X).det) ∧
      (∑ σ, pw s σ * nb σ * F σ p = (1 - p • X).det * meanW lam (p • X)) ∧
      0 ≤ meanW lam (p • X) ∧ meanW lam (p • X) ≤ N := by
    intro p hp
    set law := ArwMonotonicity.law (⟨p • X, fun _ => lam⟩ : Data V) (fun _ => 1) with hlaw
    have hsum : ∑ y, law y = 1 := sum_lawFrom (hadm p hp) _
    have hnn : ∀ y, 0 ≤ law y := fun y => lawFrom_nonneg (hadm p hp) _ y
    have key : ∀ t, ∑ σ, pw s σ * Real.exp (t * nb σ) * F σ p
        = (1 - p • X).det * ∑ y : V → Bool, law y * Real.exp (t * occ y) := by
      intro t
      have h1 := hT V (p • X) (hgood p hp) lam hlam t
      change Phi (arwSite s) (p • X) t * (1 - s + s * Real.exp t) ^ N = _ at h1
      rw [← h1]
      unfold Phi
      rw [mu_mix _ hs0 hs1 t (hGm _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hZ : (1 - s + s * Real.exp t) ^ N ≠ 0 := by
        have := mul_pos hs0 (Real.exp_pos t)
        exact pow_ne_zero _ (by linarith)
      rw [wt_eq, ← hN]
      simp only [hF]
      field_simp
    have h0 := key 0
    simp only [zero_mul, Real.exp_zero, mul_one] at h0
    rw [hsum, mul_one] at h0
    have h1 : HasDerivAt (fun t => ∑ σ, pw s σ * Real.exp (t * nb σ) * F σ p)
        (∑ σ, pw s σ * nb σ * F σ p) 0 := by
      refine HasDerivAt.fun_sum fun σ _ => ?_
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (nb σ)).exp.const_mul (pw s σ)).mul_const (F σ p)
      simpa using this
    have h2 : HasDerivAt (fun t => (1 - p • X).det * ∑ y : V → Bool, law y * Real.exp (t * occ y))
        ((1 - p • X).det * ∑ y : V → Bool, law y * occ y) 0 := by
      refine (HasDerivAt.fun_sum fun y _ => ?_).const_mul _
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (occ y : ℝ)).exp.const_mul (law y)
      simpa using this
    have h3 : (fun t => ∑ σ, pw s σ * Real.exp (t * nb σ) * F σ p)
        = fun t => (1 - p • X).det * ∑ y : V → Bool, law y * Real.exp (t * occ y) := funext key
    rw [h3] at h1
    have h4 := h1.unique h2
    have hm : meanW lam (p • X) = ∑ y : V → Bool, law y * occ y := rfl
    refine ⟨h0, by rw [h4, hm], ?_, ?_⟩
    · rw [hm]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hnn y) (Nat.cast_nonneg _)
    · rw [hm]
      have h5 : ∀ y : V → Bool, (occ y : ℝ) ≤ N := fun y => by
        exact_mod_cast (show occ y ≤ Fintype.card V from Finset.card_le_univ _)
      calc ∑ y, law y * occ y ≤ ∑ y, law y * N :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h5 y) (hnn y)
        _ = N := by rw [← Finset.sum_mul, hsum, one_mul]
  have hpw : ∑ σ : V → Bool, pw s σ = 1 := by
    simpa only [wt_zero] using sum_wt (V := V) hs0 hs1 0
  have hR0 : ∀ σ, (R X s ℓ σ).eval 0 = 1 := by
    have hRF0 : ∀ σ, (R X s ℓ σ).eval 0 = F σ 0 := by
      intro σ
      have := hRF σ 0 h00
      rw [zero_pow (Nat.succ_ne_zero ℓ), mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have hF1 : ∀ σ, F σ 0 ≤ 1 := fun σ => by
      have := measureReal_le_one (μ := muS ((0 : ℝ) • X) s σ) (s := (net ((0 : ℝ) • X)).Gev)
      exact this
    have h1 : ∑ σ, pw s σ * (1 - F σ 0) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hpw, (hid 0 h00).1, zero_smul, sub_zero, Matrix.det_one, sub_self]
    intro σ
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
      mul_nonneg (pw_pos hs0 hs1 σ).le (sub_nonneg.2 (hF1 σ))).1 h1 σ (Finset.mem_univ _)
    rw [hRF0]
    have := (mul_eq_zero.1 h2).resolve_left (pw_pos hs0 hs1 σ).ne'
    linarith
  -- the polynomials
  set B : Polynomial ℝ := ∑ σ, Polynomial.C (pw s σ) * R X s ℓ σ with hB
  set D : Polynomial ℝ := ∑ σ, Polynomial.C (pw s σ * (nb σ - N * s)) * R X s ℓ σ with hD
  set U : ℝ → Polynomial ℝ := fun t => ∑ σ, Polynomial.C (wt s σ t) * R X s ℓ σ - 1 with hU
  set T : Polynomial ℝ := ∑ m ∈ Finset.range n, (-U 0) ^ m with hTd
  set Λ : ℝ → Polynomial ℝ := fun t =>
    ∑ m ∈ Finset.range n, Polynomial.C ((-1 : ℝ) ^ m / ((m : ℝ) + 1)) * U t ^ (m + 1) with hΛ
  have hU0 : U 0 = B - 1 := by simp only [hU, hB, wt_zero]
  have hUev : ∀ t p, (U t).eval p = ∑ σ, wt s σ t * (R X s ℓ σ).eval p - 1 := by
    intro t p
    simp [hU, Polynomial.eval_finsetSum]
  have hUc : ∀ t, (U t).coeff 0 = 0 := by
    intro t
    rw [Polynomial.coeff_zero_eq_eval_zero, hUev]
    simp only [hR0, mul_one]
    rw [sum_wt hs0 hs1, sub_self]
  have hDder : ∀ σ : V → Bool, HasDerivAt (wt s σ) (pw s σ * (nb σ - N * s)) 0 :=
    fun σ => hasDerivAt_wt s σ
  have hD0 : D.coeff 0 = 0 := by
    have h1 : HasDerivAt (fun t => ∑ σ : V → Bool, wt s σ t)
        (∑ σ : V → Bool, pw s σ * (nb σ - N * s)) 0 := HasDerivAt.fun_sum fun σ _ => hDder σ
    have h2 : (fun t => ∑ σ : V → Bool, wt s σ t) = fun _ => (1 : ℝ) :=
      funext fun t => sum_wt hs0 hs1 t
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const _ _)
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [hD, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hR0, mul_one]
    exact h3
  have hUD : ∀ k, HasDerivAt (fun t => (U t).coeff k) (D.coeff k) 0 := by
    intro k
    simp only [hU, hD, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    exact (HasDerivAt.fun_sum fun σ _ => (hDder σ).mul_const _).sub_const _
  -- the derivative of the coefficient of `log`
  have hΛder : HasDerivAt (fun t => (Λ t).coeff n) ((D * T).coeff n) 0 := by
    have h1 : HasDerivAt (fun t => (Λ t).coeff n)
        (∑ m ∈ Finset.range n, (-1) ^ m / ((m : ℝ) + 1)
          * (((m + 1 : ℕ) * U 0 ^ m * D : Polynomial ℝ).coeff n)) 0 := by
      simp only [hΛ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_coeff_pow hUD m n).const_mul _
    refine h1.congr_deriv ?_
    rw [hTd, Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : ((m + 1 : ℕ) : Polynomial ℝ) * U 0 ^ m * D
        = Polynomial.C ((m : ℝ) + 1) * (U 0 ^ m * D) := by
      rw [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one, mul_assoc]
    have e2 : D * (-U 0) ^ m = Polynomial.C ((-1) ^ m) * (U 0 ^ m * D) := by
      rw [neg_pow, map_pow, map_neg, map_one]
      ring
    rw [e1, e2, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  -- small `p`
  obtain ⟨p1, hp10, hp1le, hp11, hBhalf, hdhalf⟩ : ∃ p1, 0 < p1 ∧ p1 ≤ p0 ∧ p1 ≤ 1 ∧
      (∀ p ∈ Set.Icc 0 p1, 1 / 2 ≤ B.eval p) ∧
      (∀ p ∈ Set.Icc 0 p1, 1 / 2 ≤ (1 - p • X).det) := by
    have hB0 : B.eval 0 = 1 := by
      simp only [hB, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, hR0,
        mul_one, hpw]
    have h1 : ∀ᶠ p in 𝓝 (0 : ℝ), 1 / 2 < B.eval p :=
      B.continuous.continuousAt.eventually_const_lt (by
        show 1 / 2 < B.eval 0
        rw [hB0]
        norm_num)
    have hdc : Continuous fun p : ℝ => (1 - p • X).det := by fun_prop
    have h2 : ∀ᶠ p in 𝓝 (0 : ℝ), 1 / 2 < (1 - p • X).det :=
      hdc.continuousAt.eventually_const_lt (by
        show 1 / 2 < (1 - (0 : ℝ) • X).det
        rw [zero_smul, sub_zero, Matrix.det_one]
        norm_num)
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    have hmem : ∀ p ∈ Set.Icc 0 (min (min p0 1) (ε / 2)), dist p 0 < ε := by
      intro p hp
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1]
      exact lt_of_le_of_lt (hp.2.trans (min_le_right _ _)) (by linarith)
    exact ⟨min (min p0 1) (ε / 2), lt_min (lt_min hp00 one_pos) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      fun p hp => (h (hmem p hp)).1.le, fun p hp => (h (hmem p hp)).2.le⟩
  have h01 : (0 : ℝ) ∈ Set.Icc 0 p1 := ⟨le_rfl, hp10.le⟩
  have hsmall : ∀ p ∈ Set.Icc 0 p1, p ∈ Set.Icc 0 p0 := fun p hp => ⟨hp.1, hp.2.trans hp1le⟩
  obtain ⟨cU, hcU0, hcU⟩ := poly_bound (U 0) (hUc 0)
  obtain ⟨cD, hcD0, hcD⟩ := poly_bound D hD0
  have h01' : ∀ p ∈ Set.Icc 0 p1, p ∈ Set.Icc (0 : ℝ) 1 := fun p hp => ⟨hp.1, hp.2.trans hp11⟩
  have hpow : ∀ p ∈ Set.Icc 0 p1, p ^ (ℓ + 1) ≤ p ^ (n + 1) := fun p hp =>
    pow_le_pow_of_le_one hp.1 (h01' p hp).2 (by omega)
  -- the two sums against `det` and `det * meanW`
  have hBd : ∀ p ∈ Set.Icc 0 p1, |B.eval p - (1 - p • X).det| ≤ K * p ^ (ℓ + 1) := by
    intro p hp
    have h1 := (hid p (hsmall p hp)).1
    have e : B.eval p - (1 - p • X).det = ∑ σ, pw s σ * ((R X s ℓ σ).eval p - F σ p) := by
      simp only [hB, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, mul_sub,
        Finset.sum_sub_distrib, h1]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σ, |pw s σ * ((R X s ℓ σ).eval p - F σ p)|
        ≤ ∑ σ : V → Bool, pw s σ * (K * p ^ (ℓ + 1)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [abs_mul, abs_of_pos (pw_pos hs0 hs1 σ)]
          exact mul_le_mul_of_nonneg_left (hRF σ p (hsmall p hp)) (pw_pos hs0 hs1 σ).le
      _ = K * p ^ (ℓ + 1) := by rw [← Finset.sum_mul, hpw, one_mul]
  have hAd : ∀ p ∈ Set.Icc 0 p1, |D.eval p + N * s * B.eval p
      - (1 - p • X).det * meanW lam (p • X)| ≤ N * (K * p ^ (ℓ + 1)) := by
    intro p hp
    have h1 := (hid p (hsmall p hp)).2.1
    have e : D.eval p + N * s * B.eval p - (1 - p • X).det * meanW lam (p • X)
        = ∑ σ, pw s σ * nb σ * ((R X s ℓ σ).eval p - F σ p) := by
      rw [← h1]
      simp only [hB, hD, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hKp : 0 ≤ K * p ^ (ℓ + 1) := mul_nonneg hK0 (pow_nonneg hp.1 _)
    calc ∑ σ, |pw s σ * nb σ * ((R X s ℓ σ).eval p - F σ p)|
        ≤ ∑ σ : V → Bool, pw s σ * (N * (K * p ^ (ℓ + 1))) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos (pw_pos hs0 hs1 σ), abs_of_nonneg (nb_nonneg σ),
            mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pw_pos hs0 hs1 σ).le
          exact mul_le_mul (nb_le σ) (hRF σ p (hsmall p hp)) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = N * (K * p ^ (ℓ + 1)) := by rw [← Finset.sum_mul, hpw, one_mul]
  -- `meanW`
  have hmean : coef (fun y => meanW lam (y • X)) n = (Polynomial.C (N * s) + D * T).coeff n := by
    choose H hH hHeq using fun y => law_smooth X lam hp00.le hadm y
    set G : ℝ → ℝ := fun p => ∑ y : V → Bool, H y p * occ y with hG
    have hfG : ∀ p ∈ Set.Icc 0 p1, meanW lam (p • X) = G p := by
      intro p hp
      exact Finset.sum_congr rfl fun y _ => by rw [← hHeq y p (hsmall p hp)]
    have hGs : ContDiffAt ℝ ∞ G 0 :=
      ContDiffAt.sum fun y _ => (hH y).mul contDiffAt_const
    refine coef_eq_coeff (C := 4 * N * K + 2 * (cD * cU ^ n)) hp10 hfG hGs fun p hp => ?_
    set M := meanW lam (p • X) with hM
    have hM' := (hid p (hsmall p hp)).2.2
    rw [← hfG p hp, ← hM]
    set b := B.eval p with hb
    set d := (1 - p • X).det with hd
    have hb2 : 1 / 2 ≤ b := hBhalf p hp
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) hb2
    have hKp : 0 ≤ K * p ^ (ℓ + 1) := mul_nonneg hK0 (pow_nonneg hp.1 _)
    have hgeo : b * T.eval p = 1 - (-(U 0).eval p) ^ n := by
      have h1 : (1 - -U 0) * T = 1 - (-U 0) ^ n := mul_neg_geom_sum (-U 0) n
      have h2 := congrArg (Polynomial.eval p) h1
      rw [sub_neg_eq_add, hU0] at h2
      simp only [add_sub_cancel, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_neg] at h2
      rw [hb, hU0, Polynomial.eval_sub, Polynomial.eval_one]
      exact h2
    have hsplit : M - (Polynomial.C (N * s) + D * T).eval p
        = (M * (b - d) + (d * M - (D.eval p + N * s * b))) / b
          + D.eval p * (-(U 0).eval p) ^ n / b := by
      have e : (-(U 0).eval p) ^ n = 1 - b * T.eval p := by rw [hgeo]; ring
      rw [e, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul]
      field_simp
      ring
    rw [hsplit]
    have h1 : |(M * (b - d) + (d * M - (D.eval p + N * s * b))) / b|
        ≤ 4 * N * K * p ^ (n + 1) := by
      rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
      have h2 : |M * (b - d)| ≤ N * (K * p ^ (ℓ + 1)) := by
        rw [abs_mul, abs_of_nonneg hM'.1]
        exact mul_le_mul hM'.2 (hBd p hp) (abs_nonneg _) (Nat.cast_nonneg _)
      have h3 : |d * M - (D.eval p + N * s * b)| ≤ N * (K * p ^ (ℓ + 1)) := by
        rw [abs_sub_comm]
        exact hAd p hp
      refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
      have h4 : (N : ℝ) * (K * p ^ (ℓ + 1)) ≤ N * (K * p ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow p hp) hK0) (Nat.cast_nonneg _)
      have h5 : 0 ≤ (N : ℝ) * (K * p ^ (n + 1)) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK0 (pow_nonneg hp.1 _))
      nlinarith [mul_le_mul_of_nonneg_left hb2 h5]
    have h6 : |D.eval p * (-(U 0).eval p) ^ n / b| ≤ 2 * (cD * cU ^ n) * p ^ (n + 1) := by
      rw [abs_div, abs_of_pos hb0, div_le_iff₀ hb0, abs_mul, abs_pow, abs_neg]
      have h7 : |D.eval p| * |(U 0).eval p| ^ n ≤ (cD * p) * (cU * p) ^ n :=
        mul_le_mul (hcD p (h01' p hp)) (pow_le_pow_left₀ (abs_nonneg _) (hcU p (h01' p hp)) n)
          (pow_nonneg (abs_nonneg _) _) (mul_nonneg hcD0 hp.1)
      have h8 : (cD * p) * (cU * p) ^ n = cD * cU ^ n * p ^ (n + 1) := by
        rw [mul_pow, pow_succ]
        ring
      have h9 : 0 ≤ cD * cU ^ n * p ^ (n + 1) :=
        mul_nonneg (mul_nonneg hcD0 (pow_nonneg hcU0 _)) (pow_nonneg hp.1 _)
      nlinarith [mul_le_mul_of_nonneg_left hb2 h9]
    refine (abs_add_le _ _).trans ((add_le_add h1 h6).trans (le_of_eq ?_))
    ring
  -- `log` of the cut probability
  have hlog : ∀ (t p : ℝ), |(U t).eval p| ≤ 1 / 2 →
      |Real.log (1 + (U t).eval p) - (Λ t).eval p| ≤ 2 * |(U t).eval p| ^ (n + 1) := by
    intro t p h
    set u := (U t).eval p with hu
    have h1 := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) n
    have e : ∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1) = -(Λ t).eval p := by
      simp only [hΛ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, ← hu, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_pow, pow_succ (-1 : ℝ)]
      ring
    rw [e, sub_neg_eq_add, abs_neg, neg_add_eq_sub] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (abs_nonneg u) (n + 1)]
  have hUsmall : ∀ t, ∃ p2, 0 < p2 ∧ p2 ≤ p1 ∧ ∃ c, 0 ≤ c ∧ ∀ p ∈ Set.Icc 0 p2,
      |(U t).eval p| ≤ c * p ∧ |(U t).eval p| ≤ 1 / 2 := by
    intro t
    obtain ⟨c, hc0, hc⟩ := poly_bound (U t) (hUc t)
    refine ⟨min p1 (1 / (2 * (c + 1))), lt_min hp10 (by positivity), min_le_left _ _, c, hc0,
      fun p hp => ?_⟩
    have h1 : p ∈ Set.Icc 0 p1 := ⟨hp.1, hp.2.trans (min_le_left _ _)⟩
    have h2 := hc p (h01' p h1)
    refine ⟨h2, h2.trans ?_⟩
    have h3 : p ≤ 1 / (2 * (c + 1)) := hp.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith [hp.1]
  have hg : ∀ t, g t = (Λ t).coeff n := by
    intro t
    obtain ⟨p2, hp20, hp21, c, hc0, hc⟩ := hUsmall t
    have h02 : (0 : ℝ) ∈ Set.Icc 0 p2 := ⟨le_rfl, hp20.le⟩
    have h0 : (U t).eval 0 = 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hUc]
    refine coef_eq_coeff (G := fun p => Real.log (1 + (U t).eval p)) (C := 2 * c ^ (n + 1)) hp20
      (fun p hp => ?_) ?_ fun p hp => ?_
    · have h1 : p ∈ Set.Icc 0 p0 := hsmall p ⟨hp.1, hp.2.trans hp21⟩
      congr 1
      unfold Phic
      rw [mu_mix _ hs0 hs1 t (hGcm _), hUev, add_sub_cancel]
      exact Finset.sum_congr rfl fun σ _ => by
        rw [muS_Gcut X hX hs0 hs1 ℓ σ h1.1 (hsub p h1)]
    · refine (contDiffAt_const.add ((U t).contDiff_aeval (𝕜 := ℝ) ∞).contDiffAt).log ?_
      change (1 : ℝ) + (U t).eval 0 ≠ 0
      rw [h0, add_zero]
      exact one_ne_zero
    · refine (hlog t p (hc p hp).2).trans ?_
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hc p hp).1 _)
        zero_le_two
  have hgfun : g = fun t => (Λ t).coeff n := funext hg
  have hgder : HasDerivAt g ((D * T).coeff n) 0 := by
    rw [hgfun]
    exact hΛder
  refine ⟨hgder.differentiableAt, ?_, ?_⟩
  · rw [hmean, hgder.deriv, Polynomial.coeff_add, Polynomial.coeff_C, mul_comm s]
  · -- `g 0` is the coefficient of `log det`
    obtain ⟨p2, hp20, hp21, c, hc0, hc⟩ := hUsmall 0
    rw [hg 0]
    refine (coef_eq_coeff (G := fun p => Real.log (1 - p • X).det)
      (C := 2 * K + 2 * c ^ (n + 1)) hp20 (fun _ _ => rfl) ?_ fun p hp => ?_).symm
    · have hds : ContDiff ℝ ∞ fun p : ℝ => (1 - p • X).det := by
        refine det_smooth fun i j => ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      refine hds.contDiffAt.log ?_
      rw [zero_smul, sub_zero, Matrix.det_one]
      exact one_ne_zero
    · have hp' : p ∈ Set.Icc 0 p1 := ⟨hp.1, hp.2.trans hp21⟩
      set d := (1 - p • X).det with hd
      set b := B.eval p with hb
      have hb2 : 1 / 2 ≤ b := hBhalf p hp'
      have hd2 : 1 / 2 ≤ d := hdhalf p hp'
      have hbU : b = 1 + (U 0).eval p := by
        rw [hb, hU0, Polynomial.eval_sub, Polynomial.eval_one]
        ring
      have hlip : ∀ u v : ℝ, 1 / 2 ≤ u → 1 / 2 ≤ v → Real.log u - Real.log v ≤ 2 * |u - v| := by
        intro u v hu hv
        have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
        have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
        rw [← Real.log_div hu0.ne' hv0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hu0 hv0)).trans ?_
        rw [div_sub_one hv0.ne', div_le_iff₀ hv0]
        nlinarith [le_abs_self (u - v), abs_nonneg (u - v)]
      have h1 : |Real.log d - Real.log b| ≤ 2 * |d - b| := by
        rw [abs_le]
        have h2 := hlip d b hd2 hb2
        have h3 := hlip b d hb2 hd2
        rw [abs_sub_comm b d] at h3
        constructor <;> linarith
      have h4 : |d - b| ≤ K * p ^ (n + 1) := by
        rw [abs_sub_comm]
        exact (hBd p hp').trans (mul_le_mul_of_nonneg_left (hpow p hp') hK0)
      have h5 : |Real.log b - (Λ 0).eval p| ≤ 2 * c ^ (n + 1) * p ^ (n + 1) := by
        rw [hbU]
        refine (hlog 0 p (hc p hp).2).trans ?_
        rw [mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hc p hp).1 _)
          zero_le_two
      calc |Real.log d - (Λ 0).eval p|
          ≤ |Real.log d - Real.log b| + |Real.log b - (Λ 0).eval p| := abs_sub_le _ _ _
        _ ≤ 2 * (K * p ^ (n + 1)) + 2 * c ^ (n + 1) * p ^ (n + 1) :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 zero_le_two)) h5
        _ = (2 * K + 2 * c ^ (n + 1)) * p ^ (n + 1) := by ring

end ArwHighDim
