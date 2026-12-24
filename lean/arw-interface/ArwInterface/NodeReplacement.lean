/-
The values of `(S_n, B_n)` at a point `x` are close to `(S*_n, B_n)` at the node left of `x`.
The interpolation lies between two consecutive nodes, and the sums over the random numbers of signs
may be replaced by sums over the deterministic numbers of signs.
-/
import ArwInterface.SpatialModel
import ArwInterface.InterpBasic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology unitInterval

namespace ArwInterface

open Process

namespace NodeReplace

/-- At `x` the interpolation differs from the value at the node left of `x` by at most one
increment between consecutive nodes. -/
private lemma interp_sub_node (n : ℕ) (x : I) : ∃ j ≤ n, ∃ θ : ℝ, |θ| ≤ 1 ∧ ∀ y : ℕ → ℝ,
    interp n y x - y ⌊((n : ℝ) + 1) * x⌋₊ = θ * (y (j + 1) - y j) := by
  have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * x := mul_nonneg (by positivity) x.2.1
  have h1 : ((n : ℝ) + 1) * x ≤ n + 1 := mul_le_of_le_one_right (by positivity) x.2.2
  have hk1 := Nat.floor_le h0
  have hk2 := Nat.lt_floor_add_one (((n : ℝ) + 1) * x)
  have hlin := interp_basic_holds.1
  rcases le_or_gt ⌊((n : ℝ) + 1) * x⌋₊ n with h | h
  · refine ⟨_, h, ((n : ℝ) + 1) * x - ⌊((n : ℝ) + 1) * x⌋₊, ?_, fun y => ?_⟩
    · rw [abs_le]
      constructor <;> linarith
    · rw [hlin n y _ h x hk1 hk2.le]
      ring
  · have hk : ⌊((n : ℝ) + 1) * x⌋₊ = n + 1 := by
      have : ⌊((n : ℝ) + 1) * x⌋₊ ≤ n + 1 := Nat.floor_le_of_le (by push_cast; exact h1)
      omega
    have ht : ((n : ℝ) + 1) * x = n + 1 := by
      refine le_antisymm h1 ?_
      rw [hk] at hk1
      exact_mod_cast hk1
    refine ⟨n, le_rfl, 0, by simp, fun y => ?_⟩
    rw [hk, hlin n y n le_rfl x (by rw [ht]; linarith) (by rw [ht]), ht]
    ring

/-- The interpolation is close to the node value if the increments of the node values are. -/
private lemma node_close {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (x : I)
    (v : ℕ → Ω → ℝ) (C : ℝ)
    (h : ∀ k l : ℕ, k < l → l ≤ n + 1 → MemLp (fun ω => v l ω - v k ω) 2 μ ∧
      eLpNorm (fun ω => v l ω - v k ω) 2 μ
        ≤ ENNReal.ofReal (C * (((l : ℝ) - k) / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ))) :
    eLpNorm (fun ω => interp n (fun i => v i ω) x - v ⌊((n : ℝ) + 1) * x⌋₊ ω) 2 μ
        ≤ ENNReal.ofReal (C * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨j, hj, θ, hθ, hy⟩ := interp_sub_node n x
  obtain ⟨hm, hb⟩ := h j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_succ hj)
  have e : (fun ω => interp n (fun i => v i ω) x - v ⌊((n : ℝ) + 1) * x⌋₊ ω)
      = fun ω => θ * (v (j + 1) ω - v j ω) := funext fun ω => hy fun i => v i ω
  rw [e]
  refine (eLpNorm_mono (hm.aestronglyMeasurable.const_mul θ) fun ω => ?_).trans (hb.trans_eq ?_)
  · rw [norm_mul, Real.norm_eq_abs θ]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ
  · rw [Nat.cast_add_one, add_sub_cancel_left]

private lemma measurable_signSum (Φ : Process) (hΦ : Basic Φ) (n j N : ℕ) :
    Measurable fun ω => ∑ k ∈ Finset.range N, Φ.sig n j k ω :=
  Finset.measurable_sum _ fun k _ => (hΦ n).2.2.1 j k

private lemma measurable_M (Φ : Process) (hΦ : Basic Φ) (n j : ℕ) : Measurable (Φ.M n j) := by
  have hF : Measurable fun q : ℕ × Φ.Ω n => ∑ k ∈ Finset.range q.1, Φ.sig n j k q.2 :=
    measurable_from_prod_countable_right fun N => measurable_signSum Φ hΦ n j N
  exact hF.comp (((hΦ n).2.1 j).1.prodMk measurable_id)

private lemma measurable_sNode (Φ : Process) (hΦ : Basic Φ) (n i : ℕ) :
    Measurable (sNode Φ n i) :=
  (Finset.measurable_sum _ fun j _ =>
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp (measurable_M Φ hΦ n j)).div_const _

private lemma measurable_sStar (Φ : Process) (hΦ : Basic Φ) (n i : ℕ) :
    Measurable (sStar Φ n i) :=
  (Finset.measurable_sum _ fun j _ =>
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp
      (measurable_signSum Φ hΦ n j (mNat n j))).div_const _

/-- The random numbers of signs may be replaced by the deterministic ones. -/
private lemma sign_close (Φ : Process) (hΦ : Basic Φ) (hr : Replacement Φ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
      ∫ ω, |(Φ.u n i ω : ℝ) - m n i| ∂Φ.P n ≤ C * (m n i / Real.sqrt n))
    (n k : ℕ) (hn : 1 ≤ n) :
    eLpNorm (fun ω => sNode Φ n k ω - sStar Φ n k ω) 2 (Φ.P n)
      ≤ (ENNReal.ofReal (C / Real.sqrt n)) ^ (1 / 2 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := (n : ℝ) ^ ((3 : ℝ) / 2) with hc
  have hc2 : c ^ 2 = (n : ℝ) ^ 3 := by
    rw [hc, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 3]
    norm_num
  set b : ℕ → ℝ := fun j => if j ≤ k then c⁻¹ else 0 with hb
  have hI : Finset.Icc 1 (min k n) = (Finset.Icc 1 n).filter (· ≤ k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    omega
  have e : (fun ω => sNode Φ n k ω - sStar Φ n k ω)
      = fun ω => ∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω) := by
    funext ω
    unfold sNode sStar
    rw [← hc, hI, Finset.sum_filter, Finset.sum_filter, ← sub_div, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hb]
    split_ifs <;> ring
  obtain ⟨hint, heq⟩ := hr n b
  have hle : ∫ ω, (∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) ^ 2 ∂Φ.P n
      ≤ C / Real.sqrt n := by
    rw [heq]
    have hterm : ∀ j ∈ Finset.Icc 1 n, b j ^ 2 * ∫ ω, |(Φ.u n j ω : ℝ) - m n j| ∂Φ.P n
        ≤ ((n : ℝ) ^ 3)⁻¹ * (C * ((n : ℝ) ^ 2 / Real.sqrt n)) := by
      intro j hj
      have hj' := Finset.mem_Icc.1 hj
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj'.1
      have h2 : (j : ℝ) ≤ n := by exact_mod_cast hj'.2
      have hm : m n j ≤ (n : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul h2 (by linarith) (by linarith) hn0.le
      have hbj : b j ^ 2 ≤ ((n : ℝ) ^ 3)⁻¹ := by
        simp only [hb]
        split_ifs
        · rw [inv_pow, hc2]
        · rw [zero_pow two_ne_zero]
          positivity
      refine mul_le_mul hbj ((hd n j hj).trans ?_) (integral_nonneg fun _ => abs_nonneg _)
        (by positivity)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg _)) hC
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  have hsq : ∀ f : Φ.Ω n → ℝ, AEStronglyMeasurable f (Φ.P n) →
      Integrable (fun ω => f ω ^ 2) (Φ.P n) →
      eLpNorm f 2 (Φ.P n) = (ENNReal.ofReal (∫ ω, f ω ^ 2 ∂Φ.P n)) ^ (1 / 2 : ℝ) := by
    intro f hfm hf
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hfm,
      ENNReal.toReal_ofNat,
      ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hms : AEStronglyMeasurable
      (fun ω => ∑ j ∈ Finset.Icc 1 n, b j * ((Φ.M n j ω : ℝ) - Φ.Mstar n j ω)) (Φ.P n) :=
    e ▸ ((measurable_sNode Φ hΦ n k).sub (measurable_sStar Φ hΦ n k)).aestronglyMeasurable
  rw [e, hsq _ hms hint]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)

end NodeReplace

open NodeReplace in
/-- At every point the two random functions are close to their values with deterministic numbers
of signs at the node left of the point. -/
theorem nodeReplacement_holds : NodeReplacement := by
  intro Φ hΦ hr ⟨C, hC⟩ hS hB x
  obtain ⟨CS, _, hCS⟩ := hS 2 le_rfl
  obtain ⟨CB, _, hCB⟩ := hB 2 le_rfl
  simp only [ENNReal.ofReal_ofNat] at hCS hCB
  have hdev : ∀ n : ℕ, ∀ i ∈ Finset.Icc 1 n,
      ∫ ω, |(Φ.u n i ω : ℝ) - m n i| ∂Φ.P n ≤ max C 0 * (m n i / Real.sqrt n) := by
    intro n i hi
    have hi' := Finset.mem_Icc.1 hi
    have h2 : (i : ℝ) ≤ n := by exact_mod_cast hi'.2
    have hm : 0 ≤ m n i := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact (hC n i hi).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hm (Real.sqrt_nonneg _)))
  have hrate : ∀ A : ℝ,
      Tendsto (fun n : ℕ => ENNReal.ofReal (A * (1 / ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    intro A
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := 1 / 2) (Or.inr (by norm_num))).const_mul A
    rw [Real.zero_rpow (by norm_num), mul_zero] at h
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  constructor
  · have hstar : Tendsto (fun n : ℕ => (ENNReal.ofReal (max C 0 / Real.sqrt n)) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => max C 0 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h' := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (ENNReal.ofReal 0)
      rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at h'
      exact h'.comp (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using (hrate CS).add hstar)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have b1 := node_close (Φ.P n) n x (fun i => sNode Φ n i) CS (hCS n hn)
    have b2 := sign_close Φ hΦ hr (max C 0) (le_max_right _ _) hdev n ⌊((n : ℝ) + 1) * x⌋₊ hn
    have e : (fun ω => sPath Φ n ω x - sStar Φ n ⌊((n : ℝ) + 1) * x⌋₊ ω)
        = (fun ω => interp n (fun i => sNode Φ n i ω) x - sNode Φ n ⌊((n : ℝ) + 1) * x⌋₊ ω)
          + fun ω => sNode Φ n ⌊((n : ℝ) + 1) * x⌋₊ ω - sStar Φ n ⌊((n : ℝ) + 1) * x⌋₊ ω := by
      funext ω
      simp only [sPath, Pi.add_apply]
      ring
    rw [e]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add b1 b2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hrate CB)
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact node_close (Φ.P n) n x (fun i => bNode Φ n i) CB (hCB n hn)

end ArwInterface
