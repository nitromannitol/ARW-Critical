/-
The Laplace transform of the size of the truncated tree on the scale `n`.

With no killing the tree has `1 + J` vertices, where `J` counts the emitted jumps. Its states form
a branching tree, so `E (1 - e^{-z (1 + J)})` is `ν₀ · q_z`, and the projected equation for `q_z`
becomes a quadratic equation for `√n v` in the limit.
-/
import HighDimSeeded.Proofs.PerronZero
import HighDimSeeded.Proofs.PerronAsm
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.MeasTree
import HighDimSeeded.Proofs.GWFix

set_option autoImplicit false

open Filter Matrix MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped Topology ENNReal

namespace ArwHighDim.Seeded

namespace BranchLaplace

/-! ## The size of the tree -/

lemma ae_retained (d : ℕ) (lam r : ℝ) :
    ∀ᵐ ω ∂marksLaw d lam r 1, ∀ k, (ω k).2.2.2 = true := by
  refine ae_all_iff.2 fun k => ?_
  have h1 : ∀ᵐ b ∂coin01 1, b = true := by
    rw [ae_iff]
    simp [coin01, coin]
  have h2 : ∀ᵐ m ∂markLaw d lam r 1, m.2.2.2 = true := by
    unfold markLaw
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h1))
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw d lam r 1)
    k).quasiMeasurePreserving.ae h2

variable {d : ℕ} (seed : Bool) (h : ℕ∞) (ω : Marks d)

lemma alive_zero : Alive seed h ω 0 := by
  unfold Alive
  rw [data]
  simp

lemma alive_child (hret : ∀ k, (ω k).2.2.2 = true) (p c : ℕ) (hc : c < 2) :
    Alive seed h ω (2 * p + 1 + c) ↔ Alive seed h ω p ∧ c < emitted seed h ω p := by
  have h1 : parent (2 * p + 1 + c) = p := by unfold parent; omega
  have h2 : childNo (2 * p + 1 + c) = c := by unfold childNo; omega
  unfold Alive emitted
  conv_lhs => rw [data]
  simp only [dite_eq_right (show 2 * p + 1 + c ≠ 0 by omega), h1, h2, hret, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  have := Bool.toNat_le (ω p).2.1
  omega

open scoped Classical in
lemma tsum_alive (hret : ∀ k, (ω k).2.2.2 = true) :
    (∑' k, if Alive seed h ω k then (1 : ℝ≥0∞) else 0) = 1 + jumpTotal seed h ω := by
  rw [tsum_eq_zero_add' ENNReal.summable, ite_eq_left (alive_zero seed h ω)]
  congr 1
  rw [← (Nat.divModEquiv 2).symm.tsum_eq fun j =>
      if Alive seed h ω (j + 1) then (1 : ℝ≥0∞) else 0, ENNReal.tsum_prod']
  unfold jumpTotal
  refine tsum_congr fun p => ?_
  rw [tsum_fintype, Fin.sum_univ_two]
  have e : ∀ c : Fin 2, (Nat.divModEquiv 2).symm (p, c) + 1 = 2 * p + 1 + c.val := by
    intro c
    show p * 2 + c.val + 1 = 2 * p + 1 + c.val
    omega
  rw [e, e]
  rw [Fin.val_zero, Fin.val_one]
  simp only [alive_child seed h ω hret p 0 two_pos, alive_child seed h ω hret p 1 one_lt_two]
  have h2 : emitted seed h ω p ≤ 2 := by
    unfold emitted
    have := Bool.toNat_le (data seed h ω p).2
    omega
  by_cases ha : Alive seed h ω p
  · simp only [ha, true_and, ite_true]
    obtain h0 | h0 | h0 : emitted seed h ω p = 0 ∨ emitted seed h ω p = 1 ∨
        emitted seed h ω p = 2 := by omega
    all_goals simp [h0, one_add_one_eq_two]
  · simp [ha]

/-! ## The branching tree of states -/

variable {m : ℕ}

instance : DiscreteMeasurableSpace (Option (State m)) := ⟨fun _ => trivial⟩

instance : DiscreteMeasurableSpace (Off (State m)) := ⟨fun _ => trivial⟩

instance : Countable (Off (State m)) :=
  inferInstanceAs (Countable (Option (State m) × Option (State m)))

lemma measurable_gwType (t : State m) (k : ℕ) :
    Measurable fun ξ : ℕ → State m → Off (State m) => gwType t ξ k :=
  GWTree.measurable_gwType t k

lemma isProbabilityMeasure_gwLaw {off : State m → Option (State m) × Option (State m) → ℝ}
    (hoff : IsOff off) : IsProbabilityMeasure (gwLaw off) := by
  have h1 : ∀ t : State m, IsProbabilityMeasure (∑ c : Option (State m) × Option (State m),
      ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c) := by
    intro t
    constructor
    have h2 : ∀ c : Option (State m) × Option (State m),
        (ENNReal.ofReal (off t c) • Measure.dirac (α := Off (State m)) c) Set.univ
          = ENNReal.ofReal (off t c) := fun c => by
      rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ (α := Off (State m)) c),
        smul_eq_mul, mul_one]
    rw [Measure.coe_finsetSum, Finset.sum_apply, Finset.sum_congr rfl fun c _ => h2 c,
      ← ENNReal.ofReal_sum_of_nonneg fun c _ => hoff.1 t c, hoff.2 t, ENNReal.ofReal_one]
  unfold gwLaw
  infer_instance

/-- The number of vertices of a tree of states. -/
noncomputable def size (x : ℕ → Option (State m)) : ℝ≥0∞ :=
  ∑' k, if (x k).isSome = true then 1 else 0

lemma measurable_size : Measurable (size (m := m)) :=
  Measurable.tsum fun k =>
    (measurable_of_countable fun o : Option (State m) =>
      if o.isSome = true then (1 : ℝ≥0∞) else 0).comp (measurable_pi_apply k)

lemma measurable_expNeg (z : ℝ) : Measurable (expNeg z) :=
  Measurable.ite (measurableSet_singleton ⊤) measurable_const
    (measurable_const.mul ENNReal.measurable_toReal).exp

lemma expNeg_mem {z : ℝ} (hz : 0 ≤ z) (X : ℝ≥0∞) : expNeg z X ∈ Set.Icc (0 : ℝ) 1 := by
  unfold expNeg
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
      (by have := mul_nonneg hz X.toReal_nonneg; linarith)⟩

lemma integrable_one_sub_expNeg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {z : ℝ} (hz : 0 ≤ z) {X : α → ℝ≥0∞} (hX : Measurable X) :
    Integrable (fun a => 1 - expNeg z (X a)) μ := by
  refine Integrable.of_bound (C := 1)
    (measurable_const.sub ((measurable_expNeg z).comp hX)).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  have := expNeg_mem hz (X a)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

lemma expNeg_shift {z : ℝ} (hz : 0 ≤ z) (J : ℝ≥0∞) :
    0 ≤ expNeg z J - expNeg z (1 + J) ∧ expNeg z J - expNeg z (1 + J) ≤ z := by
  by_cases hJ : J = ⊤
  · subst hJ
    simp [expNeg, hz]
  have h1 : expNeg z (1 + J) = expNeg z J * Real.exp (-z) := by
    unfold expNeg
    rw [ite_eq_right (by simp [hJ]), ite_eq_right hJ, ENNReal.toReal_add ENNReal.one_ne_top hJ,
      ENNReal.toReal_one, ← Real.exp_add]
    congr 1
    ring
  have h2 := expNeg_mem hz J
  have h3 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.add_one_le_exp (-z)
  have h5 : expNeg z J - expNeg z (1 + J) = expNeg z J * (1 - Real.exp (-z)) := by
    rw [h1]; ring
  rw [h5]
  refine ⟨mul_nonneg h2.1 (by linarith), ?_⟩
  exact (mul_le_of_le_one_left (by linarith) h2.2).trans (by linarith)

lemma tsum_genSum (t : State m) (ξ : ℕ → State m → Off (State m)) :
    (∑' n : ℕ, ENNReal.ofReal (genSum t ξ (fun _ => 1) n)) = size (gwType t ξ) :=
  (GWTree.tsum_genSum t ξ).trans (tsum_congr fun k => by cases gwType t ξ k <;> simp)

/-! ## Measurability: a vertex depends on finitely many marks -/

export ArwHighDim.Seeded (data_eq agree_pos_data measurable_of_agree)

lemma measurable_vstate (seed : Bool) (h d v : ℕ) :
    Measurable fun ω : Marks d => vstate seed h ω v := by
  classical
  set K := max v ((Finset.range (2 ^ h - 1)).sup fun j => 2 * (j + v * 2 ^ gen j) + 2) with hK
  refine measurable_of_agree _ K fun ω ω' hω => ?_
  have A : ∀ k ≤ K, data seed h ω k = data seed h ω' k ∧ ω k = ω' k ∧ pos ω k = pos ω' k := by
    intro k hk
    have H := agree_pos_data seed h ω ω' k fun i hi => hω i (hi.trans hk)
    exact ⟨H.2, hω k hk, H.1⟩
  have hAl : ∀ k ≤ K, Alive seed h ω k = Alive seed h ω' k := fun k hk => by
    unfold Alive; rw [(A k hk).1]
  have hraw : (fun j : Fin (2 ^ h - 1) => vraw h seed h ω v j.val)
      = fun j : Fin (2 ^ h - 1) => vraw h seed h ω' v j.val := by
    funext ⟨j, hj⟩
    exact vraw_agree_lt h seed h ω ω' v K j
      (le_max_of_le_right (Finset.le_sup (f := fun j => 2 * (j + v * 2 ^ gen j) + 2)
        (Finset.mem_range.2 hj))) hω
  have hv : Alive seed h ω v = Alive seed h ω' v := hAl v (le_max_left _ _)
  unfold vstate
  simp only [hraw, hv]

/-! ## The quadratic equation -/

lemma tendsto_root {c a T : ℝ} (hc : 0 < c) (hT : 0 < T) {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 a)) (hw0 : ∀ᶠ n in atTop, 0 ≤ w n)
    (heq : ∀ η > 0, ∀ᶠ n in atTop, |c * w n ^ 2 - T - g n * w n| ≤ η * (T + w n ^ 2)) :
    (∃ B : ℝ, ∀ᶠ n in atTop, w n ≤ B) ∧
      Tendsto w atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * c * T)) / (2 * c))) := by
  set K : ℝ := T * (1 + c / 2) + (|a| + 1) with hK
  have hK0 : 0 < K := by positivity
  set B : ℝ := max 1 (2 * K / c) with hB
  have hbound : ∀ᶠ n in atTop, w n ≤ B := by
    filter_upwards [heq (c / 2) (by positivity), hw0,
      hg.abs.eventually_le_const (lt_add_one |a|)] with n h1 h2 h3
    by_contra hcon
    have hwB : B < w n := not_le.1 hcon
    have hw1 : 1 < w n := lt_of_le_of_lt (le_max_left _ _) hwB
    have h4 := (abs_le.1 h1).2
    have h5 : g n * w n ≤ (|a| + 1) * w n :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) h2
    have h6 : T * (1 + c / 2) ≤ T * (1 + c / 2) * w n :=
      le_mul_of_one_le_right (by positivity) hw1.le
    have h7 : c / 2 * w n * w n ≤ K * w n := by
      rw [hK]; nlinarith
    have h8 := le_of_mul_le_mul_right h7 (by linarith)
    have h9 : w n ≤ 2 * K / c := by
      rw [le_div_iff₀ hc]; linarith
    exact absurd (h9.trans (le_max_right _ _)) hcon
  refine ⟨⟨B, hbound⟩, ?_⟩
  set e : ℕ → ℝ := fun n => c * w n ^ 2 - T - g n * w n with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hpos : 0 < T + B ^ 2 + 1 := by positivity
    filter_upwards [heq (ε / (T + B ^ 2 + 1)) (div_pos hε hpos), hbound, hw0] with n h1 h2 h3
    rw [Real.dist_eq, sub_zero]
    refine h1.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    refine mul_lt_mul_of_pos_left ?_ hε
    have := pow_le_pow_left₀ h3 h2 2
    linarith
  have hlim : Tendsto (fun n => (g n + Real.sqrt (g n ^ 2 + 4 * c * (T + e n))) / (2 * c))
      atTop (𝓝 ((a + Real.sqrt (a ^ 2 + 4 * c * (T + 0))) / (2 * c))) :=
    (hg.add ((hg.pow 2).add ((he0.const_add T).const_mul (4 * c))).sqrt).div_const _
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw0, he0.eventually_const_lt (neg_lt_zero.2 hT)] with n h1 h2
  have h3 : c * w n ^ 2 - g n * w n = T + e n := by simp only [he]; ring
  have h4 : 0 ≤ 2 * c * w n - g n := by
    by_contra hcon
    have h5 : 2 * c * w n < g n := by linarith [not_le.1 hcon]
    have h6 : c * w n - g n ≤ 0 := by
      have := mul_nonneg hc.le h1
      linarith
    have h7 := mul_nonpos_of_nonneg_of_nonpos h1 h6
    nlinarith
  have h8 : g n ^ 2 + 4 * c * (T + e n) = (2 * c * w n - g n) ^ 2 := by
    rw [← h3]; ring
  rw [h8, Real.sqrt_sq h4]
  field_simp
  ring

/-! ## The tree of states of the model -/

lemma ae_size_vstate (d : ℕ) (lam r : ℝ) (h : ℕ) (hh1 : 1 ≤ h) (hd : 2 ^ (h + 1) ≤ d) :
    ∀ᵐ ω ∂marksLaw d lam r 1,
      size (fun k => vstate true h ω k) = 1 + jumpTotal true h ω := by
  classical
  filter_upwards [ae_retained d lam r] with ω hω
  rw [← tsum_alive true h ω hω]
  refine tsum_congr fun k => ?_
  have h1 := (VStepStmt_holds d true h ω k hh1 hd).1
  exact ite_congr (propext h1) (fun _ => rfl) (fun _ => rfl)

lemma tendsto_initAt {lam : ℝ} (h : ℕ) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (sOf lam)))
    (t : State h) : Tendsto (fun d => initAt lam h true (r d) 1 (tauOf d) t) atTop
      (𝓝 (initAt lam h true (sOf lam) 1 0 t)) := by
  have h1 := ((contDiff_ev_first_third (stateInit lam h true t) 1).continuous.tendsto
    (sOf lam, (0 : ℝ))).comp (f := fun d => (r d, tauOf d)) (hr.prodMk_nhds tendsto_tauOf)
  simp only [Function.comp_def] at h1
  simp only [initAt]
  exact h1

end BranchLaplace

open BranchLaplace in
theorem BranchLaplaceStmt_holds : BranchLaplaceStmt := by
  classical
  intro hProj hP hRh hST hR lam hlam h hh n hn r a hr T hT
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
  obtain ⟨hrhs, hrh1, hrhd⟩ := hRh lam hlam h hh
  obtain ⟨ρ, d₀, hρ, γ, V, hdata, -, hconv⟩ := hP lam hlam h hh
  have hnR : Tendsto (fun d => (n d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsq : Tendsto (fun d => Real.sqrt (n d)) atTop atTop := Real.tendsto_sqrt_atTop.comp hnR
  have hnpos : ∀ᶠ d in atTop, (0 : ℝ) < n d := hnR.eventually_gt_atTop 0
  set ε : ℕ → ℝ := fun d => r d - rh d lam h with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine (hr.div_atTop hsq).congr' ?_
    filter_upwards [hnpos] with d hd
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hd).ne'
  have hrs : Tendsto r atTop (𝓝 s) := by
    have := hrhs.add hε0
    rw [add_zero] at this
    exact this.congr fun d => by simp only [hε]; ring
  have hnear : ∀ r' : ℕ → ℝ, Tendsto r' atTop (𝓝 s) →
      ∀ᶠ d in atTop, PerronData lam h d (r' d) (γ d (r' d)) (V d (r' d)) := by
    intro r' h1
    filter_upwards [Metric.tendsto_nhds.1 h1 ρ hρ, eventually_ge_atTop d₀] with d h2 h3
    rw [Real.dist_eq] at h2
    exact hdata d h3 _ h2.le
  set g : ℕ → ℝ := fun d => γ d (r d) with hg
  set U : ℕ → State h → ℝ := fun d => V d (r d) with hU
  have hg1 : Tendsto g atTop (𝓝 1) := (hconv r hrs).1
  have hUW : ∀ t, Tendsto (fun d => U d t) atTop (𝓝 (stateWidth t)) := (hconv r hrs).2
  -- `√n (γ - 1) → a`
  have hga : Tendsto (fun d => Real.sqrt (n d) * (g d - 1)) atTop (𝓝 a) := by
    set ε' : ℕ → ℝ := fun d => if ε d = 0 then 1 / (n d : ℝ) else ε d with hε'
    have h1n : Tendsto (fun d => 1 / (n d : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnR
    have h1sq : Tendsto (fun d => 1 / Real.sqrt (n d)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq
    have hid : ∀ d, (0 : ℝ) < n d → Real.sqrt (n d) * (1 / (n d : ℝ)) = 1 / Real.sqrt (n d) := by
      intro d hd
      have h0 := (Real.sqrt_pos.2 hd).ne'
      have h2 := Real.mul_self_sqrt hd.le
      field_simp
      rw [sq, h2]
    have hε'0 : Tendsto ε' atTop (𝓝 0) := h1n.if' hε0
    have hε'a : Tendsto (fun d => Real.sqrt (n d) * ε' d) atTop (𝓝 a) := by
      have h2 : Tendsto (fun d => if ε d = 0 then 1 / Real.sqrt (n d) else 0) atTop (𝓝 0) :=
        h1sq.if' tendsto_const_nhds
      have h3 := hr.add h2
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hnpos] with d hd
      show Real.sqrt (n d) * ε d + _ = Real.sqrt (n d) * ε' d
      simp only [hε']
      split_ifs with h0
      · rw [h0, mul_zero, zero_add, hid d hd]
      · rw [add_zero]
    set r' : ℕ → ℝ := fun d => rh d lam h + ε' d with hr'
    have hr's : Tendsto r' atTop (𝓝 s) := by simpa using hrhs.add hε'0
    have hq : Tendsto (fun d => (γ d (r' d) - 1) / ε' d) atTop (𝓝 1) := by
      refine hrhd ε' (fun d => γ d (r' d)) (fun d => V d (r' d)) hε'0 ?_
      filter_upwards [hnear r' hr's, hnpos] with d h2 h3
      refine ⟨?_, h2⟩
      simp only [hε']
      split_ifs with h0
      exacts [(one_div_pos.2 h3).ne', h0]
    have hprod : Tendsto (fun d => Real.sqrt (n d) * (γ d (r' d) - 1)) atTop (𝓝 a) := by
      have h2 := hq.mul hε'a
      rw [one_mul] at h2
      refine h2.congr' ?_
      filter_upwards [hnpos] with d hd
      have h3 : ε' d ≠ 0 := by
        simp only [hε']
        split_ifs with h0
        exacts [(one_div_pos.2 hd).ne', h0]
      field_simp
    have hdiff : Tendsto (fun d => if ε d = 0 then
        -((γ d (r' d) - 1) / ε' d * (1 / Real.sqrt (n d))) else 0) atTop (𝓝 0) := by
      refine Tendsto.if' ?_ tendsto_const_nhds
      have := (hq.mul h1sq).neg
      rwa [mul_zero, neg_zero] at this
    have h4 := hprod.add hdiff
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hnpos, hrh1, hnear r hrs] with d hd h5 h6
    split_ifs with h0
    · have h7 : r d = rh d lam h := by
        have : r d - rh d lam h = 0 := h0
        linarith
      have h8 : g d = 1 := by
        refine h5 (g d) (U d) ?_
        rw [← h7]
        exact h6
      have h9 : ε' d = 1 / (n d : ℝ) := by simp only [hε', ite_eq_left h0]
      have h10 := hid d hd
      rw [h8, sub_self, mul_zero, h9, ← h10]
      have h11 : (n d : ℝ) ≠ 0 := hd.ne'
      field_simp
      ring
    · have h7 : r' d = r d := by
        simp only [hr', hε', ite_eq_right h0]
        simp only [hε]
        ring
      rw [add_zero, h7]
  -- the projected equation
  set z : ℕ → ℝ := fun d => T / n d with hz
  have hz0 : ∀ d, 0 ≤ z d := fun d => div_nonneg hT.le (Nat.cast_nonneg _)
  have hzt : Tendsto z atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnR
  have hPr := hProj lam hlam h hh r g U z hrs hzt hz0 (hnear r hrs) hUW
  set q : ℕ → State h → ℝ := fun d t => ∫ ξ, 1 - expNeg (z d)
      (∑' n : ℕ, ENNReal.ofReal (genSum t ξ (fun _ => 1) n))
    ∂gwLaw (offAt lam h (r d) 1 (tauOf d)) with hq
  obtain ⟨-, v, hv0, -, hqv, hveq, -⟩ := hPr
  set w : ℕ → ℝ := fun d => Real.sqrt (n d) * v d with hw
  have hw0 : ∀ᶠ d in atTop, 0 ≤ w d := by
    filter_upwards [hv0] with d hd
    exact mul_nonneg (Real.sqrt_nonneg _) hd
  have hsu : 0 < s * u := mul_pos hs0 hu0
  obtain ⟨⟨B, hB⟩, hwlim⟩ := tendsto_root (c := s * u) (a := a) (T := T) hsu hT hga hw0 (by
    intro η hη
    filter_upwards [hveq η hη, hnpos] with d h1 hd
    have h2 := Real.mul_self_sqrt hd.le
    have h3 : w d ^ 2 = (n d : ℝ) * v d ^ 2 := by
      simp only [hw]; rw [mul_pow, sq (Real.sqrt _), h2]
    have h4 : (n d : ℝ) * z d = T := mul_div_cancel₀ _ hd.ne'
    have h5 : Real.sqrt (n d) * (g d - 1) * w d = (n d : ℝ) * ((g d - 1) * v d) := by
      simp only [hw]
      linear_combination ((g d - 1) * v d) * h2
    have h6 : s * u * w d ^ 2 - T - Real.sqrt (n d) * (g d - 1) * w d
        = (n d : ℝ) * (s * u * v d ^ 2 - z d - (g d - 1) * v d) := by
      rw [h3, h5, ← h4]; ring
    have h7 : η * (T + w d ^ 2) = (n d : ℝ) * (η * (z d + v d ^ 2)) := by
      rw [h3, ← h4]; ring
    rw [h6, h7, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left h1 hd.le)
  set wl : ℝ := (a + Real.sqrt (a ^ 2 + 4 * (s * u) * T)) / (2 * (s * u)) with hwl
  have h1sq : Tendsto (fun d => 1 / Real.sqrt (n d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hsz : ∀ᶠ d in atTop, Real.sqrt (n d) * z d = T * (1 / Real.sqrt (n d)) := by
    filter_upwards [hnpos] with d hd
    have h0 := (Real.sqrt_pos.2 hd).ne'
    have h2 := Real.mul_self_sqrt hd.le
    simp only [hz]
    field_simp
    rw [sq, h2]
  have hszt : Tendsto (fun d => Real.sqrt (n d) * z d) atTop (𝓝 0) := by
    have := h1sq.const_mul T
    rw [mul_zero] at this
    exact this.congr' (hsz.mono fun d hd => hd.symm)
  have hsq_q : ∀ t, Tendsto (fun d => Real.sqrt (n d) * q d t) atTop (𝓝 (wl * stateWidth t)) := by
    intro t
    have h1 : Tendsto (fun d => Real.sqrt (n d) * q d t - w d * U d t) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun e he => ?_
      set B' : ℝ := max B 0 + 1 with hB'
      have hB'0 : 0 < B' := by positivity
      set η : ℝ := e / (2 * B') with hη
      have hη0 : 0 < η := by positivity
      have h2 := (hszt.const_mul ((2 : ℝ) ^ (h + 2)))
      rw [mul_zero] at h2
      filter_upwards [hqv η hη0, hB, h2.eventually_lt_const (half_pos he)] with d h3 h4 h5
      have h6 := mul_le_mul_of_nonneg_left (h3 t) (Real.sqrt_nonneg (n d))
      have h7 : Real.sqrt (n d) * q d t - w d * U d t
          = Real.sqrt (n d) * (q d t - v d * U d t) := by simp only [hw]; ring
      have h8 : Real.sqrt (n d) * (η * v d + 2 ^ (h + 2) * z d)
          = η * w d + 2 ^ (h + 2) * (Real.sqrt (n d) * z d) := by simp only [hw]; ring
      have h9 : η * w d ≤ e / 2 := by
        have h10 : w d ≤ B' := h4.trans (by rw [hB']; linarith [le_max_left B 0])
        refine (mul_le_mul_of_nonneg_left h10 hη0.le).trans_eq ?_
        rw [hη]; field_simp
      rw [Real.dist_eq, sub_zero, h7, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine h6.trans_lt ?_
      rw [h8]
      linarith
    have h2 := h1.add (hwlim.mul (hUW t))
    rw [zero_add] at h2
    exact h2.congr fun d => by ring
  -- the initial law
  set ν : ℕ → State h → ℝ := fun d => initAt lam h true (r d) 1 (tauOf d) with hν
  have hνlim : ∀ t, Tendsto (fun d => ν d t) atTop (𝓝 (initAt lam h true s 1 0 t)) :=
    tendsto_initAt h hrs
  have hνW : ∑ t, initAt lam h true s 1 0 t * stateWidth t = u := by
    obtain ⟨-, -, -, h4, -⟩ := hR lam hlam h hh1 s 1
    rw [← hu, hus, mul_one, one_pow, mul_one, one_mul] at h4
    exact h4
  have hmain : Tendsto (fun d => Real.sqrt (n d) * ∑ t, ν d t * q d t) atTop (𝓝 (wl * u)) := by
    have h1 : Tendsto (fun d => ∑ t, ν d t * (Real.sqrt (n d) * q d t)) atTop
        (𝓝 (∑ t, initAt lam h true s 1 0 t * (wl * stateWidth t))) :=
      tendsto_finsetSum _ fun t _ => (hνlim t).mul (hsq_q t)
    have h2 : ∑ t, initAt lam h true s 1 0 t * (wl * stateWidth t) = wl * u := by
      rw [← hνW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [h2] at h1
    refine h1.congr fun d => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hrI : ∀ᶠ d in atTop, r d ∈ Set.Icc (0 : ℝ) 1 :=
    hrs.eventually (Icc_mem_nhds hs0 hs1)
  -- the tree of the model
  have hE : ∀ᶠ d in atTop,
      (∫ ω, 1 - expNeg (T / n d) (jumpTotal true h ω) ∂marksLaw d lam (r d) 1)
          ≤ ∑ t, ν d t * q d t ∧
        ∑ t, ν d t * q d t - z d
          ≤ ∫ ω, 1 - expNeg (T / n d) (jumpTotal true h ω) ∂marksLaw d lam (r d) 1 := by
    filter_upwards [hrI, eventually_ge_atTop (2 ^ (h + 1))] with d hrd hd
    obtain ⟨hoff, -, hmap⟩ := hST lam hlam h hh1 d hd (r d) hrd 1 ⟨zero_le_one, le_rfl⟩ true
    set μ := marksLaw d lam (r d) 1 with hμ
    set off := offAt lam h (r d) 1 (tauOf d) with hoffd
    have : IsProbabilityMeasure μ := by rw [hμ]; unfold marksLaw; infer_instance
    have := isProbabilityMeasure_gwLaw hoff
    set Φ : Marks d → ℕ → Option (State h) := fun ω k => vstate true h ω k with hΦ
    have hmt : ∀ t : State h, Measurable fun ξ : ℕ → State h → Off (State h) => gwType t ξ :=
      fun t => Measurable.of_eval fun k => measurable_gwType t k
    have hνnn : ∀ t, 0 ≤ ν d t := fun t => initAt_seed_nonneg hlam hd hrd true t
    have hΦm : AEMeasurable Φ μ :=
      (Measurable.of_eval fun k => measurable_vstate true h d k).aemeasurable
    have hsize : ∀ᵐ ω ∂μ, size (Φ ω) = 1 + jumpTotal true h ω :=
      ae_size_vstate d lam (r d) h hh1 hd
    have hF : Measurable fun x : ℕ → Option (State h) => 1 - expNeg (z d) (size x) :=
      measurable_const.sub ((measurable_expNeg _).comp measurable_size)
    have hE' : ∫ ω, 1 - expNeg (z d) (size (Φ ω)) ∂μ = ∑ t, ν d t * q d t := by
      rw [← integral_map hΦm hF.aestronglyMeasurable, hmap, integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ initAt lam h true (r d) 1
            (tauOf d) t from hνnn t), smul_eq_mul,
          integral_map (hmt t).aemeasurable hF.aestronglyMeasurable]
        congr 1
        simp only [hq, tsum_genSum]
        rfl
      · intro t _
        exact (integrable_one_sub_expNeg (hz0 d) measurable_size).smul_measure
          ENNReal.ofReal_ne_top
    have hG : Measurable fun x : ℕ → Option (State h) => size x - 1 :=
      measurable_size.sub measurable_const
    have hJ : ∀ᵐ ω ∂μ, jumpTotal true h ω = size (Φ ω) - 1 := by
      filter_upwards [hsize] with ω hω
      rw [hω, ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
    have hEJ : ∫ ω, 1 - expNeg (z d) (jumpTotal true h ω) ∂μ
        = ∫ ω, 1 - expNeg (z d) (size (Φ ω) - 1) ∂μ := by
      refine integral_congr_ae (hJ.mono fun ω hω => ?_)
      simp only [hω]
    have hint : ∀ G : (ℕ → Option (State h)) → ℝ≥0∞, Measurable G →
        Integrable (fun ω => 1 - expNeg (z d) (G (Φ ω))) μ := by
      intro G hGm
      have := integrable_one_sub_expNeg (μ := μ.map Φ) (hz0 d) hGm
      exact this.comp_aemeasurable hΦm
    have hpt : ∀ᵐ ω ∂μ,
        1 - expNeg (z d) (size (Φ ω) - 1) ≤ 1 - expNeg (z d) (size (Φ ω)) ∧
        1 - expNeg (z d) (size (Φ ω)) - z d ≤ 1 - expNeg (z d) (size (Φ ω) - 1) := by
      filter_upwards [hsize] with ω hω
      rw [hω, ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
      have := expNeg_shift (hz0 d) (jumpTotal true h ω)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    show (∫ ω, 1 - expNeg (z d) (jumpTotal true h ω) ∂μ) ≤ _ ∧
      _ ≤ ∫ ω, 1 - expNeg (z d) (jumpTotal true h ω) ∂μ
    rw [hEJ, ← hE']
    refine ⟨integral_mono_ae (hint _ hG) (hint _ measurable_size) (hpt.mono fun ω h => h.1), ?_⟩
    have h1 := integral_mono_ae ((hint _ measurable_size).sub (integrable_const (z d)))
      (hint _ hG) (hpt.mono fun ω h => h.2)
    rw [integral_sub' (hint _ measurable_size) (integrable_const (z d)), integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  -- conclusion
  have hlimit : wl * u = (a + Real.sqrt (a ^ 2 + 4 * s * u * T)) / (2 * s) := by
    rw [hwl, show 4 * (s * u) * T = 4 * s * u * T by ring]
    field_simp
  rw [← hlimit]
  have hlow := hmain.sub hszt
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hmain ?_ ?_
  · filter_upwards [hE] with d hd
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left hd.2 (Real.sqrt_nonneg _)
  · filter_upwards [hE] with d hd
    exact mul_le_mul_of_nonneg_left hd.1 (Real.sqrt_nonneg _)

end ArwHighDim.Seeded
