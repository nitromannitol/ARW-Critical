/-
The largest norms converge: along any choice of phases the normalized residual at zero input
converges in law to the limit, up to a stretch of `o(n)` sites, and has all exponential
moments bounded, so its norm converges. The largest norm over the phases is attained up to an
error that vanishes, so it has the same limit.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal Pointwise

namespace ArwHyper

/-- The norm is homogeneous. -/
private lemma L9d_scale {α : Type} [MeasurableSpace α] (μ : Measure α) (Y : α → ℝ) (c : ℝ)
    (hc : 0 < c) : normExp μ (fun e => Y e / c) = normExp μ Y / c := by
  have h : {v : ℝ | 0 < v ∧ ∫⁻ e, ENNReal.ofReal (Real.exp (Y e / c / v)) ∂μ ≤ 2}
      = c⁻¹ • {v : ℝ | 0 < v ∧ ∫⁻ e, ENNReal.ofReal (Real.exp (Y e / v)) ∂μ ≤ 2} := by
    ext v
    rw [Set.mem_inv_smul_set_iff₀ hc.ne']
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_pos_iff_of_pos_left hc, div_div]
  unfold normExp
  rw [h, Real.sInf_smul_of_nonneg (inv_nonneg.2 hc.le), smul_eq_mul, inv_mul_eq_div]

private lemma L9d_bigger_div (p : ℝ × ℝ) (c : ℝ) (hc : 0 < c) :
    bigger (p.1 / c, p.2 / c) = bigger p / c := by
  simp only [bigger, abs_div, abs_of_pos hc, max_div_div_right hc.le]

private lemma L9d_bigger_sub (p q : ℝ × ℝ) : |bigger p - bigger q| ≤ bigger (p - q) :=
  (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le_max (abs_abs_sub_abs_le _ _) (abs_abs_sub_abs_le _ _))

private lemma L9d_continuous_bigger : Continuous bigger :=
  (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)

theorem L9d_holds (𝓜 : Set Model) : L9d 𝓜 := by
  intro hUM hShift _ hAny hStr hNL lam b B κ q S hS φ hφ r l hl m hm
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hmeas : ∀ (θ : ℝ) (n : ℕ), Measurable fun ω => errZero lam θ ω n := fun θ n =>
    L9d_continuous_bigger.measurable.comp ((hShift lam hS.lam_mem).1 θ 0 n 0 0)
  have hn : Tendsto (fun j => S.n (φ j)) atTop atTop := hS.n_top.comp hφ.tendsto_atTop
  have hnR : Tendsto (fun j => (S.n (φ j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hmφ : Tendsto (fun j => (m (φ j) : ℝ) / S.n (φ j)) atTop (𝓝 (l : ℝ)) :=
    hm.comp hφ.tendsto_atTop
  have hmtop : Tendsto (fun j => m (φ j)) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hmφ.pos_mul_atTop hl' hnR).congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have : (S.n (φ j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [div_mul_cancel₀ _ this]
  have hgood : ∀ᶠ j in atTop, 1 ≤ S.n (φ j) ∧ 1 ≤ m (φ j) ∧ 0 < S.unit (φ j) := by
    filter_upwards [hn.eventually_ge_atTop 1, hmtop.eventually_ge_atTop 1] with j h1 h2
    exact ⟨h1, h2, hS.pos _ _ h1⟩
  set Z : r.Ω → ℝ := fun ω => bigger (limF r 0 l 0 0 ω, limG r 0 l 0 0 ω) with hZ
  have hZm : Measurable Z := by
    have hF : Measurable fun ω => limF r 0 l 0 0 ω :=
      Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r 0 l z.1.1 z.1.2 z.2)
        (f := fun ω => (((0 : ℝ), (0 : ℝ)), ω)) (measurable_limF r 0 l) measurable_prodMk_left
    have hG : Measurable fun ω => limG r 0 l 0 0 ω :=
      Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r 0 l z.1.1 z.1.2 z.2)
        (f := fun ω => (((0 : ℝ), (0 : ℝ)), ω)) (measurable_limG r 0 l) measurable_prodMk_left
    exact L9d_continuous_bigger.measurable.comp (hF.prodMk hG)
  -- along any choice of phases
  have main : ∀ θ : ℕ → ℝ, Tendsto (fun j =>
      normExp (lawLeft lam) (fun ω => errZero lam (θ (φ j)) ω (m (φ j))) / S.unit (φ j)) atTop
      (𝓝 (normExp r.P Z)) := by
    intro θ
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hgood
    have hsh : Tendsto (fun k : ℕ => k + J) atTop atTop := tendsto_add_atTop_nat J
    set X : ℕ → LineEnv → ℝ := fun k ω =>
      errZero lam (θ (φ (k + J))) ω (m (φ (k + J))) / S.unit (φ (k + J)) with hX
    have hXm : ∀ k, Measurable (X k) := fun k => (hmeas _ _).div_const _
    have hX0 : ∀ k ω, 0 ≤ X k ω := fun k ω =>
      div_nonneg (le_max_of_le_left (abs_nonneg _)) (hJ _ (Nat.le_add_left J k)).2.2.le
    -- the interval of the limit, and its law
    set e : Eval := ⟨0, l, hl, 0, 0⟩ with he
    set W : ℕ → LineEnv → ℝ := fun k ω =>
      bigger (disc lam (θ (φ (k + J))) S (φ (k + J)) e ω) with hW
    set m' : ℕ → ℕ := fun j => (⌊(S.n j : ℚ) * l⌋ - ⌊(S.n j : ℚ) * 0⌋).toNat with hm'
    have hdisc : ∀ (t : ℝ) (j : ℕ) (ω : LineEnv), disc lam t S j e ω
        = ((resp lam t ω 0 (m' j) 0 0).1 / S.unit j,
          (resp lam t ω 0 (m' j) 0 0).2 / S.unit j) := by
      intro t j ω
      simp only [disc, discAt, he, hm', mul_zero, Int.floor_zero]
    have hWm : ∀ k, Measurable (W k) := by
      intro k
      have h := (hShift lam hS.lam_mem).1 (θ (φ (k + J))) 0 (m' (φ (k + J))) 0 0
      have : W k = fun ω => bigger (resp lam (θ (φ (k + J))) ω 0 (m' (φ (k + J))) 0 0)
          / |S.unit (φ (k + J))| := by
        funext ω
        simp only [hW, hdisc, bigger, abs_div, max_div_div_right (abs_nonneg (S.unit (φ (k + J))))]
      rw [this]
      exact (L9d_continuous_bigger.measurable.comp h).div_const _
    have hWlaw : TendstoInDistribution W atTop Z (fun _ => lawLeft lam) r.P := by
      refine ⟨fun k => (hWm k).aemeasurable, hZm.aemeasurable, ?_⟩
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
      change Tendsto (fun k => ∫ x, f x ∂((lawLeft lam).map (W k))) atTop
        (𝓝 (∫ x, f x ∂(r.P.map Z)))
      let g : BoundedContinuousFunction (Fin 1 → ℝ × ℝ) ℝ :=
        f.compContinuous ⟨fun v => bigger (v 0),
          L9d_continuous_bigger.comp (continuous_apply 0)⟩
      have h := (hAny lam b B κ q S hS φ hφ r θ 1 (fun _ => e) g).comp hsh
      rw [integral_map hZm.aemeasurable f.continuous.aestronglyMeasurable]
      refine h.congr fun k => ?_
      rw [integral_map (hWm k).aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    -- the difference of the two lengths
    have hm'n : Tendsto (fun j => (m' (φ j) : ℝ) / S.n (φ j)) atTop (𝓝 (l : ℝ)) := by
      have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hl'.le).comp hnR
      refine h.congr fun j => ?_
      have : m' (φ j) = ⌊(l : ℝ) * (S.n (φ j) : ℝ)⌋₊ := by
        have e1 : (l : ℝ) * (S.n (φ j) : ℝ) = (((S.n (φ j) : ℚ) * l : ℚ) : ℝ) := by
          push_cast
          ring
        rw [e1, ← Int.floor_toNat, Rat.floor_cast]
        simp only [hm', mul_zero, Int.floor_zero, sub_zero]
      simp only [Function.comp_apply, this]
    have hStr' : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => lawLeft lam {ω | ε < bigger
        (resp lam (θ (φ j)) ω 0 (m' (φ j)) 0 0
          - resp lam (θ (φ j)) ω 0 (m (φ j)) 0 0) / S.unit (φ j)}) atTop (𝓝 0) := by
      intro ε hε
      -- the statement is about all levels, so the lengths off the subsequence are filled in
      classical
      set M : ℕ → ℕ := fun n => if n ∈ Set.range φ then m n else ⌊(l : ℝ) * S.n n⌋₊ with hM
      have hMφ : ∀ j, M (φ j) = m (φ j) := fun j => by simp [hM]
      have hMn : Tendsto (fun n => (M n : ℝ) / S.n n) atTop (𝓝 (l : ℝ)) := by
        have hfl := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hl'.le).comp
          (tendsto_natCast_atTop_atTop.comp hS.n_top)
        rw [Metric.tendsto_nhds] at hm hfl ⊢
        intro δ hδ
        filter_upwards [hm δ hδ, hfl δ hδ] with n h1 h2
        simp only [hM]
        split
        · exact h1
        · exact h2
      have hm'all : Tendsto (fun n => (m' n : ℝ) / S.n n) atTop (𝓝 (l : ℝ)) := by
        have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hl'.le).comp
          (tendsto_natCast_atTop_atTop.comp hS.n_top)
        refine h.congr fun n => ?_
        have : m' n = ⌊(l : ℝ) * (S.n n : ℝ)⌋₊ := by
          have e1 : (l : ℝ) * (S.n n : ℝ) = (((S.n n : ℚ) * l : ℚ) : ℝ) := by
            push_cast
            ring
          rw [e1, ← Int.floor_toNat, Rat.floor_cast]
          simp only [hm', mul_zero, Int.floor_zero, sub_zero]
        simp only [Function.comp_apply, this]
      have hdiff : Tendsto (fun n => ((m' n : ℝ) - M n) / S.n n) atTop (𝓝 0) := by
        have h := hm'all.sub hMn
        rw [sub_self] at h
        exact h.congr fun n => (sub_div _ _ _).symm
      have h := hStr lam b B κ q S hS 0 0 (fun _ => 0) (fun _ => 0) M m' l hl' hMn
        (by simp) hdiff θ ε hε
      refine (h.comp hφ.tendsto_atTop).congr fun j => ?_
      simp only [Function.comp_apply, hMφ, mul_zero, Int.floor_zero]
    have hdif : TendstoInMeasure (lawLeft lam) (X - W) atTop 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hStr' (ε / 2) (by positivity)).comp hsh) (fun _ => zero_le) fun k => ?_
      refine measure_mono fun ω hω => ?_
      have hu := (hJ _ (Nat.le_add_left J k)).2.2
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs]
        at hω ⊢
      have h1 : W k ω = bigger (resp lam (θ (φ (k + J))) ω 0 (m' (φ (k + J))) 0 0)
          / S.unit (φ (k + J)) := by
        simp only [hW, hdisc]
        exact L9d_bigger_div _ _ hu
      have h2 : |X k ω - W k ω| ≤ bigger (resp lam (θ (φ (k + J))) ω 0 (m' (φ (k + J))) 0 0
          - resp lam (θ (φ (k + J))) ω 0 (m (φ (k + J))) 0 0) / S.unit (φ (k + J)) := by
        rw [h1]
        simp only [hX, errZero]
        rw [← sub_div, abs_div, abs_of_pos hu, abs_sub_comm]
        exact div_le_div_of_nonneg_right (L9d_bigger_sub _ _) hu.le
      exact (half_lt_self hε).trans_le (hω.trans h2)
    have hXlaw : TendstoInDistribution X atTop Z (fun _ => lawLeft lam) r.P :=
      tendstoInDistribution_of_tendstoInMeasure_sub X Z hWlaw hdif fun k => (hXm k).aemeasurable
    -- the exponential moments
    have hmom : ∀ M : ℝ, ∃ C : ℝ≥0, ∀ᶠ k in atTop,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (M * X k ω)) ∂lawLeft lam ≤ C := by
      intro M
      set P : ℝ := max M 0 * (|q l| + 1) with hP
      have hP0 : 0 ≤ P := mul_nonneg (le_max_right _ _) (by positivity)
      obtain ⟨C, Q0, m0, h⟩ := hUM lam b B P hS.lam_mem hS.b_pos hS.b_le hS.B_lt hP0
      refine ⟨C.toNNReal, ?_⟩
      have hq : ∀ᶠ j in atTop, S.Q (φ j) (m (φ j)) / S.unit (φ j) ≤ |q l| + 1 := by
        have h := (hS.conv m l hl' hm).comp hφ.tendsto_atTop
        refine h.eventually_le_const ?_
        linarith [le_abs_self (q l)]
      have hlow : ∀ᶠ j in atTop, Q0 ≤ S.Q (φ j) 1 :=
        (hS.low_top.comp hφ.tendsto_atTop).eventually_ge_atTop Q0
      filter_upwards [hsh.eventually (hq.and (hlow.and (hmtop.eventually_ge_atTop m0)))]
        with k ⟨hqk, hlk, hmk⟩
      obtain ⟨hn1, hm1, hu⟩ := hJ _ (Nat.le_add_left J k)
      set j := φ (k + J) with hj
      have hQ : 0 < S.Q j (m j) := hS.pos _ _ hm1
      have hsc : ScalesUpTo lam b B (S.Q j) (m j) :=
        ⟨fun i hi _ => hS.pos _ _ hi, fun i i' h1 h2 _ => hS.ratio _ _ _ h1 h2,
          fun i hi _ t => hS.moment _ _ hi t⟩
      refine le_trans (lintegral_mono fun ω => ?_)
        (h (m j) (S.Q j) hsc hlk (m j) hmk hm1 le_rfl (θ j))
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have he0 : 0 ≤ errZero lam (θ j) ω (m j) := le_max_of_le_left (abs_nonneg _)
      have hXk : X k ω = errZero lam (θ j) ω (m j) / S.unit j := rfl
      rw [hXk]
      calc M * (errZero lam (θ j) ω (m j) / S.unit j)
          ≤ max M 0 * (errZero lam (θ j) ω (m j) / S.unit j) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg he0 hu.le)
        _ = max M 0 * (S.Q j (m j) / S.unit j) * errZero lam (θ j) ω (m j) / S.Q j (m j) := by
            field_simp
        _ ≤ P * errZero lam (θ j) ω (m j) / S.Q j (m j) := by
            rw [hP]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqk (le_max_right _ _)) he0) hQ.le
    have hlim : Tendsto (fun k => normExp (lawLeft lam) (X k)) atTop (𝓝 (normExp r.P Z)) := by
      refine hNL LineEnv r.Ω (lawLeft lam) r.P X Z hXm hZm hX0
        (fun ω => le_max_of_le_left (abs_nonneg _)) (fun f => ?_) hmom
      have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hXlaw.tendsto) f
      change Tendsto (fun k => ∫ x, f x ∂((lawLeft lam).map (X k))) atTop
        (𝓝 (∫ x, f x ∂(r.P.map Z))) at h
      rw [integral_map hZm.aemeasurable f.continuous.aestronglyMeasurable] at h
      refine h.congr fun k => ?_
      rw [integral_map (hXm k).aemeasurable f.continuous.aestronglyMeasurable]
    refine (tendsto_add_atTop_iff_nat J).1 (hlim.congr fun k => ?_)
    exact L9d_scale _ _ _ (hJ _ (Nat.le_add_left J k)).2.2
  -- the largest norm over the phases
  set V : ℕ → ℝ → ℝ := fun j t => normExp (lawLeft lam) (fun ω => errZero lam t ω (m j)) with hV
  have hbdd : ∀ j, 1 ≤ m j → BddAbove (Set.range (V j)) := by
    intro j hj
    refine ⟨S.Q j (m j), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact csInf_le ⟨0, fun v hv => hv.1.le⟩ ⟨hS.pos _ _ hj, hS.moment _ _ hj t⟩
  have hnear : ∀ j, ∃ t : ℝ, 0 < S.unit j → (⨆ s, V j s) - S.unit j / (j + 1) < V j t := by
    intro j
    by_cases hu : 0 < S.unit j
    · obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup
        (sub_lt_self (⨆ s, V j s) (div_pos hu (Nat.cast_add_one_pos (α := ℝ) j)))
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose θ hθ using hnear
  have h0 : Tendsto (fun j => 1 / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hup := (main θ).add h0
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (main θ) hup ?_ ?_
  · filter_upwards [hgood] with j hj
    exact div_le_div_of_nonneg_right (le_ciSup (hbdd _ hj.2.1) _) hj.2.2.le
  · filter_upwards [hgood] with j hj
    have h := hθ (φ j) hj.2.2
    have e : (V (φ j) (θ (φ j)) / S.unit (φ j)) + 1 / ((φ j : ℝ) + 1)
        = (V (φ j) (θ (φ j)) + S.unit (φ j) / ((φ j : ℝ) + 1)) / S.unit (φ j) := by
      have := hj.2.2.ne'
      field_simp
    show (⨆ s, V (φ j) s) / S.unit (φ j)
        ≤ V (φ j) (θ (φ j)) / S.unit (φ j) + 1 / ((φ j : ℝ) + 1)
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hj.2.2.le

end ArwHyper
