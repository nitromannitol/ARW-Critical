/-
`dsize` exists for every record limit family (`lengths:le:time` and the paragraph after it).

At rational lengths the convergence of the largest norms is a field of the limit family. Norms at
nearby lengths are close: the responses differ by little with high probability (`StretchStmt`)
and have uniform exponential moments (`UniformMoment`). The premises `RecordsRate`, `OscStmt`
and `MapFamilyOfLimit` are not used.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

private lemma DsizePiece_exp_le (t x : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * x) ≤ t * Real.exp x + (1 - t) := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ (0 : ℝ)) ht0 (sub_nonneg.2 ht1)
    (by ring : t + (1 - t) = 1)
  simpa using h

private lemma DsizePiece_split (a K : ℝ) (hK : 0 < K) :
    Real.exp a ≤ K + Real.exp (2 * a) / K := by
  rcases le_or_gt (Real.exp a) K with h | h
  · have : 0 ≤ Real.exp (2 * a) / K := by positivity
    linarith
  · have e : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [two_mul, Real.exp_add]
    have : Real.exp a ≤ Real.exp (2 * a) / K := by
      rw [le_div_iff₀ hK, e]
      exact mul_le_mul_of_nonneg_left h.le (Real.exp_pos _).le
    linarith

private lemma DsizePiece_bigger (p q : ℝ × ℝ) : bigger p ≤ bigger q + bigger (q - p) := by
  have key : ∀ a b : ℝ, |a| ≤ |b| + |b - a| := fun a b => by
    have h := abs_sub_abs_le_abs_sub a b
    rw [abs_sub_comm a b] at h
    linarith
  unfold bigger
  refine max_le ?_ ?_
  · exact (key p.1 q.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (key p.2 q.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

private lemma DsizePiece_nonneg (p : ℝ × ℝ) : 0 ≤ bigger p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

private lemma DsizePiece_le (lam : Model) (X : LineEnv → ℝ) (v : ℝ) (hv : 0 < v)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂lawLeft lam ≤ 2) :
    normExp (lawLeft lam) X ≤ v :=
  csInf_le ⟨0, fun _ hx => hx.1.le⟩ ⟨hv, h⟩

private lemma DsizePiece_norm_nonneg (lam : Model) (X : LineEnv → ℝ) : 0 ≤ normExp (lawLeft lam) X :=
  Real.sInf_nonneg fun _ hx => hx.1.le

private lemma DsizePiece_up (lam : Model) (X : LineEnv → ℝ) (hX : ∀ ω, 0 ≤ X ω) (v0 v : ℝ)
    (h0 : 0 < v0) (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v0)) ∂lawLeft lam ≤ 2)
    (hv : normExp (lawLeft lam) X < v) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂lawLeft lam ≤ 2 := by
  have hne : {v : ℝ | 0 < v ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂lawLeft lam ≤ 2}.Nonempty := ⟨v0, h0, h⟩
  obtain ⟨a, ⟨ha0, ha⟩, hav⟩ := exists_lt_of_csInf_lt hne hv
  refine le_trans (lintegral_mono fun ω => ?_) ha
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (div_le_div_of_nonneg_left (hX ω) ha0 hav.le))

private lemma DsizePiece_top (S : Scales) (hN : Tendsto S.n atTop atTop) (f : ℕ → ℕ) (l : ℝ)
    (hl : 0 < l) (hf : Tendsto (fun j => (f j : ℝ) / S.n j) atTop (𝓝 l)) :
    Tendsto f atTop atTop := by
  have h := hf.pos_mul_atTop hl (tendsto_natCast_atTop_atTop.comp hN)
  refine tendsto_natCast_atTop_iff.1 (h.congr' ?_)
  filter_upwards [hN.eventually_ge_atTop 1] with j hj
  have : (S.n j : ℝ) ≠ 0 := by
    have : 0 < S.n j := hj
    positivity
  exact div_mul_cancel₀ _ this

/-- One sequence of phases: the norm at length `m j` is at most the norm at length `k j` plus
`ε` response units. -/
private lemma DsizePiece_one (𝓜 : Set Model) (lam : Model) (S : Scales)
    (hsc : ScaleHyp 𝓜 lam (3 / 8) (5 / 8) 1 Real.sqrt S)
    (stretch : StretchStmt 𝓜) (umom : UniformMoment 𝓜) (lshift : LineShiftStmt 𝓜)
    (m k : ℕ → ℕ) (l : ℝ) (hl : 0 < l)
    (hm : Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l))
    (hk : Tendsto (fun j => (k j : ℝ) / S.n j) atTop (𝓝 l))
    (θ : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, normExp (lawLeft lam) (fun ω => errZero lam (θ j) ω (m j))
      ≤ normExp (lawLeft lam) (fun ω => errZero lam (θ j) ω (k j)) + ε * S.unit j := by
  have hlam : lam ∈ 𝓜 := hsc.lam_mem
  have hprob : IsProbabilityMeasure (lawLeft lam) := by unfold lawLeft; infer_instance
  set W : ℝ := Real.sqrt l + 1 with hW
  have hW0 : 0 < W := by positivity
  have hQm : ∀ᶠ j in atTop, S.Q j (m j) / S.unit j ≤ W :=
    (hsc.conv m l hl hm).eventually_le_const (by linarith)
  have hQk : ∀ᶠ j in atTop, S.Q j (k j) / S.unit j ≤ W :=
    (hsc.conv k l hl hk).eventually_le_const (by linarith)
  have hunit : ∀ᶠ j in atTop, 0 < S.unit j :=
    (hsc.n_top.eventually_ge_atTop 1).mono fun j h => hsc.pos j _ h
  obtain ⟨C, Q0, m0, hU⟩ := umom lam (3 / 8) (5 / 8) (2 * W / ε) hlam (by norm_num)
    (by norm_num) (by norm_num) (by positivity)
  set η : ℝ := ε / (2 * (W + ε)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    rw [hη, div_lt_one (by positivity)]
    linarith
  set δ : ℝ := ε * Real.log ((2 - η / 2) / (2 - η)) with hδdef
  have h2η : (0 : ℝ) < 2 - η := by linarith
  have h2η' : (0 : ℝ) < 2 - η / 2 := by linarith
  have hratio : 1 < (2 - η / 2) / (2 - η) := by
    rw [one_lt_div h2η]
    linarith
  have hδ : 0 < δ := mul_pos hε (Real.log_pos hratio)
  have hexpδ : Real.exp (δ / ε) = (2 - η / 2) / (2 - η) := by
    rw [hδdef, mul_div_cancel_left₀ _ hε.ne', Real.exp_log (div_pos h2η' h2η)]
  set K : ℝ := 4 * max C 0 / η + 1 with hKdef
  have hK : 0 < K := by
    have : 0 ≤ 4 * max C 0 / η := div_nonneg (by positivity) hη0.le
    linarith
  have hkm : Tendsto (fun j => ((k j : ℝ) - m j) / S.n j) atTop (𝓝 0) := by
    have h := hk.sub hm
    rw [sub_self] at h
    exact h.congr fun j => (sub_div _ _ _).symm
  have hstr := stretch lam _ _ 1 _ S hsc 0 0 (fun _ => 0) (fun _ => 0) m k l hl hm
    (by simp) hkm θ δ hδ
  have hP := hstr.eventually_le_const
    (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < η / (4 * K)))
  filter_upwards [hQm, hQk, hunit, hP,
    (DsizePiece_top S hsc.n_top m l hl hm).eventually_ge_atTop (max m0 1),
    (DsizePiece_top S hsc.n_top k l hl hk).eventually_ge_atTop (max m0 1),
    hsc.low_top.eventually_ge_atTop Q0] with j hQm hQk hu hP hm1 hk1 hQ0
  simp only [mul_zero, Int.floor_zero] at hP
  have hm1' : 1 ≤ m j := le_trans (le_max_right _ _) hm1
  have hk1' : 1 ≤ k j := le_trans (le_max_right _ _) hk1
  have hmeas : ∀ n : ℕ, Measurable fun ω => resp lam (θ j) ω 0 n 0 0 := fun n =>
    (lshift lam hlam).1 (θ j) 0 n 0 0
  have hbm : ∀ f : LineEnv → ℝ × ℝ, Measurable f → Measurable fun ω => bigger (f ω) :=
    fun f hf => hf.fst.abs.max hf.snd.abs
  have hmX : Measurable fun ω => errZero lam (θ j) ω (m j) := hbm _ (hmeas _)
  have hmY : Measurable fun ω => errZero lam (θ j) ω (k j) := hbm _ (hmeas _)
  have hX0 : ∀ ω, 0 ≤ errZero lam (θ j) ω (m j) := fun ω => DsizePiece_nonneg _
  have hY0 : ∀ ω, 0 ≤ errZero lam (θ j) ω (k j) := fun ω => DsizePiece_nonneg _
  set U : ℝ := S.unit j with hUdef
  have hQkpos : 0 < S.Q j (k j) := hsc.pos j _ hk1'
  have hQmpos : 0 < S.Q j (m j) := hsc.pos j _ hm1'
  have hQkmom := hsc.moment j (k j) hk1' (θ j)
  have hdk : normExp (lawLeft lam) (fun ω => errZero lam (θ j) ω (k j)) ≤ S.Q j (k j) :=
    DsizePiece_le lam _ _ hQkpos hQkmom
  have hQkU : S.Q j (k j) ≤ W * U := (div_le_iff₀ hu).1 hQk
  have hQmU : S.Q j (m j) ≤ W * U := (div_le_iff₀ hu).1 hQm
  set d : ℝ := normExp (lawLeft lam) (fun ω => errZero lam (θ j) ω (k j)) with hd
  have hd0 : 0 ≤ d := DsizePiece_norm_nonneg lam _
  have hεU : 0 < ε * U := mul_pos hε hu
  set v : ℝ := d + ε * U / 2 with hv
  set w : ℝ := d + ε * U with hw
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hvw : v ≤ w := by linarith
  have hYv : ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / v)) ∂lawLeft lam ≤ 2 :=
    DsizePiece_up lam _ hY0 (S.Q j (k j)) v hQkpos hQkmom (by linarith)
  set t : ℝ := v / w with ht
  have ht0 : 0 ≤ t := div_nonneg hv0.le hw0.le
  have ht1 : t ≤ 1 := (div_le_one hw0).2 hvw
  have hgap : η ≤ 1 - t := by
    have h1 : 1 - t = (ε * U / 2) / w := by
      rw [ht, one_sub_div hw0.ne']
      congr 1
      rw [hw, hv]
      ring
    have h2 : w ≤ (W + ε) * U := by
      rw [add_mul]
      linarith
    have h3 : η = (ε * U / 2) / ((W + ε) * U) := by
      have : W + ε ≠ 0 := by positivity
      have : U ≠ 0 := hu.ne'
      rw [hη]
      field_simp
    rw [h1, h3]
    exact div_le_div_of_nonneg_left (by linarith) hw0 h2
  have hYw : ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / w)) ∂lawLeft lam
      ≤ ENNReal.ofReal (2 - η) := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / w)) ∂lawLeft lam
        ≤ ∫⁻ ω, (ENNReal.ofReal t
            * ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / v))
              + ENNReal.ofReal (1 - t)) ∂lawLeft lam := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add
            (mul_nonneg ht0 (Real.exp_pos _).le) (sub_nonneg.2 ht1)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h := DsizePiece_exp_le t (errZero lam (θ j) ω (k j) / v) ht0 ht1
          have e : t * (errZero lam (θ j) ω (k j) / v) = errZero lam (θ j) ω (k j) / w := by
            have := hv0.ne'
            have := hw0.ne'
            rw [ht]
            field_simp
          rwa [e] at h
      _ = ENNReal.ofReal t
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / v)) ∂lawLeft lam
              + ENNReal.ofReal (1 - t) := by
          rw [lintegral_add_right _ measurable_const,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal t * 2 + ENNReal.ofReal (1 - t) := by gcongr
      _ = ENNReal.ofReal (t * 2 + (1 - t)) := by
          rw [ENNReal.ofReal_add (by positivity) (sub_nonneg.2 ht1), ENNReal.ofReal_mul ht0,
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (2 - η) := ENNReal.ofReal_le_ofReal (by linarith)
  set E : Set LineEnv := {ω | δ < bigger (resp lam (θ j) ω 0 (k j) 0 0
    - resp lam (θ j) ω 0 (m j) 0 0) / U} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const ((hbm _ ((hmeas _).sub (hmeas _))).div_const U)
  have hmom : ∫⁻ ω, ENNReal.ofReal
      (Real.exp (2 * (errZero lam (θ j) ω (m j) / (ε * U)))) ∂lawLeft lam
        ≤ ENNReal.ofReal (max C 0) := by
    have h := hU (m j) (S.Q j)
      ⟨fun a ha _ => hsc.pos j a ha, fun a b ha hab _ => hsc.ratio j a b ha hab,
        fun a ha _ θ' => hsc.moment j a ha θ'⟩ hQ0 (m j) (le_trans (le_max_left _ _) hm1) hm1'
      le_rfl (θ j)
    refine le_trans (lintegral_mono fun ω => ?_) (h.trans (ENNReal.ofReal_le_ofReal
      (le_max_left _ _)))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hx := hX0 ω
    rw [show 2 * (errZero lam (θ j) ω (m j) / (ε * U))
        = (2 * errZero lam (θ j) ω (m j)) / (ε * U) by ring,
      show 2 * W / ε * errZero lam (θ j) ω (m j) / S.Q j (m j)
        = (2 * errZero lam (θ j) ω (m j)) * W / (ε * S.Q j (m j)) by
          have := hε.ne'
          have := hQmpos.ne'
          field_simp,
      div_le_div_iff₀ hεU (mul_pos hε hQmpos)]
    have := mul_le_mul_of_nonneg_left hQmU (show 0 ≤ 2 * errZero lam (θ j) ω (m j) * ε by
      positivity)
    nlinarith [this]
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (m j) / w))
      ≤ ENNReal.ofReal (Real.exp (δ / ε))
          * ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / w))
        + E.indicator (fun _ => ENNReal.ofReal K) ω
        + ENNReal.ofReal (1 / K)
          * ENNReal.ofReal (Real.exp (2 * (errZero lam (θ j) ω (m j) / (ε * U)))) := by
    intro ω
    by_cases hω : ω ∈ E
    · refine le_trans ?_ (add_le_add (le_add_self) le_rfl)
      rw [Set.indicator_of_mem hω, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add hK.le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : errZero lam (θ j) ω (m j) / w ≤ errZero lam (θ j) ω (m j) / (ε * U) :=
        div_le_div_of_nonneg_left (hX0 ω) hεU (by linarith)
      refine (Real.exp_le_exp.2 h1).trans ?_
      rw [one_div_mul_eq_div]
      exact DsizePiece_split _ K hK
    · refine le_trans ?_ (le_trans le_self_add le_self_add)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : bigger (resp lam (θ j) ω 0 (k j) 0 0 - resp lam (θ j) ω 0 (m j) 0 0) ≤ δ * U :=
        (div_le_iff₀ hu).1 (not_lt.1 hω)
      have h2 : errZero lam (θ j) ω (m j) ≤ errZero lam (θ j) ω (k j) + δ * U :=
        (DsizePiece_bigger _ _).trans (add_le_add le_rfl h1)
      have h3 : δ * U / w ≤ δ / ε := by
        rw [div_le_div_iff₀ hw0 hε]
        have := mul_le_mul_of_nonneg_left (show ε * U ≤ w by linarith) hδ.le
        nlinarith [this]
      calc errZero lam (θ j) ω (m j) / w
          ≤ (errZero lam (θ j) ω (k j) + δ * U) / w := by gcongr
        _ = δ * U / w + errZero lam (θ j) ω (k j) / w := by ring
        _ ≤ δ / ε + errZero lam (θ j) ω (k j) / w := add_le_add h3 le_rfl
  have hXw : ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (m j) / w)) ∂lawLeft lam ≤ 2 := by
    have hm1f : Measurable fun ω => ENNReal.ofReal (Real.exp (δ / ε))
        * ENNReal.ofReal (Real.exp (errZero lam (θ j) ω (k j) / w)) :=
      (hmY.div_const w).exp.ennreal_ofReal.const_mul _
    have hm2f : Measurable (E.indicator fun _ => ENNReal.ofReal K) :=
      measurable_const.indicator hEm
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left (hm1f.fun_add hm2f), lintegral_add_left hm1f,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const hEm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (add_le_add (add_le_add (mul_le_mul_right hYw _) (mul_le_mul_right hP _))
      (mul_le_mul_right hmom _)) ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (δ / ε) * (2 - η) = 2 - η / 2 := by
      rw [hexpδ, div_mul_cancel₀ _ h2η.ne']
    have e2 : K * (η / (4 * K)) = η / 4 := by
      have := hK.ne'
      field_simp
    have e3 : 1 / K * max C 0 ≤ η / 4 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hK, hKdef]
      have : η / 4 * (4 * max C 0 / η + 1) = max C 0 + η / 4 := by
        have := hη0.ne'
        field_simp
      linarith
    linarith
  exact DsizePiece_le lam _ w hw0 hXw

/-- The same for the largest norms over the phases. -/
private lemma DsizePiece_norm (𝓜 : Set Model) (lam : Model) (S : Scales)
    (hsc : ScaleHyp 𝓜 lam (3 / 8) (5 / 8) 1 Real.sqrt S)
    (stretch : StretchStmt 𝓜) (umom : UniformMoment 𝓜) (lshift : LineShiftStmt 𝓜)
    (m k : ℕ → ℕ) (l : ℝ) (hl : 0 < l)
    (hm : Tendsto (fun j => (m j : ℝ) / S.n j) atTop (𝓝 l))
    (hk : Tendsto (fun j => (k j : ℝ) / S.n j) atTop (𝓝 l))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, dNorm lam (m j) ≤ dNorm lam (k j) + ε * S.unit j := by
  classical
  let Bad : ℕ → ℝ → Prop := fun j t =>
    ¬ normExp (lawLeft lam) (fun ω => errZero lam t ω (m j))
      ≤ normExp (lawLeft lam) (fun ω => errZero lam t ω (k j)) + ε * S.unit j
  let θ : ℕ → ℝ := fun j => if h : ∃ t, Bad j t then h.choose else 0
  filter_upwards [DsizePiece_one 𝓜 lam S hsc stretch umom lshift m k l hl hm hk θ ε hε,
    (DsizePiece_top S hsc.n_top k l hl hk).eventually_ge_atTop 1] with j hj hk1
  have hnot : ¬ ∃ t, Bad j t := by
    intro h
    have hθ : θ j = h.choose := dite_eq_left h
    exact h.choose_spec (hθ ▸ hj)
  have hbdd : BddAbove (Set.range fun t : ℝ =>
      normExp (lawLeft lam) fun ω => errZero lam t ω (k j)) := by
    refine ⟨S.Q j (k j), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact DsizePiece_le lam _ _ (hsc.pos j _ hk1) (hsc.moment j (k j) hk1 t)
  unfold dNorm
  refine ciSup_le fun t => ?_
  have h1 : ¬ Bad j t := fun h => hnot ⟨t, h⟩
  exact (not_not.1 h1).trans (add_le_add (le_ciSup hbdd t) le_rfl)

private lemma DsizePiece_extend (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (a d N : ℕ → ℕ) (l : ℝ)
    (ha : Tendsto (fun i => (a i : ℝ) / N (ψ i)) atTop (𝓝 l))
    (hd : Tendsto (fun j => (d j : ℝ) / N j) atTop (𝓝 l)) :
    Tendsto (fun j => ((Function.extend ψ a d j : ℕ) : ℝ) / N j) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at ha hd ⊢
  intro e he
  obtain ⟨I, hI⟩ := ha e he
  obtain ⟨J, hJ⟩ := hd e he
  refine ⟨max (ψ I) J, fun j hj => ?_⟩
  by_cases h : ∃ i, ψ i = j
  · obtain ⟨i, rfl⟩ := h
    rw [hψ.injective.extend_apply]
    exact hI i (hψ.le_iff_le.1 (le_trans (le_max_left _ _) hj))
  · rw [Function.extend_apply' _ _ _ h]
    exact hJ j (le_trans (le_max_right _ _) hj)

/-- Lengths near `l` in units of the record length have nearly the same norm. -/
private lemma DsizePiece_equi (𝓜 : Set Model) (lam : Model) (S : Scales)
    (hsc : ScaleHyp 𝓜 lam (3 / 8) (5 / 8) 1 Real.sqrt S)
    (stretch : StretchStmt 𝓜) (umom : UniformMoment 𝓜) (lshift : LineShiftStmt 𝓜)
    (l : ℝ) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a b : ℕ, |(a : ℝ) / S.n j - l| < δ →
      |(b : ℝ) / S.n j - l| < δ → dNorm lam a ≤ dNorm lam b + ε * S.unit j := by
  by_contra h
  have hfr : ∀ i : ℕ, ∃ᶠ j in atTop, ∃ a b : ℕ, |(a : ℝ) / S.n j - l| < 1 / ((i : ℝ) + 1) ∧
      |(b : ℝ) / S.n j - l| < 1 / ((i : ℝ) + 1) ∧ dNorm lam b + ε * S.unit j < dNorm lam a := by
    intro i hi
    refine h ⟨1 / ((i : ℝ) + 1), by positivity, hi.mono fun j hj a b ha hb => ?_⟩
    exact not_lt.1 fun hlt => hj ⟨a, b, ha, hb, hlt⟩
  obtain ⟨ψ, hψ, hbad⟩ := extraction_forall_of_frequently hfr
  choose a b ha hb hlt using hbad
  have hd : Tendsto (fun j => (⌊l * (S.n j : ℝ)⌋₊ : ℝ) / S.n j) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp (tendsto_natCast_atTop_atTop.comp hsc.n_top)
  have hlim : ∀ c : ℕ → ℕ, (∀ i, |(c i : ℝ) / S.n (ψ i) - l| < 1 / ((i : ℝ) + 1)) →
      Tendsto (fun i => (c i : ℝ) / S.n (ψ i)) atTop (𝓝 l) := by
    intro c hc
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (hc i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hm := DsizePiece_extend ψ hψ a _ S.n l (hlim a ha) hd
  have hk := DsizePiece_extend ψ hψ b _ S.n l (hlim b hb) hd
  have hev := DsizePiece_norm 𝓜 lam S hsc stretch umom lshift _ _ l hl hm hk ε hε
  obtain ⟨i, hi⟩ := (hψ.tendsto_atTop.eventually hev).exists
  rw [hψ.injective.extend_apply, hψ.injective.extend_apply] at hi
  exact absurd (hlt i) (not_lt.2 hi)

theorem DsizePiece_holds (𝓜 : Set Model) : DsizePiece 𝓜 := by
  intro recHyp _ stretch _ umom _ lshift lam ε S hrec φ hφ Ω _ P _ F G R hfam
  have hsc := recHyp lam ε S hrec
  have hunit : ∀ j, 0 < S.unit (φ j) := fun j => hsc.pos _ _ (hrec.n_pos _)
  let g : ℝ → ℕ → ℝ := fun l j => dNorm lam ⌊l * (S.n (φ j) : ℝ)⌋₊ / S.unit (φ j)
  have hfl : ∀ l : ℝ, 0 < l →
      Tendsto (fun j => (⌊l * (S.n j : ℝ)⌋₊ : ℝ) / S.n j) atTop (𝓝 l) := fun l hl =>
    (tendsto_nat_floor_mul_div_atTop hl.le).comp (tendsto_natCast_atTop_atTop.comp hsc.n_top)
  have hfl1 : ∀ l : ℝ, 0 < l → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j in atTop, |(⌊l * (S.n (φ j) : ℝ)⌋₊ : ℝ) / S.n (φ j) - l| < δ := by
    intro l hl δ hδ
    have h := hφ.tendsto_atTop.eventually ((Metric.tendsto_nhds.1 (hfl l hl)) δ hδ)
    exact h.mono fun j hj => by rwa [Real.dist_eq] at hj
  have key : ∀ l : ℝ, 0 < l → ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a b : ℕ,
      |(a : ℝ) / S.n (φ j) - l| < δ → |(b : ℝ) / S.n (φ j) - l| < δ →
      |dNorm lam a / S.unit (φ j) - dNorm lam b / S.unit (φ j)| ≤ e := by
    intro l hl e he
    obtain ⟨δ, hδ, h⟩ := DsizePiece_equi 𝓜 lam S hsc stretch umom lshift l hl e he
    refine ⟨δ, hδ, (hφ.tendsto_atTop.eventually h).mono fun j hj a b ha hb => ?_⟩
    have hu := hunit j
    have one : ∀ x y : ℕ, dNorm lam x ≤ dNorm lam y + e * S.unit (φ j) →
        dNorm lam x / S.unit (φ j) - dNorm lam y / S.unit (φ j) ≤ e := by
      intro x y hxy
      rw [div_sub_div_same, div_le_iff₀ hu]
      linarith
    exact abs_sub_le_iff.2 ⟨one a b (hj a b ha hb), one b a (hj b a hb ha)⟩
  have hrat : ∀ r : ℚ, 0 < r → Tendsto (g r) atTop
      (𝓝 (normExp P fun ω => bigger (F 0 r 0 0 ω, G 0 r 0 0 ω))) := fun r hr =>
    hfam.normConv r hr (fun j => ⌊(r : ℝ) * (S.n j : ℝ)⌋₊) (hfl r (by exact_mod_cast hr))
  have hcau : ∀ l : ℝ, 0 < l → CauchySeq (g l) := by
    intro l hl
    rw [Metric.cauchySeq_iff']
    intro e he
    obtain ⟨δ, hδ, h⟩ := key l hl (e / 5) (by positivity)
    obtain ⟨r, hlr, hrl⟩ := exists_rat_btwn (show l < l + δ / 2 by linarith)
    have hr0 : (0 : ℝ) < r := lt_trans hl hlr
    have hr0' : 0 < r := by exact_mod_cast hr0
    have hev : ∀ᶠ j in atTop, dist (g l j)
        (normExp P fun ω => bigger (F 0 r 0 0 ω, G 0 r 0 0 ω)) ≤ 2 * (e / 5) := by
      filter_upwards [h, hfl1 l hl δ hδ, hfl1 r hr0 (δ / 2) (by positivity),
        (Metric.tendsto_nhds.1 (hrat r hr0')) (e / 5) (by positivity)] with j hj h1 h2 h3
      have h2' : |(⌊(r : ℝ) * (S.n (φ j) : ℝ)⌋₊ : ℝ) / S.n (φ j) - l| < δ := by
        have t := abs_sub_le ((⌊(r : ℝ) * (S.n (φ j) : ℝ)⌋₊ : ℝ) / S.n (φ j)) r l
        have t' : |(r : ℝ) - l| < δ / 2 := by
          rw [abs_of_pos (sub_pos.2 hlr)]
          linarith
        linarith
      have h4 := hj _ _ h1 h2'
      rw [← Real.dist_eq] at h4
      have t := dist_triangle (g l j) (g r j)
        (normExp P fun ω => bigger (F 0 r 0 0 ω, G 0 r 0 0 ω))
      change dist (g l j) (g r j) ≤ e / 5 at h4
      linarith
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
    refine ⟨n0, fun n hn => ?_⟩
    have t := dist_triangle_right (g l n) (g l n0)
      (normExp P fun ω => bigger (F 0 r 0 0 ω, G 0 r 0 0 ω))
    linarith [hn0 n hn, hn0 n0 le_rfl]
  let dz : ℝ → ℝ := fun l => limUnder atTop (g l)
  have hg : ∀ l : ℝ, 0 < l → Tendsto (g l) atTop (𝓝 (dz l)) := fun l hl =>
    (hcau l hl).tendsto_limUnder
  have hrz : ∀ r : ℚ, 0 < r →
      dz r = normExp P fun ω => bigger (F 0 r 0 0 ω, G 0 r 0 0 ω) := fun r hr =>
    tendsto_nhds_unique (hg r (by exact_mod_cast hr)) (hrat r hr)
  refine ⟨dz, { cont := ?_, nonneg := ?_, one := ?_, le_sqrt := ?_, conv := ?_, rat := hrz }⟩
  · intro l hl
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun e he => ?_)
    have hl0 : (0 : ℝ) < l := hl
    obtain ⟨δ, hδ, h⟩ := key l hl0 (e / 2) (by positivity)
    refine ⟨min (δ / 2) l, lt_min (by positivity) hl0, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    have hs1 : |s - l| < δ / 2 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs0 : 0 < s := by
      have := (abs_lt.1 (lt_of_lt_of_le hs (min_le_right _ _))).1
      linarith
    have hev : ∀ᶠ j in atTop, |g s j - g l j| ≤ e / 2 := by
      filter_upwards [h, hfl1 l hl0 δ hδ, hfl1 s hs0 (δ / 2) (by positivity)] with j hj h1 h2
      have h2' : |(⌊s * (S.n (φ j) : ℝ)⌋₊ : ℝ) / S.n (φ j) - l| < δ := by
        have t := abs_sub_le ((⌊s * (S.n (φ j) : ℝ)⌋₊ : ℝ) / S.n (φ j)) s l
        linarith
      exact hj _ _ h2' h1
    have := le_of_tendsto ((hg s hs0).sub (hg l hl0)).abs hev
    linarith
  · intro s hs
    refine ge_of_tendsto' (hg s hs) fun j => div_nonneg ?_ (hunit j).le
    exact Real.iSup_nonneg fun t => DsizePiece_norm_nonneg lam _
  · have h := hrz 1 one_pos
    rw [Rat.cast_one] at h
    exact h.trans hfam.lengthOne
  · intro s hs
    have h2 := (hsc.conv (fun j => ⌊s * (S.n j : ℝ)⌋₊) s hs (hfl s hs)).comp hφ.tendsto_atTop
    refine le_of_tendsto_of_tendsto (hg s hs) h2 ?_
    have h1 : ∀ᶠ j in atTop, 1 ≤ ⌊s * (S.n (φ j) : ℝ)⌋₊ :=
      hφ.tendsto_atTop.eventually
        ((DsizePiece_top S hsc.n_top _ s hs (hfl s hs)).eventually_ge_atTop 1)
    filter_upwards [h1] with j hj
    exact div_le_div_of_nonneg_right (hrec.d_le _ _ hj) (hunit j).le
  · intro m l hl hm
    have hmain : Tendsto (fun j => dNorm lam (m j) / S.unit (φ j) - g l j) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro e he
      obtain ⟨δ, hδ, h⟩ := key l hl (e / 2) (by positivity)
      filter_upwards [h, hfl1 l hl δ hδ, (Metric.tendsto_nhds.1 hm) δ hδ] with j hj h1 h2
      rw [Real.dist_eq] at h2
      rw [Real.dist_eq, sub_zero]
      have := hj _ _ h2 h1
      change |dNorm lam (m j) / S.unit (φ j) - g l j| ≤ e / 2 at this
      linarith
    have := hmain.add (hg l hl)
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _

end ArwHyper.Lengths
