/-
Activated random walk in dimension one: the bound on increases, `critical:eq:up`, lines 907-913.

For `0 < γ < 1/4` the two end intervals of `⌊γ m⌋` sites are used. The inside input of an end
interval is bracketed by testing two extreme inputs against the response of the whole interval,
and the one-sided comparison then bounds the increase.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.LimitFamily.Basics

open MeasureTheory ArwStacks ArwDensity
open scoped ENNReal

namespace ArwHyper

namespace L3Aux

lemma scales_mono {lam : Model} {b B : ℝ} {Q : ℕ → ℝ} {n k : ℕ} (h : ScalesUpTo lam b B Q n)
    (hk : k ≤ n) : ScalesUpTo lam b B Q k :=
  ⟨fun m h1 h2 => h.pos m h1 (h2.trans hk),
    fun i m h1 h2 h3 => h.ratio i m h1 h2 (h3.trans hk),
    fun m h1 h2 θ => h.moment m h1 (h2.trans hk) θ⟩

lemma one_le_Q {lam : Model} {b B : ℝ} {Q : ℕ → ℝ} {n m : ℕ} (h : ScalesUpTo lam b B Q n) (hb : 0 < b)
    (h1 : 1 ≤ Q 1) (hm : 1 ≤ m) (hmn : m ≤ n) : 1 ≤ Q m := by
  have hr := (h.ratio 1 m le_rfl hm hmn).2
  have hQm := h.pos m hm hmn
  have hle : (((1 : ℕ) : ℝ) / m) ^ b ≤ 1 := by
    refine Real.rpow_le_one (by positivity) ?_ hb.le
    rw [div_le_one (by exact_mod_cast hm)]
    exact_mod_cast hm
  have := hr.trans hle
  rw [div_le_one hQm] at this
  exact h1.trans this

/-- Some integer input pair of the box of radius `R` about zero has residual above `thr`. -/
def bad (lam : Model) (θ : ℝ) (m : ℕ) (R thr : ℝ) : Set LineEnv :=
  {ω | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ R ∧ |(c : ℝ) - 0| ≤ R ∧ thr < resAt lam θ ω 0 m a c}

lemma measurableSet_bad {lam : Model} {θ : ℝ} {m : ℕ} {R thr : ℝ}
    (h : ∀ a c : ℤ, Measurable fun ω => resp lam θ ω 0 m a c) :
    MeasurableSet (bad lam θ m R thr) := by
  have hres : ∀ a c : ℤ, Measurable fun ω => resAt lam θ ω 0 m a c := by
    intro a c
    exact (((h a c).fst.sub_const _).abs).max (((h a c).snd.sub_const _).abs)
  have : bad lam θ m R thr = ⋃ a : ℤ, ⋃ c : ℤ,
      {ω | |(a : ℝ) - 0| ≤ R ∧ |(c : ℝ) - 0| ≤ R ∧ thr < resAt lam θ ω 0 m a c} := by
    ext ω; simp [bad]
  rw [this]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c => ?_
  exact (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (measurableSet_lt measurable_const (hres a c)))

lemma of_not_bad {lam : Model} {θ : ℝ} {m : ℕ} {R thr thr' : ℝ} {ω : LineEnv}
    (h : ω ∉ bad lam θ m R thr) (ht : thr ≤ thr') (a c : ℤ) (ha : |(a : ℝ)| ≤ R)
    (hc : |(c : ℝ)| ≤ R) :
    |(resp lam θ ω 0 m a c).1 - ((a : ℝ) - c) / (m + 1)| ≤ thr' ∧
      |(resp lam θ ω 0 m a c).2 - ((c : ℝ) - a) / (m + 1)| ≤ thr' := by
  have : resAt lam θ ω 0 m a c ≤ thr := by
    by_contra hlt
    exact h ⟨a, c, by simpa using ha, by simpa using hc, not_le.1 hlt⟩
  exact max_le_iff.1 (this.trans ht)

/-- An antitone function: a point whose value lies strictly between the values at `N` and `-N`
lies in `[-N, N]`. -/
lemma bracket {f : ℤ → ℝ} (hf : Antitone f) {s N : ℤ} (h1 : f N < f s) (h2 : f s < f (-N)) :
    |(s : ℝ)| ≤ N := by
  have hsN : s ≤ N := by
    by_contra h
    exact absurd (hf (le_of_lt (not_le.1 h))) (not_le.2 h1)
  have hNs : -N ≤ s := by
    by_contra h
    exact absurd (hf (le_of_lt (not_le.1 h))) (not_le.2 h2)
  rw [abs_le]
  constructor
  · exact_mod_cast hNs
  · exact_mod_cast hsN

/-- The inside input `s` of an end interval of `k` sites lies in `[-N, N]`. Here `f` is the
response of the end interval as a function of `s`, and `w` its response at the actual `s`. -/
lemma inside {f : ℤ → ℝ} (hf : Antitone f) {s N : ℤ} {a LD E w k1 : ℝ} (hk1 : 0 < k1)
    (hfs : f s = w) (ha : |a| ≤ LD)
    (hfN : |f N - (a - N) / k1| ≤ E) (hfN' : |f (-N) - (a - ((-N : ℤ) : ℝ)) / k1| ≤ E)
    (hw : |w| + E < ((N : ℝ) - LD) / k1) : |(s : ℝ)| ≤ N := by
  have h1 := (abs_le.1 hfN).2
  have h2 := (abs_le.1 hfN').1
  have h3 := abs_le.1 ha
  have h4 : (a - N) / k1 ≤ -(((N : ℝ) - LD) / k1) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hk1.le
  have h5 : ((N : ℝ) - LD) / k1 ≤ (a - ((-N : ℤ) : ℝ)) / k1 := by
    refine div_le_div_of_nonneg_right ?_ hk1.le
    push_cast; linarith
  refine bracket hf ?_ ?_
  · rw [hfs]; linarith [neg_abs_le w]
  · rw [hfs]; linarith [le_abs_self w]

end L3Aux

open L3Aux

set_option maxHeartbeats 1000000 in
-- one long estimate
theorem L3_holds (𝓜 : Set Model) : L3 𝓜 := by
  intro hbox hsolve hshift hcut hone lam b B hc
  obtain ⟨hlam, hb, hbB, hB⟩ := hc
  obtain ⟨C0, _, hboxH⟩ := hbox lam b B hlam hb hbB hB
  set C := max C0 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0C : C0 ≤ C := le_max_left _ _
  have hC : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨3, by norm_num, fun L hL => ?_⟩
  set X : ℝ := 3 * L + C * (1 + Real.log (2 + L)) + C * (1 + 2 / b) + C * Real.log (8 * C) + 1
    with hX
  set M : ℝ := 2 * X + 2 with hM
  have hlogL : 0 ≤ Real.log (2 + L) := Real.log_nonneg (by linarith only [hL])
  have hlogC : 0 ≤ Real.log (8 * C) := Real.log_nonneg (by linarith only [hC1])
  have h2b : 0 ≤ 2 / b := by positivity
  have hX1 : 3 * L + 1 ≤ X := by
    have h1 : 0 ≤ C * (1 + Real.log (2 + L)) := mul_nonneg hC.le (by linarith only [hlogL])
    have h2 : 0 ≤ C * (1 + 2 / b) := mul_nonneg hC.le (by linarith only [h2b])
    have h3 : 0 ≤ C * Real.log (8 * C) := mul_nonneg hC.le hlogC
    rw [hX]; linarith only [h1, h2, h3]
  have hML : L ≤ M := by rw [hM]; linarith only [hX1, hL]
  have hM1 : 1 ≤ M := hL.trans hML
  have hlogM : 0 ≤ Real.log (2 + 4 * M) := Real.log_nonneg (by linarith only [hM1])
  -- the logarithm in `M` is smaller than half of `M`
  have hClog : C * Real.log (2 + 4 * M) ≤ 1 / 4 + M / 2 + C * Real.log (8 * C) := by
    have h8 : (0 : ℝ) < 8 * C := by linarith only [hC]
    have h2M : (0 : ℝ) < 2 + 4 * M := by linarith only [hM1]
    have h := Real.log_le_sub_one_of_pos (div_pos h2M h8)
    rw [Real.log_div h2M.ne' h8.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hC.le
    have he : C * ((2 + 4 * M) / (8 * C) - 1) = (2 + 4 * M) / 8 - C := by
      field_simp
    rw [he, mul_sub] at h'
    linarith only [h', hC]
  set CL : ℝ := 2 + 2 * C * (3 + Real.log (2 + 4 * M)) with hCL
  have hCL2 : 2 ≤ CL := by
    have : 0 ≤ 2 * C * (3 + Real.log (2 + 4 * M)) := mul_nonneg (by linarith only [hC, hlogM]) (by linarith)
    rw [hCL]; linarith only [this]
  refine ⟨CL, by linarith only [hCL2], fun γ hγ hγ4 => ?_⟩
  have hγ1 : γ ≤ 1 := by linarith only [hγ4]
  set H : ℝ := 4 * M / γ ^ 2 with hHdef
  have hγ2 : (0 : ℝ) < γ ^ 2 := by positivity
  have hγ21 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hH1 : 1 ≤ H := by
    rw [hHdef, le_div_iff₀ hγ2]; linarith only [hM1, hγ21]
  obtain ⟨QL, hQL⟩ := hboxH L hL
  obtain ⟨QH, hQH⟩ := hboxH H hH1
  refine ⟨max 1 (max QL QH), ⌈2 / γ⌉₊, fun n Q hsc hQ0 m hm0 hm1 hmn θ t ht => ?_⟩
  have hQ1 : 1 ≤ Q 1 := (le_max_left _ _).trans hQ0
  have hQQL : QL ≤ Q 1 := (le_max_left _ _).trans ((le_max_right _ _).trans hQ0)
  have hQQH : QH ≤ Q 1 := (le_max_right _ _).trans ((le_max_right _ _).trans hQ0)
  set k := ⌊γ * m⌋₊ with hkdef
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hγm : 2 ≤ γ * m := by
    have h : 2 / γ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm0)
    rw [div_le_iff₀ hγ] at h
    linarith only [h]
  have hkle : (k : ℝ) ≤ γ * m := Nat.floor_le (by positivity)
  have hklt : γ * m < k + 1 := Nat.lt_floor_add_one _
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith only [hγm, hklt])
  have hkm : k < m := by
    have : (k : ℝ) < m := by
      have : γ * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hγ4.le (by positivity)
      linarith only [this, hγm, hmR, hkle]
    exact_mod_cast this
  have hkn : k ≤ n := by omega
  set u : ℤ := ((m - k : ℕ) : ℤ) with hu
  set θ' : ℝ := θ + u * lam.rho with hθ'
  have hQm := hsc.pos m hm1 hmn
  have hQk := hsc.pos k hk1 hkn
  have hQm1 : 1 ≤ Q m := one_le_Q hsc hb hQ1 hm1 hmn
  set D : ℝ := ((m : ℝ) + 1) * Q m with hD
  set d : ℝ := ((k : ℝ) + 1) * Q k with hd
  have hD0 : 0 < D := by positivity
  have hd0 : 0 < d := by positivity
  have ht0 : 0 < t := by linarith only [ht]
  -- the three bad events
  set S1 := bad lam θ m (L * t * D) (C0 * (t + Real.log (2 + L)) * Q m) with hS1
  set S2 := bad lam θ k (H * t * d) (C0 * (t + Real.log (2 + H)) * Q k) with hS2
  set S3 := bad lam θ' k (H * t * d) (C0 * (t + Real.log (2 + H)) * Q k) with hS3
  have hzero : ∀ R : ℝ, 0 ≤ R → |(0 : ℝ)| ≤ R := fun R hR => by simpa using hR
  have p1 : lawLeft lam S1 ≤ ENNReal.ofReal (Real.exp (-t)) :=
    hQL m Q hm1 (scales_mono hsc hmn) hQQL θ t 0 0 ht
      (hzero _ (by positivity)) (hzero _ (by positivity))
  have hH0 : 0 ≤ H := by linarith only [hH1]
  have p2 : lawLeft lam S2 ≤ ENNReal.ofReal (Real.exp (-t)) :=
    hQH k Q hk1 (scales_mono hsc hkn) hQQH θ t 0 0 ht
      (hzero _ (by positivity)) (hzero _ (by positivity))
  have p3 : lawLeft lam (trans u ⁻¹' S3) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have hm : MeasurableSet S3 :=
      measurableSet_bad fun a c => (hshift lam hlam).1 θ' 0 k a c
    rw [((hshift lam hlam).2.1 u).measure_preimage hm.nullMeasurableSet]
    exact hQH k Q hk1 (scales_mono hsc hkn) hQQH θ' t 0 0 ht
      (hzero _ (by positivity)) (hzero _ (by positivity))
  refine le_trans (measure_mono_ae (t := S1 ∪ S2 ∪ trans u ⁻¹' S3) ?_) ?_
  swap
  · refine le_trans (measure_union_le _ _) (le_trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add p1 p2)) p3) ?_)
    have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add he he, ← ENNReal.ofReal_add (add_nonneg he he) he]
    exact ENNReal.ofReal_le_ofReal (by linarith only [he])
  filter_upwards [hsolve lam hlam, hcut lam hlam, hone lam hlam] with ω hs hcutω honeω
  intro (hE : ∃ a c a' c' : ℤ, _)
  show ω ∈ S1 ∪ S2 ∪ trans u ⁻¹' S3
  by_contra hn
  simp only [Set.mem_union, not_or, Set.mem_preimage] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  obtain ⟨a, c, a', c', ha, hcc, ha', hc', haa, hccc, hlt⟩ := hE
  simp only [bigD] at ha hcc ha' hc' hlt
  rw [← hD] at ha hcc ha' hc' hlt
  refine absurd hlt (not_lt.2 ?_)
  -- the thresholds
  set Em : ℝ := C * (t + Real.log (2 + L)) * Q m with hEm
  set Ek : ℝ := C * (t + Real.log (2 + H)) * Q k with hEk
  have hlogH : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith only [hH0])
  have hinvγ : 0 ≤ Real.log (1 / γ) := Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith only [hγ1])
  have hlogH' : Real.log (2 + H) ≤ Real.log (2 + 4 * M) + 2 * Real.log (1 / γ) := by
    have h2M : (0 : ℝ) < 2 + 4 * M := by linarith only [hM1]
    have h1 : 2 + H ≤ (2 + 4 * M) / γ ^ 2 := by
      rw [hHdef, le_div_iff₀ hγ2, add_mul, div_mul_cancel₀ _ hγ2.ne']
      linarith only [hγ21]
    refine (Real.log_le_log (by linarith only [hH0]) h1).trans (le_of_eq ?_)
    rw [Real.log_div h2M.ne' hγ2.ne', Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  -- the ratios of the scales
  have hratio := hsc.ratio k m hk1 hkm.le hmn
  have hkmγ : (k : ℝ) / m ≤ γ := by
    rw [div_le_iff₀ (by linarith only [hmR])]; exact hkle
  have hQkγ : Q k ≤ γ ^ b * Q m := by
    have h := hratio.2.trans (Real.rpow_le_rpow (by positivity) hkmγ hb.le)
    rwa [div_le_iff₀ hQm] at h
  have hγb1 : γ ^ b ≤ 1 := Real.rpow_le_one hγ.le hγ1 hb.le
  have hγb0 : 0 ≤ γ ^ b := Real.rpow_nonneg hγ.le _
  have hγblog : γ ^ b * Real.log (1 / γ) ≤ 1 / b := by
    have h := Real.log_le_rpow_div (x := 1 / γ) (by positivity) hb
    have h' := mul_le_mul_of_nonneg_left h hγb0
    have he : γ ^ b * ((1 / γ) ^ b / b) = 1 / b := by
      rw [← mul_div_assoc, ← Real.mul_rpow hγ.le (by positivity), mul_one_div_cancel hγ.ne',
        Real.one_rpow]
    rwa [he] at h'
  have hhalf : γ * (m + 1) / 2 ≤ (k : ℝ) + 1 := by
    have : γ * ((m : ℝ) + 1) ≤ γ * (2 * m) := mul_le_mul_of_nonneg_left (by linarith only [hmR]) hγ.le
    linarith only [this, hklt]
  have hDd : M * t * D ≤ H * t * d := by
    have hQmk : Q m ≤ (2 / γ) * Q k := by
      have h1 := hratio.1
      have h2 : γ / 2 ≤ (k : ℝ) / m := by
        rw [le_div_iff₀ (by linarith only [hmR])]
        have : γ * ((m : ℝ) + 1) / 2 = γ / 2 * m + γ / 2 := by ring
        linarith only [this, hklt, hγm]
      have h3 : γ / 2 ≤ ((k : ℝ) / m) ^ B := by
        have hle1 : (k : ℝ) / m ≤ 1 := hkmγ.trans hγ1
        have h4 : ((k : ℝ) / m) ^ (1 : ℝ) ≤ ((k : ℝ) / m) ^ B :=
          Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le (by linarith only [hγ]) h2) hle1 hB.le
        rw [Real.rpow_one] at h4
        exact h2.trans h4
      have h5 := h3.trans h1
      rw [le_div_iff₀ hQm] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 / γ by positivity)
      have h7 : 2 / γ * (γ / 2 * Q m) = Q m := by field_simp
      rwa [h7] at h6
    have hmk : (m : ℝ) + 1 ≤ (2 / γ) * ((k : ℝ) + 1) := by
      have h := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ 2 / γ by positivity)
      have h7 : 2 / γ * (γ * ((m : ℝ) + 1) / 2) = m + 1 := by field_simp
      rwa [h7] at h
    have hDle : D ≤ (2 / γ) * ((k : ℝ) + 1) * ((2 / γ) * Q k) :=
      mul_le_mul hmk hQmk hQm.le (by positivity)
    have h := mul_le_mul_of_nonneg_left hDle (show 0 ≤ M * t by positivity)
    refine h.trans (le_of_eq ?_)
    rw [hHdef, hd]; field_simp; ring
  -- the two test inputs
  set N : ℤ := ⌊M * t * D⌋ with hN
  have hNle : (N : ℝ) ≤ M * t * D := Int.floor_le _
  have hNgt : M * t * D - 1 < N := Int.sub_one_lt_floor _
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
  have hNbox : |(N : ℝ)| ≤ H * t * d := by
    rw [abs_of_nonneg hN0]; exact hNle.trans hDd
  have hNbox' : |((-N : ℤ) : ℝ)| ≤ H * t * d := by
    push_cast; rwa [abs_neg]
  have hLD : ∀ x : ℤ, |(x : ℝ)| ≤ L * D → |(x : ℝ)| ≤ L * t * D := fun x hx =>
    hx.trans (by
      have : L * 1 ≤ L * t := mul_le_mul_of_nonneg_left ht (by linarith only [hL])
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this hD0.le)
  have hLH : ∀ x : ℤ, |(x : ℝ)| ≤ L * D → |(x : ℝ)| ≤ H * t * d := fun x hx =>
    (hLD x hx).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hML ht0.le) hD0.le).trans hDd)
  have hthr1 : C0 * (t + Real.log (2 + L)) * Q m ≤ Em :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0C (by linarith only [ht, hlogL])) hQm.le
  have hthr2 : C0 * (t + Real.log (2 + H)) * Q k ≤ Ek :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0C (by linarith only [ht, hlogH])) hQk.le
  have hU1 := of_not_bad n1 hthr1
  have hU2 := of_not_bad n2 hthr2
  have hU3 : ∀ x y : ℤ, |(x : ℝ)| ≤ H * t * d → |(y : ℝ)| ≤ H * t * d →
      |(resp lam θ ω (0 + u) k x y).1 - ((x : ℝ) - y) / (k + 1)| ≤ Ek ∧
        |(resp lam θ ω (0 + u) k x y).2 - ((y : ℝ) - x) / (k + 1)| ≤ Ek := by
    intro x y hx hy
    rw [zero_add, (hshift lam hlam).2.2 θ ω u k x y]
    exact of_not_bad n3 hthr2 x y hx hy
  -- the response of the whole interval at the lower input
  have hwhole : |(resp lam θ ω 0 m a c).1| ≤ 2 * L * Q m + Em ∧
      |(resp lam θ ω 0 m a c).2| ≤ 2 * L * Q m + Em := by
    obtain ⟨h1, h2⟩ := hU1 a c (hLD a ha) (hLD c hcc)
    have haux : ∀ x y : ℝ, |x| ≤ L * D → |y| ≤ L * D → |(x - y) / (m + 1)| ≤ 2 * L * Q m := by
      intro x y hx hy
      have hm1' : (0 : ℝ) < m + 1 := by positivity
      rw [abs_div, abs_of_pos hm1', div_le_iff₀ hm1']
      refine (abs_sub _ _).trans ((add_le_add hx hy).trans (le_of_eq ?_))
      rw [hD]; ring
    have tri : ∀ w z : ℝ, |w - z| ≤ Em → |z| ≤ 2 * L * Q m → |w| ≤ 2 * L * Q m + Em := by
      intro w z h h'
      have := abs_sub_abs_le_abs_sub w z
      linarith only [this, h, h']
    exact ⟨tri _ _ h1 (haux _ _ ha hcc), tri _ _ h2 (haux _ _ hcc ha)⟩
  have hkey : 2 * L * Q m + Em + Ek < ((N : ℝ) - L * D) / (k + 1) := by
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have htQ : 1 ≤ t * Q m := by
      have := mul_le_mul ht hQm1 zero_le_one ht0.le
      rwa [one_mul] at this
    have htQ0 : 0 ≤ t * Q m := by positivity
    have hlow : (M - L) * (t * Q m) - 1 ≤ ((N : ℝ) - L * D) / (k + 1) := by
      rw [le_div_iff₀ hk0]
      have h1 : t * Q m * (k + 1) ≤ t * D := by
        have : ((k : ℝ) + 1) ≤ m + 1 := by
          have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
          linarith only [this]
        have h := mul_le_mul_of_nonneg_left this htQ0
        refine h.trans (le_of_eq ?_)
        rw [hD]; ring
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ M - L by linarith only [hML])
      have h3 : L * D ≤ L * t * D := by
        have : L * 1 ≤ L * t := mul_le_mul_of_nonneg_left ht (by linarith only [hL])
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this hD0.le
      have h4 : (1 : ℝ) ≤ k + 1 := by
        have : (0 : ℝ) ≤ k := by positivity
        linarith only [this]
      have e1 : ((M - L) * (t * Q m) - 1) * (k + 1)
          = (M - L) * (t * Q m * (k + 1)) - (k + 1) := by ring
      have e2 : (M - L) * (t * D) = M * t * D - L * t * D := by ring
      linarith only [e1, e2, h2, h3, h4, hNgt]
    have hEm' : Em ≤ C * (1 + Real.log (2 + L)) * (t * Q m) := by
      have h : t + Real.log (2 + L) ≤ (1 + Real.log (2 + L)) * t := by
        have := mul_le_mul_of_nonneg_left ht hlogL
        linarith only [this]
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC.le) hQm.le
      refine h'.trans (le_of_eq ?_); ring
    have hEk' : Ek ≤ C * (1 + Real.log (2 + 4 * M) + 2 / b) * (t * Q m) := by
      have h0 : 0 ≤ C * (t + Real.log (2 + H)) := mul_nonneg hC.le (by linarith only [ht, hlogH])
      have h1 := mul_le_mul_of_nonneg_left hQkγ h0
      have h2 : γ ^ b * (t + Real.log (2 + H)) ≤ (1 + Real.log (2 + 4 * M) + 2 / b) * t := by
        have h3 : γ ^ b * (t + Real.log (2 + H))
            ≤ γ ^ b * (t + Real.log (2 + 4 * M)) + 2 * (γ ^ b * Real.log (1 / γ)) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right hlogH' t) hγb0
          refine le_trans ?_ (le_trans this (le_of_eq (by ring)))
          rw [add_comm]
        have h4 : γ ^ b * (t + Real.log (2 + 4 * M)) ≤ t + Real.log (2 + 4 * M) :=
          mul_le_of_le_one_left (by linarith only [ht, hlogM]) hγb1
        have h5 : t + Real.log (2 + 4 * M) + 2 / b ≤ (1 + Real.log (2 + 4 * M) + 2 / b) * t := by
          have := mul_le_mul_of_nonneg_left ht (add_nonneg hlogM h2b)
          linarith only [this]
        have h6 : 2 * (γ ^ b * Real.log (1 / γ)) ≤ 2 / b := by
          refine (mul_le_mul_of_nonneg_left hγblog zero_le_two).trans (le_of_eq ?_)
          ring
        linarith only [h3, h4, h5, h6]
      have h7 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hQm.le)
      calc Ek ≤ C * (t + Real.log (2 + H)) * (γ ^ b * Q m) := h1
        _ = C * Q m * (γ ^ b * (t + Real.log (2 + H))) := by ring
        _ ≤ C * Q m * ((1 + Real.log (2 + 4 * M) + 2 / b) * t) := h7
        _ = C * (1 + Real.log (2 + 4 * M) + 2 / b) * (t * Q m) := by ring
    have hbig : 2 * L + C * (1 + Real.log (2 + L)) + C * (1 + Real.log (2 + 4 * M) + 2 / b)
        < M - L - 1 := by
      have e1 : C * (1 + Real.log (2 + 4 * M) + 2 / b)
          = C * (1 + 2 / b) + C * Real.log (2 + 4 * M) := by ring
      have e2 : M = 2 * X + 2 := hM
      linarith only [e1, e2, hClog, hX, hM1]
    have h2L : 2 * L * Q m ≤ 2 * L * (t * Q m) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQm.le ht) (by linarith only [hL])
    have h := mul_lt_mul_of_pos_right hbig (show 0 < t * Q m by positivity)
    have e : (M - L - 1) * (t * Q m) = (M - L) * (t * Q m) - t * Q m := by ring
    have e' : (2 * L + C * (1 + Real.log (2 + L)) + C * (1 + Real.log (2 + 4 * M) + 2 / b))
        * (t * Q m) = 2 * L * (t * Q m) + C * (1 + Real.log (2 + L)) * (t * Q m)
          + C * (1 + Real.log (2 + 4 * M) + 2 / b) * (t * Q m) := by ring
    rw [e, e'] at h
    linarith only [h, hlow, h2L, hEm', hEk', htQ]
  -- the left response
  have hk0' : (0 : ℝ) < k + 1 := by positivity
  have hF : (resp lam θ ω 0 m a' c').1 - (resp lam θ ω 0 m a c).1
      ≤ ((a' : ℝ) - a) / (k + 1) + 2 * Ek := by
    set s := (cutInt lam θ ω 0 k m a c).1 with hsdef
    have hsN : |(s : ℝ)| ≤ N := by
      obtain ⟨_, _, _, hresp⟩ := hcutω θ 0 k m hk1 hkm a c
      refine inside (f := fun v => (resp lam θ ω 0 k a v).1) ((hs θ 0 k).2.1 a)
        (a := (a : ℝ)) (LD := L * D) (E := Ek) (w := (resp lam θ ω 0 m a c).1) hk0' ?_ ha
        (hU2 a N (hLH a ha) hNbox).1 (hU2 a (-N) (hLH a ha) hNbox').1 ?_
      · rw [hresp]
      · linarith only [hwhole.1, hkey]
    have hsbox : |(s : ℝ)| ≤ H * t * d := hsN.trans (hNle.trans hDd)
    have h := (honeω θ 0 k m hk1 hkm a c a' c' haa hccc).2.1 s (by simp [hsdef])
    have h1 := (abs_le.1 (hU2 a' s (hLH a' ha') hsbox).1).2
    have h2 := (abs_le.1 (hU2 a s (hLH a ha) hsbox).1).1
    have e : ((a' : ℝ) - s) / (k + 1) - ((a : ℝ) - s) / (k + 1) = ((a' : ℝ) - a) / (k + 1) := by
      ring
    linarith only [h, h1, h2, e]
  -- the right response
  have hG : (resp lam θ ω 0 m a' c').2 - (resp lam θ ω 0 m a c).2
      ≤ ((c' : ℝ) - c) / (k + 1) + 2 * Ek := by
    have hmk : m - (m - k) = k := Nat.sub_sub_self hkm.le
    have h1m : 0 < m - k := by omega
    have h2m : m - k < m := by omega
    set w := (cutInt lam θ ω 0 (m - k) m a c).1 - (cutInt lam θ ω 0 (m - k) m a c).2 with hwdef
    have hwN : |(w : ℝ)| ≤ N := by
      obtain ⟨_, _, _, hresp⟩ := hcutω θ 0 (m - k) m h1m h2m a c
      have hval : (resp lam θ ω (0 + u) k w c).2 = (resp lam θ ω 0 m a c).2 := by
        rw [hresp, hwdef, hu]
        simp only [hmk]
      have hanti : Antitone fun v : ℤ => (resp lam θ ω (0 + u) k v c).2 :=
        (hs θ (0 + u) k).2.2.1 c
      refine inside (f := fun v => (resp lam θ ω (0 + u) k v c).2) hanti
        (a := (c : ℝ)) (LD := L * D) (E := Ek) (w := (resp lam θ ω 0 m a c).2) hk0' hval hcc
        (hU3 N c hNbox (hLH c hcc)).2 (hU3 (-N) c hNbox' (hLH c hcc)).2 ?_
      linarith only [hwhole.2, hkey]
    have hwbox : |(w : ℝ)| ≤ H * t * d := hwN.trans (hNle.trans hDd)
    have h := (honeω θ 0 k m hk1 hkm a c a' c' haa hccc).2.2 w (by simp [hwdef])
    rw [← hu] at h
    have h1 := (abs_le.1 (hU3 w c' hwbox (hLH c' hc')).2).2
    have h2 := (abs_le.1 (hU3 w c hwbox (hLH c hcc)).2).1
    have e : ((c' : ℝ) - w) / (k + 1) - ((c : ℝ) - w) / (k + 1) = ((c' : ℝ) - c) / (k + 1) := by
      ring
    linarith only [h, h1, h2, e]
  -- the end of the proof
  set Z : ℝ := max ((a' : ℝ) - a) ((c' : ℝ) - c) with hZ
  have hZ0 : 0 ≤ Z := by
    have : (a : ℝ) ≤ a' := by exact_mod_cast haa
    exact le_trans (by linarith only [this]) (le_max_left _ _)
  have hlog2 : 0 ≤ Real.log (2 / γ) := Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith only [hγ1])
  have hstep : ∀ z : ℝ, z ≤ Z → z / (k + 1) + 2 * Ek
      ≤ CL * (Z / (γ * D) + γ ^ b * (t + Real.log (2 / γ))) * Q m := by
    intro z hz
    have h1 : z / (k + 1) ≤ CL * (Z / (γ * D)) * Q m := by
      have h2 : z / (k + 1) ≤ Z / (γ * (m + 1) / 2) :=
        (div_le_div_of_nonneg_right hz hk0'.le).trans
          (div_le_div_of_nonneg_left hZ0 (by positivity) hhalf)
      have e : Z / (γ * (m + 1) / 2) = 2 * (Z / (γ * D) * Q m) := by
        rw [hD]; field_simp
      have h3 : 2 * (Z / (γ * D) * Q m) ≤ CL * (Z / (γ * D) * Q m) :=
        mul_le_mul_of_nonneg_right hCL2 (mul_nonneg (div_nonneg hZ0 (by positivity)) hQm.le)
      rw [mul_assoc]
      linarith only [h2, h3, e]
    have h4 : 2 * Ek ≤ CL * (γ ^ b * (t + Real.log (2 / γ))) * Q m := by
      have hsum : t + Real.log (2 + H)
          ≤ (3 + Real.log (2 + 4 * M)) * (t + Real.log (2 / γ)) := by
        have h5 : Real.log (1 / γ) ≤ Real.log (2 / γ) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right one_le_two hγ.le)
        have h6 : Real.log (2 + 4 * M) ≤ Real.log (2 + 4 * M) * t :=
          le_mul_of_one_le_right hlogM ht
        have h7 : 0 ≤ Real.log (2 + 4 * M) * Real.log (2 / γ) := mul_nonneg hlogM hlog2
        have e : (3 + Real.log (2 + 4 * M)) * (t + Real.log (2 / γ))
            = 3 * t + 3 * Real.log (2 / γ) + Real.log (2 + 4 * M) * t
              + Real.log (2 + 4 * M) * Real.log (2 / γ) := by ring
        linarith only [e, hlogH', h5, h6, h7, ht0, hlog2]
      have h8 : 0 ≤ C * (t + Real.log (2 + H)) := mul_nonneg hC.le (by linarith only [ht, hlogH])
      have h9 : Ek ≤ C * ((3 + Real.log (2 + 4 * M)) * (t + Real.log (2 / γ))) * (γ ^ b * Q m) :=
        (mul_le_mul_of_nonneg_left hQkγ h8).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC.le)
            (mul_nonneg hγb0 hQm.le))
      have h10 : 0 ≤ γ ^ b * (t + Real.log (2 / γ)) * Q m :=
        mul_nonneg (mul_nonneg hγb0 (by linarith only [ht, hlog2])) hQm.le
      have h11 : 2 * C * (3 + Real.log (2 + 4 * M)) ≤ CL := by linarith only [hCL]
      have h12 := mul_le_mul_of_nonneg_right h11 h10
      have e : 2 * (C * ((3 + Real.log (2 + 4 * M)) * (t + Real.log (2 / γ))) * (γ ^ b * Q m))
          = 2 * C * (3 + Real.log (2 + 4 * M)) * (γ ^ b * (t + Real.log (2 / γ)) * Q m) := by
        ring
      have e' : CL * (γ ^ b * (t + Real.log (2 / γ))) * Q m
          = CL * (γ ^ b * (t + Real.log (2 / γ)) * Q m) := by ring
      linarith only [h12, h9, e, e']
    have e : CL * (Z / (γ * D) + γ ^ b * (t + Real.log (2 / γ))) * Q m
        = CL * (Z / (γ * D)) * Q m + CL * (γ ^ b * (t + Real.log (2 / γ))) * Q m := by ring
    rw [e]; linarith only [h1, h4]
  exact max_le (hF.trans (hstep _ (le_max_left _ _))) (hG.trans (hstep _ (le_max_right _ _)))

end ArwHyper
