/-
Activated random walk in dimension one, section 7: the splitting of a length into `K` parts
(lines 1246 to 1261).

At a length `l` where one response at zero has variance of order `q l ^ 2`, the average of that
response over a square of inputs has variance of the same order (the oscillation estimate). The
conditional variance estimate over `K` intervals of equal length bounds it from above by
`K log^2(2+K) q(l/K)^2`.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements
import PairedD1.FirstBound.TailMoment
import PairedD1.Balanced.BoxShift

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.Lengths

/-! ### The balanced source -/

theorem SplitPiece_prob (lam : Model) : IsProbabilityMeasure (lawLeft lam) := by
  unfold lawLeft; infer_instance

theorem SplitPiece_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    respS (balanced lam.rho θ) ω u m a c = resp lam θ ω u m a c := by
  unfold respS outS resp
  split_ifs with h
  · rfl
  · rfl

theorem SplitPiece_bigger_resid (lam : Model) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    bigger (residS (balanced lam.rho 0) ω u m a c) = resAt lam 0 ω u m a c := by
  unfold residS resAt
  rw [SplitPiece_resp]

/-! ### The boxes -/

/-- The box estimate for the sites `u+1, ..., u+m` with a smaller radius and a larger error. -/
theorem SplitPiece_box {lam : Model} {C Q0 H : ℝ}
    (hB : ∀ (n : ℕ) (Q : ℕ → ℝ), ScalesUpTo lam (9 / 20) (11 / 20) Q n → Q0 ≤ Q 1 →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n → ∀ (θ : ℝ) (v : ℤ) (t p₁ p₂ : ℝ), 1 ≤ t →
        |p₁| ≤ H * t * bigD Q ℓ → |p₂| ≤ H * t * bigD Q ℓ →
        lawLeft lam {ω | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ H * t * bigD Q ℓ ∧
            |(c : ℝ) - p₂| ≤ H * t * bigD Q ℓ ∧
            C * (t + Real.log (2 + H)) * Q ℓ < resAt lam θ ω v ℓ a c}
          ≤ ENNReal.ofReal (Real.exp (-t)))
    (u m : ℕ) (hm : 1 ≤ m) (Q : ℕ → ℝ) (hQ : ScalesUpTo lam (9 / 20) (11 / 20) Q m)
    (hQ0 : Q0 ≤ Q 1) (t : ℝ) (ht : 1 ≤ t) (p₁ p₂ R T : ℝ)
    (hR : R ≤ H * t * ((m + 1) * Q m)) (hp1 : |p₁| ≤ H * t * ((m + 1) * Q m))
    (hp2 : |p₂| ≤ H * t * ((m + 1) * Q m)) (hT : C * (t + Real.log (2 + H)) * Q m ≤ T) :
    lawLeft lam {σ | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ R ∧ |(c : ℝ) - p₂| ≤ R ∧
        T < resAt lam 0 σ (u : ℤ) m a c} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  refine (measure_mono ?_).trans (hB m Q hQ hQ0 m hm le_rfl 0 (u : ℤ) t p₁ p₂ ht hp1 hp2)
  rintro σ ⟨a, c, h1, h2, h3⟩
  exact ⟨a, c, h1.trans hR, h2.trans hR, lt_of_le_of_lt hT h3⟩

/-! ### The cuts -/

/-- The fluxes across an inner cut are at most `Z` when the whole interval has small responses
and the two parts have small errors at the inputs `Z` and `-Z`. -/
theorem SplitPiece_cutbound (hMI : MonoInputs) (hRS : Restriction) (h : ℤ → ℤ) (σ : LineEnv)
    (hσ : GoodEnv σ) (n l : ℕ) (hl : 0 < l) (hln : l < n) (a c Z : ℤ) (W Bf Er : ℝ)
    (ha : |(a : ℝ)| ≤ W) (hc : |(c : ℝ)| ≤ W) (hWZ : W ≤ Z)
    (hZ : (Er + Bf) * ((n : ℝ) + 1) < Z - W) (_hEB : 0 ≤ Er + Bf)
    (hF : |(respS h σ 0 n a c).1| ≤ Bf) (hG : |(respS h σ 0 n a c).2| ≤ Bf) :
    ((∀ z : ℤ, z = Z ∨ z = -Z → |(residS h σ (l : ℤ) (n - l) z c).2| ≤ Er) →
      |(cutR h σ 0 n a c l : ℝ)| ≤ Z) ∧
    ((∀ z : ℤ, z = Z ∨ z = -Z → |(residS h σ 0 l a z).1| ≤ Er) →
      |(cutL h σ 0 n a c l : ℝ)| ≤ Z) := by
  have hn : 0 < n := by omega
  have hnl : 0 < n - l := by omega
  set α : ℤ := cutR h σ 0 n a c l with hα
  set γ : ℤ := cutL h σ 0 n a c l with hγ
  have hL0 : cutL h σ 0 n a c 0 = (outS h σ 0 n a c).1 := by
    unfold cutL outS
    rw [dite_eq_left hn, dite_eq_left hn]
    simp
  have hRn : cutR h σ 0 n a c n = (outS h σ 0 n a c).2 := by
    have h1 : n - 1 < n := by omega
    unfold cutR outS
    rw [ite_eq_right hn.ne', dite_eq_left h1, dite_eq_left hn]
  have hR0 : cutR h σ 0 n a c 0 = a := by
    unfold cutR
    rw [ite_eq_left rfl]
  have hLn : cutL h σ 0 n a c n = c := by
    unfold cutL
    rw [dite_eq_right (lt_irrefl n)]
  have hpre : outS h σ 0 l a γ = ((outS h σ 0 n a c).1, α) := by
    have h1 := hRS σ hσ h 0 n a c 0 l (Nat.zero_le _) hln.le
    simpa only [Nat.cast_zero, add_zero, Nat.sub_zero, hR0, hL0] using h1
  have hsuf : outS h σ (l : ℤ) (n - l) α c = (γ, (outS h σ 0 n a c).2) := by
    have h1 := hRS σ hσ h 0 n a c l n hln.le le_rfl
    simpa only [zero_add, hRn, hLn] using h1
  -- monotonicity of the two parts
  have hmonoP : ∀ z z' : ℤ, z ≤ z' → (outS h σ 0 l a z).1 ≤ (outS h σ 0 l a z').1 := by
    intro z z' hz
    have h1 := (hMI σ hσ h 0 l a a z z' le_rfl hz 0 (Nat.zero_le _)).2
    have h2 : ∀ x : ℤ, cutL h σ 0 l a x 0 = (outS h σ 0 l a x).1 := by
      intro x
      unfold cutL outS
      rw [dite_eq_left hl, dite_eq_left hl]
      simp
    rwa [h2, h2] at h1
  have hmonoS : ∀ z z' : ℤ, z ≤ z' →
      (outS h σ (l : ℤ) (n - l) z c).2 ≤ (outS h σ (l : ℤ) (n - l) z' c).2 := by
    intro z z' hz
    have h1 := (hMI σ hσ h (l : ℤ) (n - l) z z' c c hz le_rfl (n - l) le_rfl).1
    have h2 : ∀ x : ℤ, cutR h σ (l : ℤ) (n - l) x c (n - l)
        = (outS h σ (l : ℤ) (n - l) x c).2 := by
      intro x
      have h3 : n - l - 1 < n - l := by omega
      unfold cutR outS
      rw [ite_eq_right hnl.ne', dite_eq_left h3, dite_eq_left hnl]
    rwa [h2, h2] at h1
  -- the values
  have hFn : (respS h σ 0 n a c).1 = (a : ℝ) - ((outS h σ 0 n a c).1 : ℝ) := by
    unfold respS
    push_cast
    rfl
  have hGn : (respS h σ 0 n a c).2 = (c : ℝ) - ((outS h σ 0 n a c).2 : ℝ) := by
    unfold respS
    push_cast
    rfl
  have hPv : ∀ z : ℤ, (residS h σ 0 l a z).1
      = (a : ℝ) - ((outS h σ 0 l a z).1 : ℝ) - ((a : ℝ) - z) / ((l : ℝ) + 1) := by
    intro z
    unfold residS respS
    push_cast
    rfl
  have hSv : ∀ z : ℤ, (residS h σ (l : ℤ) (n - l) z c).2
      = (c : ℝ) - ((outS h σ (l : ℤ) (n - l) z c).2 : ℝ)
        - ((c : ℝ) - z) / (((n - l : ℕ) : ℝ) + 1) := by
    intro z
    unfold residS respS
    push_cast
    rfl
  have ha' := abs_le.1 ha
  have hc' := abs_le.1 hc
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hZW : Er + Bf < ((Z : ℝ) - W) / ((n : ℝ) + 1) := by rwa [lt_div_iff₀ hN]
  have hZW0 : 0 ≤ (Z : ℝ) - W := by linarith
  -- a quotient with a smaller positive denominator is larger
  have hquot : ∀ (x d : ℝ), (Z : ℝ) - W ≤ x → 0 < d → d ≤ (n : ℝ) + 1 →
      ((Z : ℝ) - W) / ((n : ℝ) + 1) ≤ x / d := by
    intro x d hx hd hdn
    calc ((Z : ℝ) - W) / ((n : ℝ) + 1) ≤ ((Z : ℝ) - W) / d :=
          div_le_div_of_nonneg_left hZW0 hd hdn
      _ ≤ x / d := div_le_div_of_nonneg_right hx hd.le
  have hl1 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hl2 : (l : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : (l : ℝ) ≤ n := by exact_mod_cast hln.le
    linarith
  have hm1 : (0 : ℝ) < ((n - l : ℕ) : ℝ) + 1 := by positivity
  have hm2 : ((n - l : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : ((n - l : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n l
    linarith
  have hFb := abs_le.1 hF
  have hGb := abs_le.1 hG
  constructor
  · intro hS
    -- the flux to the right
    have hα1 : α < Z := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : ((outS h σ (l : ℤ) (n - l) Z c).2 : ℝ) ≤ ((outS h σ 0 n a c).2 : ℝ) := by
        have := hmonoS Z α hcon
        rw [hsuf] at this
        exact_mod_cast this
      have h2 := (abs_le.1 (hS Z (Or.inl rfl))).2
      rw [hSv] at h2
      have h3 := hquot ((Z : ℝ) - c) (((n - l : ℕ) : ℝ) + 1) (by linarith) hm1 hm2
      have h4 : ((c : ℝ) - Z) / (((n - l : ℕ) : ℝ) + 1)
          = -(((Z : ℝ) - c) / (((n - l : ℕ) : ℝ) + 1)) := by ring
      linarith
    have hα2 : -Z < α := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : ((outS h σ 0 n a c).2 : ℝ) ≤ ((outS h σ (l : ℤ) (n - l) (-Z) c).2 : ℝ) := by
        have := hmonoS α (-Z) hcon
        rw [hsuf] at this
        exact_mod_cast this
      have h2 := (abs_le.1 (hS (-Z) (Or.inr rfl))).1
      rw [hSv] at h2
      have h3 := hquot ((c : ℝ) - ((-Z : ℤ) : ℝ)) (((n - l : ℕ) : ℝ) + 1) (by push_cast; linarith)
        hm1 hm2
      linarith
    exact abs_le.2 ⟨by exact_mod_cast hα2.le, by exact_mod_cast hα1.le⟩
  · intro hP
    -- the flux to the left
    have hγ1 : γ < Z := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : ((outS h σ 0 l a Z).1 : ℝ) ≤ ((outS h σ 0 n a c).1 : ℝ) := by
        have := hmonoP Z γ hcon
        rw [hpre] at this
        exact_mod_cast this
      have h2 := (abs_le.1 (hP Z (Or.inl rfl))).2
      rw [hPv] at h2
      have h3 := hquot ((Z : ℝ) - a) ((l : ℝ) + 1) (by linarith) hl1 hl2
      have h4 : ((a : ℝ) - Z) / ((l : ℝ) + 1) = -(((Z : ℝ) - a) / ((l : ℝ) + 1)) := by ring
      linarith
    have hγ2 : -Z < γ := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : ((outS h σ 0 n a c).1 : ℝ) ≤ ((outS h σ 0 l a (-Z)).1 : ℝ) := by
        have := hmonoP γ (-Z) hcon
        rw [hpre] at this
        exact_mod_cast this
      have h2 := (abs_le.1 (hP (-Z) (Or.inr rfl))).1
      rw [hPv] at h2
      have h3 := hquot ((a : ℝ) - ((-Z : ℤ) : ℝ)) ((l : ℝ) + 1) (by push_cast; linarith) hl1 hl2
      linarith
    exact abs_le.2 ⟨by exact_mod_cast hγ2.le, by exact_mod_cast hγ1.le⟩

/-- The intervals of a cut into `K` parts. -/
theorem SplitPiece_cut {N K i : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (hi : i < K) :
    cutAt N K i < cutAt N K (i + 1) ∧ N ≤ 2 * K * (cutAt N K (i + 1) - cutAt N K i) ∧
      cutAt N K (i + 1) - cutAt N K i ≤ N / K + 1 ∧ cutAt N K (i + 1) ≤ N ∧
      N / K ≤ cutAt N K (i + 1) - cutAt N K i := by
  have hq : 2 ≤ N / K := (Nat.le_div_iff_mul_le hK).2 hN
  have hNq : N < K * (N / K + 1) := Nat.lt_mul_div_succ N hK
  have hNq' : N ≤ 2 * K * (N / K) := by
    have h1 : K * (N / K + 1) ≤ K * (2 * (N / K)) := Nat.mul_le_mul_left _ (by omega)
    have h2 : K * (2 * (N / K)) = 2 * K * (N / K) := by ring
    omega
  have h4 : cutAt N K (i + 1) ≤ N := by
    refine (Nat.div_le_div_right (Nat.mul_le_mul_right N (show i + 1 ≤ K by omega))).trans_eq ?_
    exact Nat.mul_div_cancel_left N hK
  have h5 : cutAt N K i + N / K ≤ cutAt N K (i + 1) := by
    refine (Nat.le_div_iff_mul_le hK).2 ?_
    have h6 : cutAt N K i * K ≤ i * N := Nat.div_mul_le_self _ _
    have h7 : N / K * K ≤ N := Nat.div_mul_le_self _ _
    rw [add_mul, add_mul, one_mul]
    omega
  have h8 : cutAt N K (i + 1) ≤ cutAt N K i + N / K + 1 := by
    unfold cutAt
    rw [add_mul, one_mul, Nat.add_div hK]
    split_ifs <;> omega
  have h9 : N / K ≤ cutAt N K (i + 1) - cutAt N K i := by omega
  exact ⟨by omega, hNq'.trans (Nat.mul_le_mul_left _ h9), by omega, h4, h9⟩

/-! ### Scales -/

theorem SplitPiece_ratio (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (h : ScaleHyp 𝓜 lam b B κ q S)
    (j k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    min (((k : ℝ) / m) ^ b) (((k : ℝ) / m) ^ B) ≤ S.Q j k / S.Q j m := by
  rcases le_total k m with hkm | hmk
  · exact (min_le_right _ _).trans (h.ratio j k m hk hkm).1
  · refine (min_le_left _ _).trans ?_
    have h1 := (h.ratio j m k hm hmk).2
    have hQk := h.pos j k hk
    have hQm := h.pos j m hm
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h2 : ((m : ℝ) / k) ^ b = (((k : ℝ) / m) ^ b)⁻¹ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [h2] at h1
    have h3 := inv_anti₀ (div_pos hQm hQk) h1
    rwa [inv_inv, inv_div] at h3

/-- The lengths `⌊l n_j⌋` divided by `n_j` tend to `l`. -/
theorem SplitPiece_floor {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun j => (⌊l * (N j : ℝ)⌋₊ : ℝ) / N j) atTop (𝓝 l) :=
  (tendsto_nat_floor_mul_div_atTop hl).comp (tendsto_natCast_atTop_atTop.comp hN)

/-- The limit of the ratios obeys the lower ratio bound. -/
theorem SplitPiece_qratio (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (h : ScaleHyp 𝓜 lam b B κ q S)
    {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') :
    min ((l' / l) ^ b) ((l' / l) ^ B) * q l ≤ q l' := by
  have hn := SplitPiece_floor h.n_top hl.le
  have hm := SplitPiece_floor h.n_top hl'.le
  have h1 := h.conv _ l hl hn
  have h2 := h.conv _ l' hl' hm
  have h3 : Tendsto (fun j => (⌊l' * (S.n j : ℝ)⌋₊ : ℝ) / (⌊l * (S.n j : ℝ)⌋₊ : ℝ)) atTop
      (𝓝 (l' / l)) := by
    refine (hm.div hn hl.ne').congr' ?_
    filter_upwards [h.n_top.eventually_ge_atTop 1] with j hj
    have : (S.n j : ℝ) ≠ 0 := by
      have : (0 : ℝ) < S.n j := by exact_mod_cast hj
      exact this.ne'
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ this]
  have hb0 : 0 ≤ b := h.b_pos.le
  have hB0 : 0 ≤ B := h.b_pos.le.trans h.b_le
  have h4 := ((h3.rpow_const (Or.inr hb0)).min (h3.rpow_const (Or.inr hB0))).mul h1
  refine le_of_tendsto_of_tendsto h4 h2 ?_
  have hbig : ∀ x : ℝ, 0 < x → ∀ᶠ j in atTop, 1 ≤ ⌊x * (S.n j : ℝ)⌋₊ := by
    intro x hx
    have : Tendsto (fun j => x * (S.n j : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp h.n_top).const_mul_atTop hx
    filter_upwards [this.eventually_ge_atTop 1] with j hj
    exact Nat.le_floor (by simpa using hj)
  filter_upwards [hbig l hl, hbig l' hl', h.n_top.eventually_ge_atTop 1] with j hj hj' hj1
  have hU : 0 < S.unit j := h.pos j _ hj1
  have hQn := h.pos j _ hj
  have hr := SplitPiece_ratio 𝓜 h j _ _ hj' hj
  rw [le_div_iff₀ hQn] at hr
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right hr hU.le

/-! ### Convergence of the variance -/

theorem SplitPiece_int4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}
    (hX : Measurable X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun ω => X ω ^ 4) μ ∧ ∫ ω, X ω ^ 4 ∂μ ≤ C := by
  have h0 : ∀ ω, 0 ≤ X ω ^ 4 := fun ω => by positivity
  have hi : Integrable (fun ω => X ω ^ 4) μ := by
    refine ⟨(hX.pow_const 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hC, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
  exact h

theorem SplitPiece_memLp2 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {X : α → ℝ} (hX : Measurable X) (h : Integrable (fun ω => X ω ^ 4) μ) : MemLp X 2 μ := by
  rw [memLp_two_iff_integrable_sq hX.aestronglyMeasurable]
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add h)
    (hX.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (X ω ^ 2 - 1)]

/-- Truncation at `M` of the first or second power costs at most `x ^ 4 / M ^ 2`. -/
theorem SplitPiece_trunc {M : ℝ} (hM : 1 ≤ M) (p : ℕ) (hp : p = 1 ∨ p = 2) (x : ℝ) :
    |x ^ p - (max (-M) (min x M)) ^ p| ≤ x ^ 4 / M ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hx4 : 0 ≤ x ^ 4 / M ^ 2 := by positivity
  by_cases hx : |x| ≤ M
  · obtain ⟨h1, h2⟩ := abs_le.1 hx
    rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero]
    exact hx4
  rw [not_le] at hx
  have hx2 : M ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ hM0.le hx.le 2
  have hsq : x ^ 2 ≤ x ^ 4 / M ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc x ^ 2 * M ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
      _ = x ^ 4 := by ring
  have hcl : |max (-M) (min x M)| = M := by
    rcases lt_abs.1 hx with h | h
    · rw [min_eq_right h.le, max_eq_right (by linarith), abs_of_pos hM0]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_neg, abs_of_pos hM0]
  refine le_trans ?_ hsq
  rcases hp with rfl | rfl
  · rw [pow_one, pow_one]
    have h1 : |x - max (-M) (min x M)| ≤ |x| := by
      rcases lt_abs.1 hx with h | h
      · rw [min_eq_right h.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_pos (by linarith : 0 < x)]
        linarith
      · rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith),
          abs_of_neg (by linarith : x < 0)]
        linarith
    have h2 : |x| ≤ x ^ 2 := by
      rw [← sq_abs x, sq]
      exact le_mul_of_one_le_left (abs_nonneg x) (hM.trans hx.le)
    exact h1.trans h2
  · have h1 : (max (-M) (min x M)) ^ 2 = M ^ 2 := by rw [← sq_abs, hcl]
    rw [h1, abs_of_nonneg (by linarith)]
    linarith [sq_nonneg M]

theorem SplitPiece_trdiff {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} [IsProbabilityMeasure ρ]
    {Y : γ → ℝ} {M C : ℝ} (hM1 : 1 ≤ M) (p : ℕ) (hp : p = 1 ∨ p = 2) (hY : Measurable Y)
    (hYi : Integrable (fun ω => Y ω ^ 4) ρ) (hYle : ∫ ω, Y ω ^ 4 ∂ρ ≤ C)
    (g : BoundedContinuousFunction ℝ ℝ) (hg : ∀ x, g x = (max (-M) (min x M)) ^ p) :
    |∫ ω, Y ω ^ p ∂ρ - ∫ ω, g (Y ω) ∂ρ| ≤ C / M ^ 2 := by
  have hM0 : 0 < M := by linarith
  have hgi : Integrable (fun ω => g (Y ω)) ρ :=
    Integrable.mono' (integrable_const ‖g‖)
      (g.continuous.measurable.comp hY).aestronglyMeasurable
      (ae_of_all _ fun ω => g.norm_coe_le_norm _)
  have hd : ∀ ω, |Y ω ^ p - g (Y ω)| ≤ Y ω ^ 4 / M ^ 2 := by
    intro ω
    rw [hg]
    exact SplitPiece_trunc hM1 p hp (Y ω)
  have hdi : Integrable (fun ω => Y ω ^ p - g (Y ω)) ρ :=
    Integrable.mono' (hYi.div_const (M ^ 2))
      ((hY.pow_const p).sub (g.continuous.measurable.comp hY)).aestronglyMeasurable
      (ae_of_all _ fun ω => hd ω)
  have hYp : Integrable (fun ω => Y ω ^ p) ρ := by
    refine (hdi.add hgi).congr (ae_of_all _ fun ω => ?_)
    simp
  rw [← integral_sub hYp hgi]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono hdi.abs (hYi.div_const (M ^ 2)) hd).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hYle (by positivity)

/-- Convergence in law with bounded fourth moments gives convergence of the variances. -/
theorem SplitPiece_varconv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsProbabilityMeasure ν]
    (X : ℕ → α → ℝ) (F : β → ℝ) (hX : ∀ j, Measurable (X j)) (hF : Measurable F) (C : ℝ)
    (hC : 0 ≤ C) (h4X : ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal (X j ω ^ 4) ∂μ ≤ ENNReal.ofReal C)
    (h4F : ∫⁻ ω, ENNReal.ofReal (F ω ^ 4) ∂ν ≤ ENNReal.ofReal C)
    (hw : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun j => ∫ ω, g (X j ω) ∂μ) atTop (𝓝 (∫ ω, g (F ω) ∂ν))) :
    Tendsto (fun j => variance (X j) μ) atTop (𝓝 (variance F ν)) := by
  obtain ⟨hFi, hFle⟩ := SplitPiece_int4 hF hC h4F
  have hpow : ∀ p : ℕ, p = 1 ∨ p = 2 →
      Tendsto (fun j => ∫ ω, X j ω ^ p ∂μ) atTop (𝓝 (∫ ω, F ω ^ p ∂ν)) := by
    intro p hp
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := 1 + 3 * C / ε with hM
    have hM1 : 1 ≤ M := le_add_of_nonneg_right (by positivity)
    have hM0 : 0 < M := by linarith
    have hCM : C / M ^ 2 < ε / 2.5 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 3 * C / ε * ε = 3 * C := div_mul_cancel₀ _ hε.ne'
      have h2 : M ≤ M ^ 2 := by
        rw [sq]
        exact le_mul_of_one_le_left hM0.le hM1
      have h3 : M * ε = ε + 3 * C := by rw [hM, add_mul, one_mul, h1]
      have h4 := mul_le_mul_of_nonneg_left h2 hε.le
      have h5 : ε / 2.5 * M ^ 2 = (ε * M ^ 2) * (2 / 5) := by ring
      nlinarith
    have hcont : Continuous fun x : ℝ => (max (-M) (min x M)) ^ p := by fun_prop
    have hbd : ∀ x : ℝ, ‖(max (-M) (min x M)) ^ p‖ ≤ M ^ p := by
      intro x
      rw [norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨le_max_left _ _, ?_⟩) p
      exact max_le (by linarith) (min_le_right _ _)
    let g := BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (M ^ p) hbd
    have h1 := (Metric.tendsto_nhds.1 (hw g)) (ε / 5) (by positivity)
    filter_upwards [h1, h4X] with j hj hj4
    obtain ⟨hXi, hXle⟩ := SplitPiece_int4 (hX j) hC hj4
    have a : |∫ ω, X j ω ^ p ∂μ - ∫ ω, g (X j ω) ∂μ| ≤ C / M ^ 2 :=
      SplitPiece_trdiff hM1 p hp (hX j) hXi hXle g (fun _ => rfl)
    have b : |∫ ω, F ω ^ p ∂ν - ∫ ω, g (F ω) ∂ν| ≤ C / M ^ 2 :=
      SplitPiece_trdiff hM1 p hp hF hFi hFle g (fun _ => rfl)
    rw [Real.dist_eq] at hj ⊢
    have e1 := abs_le.1 a
    have e2 := abs_le.1 b
    have e3 := abs_lt.1 hj
    have h25 : ε / 2.5 = 2 * ε / 5 := by ring
    rw [abs_lt]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have h1 := hpow 1 (Or.inl rfl)
  have h2 := hpow 2 (Or.inr rfl)
  have hVF : variance F ν = ∫ ω, F ω ^ 2 ∂ν - (∫ ω, F ω ^ 1 ∂ν) ^ 2 := by
    simp only [pow_one]
    exact variance_eq_sub (SplitPiece_memLp2 hF hFi)
  rw [hVF]
  refine (h2.sub (h1.pow 2)).congr' ?_
  filter_upwards [h4X] with j hj
  obtain ⟨hXi, -⟩ := SplitPiece_int4 (hX j) hC hj
  simp only [pow_one]
  exact (variance_eq_sub (SplitPiece_memLp2 (hX j) hXi)).symm

/-- An exponential moment bounds the fourth moment. -/
theorem SplitPiece_exp4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Z : α → ℝ} {v : ℝ}
    (hv : 0 < v) (hZ0 : ∀ ω, 0 ≤ Z ω) (hXZ : ∀ ω, |X ω| ≤ Z ω)
    (hZm : Measurable Z) (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω / v)) ∂μ ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤ ENNReal.ofReal (48 * v ^ 4) := by
  have h1 : ∀ ω, X ω ^ 4 ≤ 24 * v ^ 4 * Real.exp (Z ω / v) := by
    intro ω
    have h2 := Real.pow_div_factorial_le_exp (Z ω / v) (div_nonneg (hZ0 ω) hv.le) 4
    have h3 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h3, div_le_iff₀ (by norm_num), div_pow, div_le_iff₀ (by positivity)] at h2
    have h4 : X ω ^ 4 ≤ Z ω ^ 4 := by
      have h5 := pow_le_pow_left₀ (abs_nonneg _) (hXZ ω) 4
      rwa [Even.pow_abs ⟨2, rfl⟩] at h5
    refine h4.trans (h2.trans_eq (by ring))
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (24 * v ^ 4) * ENNReal.ofReal (Real.exp (Z ω / v)) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (h1 ω)
    _ = ENNReal.ofReal (24 * v ^ 4) * ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω / v)) ∂μ :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (hZm.div_const v)))
    _ ≤ ENNReal.ofReal (24 * v ^ 4) * 2 := by gcongr
    _ = ENNReal.ofReal (48 * v ^ 4) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The variance of `F0` is bounded by twice that of `Y` and twice the distance. -/
theorem SplitPiece_varcompare {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F0 Y : α → ℝ} (hF : MemLp F0 2 μ) (hY : MemLp Y 2 μ) :
    variance F0 μ ≤ 2 * ∫ ω, (Y ω - ∫ τ, Y τ ∂μ) ^ 2 ∂μ + 2 * ∫ ω, (Y ω - F0 ω) ^ 2 ∂μ := by
  set c : ℝ := ∫ τ, Y τ ∂μ with hc
  have h1 : variance F0 μ ≤ ∫ ω, (F0 ω - c) ^ 2 ∂μ := by
    rw [← variance_sub_const hF.aestronglyMeasurable c]
    exact variance_le_expectation_sq (hF.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have i1 : Integrable (fun ω => (F0 ω - c) ^ 2) μ := (hF.sub (memLp_const c)).integrable_sq
  have i2 : Integrable (fun ω => (Y ω - c) ^ 2) μ := (hY.sub (memLp_const c)).integrable_sq
  have i3 : Integrable (fun ω => (Y ω - F0 ω) ^ 2) μ := (hY.sub hF).integrable_sq
  refine h1.trans ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i2.const_mul 2) (i3.const_mul 2)]
  refine integral_mono i1 ((i2.const_mul 2).add (i3.const_mul 2)) fun ω => ?_
  simp only
  nlinarith [sq_nonneg ((Y ω - c) + (Y ω - F0 ω))]

/-! ### Steps of the main estimate -/

/-- The variance of the response at zero over the unit converges to that of the limit. -/
theorem SplitPiece_hVconv (𝓜 : Set Model) (hShift : LineShiftStmt 𝓜) {lam : Model} {κ : ℝ} (hlam : lam ∈ 𝓜) {q : ℝ → ℝ}
    {S : Scales} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ} {R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ}
    (hSH : ScaleHyp 𝓜 lam (9 / 20) (11 / 20) κ q S) (hfam : IsLimitFamily P F G R lam κ q S id)
    (sel : ℝ × ℝ → ℝ) (hselc : Continuous sel) (hselb : ∀ p, |sel p| ≤ bigger p)
    (hseld : ∀ (p : ℝ × ℝ) (u : ℝ), sel (p.1 / u, p.2 / u) = sel p / u)
    (l : ℚ) (hl : 0 < l) (hql : 0 < q l) (N : ℕ → ℕ) (hN : N = fun j => ⌊(l : ℝ) * (S.n j : ℝ)⌋₊)
    (hNtop : Tendsto N atTop atTop)
    (hQlim : Tendsto (fun j => S.Q j (N j) / S.unit j) atTop (𝓝 (q l))) :
    Tendsto (fun j => variance (fun ω => sel (resp lam 0 ω 0 (N j) 0 0) / S.unit j) (lawLeft lam))
      atTop (𝓝 (variance (fun ω => sel (F 0 l 0 0 ω, G 0 l 0 0 ω)) P)) := by
  have := SplitPiece_prob lam
  set Qn : ℕ → ℝ := fun j => S.Q j (N j) with hQn
  set X : ℕ → LineEnv → ℝ := fun j ω => sel (resp lam 0 ω 0 (N j) 0 0) / S.unit j with hX
  set F0l : Ω → ℝ := fun ω => sel (F 0 l 0 0 ω, G 0 l 0 0 ω) with hF0l
  have hmeas := (hShift lam hlam).1
  have hXm : ∀ j, Measurable (X j) := fun j =>
    (hselc.measurable.comp (hmeas 0 0 (N j) 0 0)).div_const _
  have hFm : Measurable fun ω => (F 0 l 0 0 ω, G 0 l 0 0 ω) := by
    have h1 : Measurable fun ω : Ω => (((0 : ℝ), (0 : ℝ)), ω) := measurable_prodMk_left
    exact ((hfam.measF 0 l hl).comp h1).prodMk ((hfam.measG 0 l hl).comp h1)
  have hF0m : Measurable F0l := hselc.measurable.comp hFm
  set C : ℝ := 48 * (2 * q l) ^ 4 + 48 * q l ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  refine SplitPiece_varconv X F0l hXm hF0m C hC0 ?_ ?_ ?_
  · have h2q : q l < 2 * q l := by linarith
    filter_upwards [hQlim.eventually_le_const h2q, hNtop.eventually_ge_atTop 1,
      hSH.n_top.eventually_ge_atTop 1] with j hj hj1 hj2
    have hU : 0 < S.unit j := hSH.pos j _ hj2
    have hQ : 0 < Qn j := hSH.pos j _ hj1
    set v : ℝ := Qn j / S.unit j with hv
    have hv0 : 0 < v := div_pos hQ hU
    have h1 := SplitPiece_exp4 (μ := lawLeft lam) (X := X j)
      (Z := fun ω => errZero lam 0 ω (N j) / S.unit j) (v := v) hv0
      (fun ω => div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) hU.le)
      (fun ω => by
        change |sel (resp lam 0 ω 0 (N j) 0 0) / S.unit j| ≤ _
        rw [abs_div, abs_of_pos hU]
        exact div_le_div_of_nonneg_right (hselb _) hU.le)
      (by
        have h2 := hmeas 0 0 (N j) 0 0
        exact ((h2.fst.norm).max (h2.snd.norm)).div_const _)
      (by
        refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (hSH.moment j (N j) hj1 0)
        congr 2
        rw [hv]
        exact div_div_div_cancel_right₀ hU.ne' _ _)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := pow_le_pow_left₀ hv0.le hj 4
    have h4 : (0 : ℝ) ≤ 48 * q l ^ 4 := by positivity
    rw [hC]
    linarith
  · have h1 := SplitPiece_exp4 (μ := P) (X := F0l)
      (Z := fun ω => bigger (F 0 l 0 0 ω, G 0 l 0 0 ω)) (v := q l) hql
      (fun ω => (abs_nonneg _).trans (le_max_left _ _)) (fun ω => hselb _)
      ((hFm.fst.norm).max (hFm.snd.norm))
      (by
        have h2 := hfam.moment 0 l hl 0 0
        simpa [resid] using h2)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : (0 : ℝ) ≤ 48 * (2 * q l) ^ 4 := by positivity
    rw [hC]
    linarith
  · intro g
    set e : Eval := ⟨0, l, hl, 0, 0⟩ with he
    have hfc : Continuous fun v : Fin 1 → ℝ × ℝ => g (sel (v 0)) :=
      g.continuous.comp (hselc.comp (continuous_apply 0))
    let f := BoundedContinuousFunction.ofNormedAddCommGroup _ hfc ‖g‖
      (fun v => g.norm_coe_le_norm _)
    have h1 := hfam.anyPhase (fun _ => 0) 1 (fun _ => e) f
    have h2 : ∀ (j : ℕ) (ω : LineEnv),
        sel (disc lam 0 S j e ω) = X j ω := by
      intro j ω
      have h3 : ⌊(S.n j : ℚ) * l⌋.toNat = N j := by
        rw [Int.floor_toNat, hN]
        refine Nat.floor_congr fun k => ?_
        rw [mul_comm (l : ℝ)]
        exact_mod_cast Iff.rfl
      have h4 : disc lam 0 S j e ω = ((resp lam 0 ω 0 (N j) 0 0).1 / S.unit j,
          (resp lam 0 ω 0 (N j) 0 0).2 / S.unit j) := by
        unfold disc discAt
        simp only [he, mul_zero, Int.floor_zero, sub_zero, h3]
      rw [h4, hseld]
    refine (h1.congr fun j => ?_)
    exact integral_congr_ae (ae_of_all _ fun ω => congrArg g (h2 j ω))

/-- One interval is a good block outside an event of probability `6 e^{-t}`. -/
theorem SplitPiece_good (𝓜 : Set Model) (hGAE : GoodAE 𝓜) (hMI : MonoInputs) (hRS : Restriction) {lam : Model}
    (hlam : lam ∈ 𝓜) (h : ℤ → ℤ) (hh : h = balanced lam.rho 0) (Qj : ℕ → ℝ)
    {n K i W : ℕ} (hK0' : 0 < K) (hNK : 2 * K ≤ n) (hi : i < K)
    {CB C3 C4 Cf L Q D t : ℝ} (hCB : 0 < CB) (hC30 : 0 < C3) (hCf : Cf = 2 * CB + 1)
    (hC4 : C4 = C3 + 20 * Cf + 3) (hL1 : 1 ≤ L) (hQ0 : 0 < Q) (hD : D = ((n : ℝ) + 1) * Q)
    (ht : t = 20 * L) {Z : ℤ} (hZl : C4 * L * D ≤ (Z : ℝ)) (hZu : (Z : ℝ) ≤ (C4 + 1) * (L * D))
    (hWD : (W : ℝ) ≤ D) (E : ℕ → ℤ) (m : ℕ → ℕ)
    (hm : ∀ i, m i = cutAt n K (i + 1) - cutAt n K i)
    (hstep : 1 ≤ m i ∧ m i ≤ n ∧ n ≤ 2 * K * m i ∧ C3 * Qj (m i) * L ≤ E i)
    (hE0 : (0 : ℝ) ≤ E i) (hED : 30 * ((n : ℝ) + 1) * E i ≤ D / 2)
    (hpart : ∀ len : ℕ, m i ≤ len → len ≤ n → 1 ≤ len ∧ n ≤ 2 * K * len ∧ Qj len ≤ Q)
    (hPa : lawLeft lam {σ | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ D ∧ |(c : ℝ) - 0| ≤ D ∧
        CB * (t + Real.log 3) * Q < resAt lam 0 σ ((0 : ℕ) : ℤ) n a c}
      ≤ ENNReal.ofReal (Real.exp (-t)))
    (hPev : ∀ (u len : ℕ) (p₁ p₂ r T : ℝ), 1 ≤ len → len ≤ n → n ≤ 2 * K * len →
      r ≤ (C4 + 2) * (L * D) → |p₁| ≤ (C4 + 2) * (L * D) → |p₂| ≤ (C4 + 2) * (L * D) →
      C3 * Qj len * L ≤ T → lawLeft lam {σ | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ r ∧
          |(c : ℝ) - p₂| ≤ r ∧ T < resAt lam 0 σ (u : ℤ) len a c}
        ≤ ENNReal.ofReal (Real.exp (-t))) :
    lawLeft lam {σ | ¬ GoodBlock h σ n (cutAt n K i) (cutAt n K (i + 1) - cutAt n K i) (E i) 0
        (Z : ℝ) 0 W} ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
  have := SplitPiece_prob lam
  set Ea : Set LineEnv := {σ | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ D ∧ |(c : ℝ) - 0| ≤ D ∧
    CB * (t + Real.log 3) * Q < resAt lam 0 σ ((0 : ℕ) : ℤ) n a c} with hEa
  set Ev : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Set LineEnv := fun u len p₁ p₂ r T =>
    {σ | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ r ∧ |(c : ℝ) - p₂| ≤ r ∧
      T < resAt lam 0 σ (u : ℤ) len a c} with hEv
  set Er : ℝ := C3 * Q * L with hEr
  have hC40 : 0 < C4 := by
    rw [hC4, hCf]
    linarith
  have hL0 : 0 < L := by linarith
  have hCf0 : 0 < Cf := by
    rw [hCf]
    linarith
  have hD0 : 0 < D := by
    rw [hD]
    positivity
  have ht1 : 1 ≤ t := by linarith
  have hLD : 0 < L * D := mul_pos hL0 hD0
  have hZ0 : (0 : ℝ) ≤ Z := le_trans (mul_nonneg (mul_nonneg hC40.le hL0.le) hD0.le) hZl
  have hWZ : (W : ℝ) ≤ Z := by
    refine hWD.trans (le_trans ?_ hZl)
    have h1 : 1 ≤ C4 * L := one_le_mul_of_one_le_of_one_le (by rw [hC4, hCf]; linarith) hL1
    exact le_mul_of_one_le_left hD0.le h1
  have hDLD : D ≤ (C4 + 2) * (L * D) := by
    have h1 : D ≤ L * D := le_mul_of_one_le_left hD0.le hL1
    have h2 : L * D ≤ (C4 + 2) * (L * D) :=
      le_mul_of_one_le_left hLD.le (by linarith)
    exact h1.trans h2
  have hZLD : |(Z : ℝ)| ≤ (C4 + 2) * (L * D) := by
    rw [abs_of_nonneg hZ0]
    exact hZu.trans (mul_le_mul_of_nonneg_right (by linarith) hLD.le)
  have hnZLD : |(-(Z : ℝ))| ≤ (C4 + 2) * (L * D) := by rwa [abs_neg]
  have h0LD : |(0 : ℝ)| ≤ (C4 + 2) * (L * D) := by
    rw [abs_zero]
    exact mul_nonneg (by linarith) hLD.le
  obtain ⟨hm1, hmn, hmK, hEl⟩ := hstep
  obtain ⟨hc1', -, -, hc4', -⟩ := SplitPiece_cut hK0' hNK hi
  set s : ℕ := cutAt n K i with hs
  set s' : ℕ := cutAt n K (i + 1) with hs'
  have hms : m i = s' - s := hm i
  have hsuf := hpart (n - s) (by omega) (Nat.sub_le _ _)
  have hpre := hpart s' (by omega) hc4'
  have hQsuf : C3 * Qj (n - s) * L ≤ Er :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsuf.2.2 hC30.le) hL0.le
  have hQpre : C3 * Qj s' * L ≤ Er :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpre.2.2 hC30.le) hL0.le
  set r6 : ℝ := (Z : ℝ) + 6 * ((m i : ℝ) + 1) * E i with hr6
  have hr6u : r6 ≤ (C4 + 2) * (L * D) := by
    have h1 : 6 * ((m i : ℝ) + 1) * E i ≤ D := by
      have h2 : (m i : ℝ) ≤ n := by exact_mod_cast hmn
      have h3 : 6 * ((m i : ℝ) + 1) ≤ 30 * ((n : ℝ) + 1) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hE0
      have h5 := hED
      linarith
    have h6 : D ≤ L * D := le_mul_of_one_le_left hD0.le hL1
    have h7 : (C4 + 2) * (L * D) = (C4 + 1) * (L * D) + L * D := by ring
    linarith
  have hsub : {σ | ¬ GoodBlock h σ n s (s' - s) (E i) 0 (Z : ℝ) 0 W}
      ⊆ {σ | ¬ GoodEnv σ} ∪ (Ea ∪ (Ev s (n - s) Z 0 W Er ∪ (Ev s (n - s) (-Z) 0 W Er
        ∪ (Ev 0 s' 0 Z W Er ∪ (Ev 0 s' 0 (-Z) W Er ∪
        Ev s (m i) 0 0 r6 (C3 * Qj (m i) * L)))))) := by
    intro σ hσ
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨hG, c1a, c2a, c3a, c4a, c5a, c6a⟩ := hcon
    have hG' : GoodEnv σ := by simpa using hG
    refine hσ ⟨fun a haW c hcW => ?_, fun a c ha' hc' => ?_⟩
    · rw [Finset.mem_Icc] at haW hcW
      have haW' : |(a : ℝ)| ≤ W := by
        rw [abs_of_nonneg (by exact_mod_cast haW.1)]
        exact_mod_cast haW.2
      have hcW' : |(c : ℝ)| ≤ W := by
        rw [abs_of_nonneg (by exact_mod_cast hcW.1)]
        exact_mod_cast hcW.2
      -- the whole interval
      have hres : resAt lam 0 σ 0 n a c ≤ CB * (t + Real.log 3) * Q := by
        refine not_lt.1 fun hlt => c1a ⟨a, c, ?_, ?_, by simpa using hlt⟩
        · rw [sub_zero]; exact haW'.trans hWD
        · rw [sub_zero]; exact hcW'.trans hWD
      have hres' := hres
      rw [← SplitPiece_bigger_resid, ← hh] at hres'
      have hbound : ∀ z1 z2 : ℤ, |(z1 : ℝ)| ≤ W → |(z2 : ℝ)| ≤ W →
          |((z1 : ℝ) - z2) / ((n : ℝ) + 1)| ≤ 2 * Q := by
        intro z1 z2 d1 d2
        have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
        have := abs_sub (z1 : ℝ) z2
        have h9 : 2 * Q * ((n : ℝ) + 1) = 2 * D := by rw [hD]; ring
        linarith
      have htot : CB * (t + Real.log 3) * Q + 2 * Q ≤ Cf * t * Q := by
        have h1 : Real.log 3 ≤ t := by
          have := Real.log_le_sub_one_of_pos (x := 3) (by norm_num)
          linarith
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show t + Real.log 3 ≤ 2 * t by linarith) hCB.le) hQ0.le
        have h3 : 2 * Q ≤ t * Q :=
          mul_le_mul_of_nonneg_right (by linarith) hQ0.le
        have h4 : Cf * t * Q = CB * (2 * t) * Q + t * Q := by rw [hCf]; ring
        linarith
      have hF : |(respS h σ 0 n a c).1| ≤ Cf * t * Q := by
        have h1 : |(residS h σ 0 n a c).1| ≤ CB * (t + Real.log 3) * Q :=
          (le_max_left _ _).trans hres'
        have h2 := hbound a c haW' hcW'
        have h3 : (respS h σ 0 n a c).1
            = (residS h σ 0 n a c).1 + ((a : ℝ) - c) / ((n : ℝ) + 1) := by
          simp [residS]
        rw [h3]
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans htot)
      have hGG : |(respS h σ 0 n a c).2| ≤ Cf * t * Q := by
        have h1 : |(residS h σ 0 n a c).2| ≤ CB * (t + Real.log 3) * Q :=
          (le_max_right _ _).trans hres'
        have h2 := hbound c a hcW' haW'
        have h3 : (respS h σ 0 n a c).2
            = (residS h σ 0 n a c).2 + ((c : ℝ) - a) / ((n : ℝ) + 1) := by
          simp [residS]
        rw [h3]
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans htot)
      have hEB : (Er + Cf * t * Q) * ((n : ℝ) + 1) < (Z : ℝ) - W := by
        have h1 : (Er + Cf * t * Q) * ((n : ℝ) + 1) = (C3 + 20 * Cf) * (L * D) := by
          rw [hEr, ht, hD]; ring
        have h2 : (W : ℝ) ≤ L * D := hWD.trans (le_mul_of_one_le_left hD0.le hL1)
        have h3 : C4 * L * D = (C3 + 20 * Cf) * (L * D) + 3 * (L * D) := by rw [hC4]; ring
        linarith
      have hEB0 : 0 ≤ Er + Cf * t * Q := by
        have : 0 ≤ t := by linarith
        exact add_nonneg (mul_nonneg (mul_nonneg hC30.le hQ0.le) hL0.le)
          (mul_nonneg (mul_nonneg hCf0.le this) hQ0.le)
      -- an inner cut
      have hcut : ∀ k : ℕ, 0 < k → k < n → _ := fun k hk hkn =>
        SplitPiece_cutbound hMI hRS h σ hG' n k hk hkn a c Z W (Cf * t * Q) Er haW' hcW' hWZ
          hEB hEB0 hF hGG
      -- the two tests of a part
      have hPt : ∀ k : ℕ, σ ∉ Ev 0 k 0 Z W Er → σ ∉ Ev 0 k 0 (-Z) W Er →
          ∀ z : ℤ, z = Z ∨ z = -Z → |(residS h σ 0 k a z).1| ≤ Er := by
        intro k d1 d2 z hz
        have h1 : resAt lam 0 σ 0 k a z ≤ Er := by
          refine not_lt.1 fun hlt => ?_
          rcases hz with e | e <;> subst z
          · refine d1 ⟨a, Z, ?_, ?_, by simpa using hlt⟩
            · rw [sub_zero]; exact haW'
            · rw [sub_self, abs_zero]; exact Nat.cast_nonneg _
          · refine d2 ⟨a, -Z, ?_, ?_, by simpa using hlt⟩
            · rw [sub_zero]; exact haW'
            · rw [Int.cast_neg, sub_self, abs_zero]; exact Nat.cast_nonneg _
        rw [← SplitPiece_bigger_resid, ← hh] at h1
        exact (le_max_left _ _).trans h1
      have hSt : ∀ k : ℕ, σ ∉ Ev k (n - k) Z 0 W Er → σ ∉ Ev k (n - k) (-Z) 0 W Er →
          ∀ z : ℤ, z = Z ∨ z = -Z → |(residS h σ (k : ℤ) (n - k) z c).2| ≤ Er := by
        intro k d1 d2 z hz
        have h1 : resAt lam 0 σ (k : ℤ) (n - k) z c ≤ Er := by
          refine not_lt.1 fun hlt => ?_
          rcases hz with e | e <;> subst z
          · refine d1 ⟨Z, c, ?_, ?_, hlt⟩
            · rw [sub_self, abs_zero]; exact Nat.cast_nonneg _
            · rw [sub_zero]; exact hcW'
          · refine d2 ⟨-Z, c, ?_, ?_, hlt⟩
            · rw [Int.cast_neg, sub_self, abs_zero]; exact Nat.cast_nonneg _
            · rw [sub_zero]; exact hcW'
        rw [← SplitPiece_bigger_resid, ← hh] at h1
        exact (le_max_right _ _).trans h1
      -- the left input of the block
      have hA : |(cutR h σ 0 n a c s : ℝ)| ≤ Z := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · have h1 : cutR h σ 0 n a c s = a := by
            unfold cutR
            rw [ite_eq_left h0]
          rw [h1]
          exact haW'.trans hWZ
        · have hsn : s < n := by omega
          exact (hcut s h0 hsn).1 (hSt s c2a c3a)
      -- the right input of the block
      have hB' : |(cutL h σ 0 n a c s' : ℝ)| ≤ Z := by
        rcases hc4'.lt_or_eq with h0 | h0
        · exact (hcut s' (by omega) h0).2 (hPt s' c4a c5a)
        · have h1 : cutL h σ 0 n a c s' = c := by
            unfold cutL
            rw [dite_eq_right (by omega)]
          rw [h1]
          exact hcW'.trans hWZ
      have h5 : cutAt n K i + (cutAt n K (i + 1) - cutAt n K i) = s' := by omega
      rw [h5]
      unfold bigger
      simp only [sub_zero]
      exact max_le hA hB'
    · have h1 : resAt lam 0 σ (s : ℤ) (m i) a c ≤ C3 * Qj (m i) * L := by
        refine not_lt.1 fun hlt => c6a ⟨a, c, ?_, ?_, hlt⟩
        · rw [hr6, hms]
          simpa using ha'
        · rw [hr6, hms]
          simpa using hc'
      rw [sub_zero, ← hms, hh, SplitPiece_bigger_resid]
      exact h1.trans hEl
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have h0 : lawLeft lam {σ | ¬ GoodEnv σ} = 0 := ae_iff.1 (hGAE lam hlam)
  rw [h0, zero_add]
  have hu : ∀ (A B : Set LineEnv) (k : ℕ),
      lawLeft lam A ≤ ENNReal.ofReal (Real.exp (-t)) →
      lawLeft lam B ≤ (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) →
      lawLeft lam (A ∪ B) ≤ ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) := by
    intro A B k h1 h2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring
  have hT1 : C3 * Qj (n - s) * L ≤ Er := hQsuf
  have h6 := hPev s (m i) 0 0 r6 (C3 * Qj (m i) * L) hm1 hmn hmK hr6u h0LD h0LD le_rfl
  have hWLD : (W : ℝ) ≤ (C4 + 2) * (L * D) := hWD.trans hDLD
  have e2 := hPev s (n - s) Z 0 W Er hsuf.1 (Nat.sub_le _ _) hsuf.2.1 hWLD hZLD h0LD hT1
  have e3 := hPev s (n - s) (-Z) 0 W Er hsuf.1 (Nat.sub_le _ _) hsuf.2.1 hWLD hnZLD h0LD hT1
  have e4 := hPev 0 s' 0 Z W Er hpre.1 hc4' hpre.2.1 hWLD h0LD hZLD hQpre
  have e5 := hPev 0 s' 0 (-Z) W Er hpre.1 hc4' hpre.2.1 hWLD h0LD hnZLD hQpre
  have h7 : lawLeft lam (Ev s (m i) 0 0 r6 (C3 * Qj (m i) * L))
      ≤ ((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) := by
    rw [Nat.cast_one, one_mul]
    exact h6
  have h8 := hu _ _ 5 hPa (hu _ _ 4 e2 (hu _ _ 3 e3 (hu _ _ 2 e4 (hu _ _ 1 e5 h7))))
  refine h8.trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The fourth moment of the supremum, from the box bound for the whole interval. -/
theorem SplitPiece_zs {lam : Model} (h : ℤ → ℤ) (hh : h = balanced lam.rho 0) (n Di : ℕ)
    {CB c4 Q D : ℝ} (hCB : 0 < CB) (hQ0 : 0 < Q) (hD : D = ((n : ℝ) + 1) * Q)
    (hDiD : (Di : ℝ) ≤ D)
    (htail : ∀ (X : LineEnv → ℝ), (∀ ω, 0 ≤ X ω) → ∀ a b : ℝ, 0 ≤ a → 0 < b →
      (∀ t : ℝ, 1 ≤ t → lawLeft lam {ω | a + b * t < X ω} ≤ ENNReal.ofReal (Real.exp (-t))) →
      ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂lawLeft lam ≤ ENNReal.ofReal ((c4 * (a + b)) ^ 4))
    (hc4 : 1 ≤ c4)
    (hbox0 : ∀ u : ℝ, 1 ≤ u → lawLeft lam {σ | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ D ∧
        |(c : ℝ) - 0| ≤ D ∧ CB * (u + Real.log 3) * Q < resAt lam 0 σ ((0 : ℕ) : ℤ) n a c}
      ≤ ENNReal.ofReal (Real.exp (-u))) :
    ∫⁻ σ, ENNReal.ofReal (supDev h σ n Di 0 ^ 4) ∂lawLeft lam
      ≤ ENNReal.ofReal ((c4 * (2 + CB * Real.log 3 + CB) * Q) ^ 4) := by
  set Zs : LineEnv → ℝ := fun σ => supDev h σ n Di 0 with hZs
  have hZs0 : ∀ σ, 0 ≤ Zs σ := fun σ =>
    Real.iSup_nonneg fun _ => (abs_nonneg _).trans (le_max_left _ _)
  have hne : Nonempty (Finset.Icc (-(Di : ℤ)) Di) :=
    ⟨⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩⟩
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  change ∫⁻ σ, ENNReal.ofReal (Zs σ ^ 4) ∂lawLeft lam ≤ _
  set a' : ℝ := (2 + CB * Real.log 3) * Q with ha'
  set b' : ℝ := CB * Q with hb'
  have ha0 : 0 ≤ a' := mul_nonneg (by have := mul_nonneg hCB.le hlog3; linarith) hQ0.le
  have hb0' : 0 < b' := mul_pos hCB hQ0
  have h1 := htail Zs hZs0 a' b' ha0 hb0' (by
    intro u hu1
    have hsub : {σ | a' + b' * u < Zs σ} ⊆ {σ | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ D ∧
        |(c : ℝ) - 0| ≤ D ∧ CB * (u + Real.log 3) * Q < resAt lam 0 σ ((0 : ℕ) : ℤ) n a c} := by
      intro σ hσ
      change a' + b' * u < Zs σ at hσ
      by_contra hbad
      refine absurd hσ (not_lt.2 (ciSup_le fun y => ?_))
      obtain ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩ := y
      rw [Finset.mem_Icc] at hy1 hy2
      have c1' : |(y1 : ℝ)| ≤ D :=
        (abs_le.2 ⟨by exact_mod_cast hy1.1, by exact_mod_cast hy1.2⟩ :
          |(y1 : ℝ)| ≤ Di).trans hDiD
      have c2' : |(y2 : ℝ)| ≤ D :=
        (abs_le.2 ⟨by exact_mod_cast hy2.1, by exact_mod_cast hy2.2⟩ :
          |(y2 : ℝ)| ≤ Di).trans hDiD
      have hres : resAt lam 0 σ 0 n y1 y2 ≤ CB * (u + Real.log 3) * Q := by
        refine not_lt.1 fun hlt => hbad ⟨y1, y2, ?_, ?_, by simpa using hlt⟩
        · rw [sub_zero]; exact c1'
        · rw [sub_zero]; exact c2'
      rw [← SplitPiece_bigger_resid, ← hh] at hres
      have haff : ∀ z1 z2 : ℤ, |(z1 : ℝ)| ≤ D → |(z2 : ℝ)| ≤ D →
          |((z1 : ℝ) - z2) / ((n : ℝ) + 1)| ≤ 2 * Q := by
        intro z1 z2 d1 d2
        have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
        have := abs_sub (z1 : ℝ) z2
        have h9 : 2 * Q * ((n : ℝ) + 1) = 2 * D := by rw [hD]; ring
        linarith
      have htot : a' + b' * u = CB * (u + Real.log 3) * Q + 2 * Q := by
        rw [ha', hb']; ring
      change bigger (respS h σ 0 n y1 y2 - 0) ≤ a' + b' * u
      rw [sub_zero, htot]
      obtain ⟨d1, d2⟩ := max_le_iff.1 hres
      refine max_le ?_ ?_
      · have h3 : (respS h σ 0 n y1 y2).1
            = (residS h σ 0 n y1 y2).1 + ((y1 : ℝ) - y2) / ((n : ℝ) + 1) := by
          simp [residS]
        rw [h3]
        exact (abs_add_le _ _).trans (add_le_add d1 (haff y1 y2 c1' c2'))
      · have h3 : (respS h σ 0 n y1 y2).2
            = (residS h σ 0 n y1 y2).2 + ((y2 : ℝ) - y1) / ((n : ℝ) + 1) := by
          simp [residS]
        rw [h3]
        exact (abs_add_le _ _).trans (add_le_add d2 (haff y2 y1 c2' c1'))
    exact (measure_mono hsub).trans (hbox0 u hu1))
  refine h1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 4))
  · exact mul_nonneg (by linarith) (by linarith)
  · exact le_of_eq (by rw [ha', hb']; ring)

/-- The distance in square mean of two functions that are close off a small set. -/
theorem SplitPiece_dist {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (Y F0 Zs : α → ℝ) (Bad : Set α) (hBm : MeasurableSet Bad) {ε Q M M0 : ℝ} (hε : 0 < ε)
    (hMpos : 0 < M) (hM : M = M0 * Q) (hZs0 : ∀ σ, 0 ≤ Zs σ) (hYZ : ∀ σ, |Y σ| ≤ Zs σ)
    (hF0Z : ∀ σ, |F0 σ| ≤ Zs σ) (hZi : Integrable (fun σ => Zs σ ^ 4) μ)
    (hZle : ∫ σ, Zs σ ^ 4 ∂μ ≤ M ^ 4) (hY2 : MemLp Y 2 μ) (hF2 : MemLp F0 2 μ)
    (hoff : ∀ σ, σ ∉ Bad → |Y σ - F0 σ| ≤ ε * Q) (hBP : μ.real Bad ≤ ε) :
    ∫ σ, (Y σ - F0 σ) ^ 2 ∂μ ≤ Q ^ 2 * (ε ^ 2 + 4 * M0 ^ 2 * Real.sqrt ε) := by
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  set w : ℝ := M ^ 2 / Real.sqrt ε with hw
  have hw0 : 0 < w := div_pos (pow_pos hMpos 2) hsε
  have hpt : ∀ σ, (Y σ - F0 σ) ^ 2 ≤ (ε * Q) ^ 2
      + 2 * (Zs σ ^ 4 / w + Bad.indicator (fun _ => w) σ) := by
    intro σ
    have hrest : 0 ≤ Zs σ ^ 4 / w := div_nonneg (pow_nonneg (hZs0 σ) 4) hw0.le
    by_cases hσ : σ ∈ Bad
    · rw [Set.indicator_of_mem hσ]
      have h1 : |Y σ - F0 σ| ≤ 2 * Zs σ := by
        have := abs_sub (Y σ) (F0 σ)
        have := hYZ σ
        have := hF0Z σ
        linarith
      have h2 : (Y σ - F0 σ) ^ 2 ≤ 4 * Zs σ ^ 2 := by
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h3
        refine h3.trans_eq (by ring)
      have h4 : 2 * Zs σ ^ 2 ≤ Zs σ ^ 4 / w + w := by
        rw [div_add' _ _ _ hw0.ne', le_div_iff₀ hw0]
        nlinarith [sq_nonneg (Zs σ ^ 2 - w)]
      have h5 := sq_nonneg (ε * Q)
      linarith
    · rw [Set.indicator_of_notMem hσ, add_zero]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (hoff σ hσ) 2
      rw [sq_abs] at h4
      linarith
  have hI1 : Integrable (fun σ => Zs σ ^ 4 / w) μ := hZi.div_const w
  have hI2 : Integrable (Bad.indicator fun _ => w) μ :=
    (integrable_const w).indicator hBm
  have hI : Integrable (fun σ => (ε * Q) ^ 2
      + 2 * (Zs σ ^ 4 / w + Bad.indicator (fun _ => w) σ)) μ :=
    (integrable_const _).add ((hI1.add hI2).const_mul 2)
  refine (integral_mono ((hY2.sub hF2).integrable_sq) hI hpt).trans ?_
  have e1 : ∫ σ, ((ε * Q) ^ 2 + 2 * (Zs σ ^ 4 / w + Bad.indicator (fun _ => w) σ)) ∂μ
      = (ε * Q) ^ 2 + 2 * ((∫ σ, Zs σ ^ 4 ∂μ) / w + μ.real Bad * w) := by
    rw [integral_add (g := fun σ => 2 * (Zs σ ^ 4 / w + Bad.indicator (fun _ => w) σ))
      (integrable_const _) ((hI1.add hI2).const_mul 2),
      integral_const, integral_const_mul, integral_add hI1 hI2, integral_div,
      integral_indicator_const w hBm]
    simp
  rw [e1]
  have h1 : (∫ σ, Zs σ ^ 4 ∂μ) / w ≤ M ^ 2 * Real.sqrt ε := by
    rw [div_le_iff₀ hw0]
    refine hZle.trans_eq ?_
    rw [hw]
    field_simp
  have h2 : μ.real Bad * w ≤ M ^ 2 * Real.sqrt ε := by
    refine (mul_le_mul_of_nonneg_right hBP hw0.le).trans_eq ?_
    have hss : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    rw [hw, mul_div_assoc', div_eq_iff hsε.ne']
    linear_combination -(M ^ 2) * hss
  have h3 : Q ^ 2 * (ε ^ 2 + 4 * M0 ^ 2 * Real.sqrt ε)
      = (ε * Q) ^ 2 + 2 * (M ^ 2 * Real.sqrt ε + M ^ 2 * Real.sqrt ε) := by rw [hM]; ring
  rw [h3]
  linarith

/-- The size condition of the variance estimate, for blocks large against the response unit. -/
theorem SplitPiece_window {K n mi : ℕ} {Cs e t : ℝ} (hCs : 0 < Cs) (ht1 : 1 ≤ t) (he0 : 0 ≤ e)
    (hmi : (n : ℝ) ≤ 2 * K * mi) (hn1 : (1 : ℝ) ≤ n)
    (hEA : (1920 * (K : ℝ) ^ 2 * Cs ^ 2 + 4 * K * Cs) * t ≤ e) :
    Cs * (((n : ℝ) + 1) * Real.sqrt (30 * t * e) + n * t) ≤ ((mi : ℝ) + 1) * e := by
  have _ := hn1
  set y : ℝ := Real.sqrt (30 * t * e) with hy
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have h1 : 4 * K * Cs * y ≤ e / 2 := by
    have h2 : 8 * K * Cs * y ≤ e := by
      refine (pow_le_pow_iff_left₀ (by positivity) he0 two_ne_zero).1 ?_
      have h3 : (8 * K * Cs * y) ^ 2 = (1920 * (K : ℝ) ^ 2 * Cs ^ 2 * t) * e := by
        rw [mul_pow, hy, Real.sq_sqrt (mul_nonneg (by linarith) he0)]; ring
      have h4 : 1920 * (K : ℝ) ^ 2 * Cs ^ 2 * t ≤ e := by
        refine le_trans ?_ hEA
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (by linarith)
      rw [h3, sq e]
      exact mul_le_mul_of_nonneg_right h4 he0
    linarith
  have h5 : 2 * K * Cs * t ≤ e / 2 := by
    have h6 : 4 * K * Cs * t ≤ e := by
      refine le_trans ?_ hEA
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by linarith)
    linarith
  have h7 : ((n : ℝ) + 1) * y + n * t ≤ n * (2 * y + t) := by
    have := mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ 2 * n by linarith) hy0
    linarith
  have h8 : Cs * (n * (2 * y + t)) ≤ (mi : ℝ) * e := by
    have h9 := mul_le_mul_of_nonneg_right hmi (show 0 ≤ Cs * (2 * y + t) by
      exact mul_nonneg hCs.le (by linarith))
    have h10 : 2 * (K : ℝ) * mi * (Cs * (2 * y + t))
        = mi * (4 * K * Cs * y + 2 * K * Cs * t) := by ring
    have h11 := mul_le_mul_of_nonneg_left
      (show 4 * K * Cs * y + 2 * K * Cs * t ≤ e by linarith)
      (Nat.cast_nonneg (α := ℝ) (mi))
    linarith
  have h12 : (mi : ℝ) * e ≤ ((mi : ℝ) + 1) * e :=
    mul_le_mul_of_nonneg_right (by linarith) he0
  exact ((mul_le_mul_of_nonneg_left h7 hCs.le).trans h8).trans h12

/-! ### The main estimate -/

set_option maxHeartbeats 2000000 in
-- one long chain of estimates
theorem SplitPiece_main (𝓜 : Set Model) (hGAE : GoodAE 𝓜) (hMI : MonoInputs) (hRS : Restriction)
    (hVar : VarBound 𝓜) (hBox : BoxBound 𝓜) (hOsc : OscStmt 𝓜) (hShift : LineShiftStmt 𝓜)
    (lam : Model) (κ : ℝ) (q : ℝ → ℝ) (S : Scales) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F G : ℚ → ℚ → ℝ → ℝ → Ω → ℝ)
    (R : ℚ → ℚ → ℚ → ℝ → ℝ → Ω → ℝ) (hSH : ScaleHyp 𝓜 lam (9 / 20) (11 / 20) κ q S)
    (hfam : IsLimitFamily P F G R lam κ q S id) (sel : ℝ × ℝ → ℝ) (hselc : Continuous sel)
    (hselb : ∀ p, |sel p| ≤ bigger p) (hseld : ∀ (p : ℝ × ℝ) (u : ℝ),
      sel (p.1 / u, p.2 / u) = sel p / u)
    (hselsub : ∀ p p' : ℝ × ℝ, sel (p - p') = sel p - sel p')
    (hselavg : ∀ (h : ℤ → ℤ) (ω : LineEnv) (n W : ℕ), sel (avgS h ω n W)
      = (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1), sel (respS h ω 0 n a c))
        / (W + 1) ^ 2)
    (hselvar : ∀ (h : ℤ → ℤ) (n W : ℕ) (X : ℝ),
      ∫ σ, ((avgS h σ n W).1 - ∫ τ, (avgS h τ n W).1 ∂lawLeft lam) ^ 2 ∂lawLeft lam
        + ∫ σ, ((avgS h σ n W).2 - ∫ τ, (avgS h τ n W).2 ∂lawLeft lam) ^ 2 ∂lawLeft lam ≤ X →
      ∫ σ, (sel (avgS h σ n W) - ∫ τ, sel (avgS h τ n W) ∂lawLeft lam) ^ 2 ∂lawLeft lam ≤ X)
    (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ l : ℚ, 0 < l →
      c₀ * q l ^ 2 ≤ variance (fun ω => sel (F 0 l 0 0 ω, G 0 l 0 0 ω)) P →
      ∀ K : ℕ, 2 ≤ K →
        c * q l / (Real.sqrt K * Real.log (2 + K)) ≤ q (l / K : ℚ) := by
  have hlam : lam ∈ 𝓜 := hSH.lam_mem
  have := SplitPiece_prob lam
  have hb0 : (0 : ℝ) < 9 / 20 := by norm_num
  have hbB : (9 / 20 : ℝ) ≤ 11 / 20 := by norm_num
  have hB1 : (11 / 20 : ℝ) < 1 := by norm_num
  set h : ℤ → ℤ := balanced lam.rho 0 with hh
  have hresp : ∀ (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ),
      respS h ω u m a c = resp lam 0 ω u m a c := fun ω u m a c => by
    rw [hh, SplitPiece_resp]
  obtain ⟨CB, hCB, hBX⟩ := Lib_BoxShift_bound 𝓜 hBox hShift (b := 9 / 20) (B := 11 / 20)
    ⟨hlam, hb0, hbB, hB1⟩
  obtain ⟨c4, hc4, htail⟩ := Lib_Tail_fourth
  obtain ⟨Cs, hCs, hV⟩ := hVar
  set M0 : ℝ := c4 * (2 + CB * Real.log 3 + CB) with hM0
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hM00 : 0 < M0 := by
    have : 0 < c4 := by linarith
    have := mul_nonneg hCB.le hlog3
    positivity
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 + 4 * M0 ^ 2 * Real.sqrt ε ≤ c₀ / 8 := by
    have hc : Continuous fun ε : ℝ => ε ^ 2 + 4 * M0 ^ 2 * Real.sqrt ε := by fun_prop
    have h0 : Tendsto (fun ε : ℝ => ε ^ 2 + 4 * M0 ^ 2 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have := hc.tendsto 0
      simp only [Real.sqrt_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := h0.eventually_le_const (show (0 : ℝ) < c₀ / 8 by positivity)
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨δ0, Q0o, m0o, hδ0, hO⟩ := hOsc lam _ _ ⟨hlam, hb0, hbB, hB1⟩ 0 0 ε hε
  set δ : ℝ := min δ0 (1 / 2) with hδ
  have hδp : 0 < δ := lt_min hδ0 (by norm_num)
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  set C3 : ℝ := 28 * CB + 1 with hC3
  have hC31 : 1 ≤ C3 := by rw [hC3]; linarith
  have hC30 : 0 < C3 := by linarith
  set Cf : ℝ := 2 * CB + 1 with hCf
  have hCf0 : 0 < Cf := by positivity
  set C4 : ℝ := C3 + 20 * Cf + 3 with hC4
  have hC40 : 0 < C4 := by positivity
  set A1 : ℝ := 16000 * (C3 + 1) ^ 2 * (1 + (M0 / δ) ^ 2) with hA1
  have hA10 : 0 < A1 := by positivity
  set A2 : ℝ := 12000 * M0 ^ 2 with hA2
  have hA20 : 0 < A2 := by positivity
  -- the number of intervals
  have hKev : ∀ᶠ K : ℕ in atTop,
      30 * (C3 + 1) * (2 / (K : ℝ)) ^ (9 / 20 : ℝ) * Real.log (2 + K) ≤ 1 / 2 ∧
      C4 + 2 ≤ (K : ℝ) ∧ 16 * A2 / c₀ ≤ (K : ℝ) ∧ 2 ≤ K := by
    have hx : Tendsto (fun K : ℕ => 2 + (K : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun x : ℝ => 30 * (C3 + 1) * (4 : ℝ) ^ (9 / 20 : ℝ)
        * (Real.log x / x ^ (9 / 20 : ℝ))) atTop (𝓝 0) := by
      have h2 := (isLittleO_log_rpow_atTop (r := (9 / 20 : ℝ)) hb0).tendsto_div_nhds_zero
      simpa using h2.const_mul (30 * (C3 + 1) * (4 : ℝ) ^ (9 / 20 : ℝ))
    have e1 := hx.eventually (h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [e1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (C4 + 2),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 * A2 / c₀),
      eventually_ge_atTop 2] with K hK1 hK2 hK3 hK4
    refine ⟨le_trans ?_ hK1, hK2, hK3, hK4⟩
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK4
    have hx0 : (0 : ℝ) < 2 + K := by linarith
    have h3 : 2 / (K : ℝ) ≤ 4 / (2 + K) := by
      rw [div_le_div_iff₀ (by linarith) hx0]
      linarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 hb0.le
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 4) hx0.le] at h4
    have h5 : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
    have h6 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (show 0 ≤ 30 * (C3 + 1) by positivity)) h5
    refine h6.trans_eq ?_
    ring
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 hKev
  set c1 : ℝ := Real.sqrt (c₀ / (16 * A1)) with hc1
  have hc10 : 0 < c1 := Real.sqrt_pos.2 (by positivity)
  set c2 : ℝ := (1 / ((K0 : ℝ) + 1)) ^ (11 / 20 : ℝ) with hc2
  have hc20 : 0 < c2 := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨min c1 c2, lt_min hc10 hc20, fun l hl hvar K hK => ?_⟩
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hK0' : 0 < K := by omega
  have hK2R : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKR : (0 : ℝ) < K := by linarith
  have hlK : (((l / K : ℚ)) : ℝ) = (l : ℝ) / K := by push_cast; rfl
  have hlK0 : (0 : ℝ) < (l : ℝ) / K := div_pos hlR hKR
  -- positivity of `q`
  have hq1 : q 1 = 1 := by
    have h1 : Tendsto (fun j => (S.n j : ℝ) / S.n j) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hSH.n_top.eventually_ge_atTop 1] with j hj
      have : (S.n j : ℝ) ≠ 0 := by
        have : (0 : ℝ) < S.n j := by exact_mod_cast hj
        exact this.ne'
      rw [div_self this]
    have h2 := hSH.conv S.n 1 one_pos h1
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hSH.n_top.eventually_ge_atTop 1] with j hj
    have : S.unit j ≠ 0 := (hSH.pos j _ hj).ne'
    exact (div_self this).symm
  have hqpos : ∀ x : ℝ, 0 < x → 0 < q x := by
    intro x hx
    have h1 := SplitPiece_qratio 𝓜 hSH one_pos hx
    rw [hq1, mul_one] at h1
    refine lt_of_lt_of_le (lt_min ?_ ?_) h1 <;>
      exact Real.rpow_pos_of_pos (div_pos hx one_pos) _
  have hql := hqpos _ hlR
  have hqlK := hqpos _ hlK0
  rw [hlK]
  set x : ℝ := 2 + (K : ℝ) with hx
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  have hsK : 1 ≤ Real.sqrt K := by
    rw [Real.one_le_sqrt]
    linarith
  have hden : 0 < Real.sqrt K * L := mul_pos (by linarith) hL0
  rw [div_le_iff₀ hden]
  rcases lt_or_ge K K0 with hsmall | hlarge
  · -- few intervals: the ratio bound
    have h1 := SplitPiece_qratio 𝓜 hSH hlR hlK0
    have h2 : (l : ℝ) / K / l = 1 / K := by
      field_simp
    rw [h2] at h1
    have h3 : (1 / (K : ℝ)) ^ (11 / 20 : ℝ) ≤ (1 / (K : ℝ)) ^ (9 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity)
        ((div_le_one hKR).2 (by linarith)) hbB
    rw [min_eq_right h3] at h1
    have h4 : c2 ≤ (1 / (K : ℝ)) ^ (11 / 20 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      refine one_div_le_one_div_of_le hKR ?_
      have : (K : ℝ) ≤ K0 := by exact_mod_cast hsmall.le
      linarith
    have h5 : min c1 c2 * q l ≤ q ((l : ℝ) / K) :=
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans h4) hql.le).trans h1
    exact h5.trans (le_mul_of_one_le_right hqlK.le (one_le_mul_of_one_le_of_one_le hsK hL1))
  obtain ⟨hKD, hKC, hKA, -⟩ := hK0 K hlarge
  rw [← hx, ← hL] at hKD
  set ρ : ℝ := q ((l : ℝ) / K) / q l with hρ
  have hρ0 : 0 < ρ := div_pos hqlK hql
  set θ : ℝ := (2 / (K : ℝ)) ^ (9 / 20 : ℝ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set H : ℝ := (K : ℝ) ^ 8 with hH
  have hH1 : 1 ≤ H := one_le_pow₀ (by linarith)
  obtain ⟨Q1, hB1'⟩ := hBX 1 le_rfl
  obtain ⟨QH, hBH⟩ := hBX H hH1
  have hlogH : Real.log (2 + H) ≤ 8 * L := by
    have h1 : 2 + H ≤ x ^ 8 := by
      have h2 : (K : ℝ) ^ 8 + 2 ^ 8 ≤ ((K : ℝ) + 2) ^ 8 :=
        pow_add_pow_le hKR.le (by norm_num) (by norm_num)
      rw [hH, hx, add_comm (2 : ℝ) (K : ℝ)]
      have h3 : (2 : ℝ) ≤ 2 ^ 8 := by norm_num
      linarith
    have h4 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, ← hL] at h4
  -- the lengths
  set N : ℕ → ℕ := fun j => ⌊(l : ℝ) * (S.n j : ℝ)⌋₊ with hN
  have hNlim : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 l) :=
    SplitPiece_floor hSH.n_top hlR.le
  have hNtop : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp hSH.n_top).const_mul_atTop hlR)
  set Qn : ℕ → ℝ := fun j => S.Q j (N j) with hQn
  have hQlim : Tendsto (fun j => Qn j / S.unit j) atTop (𝓝 (q l)) := hSH.conv N l hlR hNlim
  -- the second moment at zero
  set X : ℕ → LineEnv → ℝ := fun j ω => sel (resp lam 0 ω 0 (N j) 0 0) / S.unit j with hX
  set F0l : Ω → ℝ := fun ω => sel (F 0 l 0 0 ω, G 0 l 0 0 ω) with hF0l
  have hmeas := (hShift lam hlam).1
  have hVconv : Tendsto (fun j => variance (X j) (lawLeft lam)) atTop
      (𝓝 (variance F0l P)) :=
    SplitPiece_hVconv 𝓜 hShift hlam hSH hfam sel hselc hselb hseld l hl hql N hN hNtop hQlim
  -- the variance at zero in the units `Qn`
  have hVlow : ∀ᶠ j in atTop,
      c₀ / 2 * Qn j ^ 2 ≤ variance (fun ω => sel (resp lam 0 ω 0 (N j) 0 0)) (lawLeft lam) := by
    have hinv : Tendsto (fun j => S.unit j / Qn j) atTop (𝓝 (q l)⁻¹) := by
      refine (hQlim.inv₀ hql.ne').congr fun j => ?_
      rw [inv_div]
    have h1 := hVconv.mul (hinv.pow 2)
    have h2 : c₀ / 2 < variance F0l P * (q l)⁻¹ ^ 2 := by
      have h3 : c₀ ≤ variance F0l P * (q l)⁻¹ ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hvar
      linarith
    filter_upwards [h1.eventually_const_le h2, hNtop.eventually_ge_atTop 1,
      hSH.n_top.eventually_ge_atTop 1] with j hj hj1 hj2
    have hU : 0 < S.unit j := hSH.pos j _ hj2
    have hQ : 0 < Qn j := hSH.pos j _ hj1
    have h4 : (fun ω => sel (resp lam 0 ω 0 (N j) 0 0)) = fun ω => S.unit j * X j ω := by
      funext ω
      rw [hX]
      exact (mul_div_cancel₀ _ hU.ne').symm
    rw [h4, variance_const_mul]
    have h5 := mul_le_mul_of_nonneg_right hj (sq_nonneg (Qn j))
    refine h5.trans_eq ?_
    field_simp
  -- the lengths of the intervals
  have hmlim : ∀ᶠ j in atTop, ∀ i ∈ Finset.range K,
      S.Q j (cutAt (N j) K (i + 1) - cutAt (N j) K i) ≤ 2 * ρ * Qn j := by
    rw [eventually_all_finset]
    intro i hi
    rw [Finset.mem_range] at hi
    have hml : Tendsto (fun j => ((cutAt (N j) K (i + 1) - cutAt (N j) K i : ℕ) : ℝ) / S.n j)
        atTop (𝓝 ((l : ℝ) / K)) := by
      have hn0 : Tendsto (fun j => (1 : ℝ) / S.n j) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hSH.n_top)
      have h1 : Tendsto (fun j => (N j : ℝ) / S.n j / K - 1 / S.n j) atTop
          (𝓝 ((l : ℝ) / K)) := by
        simpa using (hNlim.div_const (K : ℝ)).sub hn0
      have h2 : Tendsto (fun j => (N j : ℝ) / S.n j / K + 1 / S.n j) atTop
          (𝓝 ((l : ℝ) / K)) := by
        simpa using (hNlim.div_const (K : ℝ)).add hn0
      have hb : ∀ᶠ j in atTop,
          (N j : ℝ) / K - 1 ≤ ((cutAt (N j) K (i + 1) - cutAt (N j) K i : ℕ) : ℝ) ∧
          ((cutAt (N j) K (i + 1) - cutAt (N j) K i : ℕ) : ℝ) ≤ (N j : ℝ) / K + 1 := by
        filter_upwards [hNtop.eventually_ge_atTop (2 * K)] with j hj
        obtain ⟨-, -, h3, -, h4⟩ := SplitPiece_cut hK0' hj hi
        constructor
        · have h5 : (N j : ℝ) < K * (((N j / K : ℕ) : ℝ) + 1) := by
            exact_mod_cast Nat.lt_mul_div_succ (N j) hK0'
          have h6 : (N j : ℝ) / K < ((N j / K : ℕ) : ℝ) + 1 := by
            rwa [div_lt_iff₀ hKR, mul_comm]
          have h7 : ((N j / K : ℕ) : ℝ)
              ≤ ((cutAt (N j) K (i + 1) - cutAt (N j) K i : ℕ) : ℝ) := by exact_mod_cast h4
          linarith
        · have h5 : ((cutAt (N j) K (i + 1) - cutAt (N j) K i : ℕ) : ℝ)
              ≤ ((N j / K : ℕ) : ℝ) + 1 := by exact_mod_cast h3
          have h6 : ((N j / K : ℕ) : ℝ) ≤ (N j : ℝ) / K := Nat.cast_div_le
          linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
      · filter_upwards [hb] with j hj
        refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hj.1 (Nat.cast_nonneg _))
        ring
      · filter_upwards [hb] with j hj
        refine le_of_le_of_eq (div_le_div_of_nonneg_right hj.2 (Nat.cast_nonneg _)) ?_
        ring
    have h1 := hSH.conv _ _ hlK0 hml
    have h2 : Tendsto (fun j => S.Q j (cutAt (N j) K (i + 1) - cutAt (N j) K i) / Qn j) atTop
        (𝓝 ρ) := by
      refine (h1.div hQlim hql.ne').congr' ?_
      filter_upwards [hSH.n_top.eventually_ge_atTop 1] with j hj
      have hU : S.unit j ≠ 0 := (hSH.pos j _ hj).ne'
      simp only [Pi.div_apply]
      exact div_div_div_cancel_right₀ hU _ _
    have h3 : ρ < 2 * ρ := by linarith
    filter_upwards [h2.eventually_le_const h3, hNtop.eventually_ge_atTop 1] with j hj hj1
    have hQ : 0 < Qn j := hSH.pos j _ hj1
    rwa [div_le_iff₀ hQ] at hj
  -- the size of the response unit
  set AL : ℝ := (1920 * (K : ℝ) ^ 2 * Cs ^ 2 + 4 * K * Cs) * (20 * L) with hAL
  -- one large level
  have hfinal : ∀ᶠ j in (atTop : Filter ℕ), c₀ / 8 ≤ A1 * K * L ^ 2 * ρ ^ 2 + A2 / x ^ 9 := by
    filter_upwards [hVlow, hmlim, hNtop.eventually_ge_atTop (2 * K), hNtop.eventually_ge_atTop m0o,
      hSH.low_top.eventually_ge_atTop (max (max 1 AL) (max (max Q1 QH) Q0o))]
      with j hVj hmj hNK hNm hlow
    set n : ℕ := N j with hn
    set Q : ℝ := Qn j with hQ
    have hQ1le : 1 ≤ S.Q j 1 := (le_max_left _ _).trans ((le_max_left _ _).trans hlow)
    have hALle : AL ≤ S.Q j 1 := (le_max_right _ _).trans ((le_max_left _ _).trans hlow)
    have hQ1j : Q1 ≤ S.Q j 1 :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hlow))
    have hQHj : QH ≤ S.Q j 1 :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hlow))
    have hQoj : Q0o ≤ S.Q j 1 := (le_max_right _ _).trans ((le_max_right _ _).trans hlow)
    have hSU : ∀ m, ScalesUpTo lam (9 / 20) (11 / 20) (S.Q j) m := fun m =>
      ⟨fun k hk _ => hSH.pos j k hk, fun k k' hk hk' _ => hSH.ratio j k k' hk hk',
        fun k hk _ θ => hSH.moment j k hk θ⟩
    have hQmono : ∀ m, 1 ≤ m → S.Q j 1 ≤ S.Q j m := by
      intro m hm
      have h1 := (hSH.ratio j 1 m le_rfl hm).2
      have h2 : (((1 : ℕ) : ℝ) / m) ^ (9 / 20 : ℝ) ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hb0.le
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
        rw [Nat.cast_one, div_le_one (by linarith)]
        exact hm'
      have h3 := h1.trans h2
      rwa [div_le_one (hSH.pos j m hm)] at h3
    have hn1 : 1 ≤ n := by omega
    have hQ1 : 1 ≤ Q := hQ1le.trans (hQmono n hn1)
    have hQ0 : 0 < Q := by linarith
    have hNR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    set D : ℝ := ((n : ℝ) + 1) * Q with hD
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) hQ1
    have hD0 : 0 < D := by linarith
    set Di : ℕ := ⌊D⌋₊ with hDi
    have hDiD : (Di : ℝ) ≤ D := Nat.floor_le hD0.le
    set W : ℕ := ⌊δ * D⌋₊ with hW
    have hWδ : (W : ℝ) ≤ δ * D := Nat.floor_le (by positivity)
    have hWD : (W : ℝ) ≤ D := hWδ.trans (mul_le_of_le_one_left hD0.le (by linarith))
    have hWh : (W : ℝ) ≤ D / 2 := by
      refine hWδ.trans ((mul_le_mul_of_nonneg_right hδh hD0.le).trans_eq ?_)
      ring
    have hW1 : δ * D ≤ (W : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    set m : ℕ → ℕ := fun i => cutAt n K (i + 1) - cutAt n K i with hm
    set E : ℕ → ℤ := fun i => ⌈C3 * S.Q j (m i) * L⌉ with hE
    set Z : ℤ := ⌈C4 * L * D⌉ with hZ
    have hLD : 1 ≤ L * D := one_le_mul_of_one_le_of_one_le hL1 hD1
    have hZl : C4 * L * D ≤ (Z : ℝ) := Int.le_ceil _
    have hZu : (Z : ℝ) ≤ (C4 + 1) * (L * D) := by
      have h1 := (Int.ceil_lt_add_one (C4 * L * D)).le
      rw [← hZ] at h1
      have h2 : (C4 + 1) * (L * D) = C4 * L * D + L * D := by ring
      linarith
    have hZ0 : (0 : ℝ) ≤ Z := le_trans (by positivity) hZl
    have hWZ : (W : ℝ) ≤ Z := by
      refine hWD.trans (le_trans ?_ hZl)
      have h1 : 1 ≤ C4 * L := one_le_mul_of_one_le_of_one_le (by rw [hC4]; linarith) hL1
      exact le_mul_of_one_le_left hD0.le h1
    -- one interval
    have hstep : ∀ i < K, 1 ≤ m i ∧ m i ≤ n ∧ n ≤ 2 * K * m i ∧ 1 ≤ S.Q j (m i) ∧
        S.Q j (m i) ≤ θ * Q ∧ S.Q j (m i) ≤ 2 * ρ * Q ∧ C3 * S.Q j (m i) * L ≤ E i ∧
        (E i : ℝ) ≤ (C3 + 1) * S.Q j (m i) * L := by
      intro i hi
      obtain ⟨h1, h2, h3, h4, h5⟩ := SplitPiece_cut hK0' hNK hi
      have hm1 : 1 ≤ m i := by simp only [hm]; omega
      have hmn : m i ≤ n := by simp only [hm]; omega
      have hQm1 : 1 ≤ S.Q j (m i) := hQ1le.trans (hQmono _ hm1)
      have hmq : (m i : ℝ) ≤ 2 / K * n := by
        have h6 : (m i : ℝ) ≤ ((n / K : ℕ) : ℝ) + 1 := by exact_mod_cast h3
        have h7 : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / K := Nat.cast_div_le
        have h8 : 1 ≤ (n : ℝ) / K := by
          rw [le_div_iff₀ hKR, one_mul]
          exact_mod_cast (show K ≤ n by omega)
        have h9 : 2 / (K : ℝ) * n = 2 * ((n : ℝ) / K) := by ring
        linarith
      have hQmθ : S.Q j (m i) ≤ θ * Q := by
        have h6 := (hSH.ratio j (m i) n hm1 hmn).2
        have h7 : ((m i : ℝ) / n) ^ (9 / 20 : ℝ) ≤ θ := by
          refine Real.rpow_le_rpow (by positivity) ?_ hb0.le
          rwa [div_le_iff₀ (by linarith)]
        have h8 := h6.trans h7
        rwa [div_le_iff₀ (hSH.pos j n hn1)] at h8
      have hEl : C3 * S.Q j (m i) * L ≤ E i := Int.le_ceil _
      have hEu : (E i : ℝ) ≤ (C3 + 1) * S.Q j (m i) * L := by
        have h6 := (Int.ceil_lt_add_one (C3 * S.Q j (m i) * L)).le
        have h7 : 1 ≤ S.Q j (m i) * L := one_le_mul_of_one_le_of_one_le hQm1 hL1
        have h8 : (C3 + 1) * S.Q j (m i) * L = C3 * S.Q j (m i) * L + S.Q j (m i) * L := by ring
        change (E i : ℝ) ≤ C3 * S.Q j (m i) * L + 1 at h6
        linarith
      exact ⟨hm1, hmn, h2, hQm1, hQmθ, hmj i (Finset.mem_range.2 hi), hEl, hEu⟩
    have hE0 : ∀ i < K, (0 : ℝ) ≤ E i := by
      intro i hi
      obtain ⟨-, -, -, hQm1, -, -, hEl, -⟩ := hstep i hi
      exact le_trans (mul_nonneg (mul_nonneg hC30.le (by linarith)) hL0.le) hEl
    -- the block errors are small against `D`
    have hED : ∀ i < K, 30 * ((n : ℝ) + 1) * E i ≤ D / 2 := by
      intro i hi
      obtain ⟨-, -, -, -, hQmθ, -, -, hEu⟩ := hstep i hi
      have h1 : (E i : ℝ) ≤ (C3 + 1) * (θ * Q) * L :=
        hEu.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQmθ (by linarith)) hL0.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 30 * ((n : ℝ) + 1) by positivity)
      have h3 := mul_le_mul_of_nonneg_right hKD hD0.le
      have h4 : 30 * ((n : ℝ) + 1) * ((C3 + 1) * (θ * Q) * L)
          = 30 * (C3 + 1) * θ * L * D := by rw [hD]; ring
      linarith
    -- the length of a part is comparable to `n`
    have hlen : ∀ len : ℕ, 1 ≤ len → len ≤ n → n ≤ 2 * K * len →
        D ≤ 4 * (K : ℝ) ^ 2 * (((len : ℝ) + 1) * S.Q j len) := by
      intro len h1 h2 h3
      have h4 : (n : ℝ) ≤ 2 * K * len := by exact_mod_cast h3
      have h5 : (n : ℝ) + 1 ≤ 2 * K * ((len : ℝ) + 1) := by
        have : 2 * (K : ℝ) * ((len : ℝ) + 1) = 2 * K * len + 2 * K := by ring
        linarith
      have h6 : Q ≤ 2 * K * S.Q j len := by
        have h7 := (hSH.ratio j len n h1 h2).1
        have hlenR : (1 : ℝ) ≤ len := by exact_mod_cast h1
        have h8 : 1 / (2 * (K : ℝ)) ≤ (len : ℝ) / n := by
          rw [div_le_div_iff₀ (by positivity) (by linarith), one_mul, mul_comm]
          exact h4
        have h9 : 1 / (2 * (K : ℝ)) ≤ ((len : ℝ) / n) ^ (11 / 20 : ℝ) := by
          refine h8.trans (Real.self_le_rpow_of_le_one (by positivity) ?_ (by norm_num))
          rw [div_le_one (by linarith)]
          exact_mod_cast h2
        have h10 := h9.trans h7
        rw [div_le_div_iff₀ (by positivity) (hSH.pos j n hn1), one_mul] at h10
        have h11 : S.Q j len * (2 * K) = 2 * K * S.Q j len := by ring
        change S.Q j n ≤ 2 * K * S.Q j len
        linarith
      have h12 := mul_le_mul h5 h6 hQ0.le (by positivity)
      refine h12.trans_eq ?_
      ring
    -- the confidence
    set t : ℝ := 20 * L with ht
    have ht1 : 1 ≤ t := by linarith
    have hHt : ∀ len : ℕ, 1 ≤ len → len ≤ n → n ≤ 2 * K * len →
        (C4 + 2) * (L * D) ≤ H * t * (((len : ℝ) + 1) * S.Q j len) := by
      intro len h1 h2 h3
      have h4 := hlen len h1 h2 h3
      set Dl : ℝ := ((len : ℝ) + 1) * S.Q j len with hDl
      have hDl0 : 0 ≤ Dl := mul_nonneg (by positivity) (hSH.pos j len h1).le
      have h5 : (C4 + 2) * D ≤ (K : ℝ) * (4 * (K : ℝ) ^ 2 * Dl) :=
        mul_le_mul hKC h4 hD0.le hKR.le
      have h6 : (K : ℝ) * (4 * (K : ℝ) ^ 2 * Dl) ≤ H * 20 * Dl := by
        have h7 : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h8 : 4 * (K : ℝ) ^ 3 ≤ H * 20 := by
          have h9 : (0 : ℝ) ≤ (K : ℝ) ^ 8 := by positivity
          rw [hH]
          linarith
        have h10 := mul_le_mul_of_nonneg_right h8 hDl0
        refine le_of_eq_of_le (by ring) h10
      have h11 := mul_le_mul_of_nonneg_left (h5.trans h6) hL0.le
      refine le_of_eq_of_le (by ring) (h11.trans_eq ?_)
      rw [ht]
      ring
    have herr : ∀ len : ℕ, 1 ≤ len → CB * (t + Real.log (2 + H)) * S.Q j len
        ≤ C3 * S.Q j len * L := by
      intro len h1
      have hQl := (hSH.pos j len h1).le
      have h2 : t + Real.log (2 + H) ≤ 28 * L := by linarith
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCB.le) hQl
      have h4 : 0 ≤ L * S.Q j len := mul_nonneg hL0.le hQl
      have h5 : C3 * S.Q j len * L = CB * (28 * L) * S.Q j len + L * S.Q j len := by
        rw [hC3]; ring
      linarith
    -- the parts seen from a cut
    have hpart : ∀ i < K, ∀ len : ℕ, m i ≤ len → len ≤ n →
        1 ≤ len ∧ n ≤ 2 * K * len ∧ S.Q j len ≤ Q := by
      intro i hi len h1 h2
      obtain ⟨hm1, -, hmK, -⟩ := hstep i hi
      have h3 : 1 ≤ len := hm1.trans h1
      refine ⟨h3, hmK.trans (Nat.mul_le_mul_left _ h1), ?_⟩
      have h4 := (hSH.ratio j len n h3 h2).2
      have h5 : ((len : ℝ) / n) ^ (9 / 20 : ℝ) ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hb0.le
        rw [div_le_one (by linarith)]
        exact_mod_cast h2
      have h6 := h4.trans h5
      rwa [div_le_one (hSH.pos j n hn1)] at h6
    -- the events
    have hbox0 : ∀ u : ℝ, 1 ≤ u → lawLeft lam {σ | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ D ∧
          |(c : ℝ) - 0| ≤ D ∧ CB * (u + Real.log 3) * Q < resAt lam 0 σ ((0 : ℕ) : ℤ) n a c}
        ≤ ENNReal.ofReal (Real.exp (-u)) := by
      intro u hu1
      have h1 : D ≤ 1 * u * D := by
        rw [one_mul]
        exact le_mul_of_one_le_left hD0.le hu1
      refine SplitPiece_box hB1' 0 n hn1 (S.Q j) (hSU n) hQ1j u hu1 0 0 D _ h1
        (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) (le_of_eq ?_)
      rw [show (2 : ℝ) + 1 = 3 by norm_num]
    have hPa := hbox0 t ht1
    set Ev : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Set LineEnv := fun u len p₁ p₂ r T =>
      {σ | ∃ a c : ℤ, |(a : ℝ) - p₁| ≤ r ∧ |(c : ℝ) - p₂| ≤ r ∧
        T < resAt lam 0 σ (u : ℤ) len a c} with hEv
    have hPev : ∀ (u len : ℕ) (p₁ p₂ r T : ℝ), 1 ≤ len → len ≤ n → n ≤ 2 * K * len →
        r ≤ (C4 + 2) * (L * D) → |p₁| ≤ (C4 + 2) * (L * D) → |p₂| ≤ (C4 + 2) * (L * D) →
        C3 * S.Q j len * L ≤ T → lawLeft lam (Ev u len p₁ p₂ r T)
          ≤ ENNReal.ofReal (Real.exp (-t)) := by
      intro u len p₁ p₂ r T h1 h2 h3 hr hp1 hp2 hT
      have h4 := hHt len h1 h2 h3
      exact SplitPiece_box hBH u len h1 (S.Q j) (hSU len) hQHj t ht1 p₁ p₂ r T
        (hr.trans h4) (hp1.trans h4) (hp2.trans h4) ((herr len h1).trans hT)
    set Er : ℝ := C3 * Q * L with hEr
    have hDLD : D ≤ (C4 + 2) * (L * D) := by
      have h1 : D ≤ L * D := le_mul_of_one_le_left hD0.le hL1
      have h2 : L * D ≤ (C4 + 2) * (L * D) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact h1.trans h2
    have hZLD : |(Z : ℝ)| ≤ (C4 + 2) * (L * D) := by
      rw [abs_of_nonneg hZ0]
      exact hZu.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hnZLD : |(-(Z : ℝ))| ≤ (C4 + 2) * (L * D) := by rwa [abs_neg]
    have h0LD : |(0 : ℝ)| ≤ (C4 + 2) * (L * D) := by
      rw [abs_zero]
      positivity
    set q' : ℝ := 6 * Real.exp (-t) with hq'
    have hgood : ∀ i < K, lawLeft lam {σ | ¬ GoodBlock h σ n (cutAt n K i)
        (cutAt n K (i + 1) - cutAt n K i) (E i) 0 (Z : ℝ) 0 W} ≤ ENNReal.ofReal q' := by
      intro i hi
      obtain ⟨hm1, hmn, hmK, -, -, -, hEl, -⟩ := hstep i hi
      exact (SplitPiece_good 𝓜) hGAE hMI hRS hlam h hh (S.Q j) hK0' hNK hi hCB hC30 hCf hC4 hL1 hQ0
        hD ht hZl hZu hWD E m (fun _ => rfl) ⟨hm1, hmn, hmK, hEl⟩ (hE0 i hi) (hED i hi)
        (hpart i hi) hPa hPev
    -- the fourth moment of the supremum
    set M : ℝ := M0 * Q with hM
    have hMpos : 0 < M := mul_pos hM00 hQ0
    set Zs : LineEnv → ℝ := fun σ => supDev h σ n Di 0 with hZs
    have hne : Nonempty (Finset.Icc (-(Di : ℤ)) Di) :=
      ⟨⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩⟩
    have hZs0 : ∀ σ, 0 ≤ Zs σ := fun σ =>
      Real.iSup_nonneg fun _ => (abs_nonneg _).trans (le_max_left _ _)
    have hrm : ∀ a c : ℤ, Measurable fun σ => respS h σ 0 n a c := by
      intro a c
      simp_rw [hresp]
      exact hmeas 0 0 n a c
    have hZsm : Measurable Zs := by
      refine Measurable.iSup fun y => ?_
      have h1 := hrm y.1.1 y.2.1
      exact ((h1.fst.sub_const _).norm).max ((h1.snd.sub_const _).norm)
    have hle : ∀ (σ : LineEnv) (a c : ℤ), -(Di : ℤ) ≤ a → a ≤ Di → -(Di : ℤ) ≤ c → c ≤ Di →
        bigger (respS h σ 0 n a c) ≤ Zs σ := by
      intro σ a c h1 h2 h3 h4
      have h5 := le_ciSup (Finite.bddAbove_range fun y :
          Finset.Icc (-(Di : ℤ)) Di × Finset.Icc (-(Di : ℤ)) Di =>
          bigger (respS h σ 0 n y.1.1 y.2.1 - 0))
        (⟨a, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, ⟨c, Finset.mem_Icc.2 ⟨h3, h4⟩⟩)
      refine le_trans (le_of_eq ?_) h5
      simp only [sub_zero]
    have hZ4 : ∫⁻ σ, ENNReal.ofReal (Zs σ ^ 4) ∂lawLeft lam ≤ ENNReal.ofReal (M ^ 4) := by
      have h1 := SplitPiece_zs h hh n Di hCB hQ0 hD hDiD (fun X => htail (lawLeft lam) X)
        (by linarith) hbox0
      refine h1.trans_eq ?_
      rw [hM, hM0]
    -- the variance estimate
    have hcut0 : cutAt n K 0 = 0 := by simp [cutAt]
    have hcutK : cutAt n K K = n := Nat.mul_div_cancel_left n hK0'
    have hVB := hV lam hlam h n K (cutAt n K) hcut0 hcutK
      (fun i hi => (SplitPiece_cut hK0' hNK hi).1) E
      (fun i hi => by
        obtain ⟨-, -, -, hQm1, -, -, hEl, -⟩ := hstep i hi
        have h1 : (0 : ℝ) < E i := lt_of_lt_of_le (mul_pos (mul_pos hC30 (by linarith)) hL0) hEl
        have h2 : (0 : ℤ) < E i := by exact_mod_cast h1
        omega)
      W Di t ht1 (fun _ => 0) (Z : ℝ) (fun _ => 0) 0 q' M (by positivity) hMpos.le
      (fun i hi => by
        obtain ⟨hm1, -, hmK, hQm1, -, -, hEl, -⟩ := hstep i hi
        change Cs * ((n + 1) * Real.sqrt (30 * t * E i) + n * t) ≤ ((m i : ℕ) + 1) * E i
        have hEA : AL ≤ (E i : ℝ) := by
          have h1 : S.Q j (m i) ≤ C3 * S.Q j (m i) * L := by
            have h2 : 1 ≤ C3 * L := one_le_mul_of_one_le_of_one_le hC31 hL1
            have h4 := le_mul_of_one_le_right (show 0 ≤ S.Q j (m i) by linarith) h2
            have h5 : S.Q j (m i) * (C3 * L) = C3 * S.Q j (m i) * L := by ring
            linarith
          exact hALle.trans ((hQmono _ hm1).trans (h1.trans hEl))
        exact SplitPiece_window hCs ht1 (hE0 i hi) (by exact_mod_cast hmK) hNR (hAL ▸ hEA))
      (fun i hi => by
        have h1 := hED i hi
        have h2 : (W : ℝ) + 30 * ((n : ℝ) + 1) * E i ≤ D := by linarith
        have h3 : (((W : ℤ) + 30 * ((n : ℤ) + 1) * E i : ℤ) : ℝ) ≤ D := by
          push_cast
          exact h2
        have h4 : (W : ℤ) + 30 * ((n : ℤ) + 1) * E i ≤ ⌊D⌋ := Int.le_floor.2 h3
        have h5 : (Di : ℤ) = ⌊D⌋ := by
          rw [hDi]
          exact Int.natCast_floor_eq_floor hD0.le
        omega)
      hgood hZ4
    have hVY := hselvar h n W _ hVB
    -- the average and the value at zero
    set F0 : LineEnv → ℝ := fun σ => sel (respS h σ 0 n 0 0) with hF0
    set Y : LineEnv → ℝ := fun σ => sel (avgS h σ n W) with hY
    have hselm : ∀ a c : ℤ, Measurable fun σ => sel (respS h σ 0 n a c) := fun a c =>
      hselc.measurable.comp (hrm a c)
    have hF0m' : Measurable F0 := hselm 0 0
    have hYm : Measurable Y := by
      have h1 : Y = fun σ => (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1),
          sel (respS h σ 0 n a c)) / (W + 1) ^ 2 := funext fun σ => hselavg h σ n W
      rw [h1]
      exact (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun c _ =>
        hselm _ _).div_const _
    have hWDi : W ≤ Di := Nat.floor_le_floor (mul_le_of_le_one_left hD0.le (by linarith))
    have hbox : ∀ σ, ∀ a ∈ Finset.range (W + 1), ∀ c ∈ Finset.range (W + 1),
        |sel (respS h σ 0 n a c)| ≤ Zs σ := by
      intro σ a ha c hc
      rw [Finset.mem_range] at ha hc
      exact (hselb _).trans (hle σ a c (by omega) (by omega) (by omega) (by omega))
    have hF0Z : ∀ σ, |F0 σ| ≤ Zs σ := fun σ =>
      (hselb _).trans (hle σ 0 0 (by omega) (by omega) (by omega) (by omega))
    have havg : ∀ (σ : LineEnv) (r B : ℝ),
        (∀ a ∈ Finset.range (W + 1), ∀ c ∈ Finset.range (W + 1),
          |sel (respS h σ 0 n a c) - r| ≤ B) → |Y σ - r| ≤ B := by
      intro σ r B hb
      have hW0 : (0 : ℝ) < ((W : ℝ) + 1) ^ 2 := by positivity
      have h1 : Y σ - r = (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1),
          (sel (respS h σ 0 n a c) - r)) / ((W : ℝ) + 1) ^ 2 := by
        have h2 : Y σ = (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1),
            sel (respS h σ 0 n a c)) / ((W : ℝ) + 1) ^ 2 := hselavg h σ n W
        rw [h2]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
      rw [h1, abs_div, abs_of_pos hW0, div_le_iff₀ hW0]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun a ha => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun c hc => hb a ha c hc)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hYZ : ∀ σ, |Y σ| ≤ Zs σ := by
      intro σ
      have h1 := havg σ 0 (Zs σ) (fun a ha c hc => by rw [sub_zero]; exact hbox σ a ha c hc)
      rwa [sub_zero] at h1
    obtain ⟨hZi, hZle⟩ := SplitPiece_int4 (μ := lawLeft lam) hZsm (show 0 ≤ M ^ 4 by positivity) hZ4
    have hZ2 : MemLp Zs 2 (lawLeft lam) := SplitPiece_memLp2 hZsm hZi
    have hF2 : MemLp F0 2 (lawLeft lam) := hZ2.mono hF0m'.aestronglyMeasurable
      (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (hZs0 σ)]
        exact hF0Z σ)
    have hY2 : MemLp Y 2 (lawLeft lam) := hZ2.mono hYm.aestronglyMeasurable
      (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (hZs0 σ)]
        exact hYZ σ)
    -- the bad set of the oscillation
    set Bad : Set LineEnv := {σ | ∃ a ∈ Finset.range (W + 1), ∃ c ∈ Finset.range (W + 1),
      ε * Q < bigger (respS h σ 0 n a c - respS h σ 0 n 0 0)} with hBad
    have hBm : MeasurableSet Bad := by
      have hrw : Bad = ⋃ a ∈ Finset.range (W + 1), ⋃ c ∈ Finset.range (W + 1),
          {σ | ε * Q < bigger (respS h σ 0 n a c - respS h σ 0 n 0 0)} := by
        ext σ
        simp [hBad]
      rw [hrw]
      refine Finset.measurableSet_biUnion _ fun a _ => Finset.measurableSet_biUnion _ fun c _ => ?_
      have h1 := (hrm (a : ℤ) (c : ℤ)).sub (hrm 0 0)
      exact measurableSet_lt measurable_const ((h1.fst.norm).max (h1.snd.norm))
    have hBP : (lawLeft lam).real Bad ≤ ε := by
      have h1 := hO n (S.Q j) (hSU n) hQoj n hNm hn1 le_rfl 0
      have h2 : Bad ⊆ {ω | ∃ a c a' c' : ℤ,
          |(a : ℝ) - 0 * bigD (S.Q j) n| ≤ δ0 * bigD (S.Q j) n ∧
          |(c : ℝ) - 0 * bigD (S.Q j) n| ≤ δ0 * bigD (S.Q j) n ∧
          |(a' : ℝ) - 0 * bigD (S.Q j) n| ≤ δ0 * bigD (S.Q j) n ∧
          |(c' : ℝ) - 0 * bigD (S.Q j) n| ≤ δ0 * bigD (S.Q j) n ∧
          ε * S.Q j n < bigger (resp lam 0 ω 0 n a c - resp lam 0 ω 0 n a' c')} := by
        rintro σ ⟨a, ha, c, hc, hlt⟩
        rw [Finset.mem_range] at ha hc
        have hDb : bigD (S.Q j) n = D := rfl
        have hδD : δ * D ≤ δ0 * D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le
        have hsmall : ∀ k : ℕ, k < W + 1 → |((k : ℤ) : ℝ) - 0 * D| ≤ δ0 * D := by
          intro k hk
          have h3 : (k : ℝ) ≤ W := by exact_mod_cast Nat.lt_succ_iff.1 hk
          rw [zero_mul, sub_zero, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          exact h3.trans (hWδ.trans hδD)
        have hz : |((0 : ℤ) : ℝ) - 0 * D| ≤ δ0 * D := by
          rw [Int.cast_zero, zero_mul, sub_zero, abs_zero]
          exact mul_nonneg hδ0.le hD0.le
        rw [hresp, hresp] at hlt
        rw [hDb]
        exact ⟨a, c, 0, 0, hsmall a ha, hsmall c hc, hz, hz, hlt⟩
      have h4 := (measure_mono h2).trans h1
      exact ENNReal.toReal_le_of_le_ofReal hε.le h4
    -- the distance of the average from the value at zero
    have hoff : ∀ σ, σ ∉ Bad → |Y σ - F0 σ| ≤ ε * Q := by
      intro σ hσ
      refine havg σ (F0 σ) _ fun a ha c hc => ?_
      have h2 : bigger (respS h σ 0 n a c - respS h σ 0 n 0 0) ≤ ε * Q :=
        not_lt.1 fun hlt => hσ ⟨a, ha, c, hc, hlt⟩
      have h3 := (hselb _).trans h2
      rwa [hselsub] at h3
    have hdist : ∫ σ, (Y σ - F0 σ) ^ 2 ∂lawLeft lam
        ≤ Q ^ 2 * (ε ^ 2 + 4 * M0 ^ 2 * Real.sqrt ε) :=
      SplitPiece_dist (lawLeft lam) Y F0 Zs Bad hBm hε hMpos hM hZs0 hYZ hF0Z hZi hZle hY2 hF2
        hoff hBP
    -- the lower bound for the variance of the average
    have hlow' : c₀ / 8 * Q ^ 2
        ≤ ∫ σ, (Y σ - ∫ τ, Y τ ∂lawLeft lam) ^ 2 ∂lawLeft lam := by
      have h1 := SplitPiece_varcompare (μ := lawLeft lam) hF2 hY2
      have h2 : F0 = fun ω => sel (resp lam 0 ω 0 n 0 0) := by
        funext ω
        exact congrArg sel (hresp ω 0 n 0 0)
      have h3 : c₀ / 2 * Q ^ 2 ≤ variance F0 (lawLeft lam) := by
        rw [h2]
        exact hVj
      have h4 := mul_le_mul_of_nonneg_left hεs (sq_nonneg Q)
      have h5 : Q ^ 2 * (c₀ / 8) = c₀ / 8 * Q ^ 2 := by ring
      have h6 : c₀ / 2 * Q ^ 2 = 4 * (c₀ / 8 * Q ^ 2) := by ring
      linarith
    -- the sum of the terms
    have hterm : ∀ i ∈ Finset.range K, 4000 * ((E i : ℝ) ^ 2
        + ((n + 1) * E i / (W + 1)) ^ 2 * M ^ 2 + Real.sqrt (q' + Real.exp (-t)) * M ^ 2)
        ≤ (A1 * L ^ 2 * ρ ^ 2 + A2 / x ^ 10) * Q ^ 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨-, -, -, hQm1, -, hQmρ, -, hEu⟩ := hstep i hi
      have h1 : (E i : ℝ) ≤ 2 * (C3 + 1) * ρ * L * Q := by
        refine hEu.trans ?_
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hQmρ (show 0 ≤ C3 + 1 by linarith)) hL0.le
        refine this.trans_eq (by ring)
      have h2 : ((n : ℝ) + 1) * E i / (W + 1) ≤ 2 * (C3 + 1) * ρ * L / δ := by
        rw [div_le_div_iff₀ (by positivity) hδp]
        have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((n : ℝ) + 1) * δ by positivity)
        have h4 := mul_le_mul_of_nonneg_left hW1 (show 0 ≤ 2 * (C3 + 1) * ρ * L by positivity)
        have h5 : 2 * (C3 + 1) * ρ * L * (δ * D)
            = ((n : ℝ) + 1) * δ * (2 * (C3 + 1) * ρ * L * Q) := by rw [hD]; ring
        linarith
      have h6 : Real.sqrt (q' + Real.exp (-t)) ≤ 3 / x ^ 10 := by
        have h7 : Real.exp (-t) = (1 / x ^ 10) ^ 2 := by
          have h8 : Real.exp t = x ^ 20 := by
            rw [ht, hL]
            have := Real.exp_nat_mul (Real.log x) 20
            rw [Real.exp_log hx0] at this
            exact_mod_cast this
          rw [Real.exp_neg, h8, div_pow, one_pow, ← pow_mul, one_div]
        rw [Real.sqrt_le_left (by positivity), hq', h7]
        have h9 : (3 / x ^ 10) ^ 2 = 9 * (1 / x ^ 10) ^ 2 := by ring
        rw [h9]
        have := sq_nonneg (1 / x ^ 10)
        linarith
      have a1 : (E i : ℝ) ^ 2 ≤ (2 * (C3 + 1) * ρ * L * Q) ^ 2 :=
        pow_le_pow_left₀ (hE0 i hi) h1 2
      have a2 : (((n : ℝ) + 1) * E i / (W + 1)) ^ 2 * M ^ 2
          ≤ (2 * (C3 + 1) * ρ * L / δ) ^ 2 * M ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (div_nonneg (mul_nonneg (by positivity) (hE0 i hi)) (by positivity)) h2 2) (sq_nonneg M)
      have a3 : Real.sqrt (q' + Real.exp (-t)) * M ^ 2 ≤ 3 / x ^ 10 * M ^ 2 :=
        mul_le_mul_of_nonneg_right h6 (sq_nonneg M)
      have a4 : 4000 * ((2 * (C3 + 1) * ρ * L * Q) ^ 2
            + (2 * (C3 + 1) * ρ * L / δ) ^ 2 * M ^ 2 + 3 / x ^ 10 * M ^ 2)
          = (A1 * L ^ 2 * ρ ^ 2 + A2 / x ^ 10) * Q ^ 2 := by
        rw [hA1, hA2, hM]
        ring
      rw [← a4]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add a1 a2) a3) (by norm_num)
    have hsum := hVY.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have h1 := hlow'.trans hsum
    have h2 : (K : ℝ) * ((A1 * L ^ 2 * ρ ^ 2 + A2 / x ^ 10) * Q ^ 2)
        = (A1 * K * L ^ 2 * ρ ^ 2 + A2 * (K / x ^ 10)) * Q ^ 2 := by ring
    have h3 : A2 * (K / x ^ 10) ≤ A2 / x ^ 9 := by
      have h4 : (K : ℝ) / x ^ 10 ≤ 1 / x ^ 9 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          show x ^ 10 = x * x ^ 9 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 := mul_le_mul_of_nonneg_left h4 hA20.le
      rwa [mul_one_div] at h5
    rw [h2] at h1
    have h6 := le_of_mul_le_mul_right h1 (pow_pos hQ0 2)
    linarith
  obtain ⟨j, hj⟩ := hfinal.exists
  have h1 : A2 / x ^ 9 ≤ c₀ / 16 := by
    have h2 : x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 1 ≤ 9 by norm_num)
      rwa [pow_one] at this
    rw [div_le_iff₀ (by positivity)]
    have h3 : 16 * A2 ≤ (K : ℝ) * c₀ := by rwa [div_le_iff₀ hc₀] at hKA
    have h4 : (K : ℝ) * c₀ ≤ x ^ 9 * c₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hc₀.le
    have h5 : c₀ / 16 * x ^ 9 = x ^ 9 * c₀ / 16 := by ring
    linarith
  have h2 : c₀ / (16 * A1) ≤ (Real.sqrt K * L * ρ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hKR.le, div_le_iff₀ (by positivity)]
    have h3 : (K : ℝ) * L ^ 2 * ρ ^ 2 * (16 * A1) = 16 * (A1 * K * L ^ 2 * ρ ^ 2) := by ring
    linarith
  have h3 : c1 ≤ Real.sqrt K * L * ρ := by
    rw [hc1, Real.sqrt_le_left (by positivity)]
    exact h2
  have h4 : min c1 c2 * q l ≤ Real.sqrt K * L * ρ * q l :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans h3) hql.le
  refine h4.trans_eq ?_
  rw [hρ]
  field_simp

theorem SplitPiece_holds (𝓜 : Set Model) : SplitPiece 𝓜 := by
  intro hNew hUp hGAE hMI hRS hVar hBox _ hOsc hShift _ lam εr S hS φ hφ Ω _ P _ F G R hfam dz
    hdz c₀ hc₀
  obtain ⟨j₀, hunit, hSH⟩ := hNew lam εr S hS φ hφ Ω P F G R hfam dz hdz
  have hfam' := hUp lam εr S hS φ hφ Ω P F G R hfam dz hdz (fun j => j + j₀)
    (fun _ _ h => Nat.add_lt_add_right h j₀) hunit hSH
  obtain ⟨c1, hc1, h1⟩ := SplitPiece_main 𝓜 hGAE hMI hRS hVar hBox hOsc hShift lam 1 (qOf dz) _ P
    F G R hSH hfam' Prod.fst continuous_fst (fun p => le_max_left _ _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun h n W X hX => le_trans (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) hX)
    c₀ hc₀
  obtain ⟨c2, hc2, h2⟩ := SplitPiece_main 𝓜 hGAE hMI hRS hVar hBox hOsc hShift lam 1 (qOf dz) _ P
    F G R hSH hfam' Prod.snd continuous_snd (fun p => le_max_right _ _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun h n W X hX => le_trans (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) hX)
    c₀ hc₀
  refine ⟨min c1 c2, lt_min hc1 hc2, fun l hl hvar K hK => ?_⟩
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : 0 ≤ Real.sqrt K * Real.log (2 + K) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  have hq0 : 0 ≤ qOf dz l := by
    unfold qOf
    refine Real.sSup_nonneg ?_
    rintro y ⟨r, hr, rfl⟩
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have hr' : (0 : ℝ) < r := hr
    exact mul_nonneg (le_min (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)) (hdz.nonneg r hr')
  have hm : ∀ c' : ℝ, min c1 c2 ≤ c' →
      min c1 c2 * qOf dz l / (Real.sqrt K * Real.log (2 + K))
        ≤ c' * qOf dz l / (Real.sqrt K * Real.log (2 + K)) := fun c' h =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hq0) hden
  rcases hvar with hv | hv
  · exact (hm c1 (min_le_left _ _)).trans (h1 l hl hv K hK)
  · exact (hm c2 (min_le_right _ _)).trans (h2 l hl hv K hK)

end ArwHyper.Lengths
