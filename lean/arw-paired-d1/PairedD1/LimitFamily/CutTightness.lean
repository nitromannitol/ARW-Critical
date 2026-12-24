/-
The cut input and the cut flux are tight, for portions of comparable lengths.

The left response of the first portion is antitone in the input at the cut and equals the left
response of the whole interval at the cut input. The box bound for the first portion and for the
whole interval shows that the order is reversed at two extreme integers, so the cut input lies
between them. The flux is then bounded by the box bound for the first portion.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A response is an integer. -/
private lemma respI_snd (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    ((respI lam θ ω u m a c).2 : ℝ) = (resp lam θ ω u m a c).2 := by
  unfold respI resp
  split_ifs <;> exact congrArg _ (Int.floor_intCast _)

/-- The length unit and the input unit of a portion of comparable length. -/
private lemma scale_compare {lam : Model} {b B τ : ℝ} {Q : ℕ → ℝ} {n k m : ℕ}
    (hb : 0 < b) (hbB : b ≤ B) (hS : ScalesUpTo lam b B Q n) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hk : 0 < k) (hkm : k < m) (hmn : m ≤ n) (hτk : τ * m ≤ k) :
    Q k ≤ Q m ∧ Q 1 ≤ Q m ∧ τ ^ (1 + B) * bigD Q m ≤ bigD Q k ∧
      τ * ((m : ℝ) + 1) ≤ (k : ℝ) + 1 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hQm : 0 < Q m := hS.pos m (by omega) hmn
  have hB0 : 0 ≤ B := hb.le.trans hbB
  have hle : ∀ j : ℕ, 1 ≤ j → j ≤ m → Q j ≤ Q m := by
    intro j hj hjm
    have h1 := (hS.ratio j m hj hjm hmn).2
    have h2 : ((j : ℝ) / m) ^ b ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hm).2 (by exact_mod_cast hjm)) hb.le
    exact (div_le_one hQm).1 (h1.trans h2)
  have hlen : τ * ((m : ℝ) + 1) ≤ (k : ℝ) + 1 := by linarith
  refine ⟨hle k (by omega) hkm.le, hle 1 le_rfl (by omega), ?_, hlen⟩
  have h1 : τ ^ B * Q m ≤ Q k := by
    have h2 := (hS.ratio k m (by omega) hkm.le hmn).1
    have h3 : τ ^ B ≤ ((k : ℝ) / m) ^ B :=
      Real.rpow_le_rpow hτ.le ((le_div_iff₀ hm).2 hτk) hB0
    exact (le_div_iff₀ hQm).1 (h3.trans h2)
  have h4 : τ ^ (1 + B) = τ * τ ^ B := by rw [Real.rpow_add hτ, Real.rpow_one]
  unfold bigD
  calc τ ^ (1 + B) * (((m : ℝ) + 1) * Q m)
      = (τ * ((m : ℝ) + 1)) * (τ ^ B * Q m) := by rw [h4]; ring
    _ ≤ ((k : ℝ) + 1) * Q k :=
        mul_le_mul hlen h1 (mul_nonneg (Real.rpow_nonneg hτ.le _) hQm.le) (by positivity)

theorem L2c_holds (𝓜 : Set Model) : L2c 𝓜 := by
  intro hBox hSolve hShift hCut lam b B τ A hC hτ hA ε hε
  obtain ⟨hl, hb, hbB, hB1⟩ := hC
  obtain ⟨C, hC0, hbox⟩ := hBox lam b B hl hb hbB hB1
  set σ : ℝ := min τ 1 with hσdef
  have hσ : 0 < σ := lt_min hτ one_pos
  have hσ1 : σ ≤ 1 := min_le_right _ _
  set ρ : ℝ := σ ^ (1 + B) with hρdef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hσ _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hσ.le hσ1 (by linarith)
  set t : ℝ := max 1 (Real.log (2 / ε)) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  set R : ℝ := 3 * A + (3 + A) / 2 + 2 * C * t + 2 * C * (Real.log (4 * C) - 1)
    - 2 * C * ((1 + B) * Real.log σ) with hR
  set K' : ℝ := 2 * |R| + 1 with hK'
  have hK0 : 0 ≤ K' := by positivity
  set H : ℝ := (K' + 1 + A) / ρ with hHdef
  have hHρ : H * ρ = K' + 1 + A := div_mul_cancel₀ _ hρ.ne'
  have hH : 1 ≤ H := (le_div_iff₀ hρ).2 (by linarith)
  set M : ℝ := C * (t + Real.log (2 + H)) with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
    exact mul_nonneg hC0.le (by linarith)
  have hKM : 3 * A + 2 * M < K' := by
    have h1 : Real.log (2 + H) ≤ Real.log (K' + 3 + A) - (1 + B) * Real.log σ := by
      have h2 : 2 + H ≤ (K' + 3 + A) / ρ := by
        rw [le_div_iff₀ hρ, add_mul, hHρ]
        linarith
      refine (Real.log_le_log (by linarith) h2).trans_eq ?_
      rw [Real.log_div (by positivity) hρ.ne', hρdef, Real.log_rpow hσ]
    have h3 : Real.log (K' + 3 + A) ≤ (K' + 3 + A) / (4 * C) - 1 + Real.log (4 * C) := by
      have h := Real.log_le_sub_one_of_pos (x := (K' + 3 + A) / (4 * C)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      linarith
    have h4 : C * ((K' + 3 + A) / (4 * C)) = (K' + 3 + A) / 4 := by
      field_simp
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (sub_le_sub_right h3 _)) hC0.le
    have h6 := le_abs_self R
    rw [mul_sub, mul_add, mul_sub, h4] at h5
    have h7 : M = C * t + C * Real.log (2 + H) := by rw [hMdef]; ring
    linarith
  obtain ⟨Q0, hQ0⟩ := hbox H hH
  refine ⟨max (K' + 1) ((K' + 1 + A) / σ + M), max Q0 1, 1, ?_⟩
  intro n Q hS hQ1 θ u k m _ _ hk hkm hmn hτk _ a c ha hc
  have hστk : σ * m ≤ k :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg m)).trans hτk
  obtain ⟨hQk, hQm1, hDk, hlen⟩ := scale_compare hb hbB hS hσ hσ1 hk hkm hmn hστk
  rw [← hρdef] at hDk
  have hQm : 1 ≤ Q m := ((le_max_right _ _).trans hQ1).trans hQm1
  have hQm0 : 0 ≤ Q m := zero_le_one.trans hQm
  set D : ℝ := bigD Q m with hD
  have hDm : D = ((m : ℝ) + 1) * Q m := rfl
  have hD1 : 1 ≤ D :=
    hQm.trans (le_mul_of_one_le_left hQm0 (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith))
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  set θ' : ℝ := θ + u * lam.rho with hθ'
  -- the two box events
  set E : ℕ → Set LineEnv := fun j => {ω | ∃ a' c' : ℤ, |(a' : ℝ) - 0| ≤ H * t * ((j + 1) * Q j) ∧
    |(c' : ℝ) - 0| ≤ H * t * ((j + 1) * Q j) ∧ M * Q j < resAt lam θ' ω 0 j a' c'} with hE
  have hEμ : ∀ j : ℕ, 1 ≤ j → j ≤ n → lawLeft lam (trans u ⁻¹' E j) ≤ ENNReal.ofReal (ε / 2) := by
    intro j hj hjn
    have hSj : ScalesUpTo lam b B Q j :=
      ⟨fun i hi hij => hS.pos i hi (hij.trans hjn),
        fun i i' hi hii hij => hS.ratio i i' hi hii (hij.trans hjn),
        fun i hi hij => hS.moment i hi (hij.trans hjn)⟩
    have h0 : |(0 : ℝ)| ≤ H * t * ((j + 1) * Q j) := by
      rw [abs_zero]
      have := (hS.pos j hj hjn).le
      positivity
    have h1 := hQ0 j Q hj hSj ((le_max_left _ _).trans hQ1) θ' t 0 0 ht h0 h0
    have hmp := (hShift lam hl).2.1 u
    have h2 : lawLeft lam (trans u ⁻¹' E j) ≤ lawLeft lam (E j) := by
      refine (Measure.le_map_apply hmp.measurable.aemeasurable _).trans_eq ?_
      rw [hmp.map_eq]
    refine h2.trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    have h3 : Real.log (2 / ε) ≤ t := le_max_right _ _
    refine (Real.exp_le_exp.2 (neg_le_neg h3)).trans_eq ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hae : ∀ᵐ ω ∂lawLeft lam,
      (ω ∈ {ω | max (K' + 1) ((K' + 1 + A) / σ + M) * D <
          |((cutInt lam θ ω u k m a c).1 : ℝ)| ∨
        max (K' + 1) ((K' + 1 + A) / σ + M) * Q m < |((cutInt lam θ ω u k m a c).2 : ℝ)|} →
        ω ∈ trans u ⁻¹' E m ∪ trans u ⁻¹' E k) := by
    filter_upwards [hSolve lam hl, hCut lam hl] with ω hsol hcut
    intro hbad
    by_contra hgood
    rw [Set.mem_union, not_or] at hgood
    obtain ⟨hgm, hgk⟩ := hgood
    -- outside the box events the residuals are small
    have hres : ∀ j : ℕ, trans u ω ∉ E j → ∀ a' c' : ℤ, |(a' : ℝ)| ≤ H * t * bigD Q j →
        |(c' : ℝ)| ≤ H * t * bigD Q j →
        |(resp lam θ ω u j a' c').1 - ((a' : ℝ) - c') / (j + 1)| ≤ M * Q j ∧
        |(resp lam θ ω u j a' c').2 - ((c' : ℝ) - a') / (j + 1)| ≤ M * Q j := by
      intro j hj a' c' ha' hc'
      have h1 : resAt lam θ' (trans u ω) 0 j a' c' ≤ M * Q j :=
        not_lt.1 fun h => hj ⟨a', c', by rwa [sub_zero], by rwa [sub_zero], h⟩
      unfold resAt bigger at h1
      rw [← (hShift lam hl).2.2 θ ω u j a' c'] at h1
      exact max_le_iff.1 h1
    have hHt : H ≤ H * t := le_mul_of_one_le_right (by linarith) ht
    have hboxm : ∀ x : ℝ, |x| ≤ A * D → |x| ≤ H * t * bigD Q m := by
      intro x hx
      refine hx.trans (mul_le_mul_of_nonneg_right ?_ hD0)
      have h1 : H * ρ ≤ H := mul_le_of_le_one_right (by linarith) hρ1
      linarith
    have hboxk : ∀ x : ℝ, |x| ≤ (K' + 1 + A) * D → |x| ≤ H * t * bigD Q k := by
      intro x hx
      have h1 : (K' + 1 + A) * D ≤ H * bigD Q k := by
        rw [← hHρ, mul_assoc]
        exact mul_le_mul_of_nonneg_left hDk (by linarith)
      exact (hx.trans h1).trans (mul_le_mul_of_nonneg_right hHt
        ((mul_nonneg (Real.rpow_nonneg hσ.le _) hD0).trans (hρdef ▸ hDk)))
    have haK : |(a : ℝ)| ≤ (K' + 1 + A) * D :=
      ha.trans (mul_le_mul_of_nonneg_right (by linarith) hD0)
    set v : ℤ := ⌈K' * D⌉ with hv
    have hv1 : K' * D ≤ v := Int.le_ceil _
    have hv2 : (v : ℝ) ≤ K' * D + 1 := (Int.ceil_lt_add_one _).le
    have hv0 : (0 : ℝ) ≤ v := (mul_nonneg hK0 hD0).trans hv1
    have hvbox : ∀ w : ℤ, |(w : ℝ)| ≤ v → |(w : ℝ)| ≤ (K' + 1 + A) * D := by
      intro w hw
      have h1 : 0 ≤ A * D := mul_nonneg hA hD0
      linarith
    obtain ⟨hF, hG⟩ := hres m hgm a c (hboxm _ ha) (hboxm _ hc)
    set s : ℤ := (cutInt lam θ ω u k m a c).1 with hs
    obtain ⟨-, hflux, -, hresp⟩ := hcut θ u k m hk hkm a c
    have hFs : (resp lam θ ω u m a c).1 = (resp lam θ ω u k a s).1 := (Prod.ext_iff.1 hresp).1
    have hanti : Antitone fun w : ℤ => (resp lam θ ω u k a w).1 := (hsol θ u k).2.1 a
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
      linarith
    have hac : |((a : ℝ) - c) / (m + 1)| ≤ 2 * A * Q m := by
      rw [abs_div, abs_of_pos hm1, div_le_iff₀ hm1]
      have h1 := abs_sub (a : ℝ) c
      have h2 : A * D + A * D = 2 * A * Q m * ((m : ℝ) + 1) := by rw [hDm]; ring
      linarith
    have hMk : M * Q k ≤ M * Q m := mul_le_mul_of_nonneg_left hQk hM0
    have hgap : (3 * A + 2 * M) * Q m < K' * Q m :=
      mul_lt_mul_of_pos_right hKM (zero_lt_one.trans_le hQm)
    have hbig : (K' - A) * Q m ≤ (K' - A) * D / (k + 1) := by
      rw [le_div_iff₀ hk1, hDm]
      have h1 : 0 ≤ (K' - A) * Q m := mul_nonneg (by linarith) hQm0
      refine (mul_le_mul_of_nonneg_left hkm' h1).trans_eq ?_
      ring
    -- the two extreme tests
    have hup : s ≤ v := by
      by_contra hlt
      have h1 := hanti (show v ≤ s by omega)
      obtain ⟨h2, -⟩ := hres k hgk a v (hboxk _ haK)
        (hboxk _ (hvbox v (abs_of_nonneg hv0).le))
      have h3 : ((a : ℝ) - v) / (k + 1) ≤ -((K' - A) * D / (k + 1)) := by
        rw [← neg_div]
        refine div_le_div_of_nonneg_right ?_ hk1.le
        have h4 := (abs_le.1 ha).2
        linarith
      have h5 := (abs_le.1 h2).2
      have h6 := (abs_le.1 hF).1
      have h7 := (abs_le.1 hac).1
      dsimp only at h1
      linarith
    have hlow : -v ≤ s := by
      by_contra hlt
      have h1 := hanti (show s ≤ -v by omega)
      obtain ⟨h2, -⟩ := hres k hgk a (-v) (hboxk _ haK)
        (hboxk _ (hvbox (-v) (by rw [Int.cast_neg, abs_neg, abs_of_nonneg hv0])))
      have h3 : (K' - A) * D / (k + 1) ≤ ((a : ℝ) - ((-v : ℤ) : ℝ)) / (k + 1) := by
        refine div_le_div_of_nonneg_right ?_ hk1.le
        have h4 := (abs_le.1 ha).1
        push_cast
        linarith
      have h5 := (abs_le.1 h2).1
      have h6 := (abs_le.1 hF).2
      have h7 := (abs_le.1 hac).2
      dsimp only at h1
      linarith
    have hsv : |(s : ℝ)| ≤ v := by
      rw [abs_le]
      exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩
    have hsD : |(s : ℝ)| ≤ (K' + 1) * D := by linarith
    -- the flux
    have hflux' : |((cutInt lam θ ω u k m a c).2 : ℝ)| ≤ ((K' + 1 + A) / σ + M) * Q m := by
      obtain ⟨-, h2⟩ := hres k hgk a s (hboxk _ haK) (hboxk _ (hvbox s hsv))
      have hflux2 : (respI lam θ ω u k a s).2 = (cutInt lam θ ω u k m a c).2 := hflux
      rw [← respI_snd, hflux2] at h2
      have h3 : |((s : ℝ) - a) / (k + 1)| ≤ (K' + 1 + A) / σ * Q m := by
        rw [abs_div, abs_of_pos hk1, div_le_iff₀ hk1]
        have h4 := abs_sub (s : ℝ) a
        have h5 : (K' + 1 + A) * D ≤ (K' + 1 + A) / σ * Q m * ((k : ℝ) + 1) := by
          have h6 : (K' + 1 + A) / σ * Q m * (σ * ((m : ℝ) + 1)) = (K' + 1 + A) * D := by
            rw [hDm]
            field_simp
          rw [← h6]
          exact mul_le_mul_of_nonneg_left hlen (mul_nonneg (by positivity) hQm0)
        linarith
      have h7 := abs_sub_abs_le_abs_sub ((cutInt lam θ ω u k m a c).2 : ℝ)
        (((s : ℝ) - a) / (k + 1))
      linarith
    rcases hbad with hbad | hbad
    · exact absurd hbad (not_lt.2 (hsD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0)))
    · exact absurd hbad
        (not_lt.2 (hflux'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQm0)))
  calc lawLeft lam {ω | max (K' + 1) ((K' + 1 + A) / σ + M) * D <
          |((cutInt lam θ ω u k m a c).1 : ℝ)| ∨
        max (K' + 1) ((K' + 1 + A) / σ + M) * Q m < |((cutInt lam θ ω u k m a c).2 : ℝ)|}
      ≤ lawLeft lam (trans u ⁻¹' E m ∪ trans u ⁻¹' E k) :=
        measure_mono_ae hae
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        (measure_union_le _ _).trans
          (add_le_add (hEμ m (by omega) hmn) (hEμ k (by omega) (by omega)))
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end ArwHyper
