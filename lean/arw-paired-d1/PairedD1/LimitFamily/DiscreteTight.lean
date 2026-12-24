/-
Lines 922 and 948: each member of the countable family is tight. Values at rational
inputs use the box bound, the largest increases use `critical:eq:up`, and the cuts use their own
tightness statement. A length `y - x` of macroscopic order gives comparable units.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The number of sites of `(x, y]` at level `j`. -/
private noncomputable def L5a2_m (S : Scales) (j : ℕ) (x y : ℚ) : ℕ :=
  (⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋).toNat

private lemma L5a2_sites (S : Scales) (j : ℕ) (x y : ℚ) (h : x < y) :
    (S.n j : ℝ) * ((y : ℝ) - x) - 1 ≤ L5a2_m S j x y ∧
      (L5a2_m S j x y : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := by
  have hmono : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg _))
  have hm : (L5a2_m S j x y : ℤ) = ⌊(S.n j : ℚ) * y⌋ - ⌊(S.n j : ℚ) * x⌋ :=
    Int.toNat_of_nonneg (by omega)
  have hm' : (L5a2_m S j x y : ℝ)
      = (⌊(S.n j : ℚ) * y⌋ : ℝ) - (⌊(S.n j : ℚ) * x⌋ : ℝ) := by exact_mod_cast hm
  have key : ∀ z : ℚ, (S.n j : ℝ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℝ) ∧
      (⌊(S.n j : ℚ) * z⌋ : ℝ) ≤ (S.n j : ℝ) * z := by
    intro z
    have h1 : (S.n j : ℚ) * z - 1 ≤ (⌊(S.n j : ℚ) * z⌋ : ℚ) := (Int.sub_one_lt_floor _).le
    have h2 : (⌊(S.n j : ℚ) * z⌋ : ℚ) ≤ (S.n j : ℚ) * z := Int.floor_le _
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨hx1, hx2⟩ := key x
  obtain ⟨hy1, hy2⟩ := key y
  constructor <;> rw [hm'] <;> linarith

/-- A macroscopic interval: enough sites, and units comparable with those of the level. -/
private lemma L5a2_len (𝓜 : Set Model) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S)
    (x y : ℚ) (hxy : x < y) :
    ∃ c₂ α β : ℝ, 0 < c₂ ∧ 0 < α ∧ 0 < β ∧ ∀ (m₀ : ℕ) (Q₀ : ℝ), ∀ᶠ j in atTop,
      m₀ ≤ L5a2_m S j x y ∧ 1 ≤ L5a2_m S j x y ∧ Q₀ ≤ S.Q j 1 ∧ 0 < S.unit j ∧
      1 ≤ bigD (S.Q j) (L5a2_m S j x y) ∧ S.Q j (L5a2_m S j x y) ≤ c₂ * S.unit j ∧
      S.inUnit j ≤ α * bigD (S.Q j) (L5a2_m S j x y) ∧
      bigD (S.Q j) (L5a2_m S j x y) ≤ β * S.inUnit j := by
  have hl : (0 : ℝ) < (y : ℝ) - x := sub_pos.2 (by exact_mod_cast hxy)
  set l : ℝ := (y : ℝ) - x with hldef
  have hB : 0 ≤ B := hS.b_pos.le.trans hS.b_le
  set c₁ : ℝ := (min (l / 2) 1) ^ B with hc₁def
  set c₂ : ℝ := (max (2 * l) 1) ^ B with hc₂def
  have hmin : 0 < min (l / 2) 1 := lt_min (by linarith) one_pos
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos hmin _
  have hc₁1 : c₁ ≤ 1 := Real.rpow_le_one hmin.le (min_le_right _ _) hB
  have hc₂1 : 1 ≤ c₂ := Real.one_le_rpow (le_max_right _ _) hB
  have hc₂ : 0 < c₂ := one_pos.trans_le hc₂1
  refine ⟨c₂, 2 / (c₁ * l), (2 * l + 1) * c₂, hc₂, div_pos two_pos (mul_pos hc₁ hl),
    mul_pos (by linarith) hc₂, fun m₀ Q₀ => ?_⟩
  have hn : ∀ᶠ j in atTop, ((m₀ : ℝ) + 2) / l ≤ (S.n j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hS.n_top).eventually_ge_atTop _
  filter_upwards [hn, hS.low_top.eventually_ge_atTop (max Q₀ 1)] with j hj hQ
  have hnl : (m₀ : ℝ) + 2 ≤ (S.n j : ℝ) * l := (div_le_iff₀ hl).1 hj
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
  obtain ⟨hlo, hhi⟩ := L5a2_sites S j x y hxy
  rw [← hldef] at hlo hhi
  set m := L5a2_m S j x y with hmdef
  have hmm₀ : m₀ ≤ m := by
    have : (m₀ : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hnpos : (0 : ℝ) < S.n j := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h => ?_
    rw [← h, zero_mul] at hnl
    linarith
  have hn1 : 1 ≤ S.n j := by exact_mod_cast hnpos
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hQm : 0 < S.Q j m := hS.pos j m hm1
  have hQn : 0 < S.unit j := hS.pos j _ hn1
  have hQ1m : S.Q j 1 ≤ S.Q j m := by
    have h := (hS.ratio j 1 m le_rfl hm1).2
    have h1 : (((1 : ℕ) : ℝ) / m) ^ b ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
      rw [div_le_one hmpos]
      exact_mod_cast hm1
    exact (div_le_one hQm).1 (h.trans h1)
  have hQm1 : 1 ≤ S.Q j m := ((le_max_right _ _).trans hQ).trans hQ1m
  have hratio : c₁ * S.unit j ≤ S.Q j m ∧ S.Q j m ≤ c₂ * S.unit j := by
    rcases le_total m (S.n j) with h | h
    · obtain ⟨h1, h2⟩ := hS.ratio j m (S.n j) hm1 h
      change _ ≤ S.Q j m / S.unit j at h1
      change S.Q j m / S.unit j ≤ _ at h2
      have hmn : l / 2 ≤ (m : ℝ) / S.n j := by
        rw [le_div_iff₀ hnpos]; nlinarith
      have hc : c₁ ≤ ((m : ℝ) / S.n j) ^ B :=
        Real.rpow_le_rpow hmin.le ((min_le_left _ _).trans hmn) hB
      have h3 : ((m : ℝ) / S.n j) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hnpos]
        exact_mod_cast h
      refine ⟨(le_div_iff₀ hQn).1 (hc.trans h1), ?_⟩
      exact ((div_le_one hQn).1 (h2.trans h3)).trans (le_mul_of_one_le_left hQn.le hc₂1)
    · obtain ⟨h1, h2⟩ := hS.ratio j (S.n j) m hn1 h
      change _ ≤ S.unit j / S.Q j m at h1
      change S.unit j / S.Q j m ≤ _ at h2
      have h3 : ((S.n j : ℝ) / m) ^ b ≤ 1 := by
        refine Real.rpow_le_one (by positivity) ?_ hS.b_pos.le
        rw [div_le_one hmpos]
        exact_mod_cast h
      have hnQ : S.unit j ≤ S.Q j m := (div_le_one hQm).1 (h2.trans h3)
      refine ⟨(mul_le_of_le_one_left hQn.le hc₁1).trans hnQ, ?_⟩
      have hmn : (m : ℝ) / S.n j ≤ max (2 * l) 1 := by
        refine le_trans ?_ (le_max_left _ _)
        rw [div_le_iff₀ hnpos]; nlinarith
      have hc : ((m : ℝ) / S.n j) ^ B ≤ c₂ := Real.rpow_le_rpow (by positivity) hmn hB
      have hpos : (0 : ℝ) < ((S.n j : ℝ) / m) ^ B := Real.rpow_pos_of_pos (div_pos hnpos hmpos) _
      have hinv : ((m : ℝ) / S.n j) ^ B = (((S.n j : ℝ) / m) ^ B)⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      have h4 : ((S.n j : ℝ) / m) ^ B * S.Q j m ≤ S.unit j := (le_div_iff₀ hQm).1 h1
      have h5 : S.Q j m ≤ (((S.n j : ℝ) / m) ^ B)⁻¹ * S.unit j := by
        rw [le_inv_mul_iff₀ hpos]; exact h4
      rw [← hinv] at h5
      exact h5.trans (mul_le_mul_of_nonneg_right hc hQn.le)
  have hD : bigD (S.Q j) m = ((m : ℝ) + 1) * S.Q j m := rfl
  have hin : S.inUnit j = (S.n j : ℝ) * S.unit j := rfl
  refine ⟨hmm₀, hm1, (le_max_left _ _).trans hQ, hQn, ?_, hratio.2, ?_, ?_⟩
  · rw [hD]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hQm1
  · rw [hD, hin, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc₁ hl)]
    have h1 : (S.n j : ℝ) * l ≤ 2 * ((m : ℝ) + 1) := by linarith
    have h2 := mul_le_mul h1 hratio.1 (mul_nonneg hc₁.le hQn.le) (by positivity)
    nlinarith [h2]
  · rw [hD, hin]
    have h1 : (m : ℝ) + 1 ≤ (2 * l + 1) * S.n j := by
      have : (1 : ℝ) ≤ S.n j := by exact_mod_cast hn1
      nlinarith
    have h2 := mul_le_mul h1 hratio.2 hQm.le (mul_nonneg (by linarith) hnpos.le)
    nlinarith [h2]

/-- An event on the responses of the sites after `u` is at most as likely as the same event on the
sites after `0`, at the phase that goes with the shift. -/
private lemma L5a2_shift (𝓜 : Set Model) (sh : LineShiftStmt 𝓜) (lam : Model) (hl : lam ∈ 𝓜) (θ : ℝ) (u : ℤ) (m : ℕ)
    (P : (ℤ → ℤ → ℝ × ℝ) → Prop) :
    lawLeft lam {ω | P (resp lam θ ω u m)}
      ≤ lawLeft lam {ω | P (resp lam (θ + u * lam.rho) ω 0 m)} := by
  obtain ⟨-, mp, eq⟩ := sh lam hl
  have e : {ω | P (resp lam θ ω u m)}
      = trans u ⁻¹' {ω | P (resp lam (θ + u * lam.rho) ω 0 m)} := by
    ext ω
    have : resp lam θ ω u m = resp lam (θ + u * lam.rho) (trans u ω) 0 m := by
      funext a c
      exact eq θ ω u m a c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, this]
  rw [e]
  exact (Measure.le_map_apply (mp u).measurable.aemeasurable _).trans_eq (by rw [(mp u).map_eq])

/-- An integer input that stands for the rational input `a`. -/
private lemma L5a2_input {i D α : ℝ} (hi : 0 ≤ i) (hiD : i ≤ α * D) (hD : 1 ≤ D) (a : ℝ) :
    |(⌊i * a⌋ : ℝ)| ≤ (α * |a| + 1) * D := by
  have h1 : |(⌊i * a⌋ : ℝ)| ≤ |i * a| + 1 := by
    have := Int.floor_le (i * a)
    have := Int.sub_one_lt_floor (i * a)
    have := le_abs_self (i * a)
    have := neg_abs_le (i * a)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_nonneg hi] at h1
  have h2 := mul_le_mul_of_nonneg_right hiD (abs_nonneg a)
  nlinarith

private lemma L5a2_zero (lam : Model) (ε : ℝ) (f : ℕ → LineEnv → ℝ) (hf : ∀ j ω, f j ω = 0) :
    ∃ K : ℝ, ∀ᶠ j in atTop, lawLeft lam {ω | K < |f j ω|} ≤ ENNReal.ofReal ε := by
  refine ⟨1, Eventually.of_forall fun j => ?_⟩
  have : {ω | (1 : ℝ) < |f j ω|} = ∅ := by
    ext ω
    simp [hf]
  simp [this]

/-- Values at rational inputs. -/
private lemma L5a2_value (𝓜 : Set Model) (box : BoxBound 𝓜) (sh : LineShiftStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ}
    {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) (x y a c : ℚ) (s : Bool) (hxy : x < y) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, ∀ᶠ j in atTop,
      lawLeft lam {ω | K < |pick s (discAt lam (S.θ j) S j x y ⌊S.inUnit j * a⌋
        ⌊S.inUnit j * c⌋ ω)|} ≤ ENNReal.ofReal ε := by
  obtain ⟨c₂, α, β, hc₂, hα, -, hlen⟩ := L5a2_len 𝓜 hS x y hxy
  obtain ⟨C, hC, hbox⟩ := box lam b B hS.lam_mem hS.b_pos hS.b_le hS.B_lt
  set H : ℝ := α * (|(a : ℝ)| + |(c : ℝ)|) + 1 with hHdef
  have hH : 1 ≤ H := by
    have : 0 ≤ α * (|(a : ℝ)| + |(c : ℝ)|) := by positivity
    linarith
  obtain ⟨Q₀, hQ⟩ := hbox H hH
  set t : ℝ := max 1 (Real.log (1 / ε)) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  have hexp : Real.exp (-t) ≤ ε := by
    have h1 : Real.log (1 / ε) ≤ t := le_max_right _ _
    rw [one_div, Real.log_inv] at h1
    calc Real.exp (-t) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.2 (by linarith)
      _ = ε := Real.exp_log hε
  have hlog : 0 ≤ Real.log (2 + H) := Real.log_nonneg (by linarith)
  refine ⟨(2 * H + C * (t + Real.log (2 + H))) * c₂, ?_⟩
  filter_upwards [hlen 1 Q₀] with j hj
  obtain ⟨-, hm1, hQ1, hu, hD, hQm, hin, -⟩ := hj
  set u : ℤ := ⌊(S.n j : ℚ) * x⌋ with hudef
  set m := L5a2_m S j x y with hmdef
  set ai : ℤ := ⌊S.inUnit j * a⌋ with haidef
  set ci : ℤ := ⌊S.inUnit j * c⌋ with hcidef
  set K : ℝ := (2 * H + C * (t + Real.log (2 + H))) * c₂ with hKdef
  have hsc : ScalesUpTo lam b B (S.Q j) m :=
    ⟨fun k hk _ => hS.pos j k hk, fun k k' h1 h2 _ => hS.ratio j k k' h1 h2,
      fun k hk _ θ => hS.moment j k hk θ⟩
  have hQmpos : 0 < S.Q j m := hS.pos j m hm1
  have hDpos : 0 < bigD (S.Q j) m := one_pos.trans_le hD
  have hinput : ∀ z : ℚ, |(z : ℝ)| ≤ |(a : ℝ)| + |(c : ℝ)| →
      |(⌊S.inUnit j * z⌋ : ℝ)| ≤ H * t * (((m : ℝ) + 1) * S.Q j m) := by
    intro z hz
    have hi : 0 ≤ S.inUnit j := mul_nonneg (Nat.cast_nonneg _) hu.le
    have h1 := L5a2_input hi hin hD (z : ℝ)
    have h2 : α * |(z : ℝ)| + 1 ≤ H * t := by
      have : α * |(z : ℝ)| + 1 ≤ H := by
        have := mul_le_mul_of_nonneg_left hz hα.le
        linarith
      exact this.trans (le_mul_of_one_le_right (by linarith) ht)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hDpos.le)
  have h0 : |(0 : ℝ)| ≤ H * t * (((m : ℝ) + 1) * S.Q j m) := by
    rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDpos.le
  have hbig := hQ m (S.Q j) hm1 hsc hQ1 (S.θ j + u * lam.rho) t 0 0 ht h0 h0
  have step : {ω | K < |pick s (discAt lam (S.θ j) S j x y ai ci ω)|}
      ⊆ {ω | (fun R : ℤ → ℤ → ℝ × ℝ => K * S.unit j < bigger (R ai ci))
          (resp lam (S.θ j) ω u m)} := by
    intro ω hω
    have e : discAt lam (S.θ j) S j x y ai ci ω
        = ((resp lam (S.θ j) ω u m ai ci).1 / S.unit j,
          (resp lam (S.θ j) ω u m ai ci).2 / S.unit j) := rfl
    rw [Set.mem_ofPred_eq, e] at hω
    change K * S.unit j < bigger (resp lam (S.θ j) ω u m ai ci)
    cases s
    · change K < |(resp lam (S.θ j) ω u m ai ci).1 / S.unit j| at hω
      rw [abs_div, abs_of_pos hu, lt_div_iff₀ hu] at hω
      exact hω.trans_le (le_max_left _ _)
    · change K < |(resp lam (S.θ j) ω u m ai ci).2 / S.unit j| at hω
      rw [abs_div, abs_of_pos hu, lt_div_iff₀ hu] at hω
      exact hω.trans_le (le_max_right _ _)
  refine (measure_mono step).trans ((L5a2_shift 𝓜 sh lam hS.lam_mem (S.θ j) u m
    (fun R => K * S.unit j < bigger (R ai ci))).trans ?_)
  refine (measure_mono ?_).trans (hbig.trans (ENNReal.ofReal_le_ofReal hexp))
  intro ω hω
  have hai := hinput a (le_add_of_nonneg_right (abs_nonneg _))
  have hci := hinput c (le_add_of_nonneg_left (abs_nonneg _))
  rw [← haidef] at hai
  rw [← hcidef] at hci
  refine ⟨ai, ci, by rwa [sub_zero], by rwa [sub_zero], ?_⟩
  set θ' : ℝ := S.θ j + u * lam.rho
  change K * S.unit j < bigger (resp lam θ' ω 0 m ai ci) at hω
  have hai' : |(ai : ℝ)| ≤ H * (((m : ℝ) + 1) * S.Q j m) := by
    refine (L5a2_input (mul_nonneg (Nat.cast_nonneg _) hu.le) hin hD (a : ℝ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hDpos.le
    have : α * |(a : ℝ)| ≤ α * (|(a : ℝ)| + |(c : ℝ)|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hα.le
    linarith
  have hci' : |(ci : ℝ)| ≤ H * (((m : ℝ) + 1) * S.Q j m) := by
    refine (L5a2_input (mul_nonneg (Nat.cast_nonneg _) hu.le) hin hD (c : ℝ)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hDpos.le
    have : α * |(c : ℝ)| ≤ α * (|(a : ℝ)| + |(c : ℝ)|) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hα.le
    linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hdiff : ∀ v w : ℝ, |v| ≤ H * (((m : ℝ) + 1) * S.Q j m) →
      |w| ≤ H * (((m : ℝ) + 1) * S.Q j m) → |(v - w) / ((m : ℝ) + 1)| ≤ 2 * H * S.Q j m := by
    intro v w hv hw
    rw [abs_div, abs_of_pos hm1pos, div_le_iff₀ hm1pos]
    refine (abs_sub _ _).trans ?_
    nlinarith
  have hK : (2 * H + C * (t + Real.log (2 + H))) * S.Q j m ≤ K * S.unit j := by
    rw [hKdef, mul_assoc]
    refine mul_le_mul_of_nonneg_left hQm ?_
    have : 0 ≤ C * (t + Real.log (2 + H)) := mul_nonneg hC.le (by linarith)
    linarith
  have hb : bigger (resp lam θ' ω 0 m ai ci)
      ≤ resAt lam θ' ω 0 m ai ci + 2 * H * S.Q j m := by
    refine max_le ?_ ?_
    · have h1 : |(resp lam θ' ω 0 m ai ci).1 - ((ai : ℝ) - ci) / (m + 1)|
          ≤ resAt lam θ' ω 0 m ai ci := le_max_left _ _
      have h2 := hdiff _ _ hai' hci'
      have h3 := abs_sub_abs_le_abs_sub (resp lam θ' ω 0 m ai ci).1 (((ai : ℝ) - ci) / (m + 1))
      linarith
    · have h1 : |(resp lam θ' ω 0 m ai ci).2 - ((ci : ℝ) - ai) / (m + 1)|
          ≤ resAt lam θ' ω 0 m ai ci := le_max_right _ _
      have h2 := hdiff _ _ hci' hai'
      have h3 := abs_sub_abs_le_abs_sub (resp lam θ' ω 0 m ai ci).2 (((ci : ℝ) - ai) / (m + 1))
      linarith
  nlinarith

/-- The largest increases on a box. -/
private lemma L5a2_rise (𝓜 : Set Model) (inc : IncreaseStmt 𝓜) (sh : LineShiftStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ}
    {S : Scales} (hS : ScaleHyp 𝓜 lam b B κ q S) (x y : ℚ) (K k : ℕ) (hxy : x < y) (ε : ℝ)
    (hε : 0 < ε) : ∃ M : ℝ, ∀ᶠ j in atTop,
      lawLeft lam {ω | M < |riseSup lam (S.θ j) S j x y K k ω|} ≤ ENNReal.ofReal ε := by
  obtain ⟨c₂, α, β, hc₂, hα, -, hlen⟩ := L5a2_len 𝓜 hS x y hxy
  obtain ⟨C, hC, hinc⟩ := inc lam b B ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩
  set L : ℝ := max 1 ((K : ℝ) * α) with hLdef
  obtain ⟨CL, hCL, hγ⟩ := hinc L (le_max_left _ _)
  obtain ⟨Q₀, m₀, h⟩ := hγ (1 / 8) (by norm_num) (by norm_num)
  set t : ℝ := max 1 (Real.log (C / ε)) with htdef
  have ht : 1 ≤ t := le_max_left _ _
  have hexp : C * Real.exp (-t) ≤ ε := by
    have h1 : Real.log (C / ε) ≤ t := le_max_right _ _
    have h2 : Real.exp (-t) ≤ ε / C := by
      calc Real.exp (-t) ≤ Real.exp (Real.log (ε / C)) := by
            refine Real.exp_le_exp.2 ?_
            rw [Real.log_div hε.ne' hC.ne']
            rw [Real.log_div hC.ne' hε.ne'] at h1
            linarith
        _ = ε / C := Real.exp_log (div_pos hε hC)
    rw [le_div_iff₀ hC] at h2
    linarith
  set E : ℝ := (1 / 8 : ℝ) ^ b * (t + Real.log (2 / (1 / 8))) with hEdef
  have hE : 0 ≤ E := by
    have : 0 ≤ Real.log (2 / (1 / 8 : ℝ)) := Real.log_nonneg (by norm_num)
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
  set M : ℝ := CL * (α / (1 / 8) + E) * c₂ with hMdef
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg hCL.le (add_nonneg (div_nonneg hα.le (by norm_num)) hE)) hc₂.le
  refine ⟨M, ?_⟩
  filter_upwards [hlen (max m₀ 1) Q₀] with j hj
  obtain ⟨hm0, hm1, hQ1, hu, hD, hQm, hin, -⟩ := hj
  set u : ℤ := ⌊(S.n j : ℚ) * x⌋ with hudef
  set m := L5a2_m S j x y with hmdef
  have hsc : ScalesUpTo lam b B (S.Q j) m :=
    ⟨fun k hk _ => hS.pos j k hk, fun k k' h1 h2 _ => hS.ratio j k k' h1 h2,
      fun k hk _ θ => hS.moment j k hk θ⟩
  have hQmpos : 0 < S.Q j m := hS.pos j m hm1
  have hDpos : 0 < bigD (S.Q j) m := one_pos.trans_le hD
  have hi : 0 ≤ S.inUnit j := mul_nonneg (Nat.cast_nonneg _) hu.le
  have hbig := h m (S.Q j) hsc hQ1 m ((le_max_left _ _).trans hm0) hm1 le_rfl
    (S.θ j + u * lam.rho) t ht
  let P : (ℤ → ℤ → ℝ × ℝ) → Prop := fun R => ∃ a c a' c' : ℤ,
    |(a : ℝ)| ≤ L * bigD (S.Q j) m ∧ |(c : ℝ)| ≤ L * bigD (S.Q j) m ∧
    |(a' : ℝ)| ≤ L * bigD (S.Q j) m ∧ |(c' : ℝ)| ≤ L * bigD (S.Q j) m ∧ a ≤ a' ∧ c ≤ c' ∧
    CL * (max ((a' : ℝ) - a) ((c' : ℝ) - c) / ((1 / 8) * bigD (S.Q j) m)
        + (1 / 8 : ℝ) ^ b * (t + Real.log (2 / (1 / 8)))) * S.Q j m
      < max ((R a' c').1 - (R a c).1) ((R a' c').2 - (R a c).2)
  have step : {ω | M < |riseSup lam (S.θ j) S j x y K k ω|}
      ⊆ {ω | P (resp lam (S.θ j) ω u m)} := by
    intro ω hω
    by_contra hP
    have hle : riseSup lam (S.θ j) S j x y K k ω ≤ M := by
      unfold riseSup
      refine (Finset.fold_max_le _).2 ⟨hM, fun p hp => ?_⟩
      split_ifs with hp'
      swap
      · exact hM
      obtain ⟨h1, h2, h3, h4⟩ := hp'
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      have hbox : ∀ z : ℤ, -⌊(K : ℝ) * S.inUnit j⌋ ≤ z → z ≤ ⌊(K : ℝ) * S.inUnit j⌋ →
          |(z : ℝ)| ≤ L * bigD (S.Q j) m := by
        intro z hz1 hz2
        have hN : (⌊(K : ℝ) * S.inUnit j⌋ : ℝ) ≤ (K : ℝ) * S.inUnit j := Int.floor_le _
        have hz1' : -(⌊(K : ℝ) * S.inUnit j⌋ : ℝ) ≤ z := by exact_mod_cast hz1
        have hz2' : (z : ℝ) ≤ (⌊(K : ℝ) * S.inUnit j⌋ : ℝ) := by exact_mod_cast hz2
        have h5 : (K : ℝ) * S.inUnit j ≤ L * bigD (S.Q j) m := by
          refine (mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg K)).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hDpos.le
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hnot : ¬ CL * (max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2)
            / ((1 / 8) * bigD (S.Q j) m)
            + (1 / 8 : ℝ) ^ b * (t + Real.log (2 / (1 / 8)))) * S.Q j m
          < max ((resp lam (S.θ j) ω u m p.2.1 p.2.2).1 - (resp lam (S.θ j) ω u m p.1.1 p.1.2).1)
            ((resp lam (S.θ j) ω u m p.2.1 p.2.2).2 - (resp lam (S.θ j) ω u m p.1.1 p.1.2).2) :=
        fun hlt => hP ⟨p.1.1, p.1.2, p.2.1, p.2.2, hbox _ hp.1.1.1 hp.1.1.2,
          hbox _ hp.1.2.1 hp.1.2.2, hbox _ hp.2.1.1 hp.2.1.2, hbox _ hp.2.2.1 hp.2.2.2, h1, h2, hlt⟩
      have hdist : max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2)
          / ((1 / 8) * bigD (S.Q j) m) ≤ α / (1 / 8) := by
        have hsmall : S.inUnit j / 2 ^ k ≤ S.inUnit j :=
          div_le_self hi (one_le_pow₀ (by norm_num))
        have h5 : max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2) ≤ α * bigD (S.Q j) m := by
          refine max_le ?_ ?_
          · push_cast at h3
            exact h3.trans (hsmall.trans hin)
          · push_cast at h4
            exact h4.trans (hsmall.trans hin)
        rw [div_le_iff₀ (mul_pos (by norm_num) hDpos)]
        refine h5.trans_eq ?_
        ring
      have hbound : CL * (max ((p.2.1 : ℝ) - p.1.1) ((p.2.2 : ℝ) - p.1.2)
            / ((1 / 8) * bigD (S.Q j) m)
            + (1 / 8 : ℝ) ^ b * (t + Real.log (2 / (1 / 8)))) * S.Q j m ≤ M * S.unit j := by
        rw [← hEdef, hMdef, mul_assoc _ c₂]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hdist le_rfl) hCL.le) hQm
          hQmpos.le ?_
        exact mul_nonneg hCL.le (add_nonneg (div_nonneg hα.le (by norm_num)) hE)
      have hfinal := (not_lt.1 hnot).trans hbound
      have e : ∀ v w : ℤ, discAt lam (S.θ j) S j x y v w ω
          = ((resp lam (S.θ j) ω u m v w).1 / S.unit j,
            (resp lam (S.θ j) ω u m v w).2 / S.unit j) := fun _ _ => rfl
      simp only [e]
      rw [← sub_div, ← sub_div]
      refine max_le ?_ ?_
      · exact (div_le_iff₀ hu).2 ((le_max_left _ _).trans hfinal)
      · exact (div_le_iff₀ hu).2 ((le_max_right _ _).trans hfinal)
    have h0 : 0 ≤ riseSup lam (S.θ j) S j x y K k ω := by
      unfold riseSup
      exact (Finset.le_fold_max _).2 (Or.inl le_rfl)
    rw [Set.mem_ofPred_eq, abs_of_nonneg h0] at hω
    exact absurd hω (not_lt.2 hle)
  exact (measure_mono step).trans ((L5a2_shift 𝓜 sh lam hS.lam_mem (S.θ j) u m P).trans
    (hbig.trans (ENNReal.ofReal_le_ofReal hexp)))

/-- The cut input and the cut flux. -/
private lemma L5a2_cut (𝓜 : Set Model) (cut : CutTightStmt 𝓜) {lam : Model} {b B κ : ℝ} {q : ℝ → ℝ} {S : Scales}
    (hS : ScaleHyp 𝓜 lam b B κ q S) (x w y a c : ℚ) (s : Bool) (h : x < w ∧ w < y) (ε : ℝ)
    (hε : 0 < ε) : ∃ M : ℝ, ∀ᶠ j in atTop,
      lawLeft lam {ω | M < |pick s (discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω)|}
        ≤ ENNReal.ofReal ε := by
  have hxy : x < y := h.1.trans h.2
  obtain ⟨c₂, α, β, hc₂, hα, hβ, hlen⟩ := L5a2_len 𝓜 hS x y hxy
  obtain ⟨_, _, _, _, _, _, hlen₁⟩ := L5a2_len 𝓜 hS x w h.1
  obtain ⟨_, _, _, _, _, _, hlen₂⟩ := L5a2_len 𝓜 hS w y h.2
  have h1 : (0 : ℝ) < (w : ℝ) - x := sub_pos.2 (by exact_mod_cast h.1)
  have h2 : (0 : ℝ) < (y : ℝ) - w := sub_pos.2 (by exact_mod_cast h.2)
  have hl : (0 : ℝ) < (y : ℝ) - x := by linarith
  set τ : ℝ := min ((w : ℝ) - x) ((y : ℝ) - w) / (2 * ((y : ℝ) - x)) with hτdef
  have hτ : 0 < τ := div_pos (lt_min h1 h2) (by linarith)
  set A : ℝ := α * (|(a : ℝ)| + |(c : ℝ)|) + 1 with hAdef
  have hA : 0 ≤ A := by
    have : 0 ≤ α * (|(a : ℝ)| + |(c : ℝ)|) := by positivity
    linarith
  obtain ⟨K, Q₀, m₀, hcut⟩ := cut lam b B τ A ⟨hS.lam_mem, hS.b_pos, hS.b_le, hS.B_lt⟩ hτ hA ε hε
  refine ⟨|K| * (β + c₂), ?_⟩
  have hn : ∀ z : ℝ, 0 < z → ∀ᶠ j in atTop, 3 / z ≤ (S.n j : ℝ) := fun z _ =>
    (tendsto_natCast_atTop_atTop.comp hS.n_top).eventually_ge_atTop _
  filter_upwards [hlen m₀ Q₀, hlen₁ m₀ Q₀, hlen₂ m₀ Q₀, hn _ h1, hn _ h2]
    with j hj hj₁ hj₂ hn1 hn2
  obtain ⟨-, hm1, hQ1, hu, hD, hQm, hin, hDin⟩ := hj
  obtain ⟨hk0, hk1, -⟩ := hj₁
  obtain ⟨hr0, hr1, -⟩ := hj₂
  set u : ℤ := ⌊(S.n j : ℚ) * x⌋ with hudef
  set m := L5a2_m S j x y with hmdef
  set k := L5a2_m S j x w with hkdef
  have hsplit : L5a2_m S j w y = m - k := by
    have e1 : ⌊(S.n j : ℚ) * x⌋ ≤ ⌊(S.n j : ℚ) * w⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h.1.le (Nat.cast_nonneg _))
    have e2 : ⌊(S.n j : ℚ) * w⌋ ≤ ⌊(S.n j : ℚ) * y⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h.2.le (Nat.cast_nonneg _))
    simp only [hmdef, hkdef, L5a2_m]
    omega
  rw [hsplit] at hr0 hr1
  have hkm : k < m := by omega
  have hk : 0 < k ∧ k < m := ⟨by omega, hkm⟩
  have hsc : ScalesUpTo lam b B (S.Q j) m :=
    ⟨fun k hk _ => hS.pos j k hk, fun k k' h1 h2 _ => hS.ratio j k k' h1 h2,
      fun k hk _ θ => hS.moment j k hk θ⟩
  have hQmpos : 0 < S.Q j m := hS.pos j m hm1
  have hDpos : 0 < bigD (S.Q j) m := one_pos.trans_le hD
  have hi : 0 ≤ S.inUnit j := mul_nonneg (Nat.cast_nonneg _) hu.le
  have hipos : 0 < S.inUnit j := by
    have : 0 < β * S.inUnit j := hDpos.trans_le hDin
    exact pos_of_mul_pos_right this hβ.le
  have hsites : (m : ℝ) ≤ (S.n j : ℝ) * ((y : ℝ) - x) + 1 := (L5a2_sites S j x y hxy).2
  have hτk : ∀ (z : ℝ) (i : ℕ), min ((w : ℝ) - x) ((y : ℝ) - w) ≤ z → z ≤ (y : ℝ) - x →
      3 ≤ (S.n j : ℝ) * z → (S.n j : ℝ) * z - 1 ≤ i → τ * m ≤ i := by
    intro z i hz1 hz2 hz3 hz4
    have hτz : τ ≤ z / (2 * ((y : ℝ) - x)) :=
      div_le_div_of_nonneg_right hz1 (by linarith)
    have hz0 : 0 ≤ z := le_trans (le_min h1.le h2.le) hz1
    refine (mul_le_mul hτz hsites (Nat.cast_nonneg _) (div_nonneg hz0 (by linarith))).trans ?_
    have e : z / (2 * ((y : ℝ) - x)) * ((S.n j : ℝ) * ((y : ℝ) - x) + 1)
        = (S.n j : ℝ) * z / 2 + z / ((y : ℝ) - x) / 2 := by
      field_simp
    have h3 : z / ((y : ℝ) - x) ≤ 1 := (div_le_one hl).2 hz2
    rw [e]
    linarith
  have hτ1 : τ * m ≤ k :=
    hτk _ k (min_le_left _ _) (by linarith) ((div_le_iff₀ h1).1 hn1) (L5a2_sites S j x w h.1).1
  have hτ2 : τ * m ≤ ((m - k : ℕ) : ℝ) := by
    refine hτk _ (m - k) (min_le_right _ _) (by linarith) ((div_le_iff₀ h2).1 hn2) ?_
    rw [← hsplit]
    exact (L5a2_sites S j w y h.2).1
  set ai : ℤ := ⌊S.inUnit j * a⌋ with haidef
  set ci : ℤ := ⌊S.inUnit j * c⌋ with hcidef
  have hinput : ∀ z : ℚ, |(z : ℝ)| ≤ |(a : ℝ)| + |(c : ℝ)| →
      |(⌊S.inUnit j * z⌋ : ℝ)| ≤ A * bigD (S.Q j) m := by
    intro z hz
    refine (L5a2_input hi hin hD (z : ℝ)).trans (mul_le_mul_of_nonneg_right ?_ hDpos.le)
    have := mul_le_mul_of_nonneg_left hz hα.le
    linarith
  have hbig := hcut m (S.Q j) hsc hQ1 (S.θ j) u k m hk0 hr0 hk.1 hk.2 le_rfl hτ1 hτ2 ai ci
    (hinput a (le_add_of_nonneg_right (abs_nonneg _)))
    (hinput c (le_add_of_nonneg_left (abs_nonneg _)))
  refine (measure_mono ?_).trans hbig
  intro ω hω
  have e : discCut lam (S.θ j) S j ⟨x, w, y, h.1, h.2, a, c⟩ ω
      = (((cutInt lam (S.θ j) ω u k m ai ci).1 : ℝ) / S.inUnit j,
        ((cutInt lam (S.θ j) ω u k m ai ci).2 : ℝ) / S.unit j) := by
    change (if hh : 0 < k ∧ k < m then _ else _) = _
    unfold cutInt
    rw [dite_eq_left hk, dite_eq_left hk]
    rfl
  rw [Set.mem_ofPred_eq, e] at hω
  cases s
  · change |K| * (β + c₂) < |((cutInt lam (S.θ j) ω u k m ai ci).1 : ℝ) / S.inUnit j| at hω
    rw [abs_div, abs_of_pos hipos, lt_div_iff₀ hipos] at hω
    left
    refine lt_of_le_of_lt ?_ hω
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) hDpos.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hDin.trans ?_) (abs_nonneg K)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc₂.le) hi
  · change |K| * (β + c₂) < |((cutInt lam (S.θ j) ω u k m ai ci).2 : ℝ) / S.unit j| at hω
    rw [abs_div, abs_of_pos hu, lt_div_iff₀ hu] at hω
    right
    refine lt_of_le_of_lt ?_ hω
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) hQmpos.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hQm.trans ?_) (abs_nonneg K)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hβ.le) hu.le

theorem L5a2_holds (𝓜 : Set Model) : L5a2 𝓜 := by
  intro box sh inc cut lam b B κ q S hS i ε hε
  rcases i with ⟨x, y, a, c, s⟩ | ⟨x, y, K, k⟩ | ⟨x, w, y, a, c, s⟩
  · by_cases hxy : x < y
    · simpa only [coord, ite_eq_left hxy] using (L5a2_value 𝓜) box sh hS x y a c s hxy ε hε
    · exact L5a2_zero lam ε _ fun j ω => by simp only [coord, ite_eq_right hxy]
  · by_cases hxy : x < y
    · simpa only [coord, ite_eq_left hxy] using (L5a2_rise 𝓜) inc sh hS x y K k hxy ε hε
    · exact L5a2_zero lam ε _ fun j ω => by simp only [coord, ite_eq_right hxy]
  · by_cases h : x < w ∧ w < y
    · simpa only [coord, dite_eq_left h] using (L5a2_cut 𝓜) cut hS x w y a c s h ε hε
    · exact L5a2_zero lam ε _ fun j ω => by simp only [coord, dite_eq_right h]

#print axioms L5a2_holds

end ArwHyper
