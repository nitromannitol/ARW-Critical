/-
The square bound of text lines 1583 to 1586: the corner bound at the two corners of a
larger square, and monotonicity of the least solutions in both inputs.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Steps
import PairedD1.FirstBound.Blocks

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-- The number of sites over the unit of length tends to `l`. -/
lemma StripSquarePiece_len (S : Scales) (l : ℚ) (hl : 0 < l)
    (hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop) :
    Tendsto (fun j => (lenAt S j l : ℝ) / S.n j) atTop (𝓝 (l : ℝ)) := by
  have hN1 : ∀ᶠ j in atTop, 1 ≤ (S.n j : ℝ) := hN.eventually_ge_atTop 1
  have hbounds : ∀ j, (S.n j : ℝ) * l - 1 ≤ (lenAt S j l : ℝ) ∧
      (lenAt S j l : ℝ) ≤ (S.n j : ℝ) * l := by
    intro j
    have h0 : 0 ≤ ⌊(S.n j : ℚ) * l⌋ := Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hl.le)
    have hc : (lenAt S j l : ℝ) = ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) := by
      have : ((lenAt S j l : ℕ) : ℤ) = ⌊(S.n j : ℚ) * l⌋ := Int.toNat_of_nonneg h0
      exact_mod_cast this
    have b1 : ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) ≤ (S.n j : ℝ) * l := by
      exact_mod_cast Int.floor_le ((S.n j : ℚ) * l)
    have b2 : (S.n j : ℝ) * l - 1 ≤ ((⌊(S.n j : ℚ) * l⌋ : ℤ) : ℝ) := by
      exact_mod_cast (Int.sub_one_lt_floor ((S.n j : ℚ) * l)).le
    rw [hc]
    exact ⟨b2, b1⟩
  have h0 : Tendsto (fun j => (l : ℝ) - ((S.n j : ℝ))⁻¹) atTop (𝓝 (l : ℝ)) := by
    simpa using tendsto_const_nhds.sub hN.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [hN1] with j hj
    have hp : (0 : ℝ) < S.n j := by linarith
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne', mul_comm]
    exact (hbounds j).1
  · filter_upwards [hN1] with j hj
    have hp : (0 : ℝ) < S.n j := by linarith
    rw [div_le_iff₀ hp, mul_comm]
    exact (hbounds j).2

/-- The left jumps across a cut do not decrease when an input grows. -/
lemma StripSquarePiece_mono {ω : LineEnv} (hω : GoodEnv ω) (h : ℤ → ℤ) (u : ℤ) (m : ℕ)
    {a a' c c' : ℤ} (ha : a ≤ a') (hc : c ≤ c') (k : ℕ) :
    cutL h ω u m a c k ≤ cutL h ω u m a' c' k := by
  have l1 := Lib_Blocks.least_spec (hω.2.2 h u m a c)
  have l2 := Lib_Blocks.least_spec (hω.2.2 h u m a' c')
  have h2 : Lib_Blocks.IsSup h ω u m a' c' (Lib_Blocks.zN h ω u m a' c') :=
    (Lib_Blocks.super_iff h ω u m a' c' (zsolS h ω u m a' c') _ fun i => by
      simp only [Lib_Blocks.zN, dite_eq_left i.2, Fin.eta]).1 l2.1
  have h3 : Lib_Blocks.IsSup h ω u m a c (Lib_Blocks.zN h ω u m a' c') := fun j hj =>
    le_trans (add_le_add (add_le_add le_rfl (Lib_Blocks.fr_le ω u ha fun _ => le_rfl))
      (Lib_Blocks.fl_le ω u m hc fun _ => le_rfl)) (h2 j hj)
  have h4 : ∀ j < m, Lib_Blocks.zN h ω u m a c j ≤ Lib_Blocks.zN h ω u m a' c' j := by
    intro j hj
    have := l1.2 ((Lib_Blocks.super_iff h ω u m a c
      (fun i => Lib_Blocks.zN h ω u m a' c' i.1) _ fun _ => rfl).2 h3) ⟨j, hj⟩
    have e : Lib_Blocks.zN h ω u m a c j = zsolS h ω u m a c ⟨j, hj⟩ := by
      simp only [Lib_Blocks.zN, dite_eq_left hj]
    rw [e]
    exact this
  rw [Lib_Blocks.cutL_eq, Lib_Blocks.cutL_eq]
  exact Lib_Blocks.fl_le ω u m hc fun hk => Lib_Blocks.dp_le ω u (h4 k hk)

theorem StripSquarePiece_holds (𝓜 : Set Model) : StripSquarePiece 𝓜 := by
  intro hCorner hGood hScale lam ε₀ S hR
  obtain ⟨C, hC, hc⟩ := hCorner lam ε₀ S hR
  have hS := hScale lam ε₀ S hR
  have hlam := hR.lam_mem
  refine ⟨2 * C + 4, by linarith, ?_⟩
  intro l hl b u hb hu θ ε hε
  have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set n : ℕ → ℕ := fun j => lenAt S j l with hn
  have hN : Tendsto (fun j => (S.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hS.n_top
  have hN1 : ∀ᶠ j in atTop, 1 ≤ (S.n j : ℝ) := hN.eventually_ge_atTop 1
  have hnN : Tendsto (fun j => (n j : ℝ) / S.n j) atTop (𝓝 (l : ℝ)) :=
    StripSquarePiece_len S l hl hN
  have hL : (l : ℝ) ^ (3 / 2 : ℝ) = l * Real.sqrt l := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hl', Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  set L : ℝ := (l : ℝ) ^ (3 / 2 : ℝ) with hLdef
  have hL0 : 0 < L := Real.rpow_pos_of_pos hl' _
  have hratio : ∀ᶠ j in atTop,
      L / 2 ≤ ((n j : ℝ) + 1) / S.n j * (S.Q j (n j) / S.unit j) := by
    have h1 : Tendsto (fun j => ((n j : ℝ) + 1) / S.n j) atTop (𝓝 (l : ℝ)) := by
      have := hnN.add hN.inv_tendsto_atTop
      rw [add_zero] at this
      refine this.congr fun j => ?_
      simp only [Pi.inv_apply]
      ring
    have h2 := h1.mul (hS.conv n l hl' hnN)
    rw [← hL] at h2
    exact h2.eventually_const_le (half_lt_self hL0)
  set A : ℝ := b + 2 * L with hA
  have hp := hc l hl A u hu θ (ε / 2) (half_pos hε)
  have hm := hc l hl (-A) u hu θ (ε / 2) (half_pos hε)
  filter_upwards [hp, hm, hratio, hN1] with j hpj hmj hr hNj
  set h : ℤ → ℤ := balanced (lam.rho) (θ j) with hh
  set D : ℝ := S.inUnit j with hD
  set Dn : ℝ := bigD (S.Q j) (n j) with hDn
  have hNn : 1 ≤ S.n j := by exact_mod_cast hNj
  have hQN : 0 < S.unit j := hS.pos j _ hNn
  have hDa : D = S.n j * S.unit j := rfl
  have hD0 : 0 < D := by
    rw [hDa]
    exact mul_pos (by linarith) hQN
  have hDL : D * L ≤ 2 * Dn := by
    have e : ((n j : ℝ) + 1) / S.n j * (S.Q j (n j) / S.unit j) = Dn / D := by
      rw [div_mul_div_comm, hDa]
      rfl
    rw [e, le_div_iff₀ hD0] at hr
    linear_combination 2 * hr
  have hDn0 : 0 ≤ Dn := by nlinarith [mul_pos hD0 hL0]
  set Ep : Set LineEnv := {ω | ∃ k < lenAt S j l,
    C * u * bigD (S.Q j) (lenAt S j l)
      < |(cutL h ω 0 (lenAt S j l) ⌊D * A⌋ ⌊D * A⌋ k : ℝ) - D * A|} with hEp
  set Em : Set LineEnv := {ω | ∃ k < lenAt S j l,
    C * u * bigD (S.Q j) (lenAt S j l)
      < |(cutL h ω 0 (lenAt S j l) ⌊D * -A⌋ ⌊D * -A⌋ k : ℝ) - D * -A|} with hEm
  have hG : lawLeft lam {ω | ¬ GoodEnv ω} = 0 := ae_iff.1 (hGood lam hlam)
  have hsub : {ω : LineEnv | ∃ a c : ℤ,
        |(a : ℝ)| ≤ (b + L) * D ∧ |(c : ℝ)| ≤ (b + L) * D ∧
        ∃ k < lenAt S j l, D * b + (2 * C + 4) * u * bigD (S.Q j) (lenAt S j l)
          < |(cutL h ω 0 (lenAt S j l) a c k : ℝ)|}
      ⊆ {ω | ¬ GoodEnv ω} ∪ Ep ∪ Em := by
    rintro ω ⟨a, c, ha, hcc, k, hk, hbad⟩
    by_cases hg : GoodEnv ω
    swap
    · exact Or.inl (Or.inl hg)
    by_cases hp' : ω ∈ Ep
    · exact Or.inl (Or.inr hp')
    by_cases hm' : ω ∈ Em
    · exact Or.inr hm'
    exfalso
    have e1 : |(cutL h ω 0 (lenAt S j l) ⌊D * A⌋ ⌊D * A⌋ k : ℝ) - D * A| ≤ C * u * Dn :=
      not_lt.1 fun hc' => hp' ⟨k, hk, hc'⟩
    have e2 : |(cutL h ω 0 (lenAt S j l) ⌊D * -A⌋ ⌊D * -A⌋ k : ℝ) - D * -A| ≤ C * u * Dn :=
      not_lt.1 fun hc' => hm' ⟨k, hk, hc'⟩
    have hbox : (b + L) * D ≤ D * A := by
      have := mul_pos hD0 hL0
      rw [hA]
      linear_combination this.le
    have hin : ∀ x : ℤ, |(x : ℝ)| ≤ (b + L) * D → ⌊D * -A⌋ ≤ x ∧ x ≤ ⌊D * A⌋ := by
      intro x hx
      have hx' := abs_le.1 (hx.trans hbox)
      refine ⟨?_, Int.le_floor.2 hx'.2⟩
      have h1 : ((⌊D * -A⌋ : ℤ) : ℝ) ≤ (x : ℝ) := by
        refine (Int.floor_le _).trans ?_
        rw [mul_neg]
        exact hx'.1
      exact_mod_cast h1
    have m1 : (cutL h ω 0 (lenAt S j l) a c k : ℝ)
        ≤ cutL h ω 0 (lenAt S j l) ⌊D * A⌋ ⌊D * A⌋ k := by
      exact_mod_cast StripSquarePiece_mono hg h 0 _ (hin a ha).2 (hin c hcc).2 k
    have m2 : (cutL h ω 0 (lenAt S j l) ⌊D * -A⌋ ⌊D * -A⌋ k : ℝ)
        ≤ cutL h ω 0 (lenAt S j l) a c k := by
      exact_mod_cast StripSquarePiece_mono hg h 0 _ (hin a ha).1 (hin c hcc).1 k
    have e3 : |(cutL h ω 0 (lenAt S j l) a c k : ℝ)| ≤ D * A + C * u * Dn := by
      have f1 := (abs_le.1 e1).2
      have f2 := (abs_le.1 e2).1
      rw [mul_neg] at f2 m2
      rw [abs_le]
      constructor <;> linarith
    have e4 : D * A + C * u * Dn ≤ D * b + (2 * C + 4) * u * Dn := by
      have g1 : Dn ≤ u * Dn := le_mul_of_one_le_left hDn0 hu
      have g2 : 0 ≤ C * u * Dn := mul_nonneg (mul_nonneg hC.le (by linarith)) hDn0
      rw [hA]
      linear_combination 2 * hDL + 4 * g1 + g2
    exact absurd hbad (not_lt.2 (e3.trans e4))
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_union_le _ _) ?_
  refine le_trans (add_le_add (measure_union_le _ _) le_rfl) ?_
  rw [hG, zero_add]
  refine le_trans (add_le_add hpj hmj) ?_
  have h8 : 0 ≤ C * Real.exp (-u) := mul_nonneg hC.le (Real.exp_pos _).le
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 := Real.exp_pos (-u)
  linarith

end ArwHyper.Variance
