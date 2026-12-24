/-
Activated random walk in dimension one: there is no record at a large constant (lines 692-694).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics
import PairedD1.FirstBound.ResponseBound

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Splitting the exponential: small values, and large ones by the doubled exponent. -/
private theorem P1_NoRecord_exp (y M : ℝ) (hy : 0 ≤ y) (hM : 1 ≤ M) :
    Real.exp y ≤ 3 / 2 + 1 / (5 * M) * Real.exp (2 * y) + 20 * M * y ^ 2 := by
  have hM0 : 0 < M := by linarith
  have h2 : 0 ≤ 1 / (5 * M) * Real.exp (2 * y) := by positivity
  have h3 : 0 ≤ 20 * M * y ^ 2 := by positivity
  rcases le_or_gt y (1 / 4) with h | h
  · have h4 : Real.exp (1 / 4) ≤ 3 / 2 := by
      have := Real.abs_exp_sub_one_le (x := 1 / 4) (by rw [abs_of_pos] <;> norm_num)
      rw [abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)] at this
      have := (abs_le.1 this).2
      linarith
    have := (Real.exp_le_exp.2 h).trans h4
    linarith
  · have hs : Real.exp y ≤ 1 / (5 * M) * Real.exp (2 * y) + 5 * M / 4 := by
      have he : Real.exp (2 * y) = Real.exp y ^ 2 := by
        rw [sq, ← Real.exp_add, two_mul]
      rw [he]
      have : 1 / (5 * M) * Real.exp y ^ 2 + 5 * M / 4 - Real.exp y
          = 1 / (5 * M) * (Real.exp y - 5 * M / 2) ^ 2 := by
        field_simp
        ring
      have h5 : 0 ≤ 1 / (5 * M) * (Real.exp y - 5 * M / 2) ^ 2 := by positivity
      linarith
    have h16 : 1 ≤ 16 * y ^ 2 := by nlinarith
    have h6 : 5 * M / 4 ≤ 20 * M * y ^ 2 := by
      have := mul_le_mul_of_nonneg_left h16 (show (0 : ℝ) ≤ 5 * M / 4 by positivity)
      linarith
    linarith

theorem P1_NoRecord_holds (𝓜 : Set Model) : P1_NoRecord 𝓜 := by
  intro hSol hMeas hZero hStrong hAve hVar lam hlam β hβ hβ1
  obtain ⟨M0, AS, NS, hS⟩ := hStrong lam hlam β hβ hβ1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M0 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hε1 : 0 < 1 / (40 * M) := by positivity
  obtain ⟨δ0, hδ0, hA⟩ := hAve lam hlam β hβ hβ1 _ hε1
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δ0 (1 / 8) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min hδ0 (by norm_num)
  have hδ4 : δ < 1 / 4 := by
    rw [hδ]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨AA, NA, hA'⟩ := hA δ hδpos (by rw [hδ]; exact min_le_left _ _)
  have hε2 : 0 < 1 / (400 * M) := by positivity
  obtain ⟨AV, NV, hV⟩ := hVar lam hlam β hβ hβ1 δ hδpos hδ4 _ hε2
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = max NS (max NA NV) := ⟨_, rfl⟩
  refine ⟨max (max AS AA) (max AV (max 1 (2 * N0))), fun A hAA N hN hRec => ?_⟩
  have hAS : AS ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hAA
  have hAA' : AA ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hAA
  have hAV : AV ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAA
  have hA1 : 1 ≤ A := le_trans
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hAA
  have hA2 : (2 * N0 : ℝ) ≤ A := le_trans
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hAA
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Qs β A N := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hNN0 : N0 ≤ N := by
    have h1 : A ≤ Qs β A N := by
      have h := Real.one_le_rpow hNR (show 0 ≤ β by linarith)
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ A by linarith)
      rwa [mul_one] at this
    have h2 : (N0 : ℝ) ≤ N := by linarith [hRec.2]
    exact_mod_cast h2
  have hNS : NS ≤ N := le_trans (by rw [hN0]; exact le_max_left _ _) hNN0
  have hNA : NA ≤ N := le_trans
    (by rw [hN0]; exact le_trans (le_max_left _ _) (le_max_right _ _)) hNN0
  have hNV : NV ≤ N := le_trans
    (by rw [hN0]; exact le_trans (le_max_right _ _) (le_max_right _ _)) hNN0
  have hStr := hS A hAS N hNS hRec
  have hAv := hA' A hAA' N hNA hRec
  have hVa := hV A hAV N hNV hRec
  rw [← hQ] at hStr hAv hVa ⊢
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ⌊δ * bigD (Qs β A) N⌋₊ := ⟨_, rfl⟩
  rw [← hW] at hAv hVa
  obtain ⟨F, hF⟩ : ∃ F : LineEnv → ℝ, F = fun ω => (respS 0 ω 0 N 0 0).1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : LineEnv → ℝ, G = fun ω => (respS 0 ω 0 N 0 0).2 := ⟨_, rfl⟩
  obtain ⟨Fa, hFa⟩ : ∃ Fa : LineEnv → ℝ, Fa = fun ω => (avgS 0 ω N W).1 := ⟨_, rfl⟩
  obtain ⟨Ga, hGa⟩ : ∃ Ga : LineEnv → ℝ, Ga = fun ω => (avgS 0 ω N W).2 := ⟨_, rfl⟩
  have eF : ∀ ω, (respS 0 ω 0 N 0 0).1 = F ω := fun ω => by rw [hF]
  have eG : ∀ ω, (respS 0 ω 0 N 0 0).2 = G ω := fun ω => by rw [hG]
  have eFa : ∀ ω, (avgS 0 ω N W).1 = Fa ω := fun ω => by rw [hFa]
  have eGa : ∀ ω, (avgS 0 ω N W).2 = Ga ω := fun ω => by rw [hGa]
  simp only [eF, eG, eFa, eGa] at hAv hVa
  have hresp : ∀ a c : ℤ, Measurable fun ω => respS 0 ω 0 N a c := fun a c =>
    (hMeas 0 0 N a c).2.2
  have hFm : Measurable F := by rw [hF]; exact (hresp 0 0).fst
  have hGm : Measurable G := by rw [hG]; exact (hresp 0 0).snd
  have hFam : Measurable Fa := by
    rw [hFa]
    unfold avgS
    dsimp only
    exact (Finset.measurable_sum _ fun (a : ℕ) _ => Finset.measurable_sum _ fun (c : ℕ) _ =>
      (hresp (a : ℤ) (c : ℤ)).fst).div_const _
  have hGam : Measurable Ga := by
    rw [hGa]
    unfold avgS
    dsimp only
    exact (Finset.measurable_sum _ fun (a : ℕ) _ => Finset.measurable_sum _ fun (c : ℕ) _ =>
      (hresp (a : ℤ) (c : ℤ)).snd).div_const _
  have hsol := (hSol lam hlam).1
  -- the responses and their averages are bounded
  have havg : ∀ (f : ℕ → ℕ → ℝ), (∀ a ∈ Finset.range (W + 1), ∀ c ∈ Finset.range (W + 1),
      |f a c| ≤ 2 * (W : ℝ) + N) →
      |(∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1), f a c) / ((W : ℝ) + 1) ^ 2|
        ≤ 2 * (W : ℝ) + N := by
    intro f hf
    have hW1 : (0 : ℝ) < ((W : ℝ) + 1) ^ 2 := by positivity
    rw [abs_div, abs_of_pos hW1, div_le_iff₀ hW1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a ha => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c hc => hf a ha c hc)).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hbd : ∀ᵐ ω ∂lawLeft lam, (|F ω| ≤ N ∧ |G ω| ≤ N) ∧
      (|Fa ω| ≤ 2 * (W : ℝ) + N ∧ |Ga ω| ≤ 2 * (W : ℝ) + N) := by
    filter_upwards [hsol] with ω hω
    have hone : ∀ a ∈ Finset.range (W + 1), ∀ c ∈ Finset.range (W + 1),
        |(respS 0 ω 0 N a c).1| ≤ 2 * (W : ℝ) + N ∧
          |(respS 0 ω 0 N a c).2| ≤ 2 * (W : ℝ) + N := by
      intro a ha c hc
      have haW : (a : ℝ) ≤ W := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hcW : (c : ℝ) ≤ W := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
      have h := Lib_RespBound_abs hZero ω hω 0 N a c (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      simp only [Int.cast_natCast] at h
      exact ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := Lib_RespBound_abs hZero ω hω 0 N 0 0 le_rfl le_rfl
      simp only [Int.cast_zero, add_zero, zero_add, eF, eG] at h
      exact h
    · rw [← eFa]
      exact havg _ fun a ha c hc => (hone a ha c hc).1
    · rw [← eGa]
      exact havg _ fun a ha c hc => (hone a ha c hc).2
  have hsqint : ∀ (u : LineEnv → ℝ) (B : ℝ), Measurable u → (∀ᵐ ω ∂lawLeft lam, |u ω| ≤ B) →
      Integrable (fun ω => u ω ^ 2) (lawLeft lam) := by
    intro u B hu hb
    refine Integrable.of_bound (hu.pow_const 2).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  -- the second moment about the mean, through the average
  have hvar : ∀ (u ua : LineEnv → ℝ) (B Ba : ℝ), Measurable u → Measurable ua →
      (∀ᵐ ω ∂lawLeft lam, |u ω| ≤ B) → (∀ᵐ ω ∂lawLeft lam, |ua ω| ≤ Ba) →
      ∫ ω, (u ω - ∫ x, u x ∂lawLeft lam) ^ 2 ∂lawLeft lam
        ≤ 2 * (∫ ω, (ua ω - u ω) ^ 2 ∂lawLeft lam)
          + 2 * ∫ ω, (ua ω - ∫ x, ua x ∂lawLeft lam) ^ 2 ∂lawLeft lam := by
    intro u ua B Ba hu hua hb hba
    obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, u x ∂lawLeft lam := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = ∫ x, ua x ∂lawLeft lam := ⟨_, rfl⟩
    rw [← hm, ← hk]
    have hbk : ∀ z : ℝ, ∀ᵐ ω ∂lawLeft lam, |u ω - z| ≤ B + |z| := fun z => by
      filter_upwards [hb] with ω hω
      exact (abs_sub _ _).trans (by linarith)
    have i1 := hsqint (fun ω => u ω - m) _ (hu.sub_const _) (hbk m)
    have i2 := hsqint (fun ω => u ω - k) _ (hu.sub_const _) (hbk k)
    have i3 : Integrable (fun ω => (ua ω - u ω) ^ 2) (lawLeft lam) := by
      refine hsqint (fun ω => ua ω - u ω) (Ba + B) (hua.sub hu) ?_
      filter_upwards [hb, hba] with ω h1 h2
      exact (abs_sub _ _).trans (by linarith)
    have i4 : Integrable (fun ω => (ua ω - k) ^ 2) (lawLeft lam) := by
      refine hsqint (fun ω => ua ω - k) (Ba + |k|) (hua.sub_const _) ?_
      filter_upwards [hba] with ω h
      exact (abs_sub _ _).trans (by linarith)
    have iu : Integrable u (lawLeft lam) := Integrable.of_bound hu.aestronglyMeasurable B hb
    have hmin : ∫ ω, (u ω - m) ^ 2 ∂lawLeft lam ≤ ∫ ω, (u ω - k) ^ 2 ∂lawLeft lam := by
      have e : (fun ω => (u ω - k) ^ 2)
          = fun ω => (u ω - m) ^ 2 + (2 * (m - k) * (u ω - m) + (m - k) ^ 2) := by
        funext ω; ring
      have il : Integrable (fun ω => 2 * (m - k) * (u ω - m)) (lawLeft lam) :=
        (iu.sub (integrable_const m)).const_mul _
      have i5 : Integrable (fun ω => 2 * (m - k) * (u ω - m) + (m - k) ^ 2) (lawLeft lam) :=
        il.add (integrable_const _)
      have h0 : ∫ ω, (u ω - m) ∂lawLeft lam = 0 := by
        rw [integral_sub iu (integrable_const m), integral_const, probReal_univ, one_smul, hm,
          sub_self]
      rw [e, integral_add i1 i5, integral_add il (integrable_const _), integral_const_mul, h0,
        mul_zero, zero_add, integral_const, probReal_univ, one_smul]
      exact le_add_of_nonneg_right (sq_nonneg _)
    refine hmin.trans ?_
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i3.const_mul 2) (i4.const_mul 2)]
    refine integral_mono i2 ((i3.const_mul 2).add (i4.const_mul 2)) fun ω => ?_
    have := sq_nonneg (ua ω - u ω + (ua ω - k))
    nlinarith
  have hbF : ∀ᵐ ω ∂lawLeft lam, |F ω| ≤ N := hbd.mono fun _ h => h.1.1
  have hbG : ∀ᵐ ω ∂lawLeft lam, |G ω| ≤ N := hbd.mono fun _ h => h.1.2
  have hVF := hvar F Fa _ _ hFm hFam hbF (hbd.mono fun _ h => h.2.1)
  have hVG := hvar G Ga _ _ hGm hGam hbG (hbd.mono fun _ h => h.2.2)
  have hfm : fmean lam N = ∫ x, F x ∂lawLeft lam := by rw [hF]; rfl
  have hgm : gmean lam N = ∫ x, G x ∂lawLeft lam := by rw [hG]; rfl
  obtain ⟨X, hX⟩ : ∃ X : LineEnv → ℝ, X = fun ω => errS lam ω 0 N 0 0 := ⟨_, rfl⟩
  have hXe : ∀ ω, X ω = max |F ω - fmean lam N| |G ω - gmean lam N| := by
    intro ω
    rw [hX]
    simp only [errS, bigger, residS, Prod.fst_sub, Prod.snd_sub, Int.cast_zero, sub_self,
      zero_div, sub_zero, eF, eG]
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    rw [hXe]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hXm : Measurable X := by
    have : X = fun ω => max |F ω - fmean lam N| |G ω - gmean lam N| := funext hXe
    rw [this]
    exact (continuous_abs.measurable.comp (hFm.sub_const _)).max
      (continuous_abs.measurable.comp (hGm.sub_const _))
  have hiF : Integrable (fun ω => (F ω - fmean lam N) ^ 2) (lawLeft lam) := by
    refine hsqint (fun ω => F ω - fmean lam N) (N + |fmean lam N|) (hFm.sub_const _) ?_
    filter_upwards [hbF] with ω h
    exact (abs_sub _ _).trans (by linarith)
  have hiG : Integrable (fun ω => (G ω - gmean lam N) ^ 2) (lawLeft lam) := by
    refine hsqint (fun ω => G ω - gmean lam N) (N + |gmean lam N|) (hGm.sub_const _) ?_
    filter_upwards [hbG] with ω h
    exact (abs_sub _ _).trans (by linarith)
  have hXsq : ∀ ω, X ω ^ 2 ≤ (F ω - fmean lam N) ^ 2 + (G ω - gmean lam N) ^ 2 := by
    intro ω
    rw [hXe]
    rcases max_cases |F ω - fmean lam N| |G ω - gmean lam N| with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h, sq_abs]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hiX : Integrable (fun ω => X ω ^ 2) (lawLeft lam) := by
    refine Integrable.mono' (hiF.add hiG) (hXm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hXsq ω
  have hEX : ∫ ω, X ω ^ 2 ∂lawLeft lam ≤ Q ^ 2 / (100 * M) := by
    have h1 : ∫ ω, X ω ^ 2 ∂lawLeft lam
        ≤ (∫ ω, (F ω - fmean lam N) ^ 2 ∂lawLeft lam)
          + ∫ ω, (G ω - gmean lam N) ^ 2 ∂lawLeft lam := by
      rw [← integral_add hiF hiG]
      exact integral_mono hiX (hiF.add hiG) hXsq
    rw [← hfm] at hVF
    rw [← hgm] at hVG
    have h2 : (1 / (40 * M) * Q) ^ 2 ≤ Q ^ 2 / (1600 * M) := by
      have e : (1 / (40 * M) * Q) ^ 2 = Q ^ 2 / (1600 * M ^ 2) := by ring
      rw [e]
      have : M ≤ M ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have e1 : Q ^ 2 / (1600 * M) = Q ^ 2 / M * (1 / 1600) := by ring
    have e2 : 1 / (400 * M) * Q ^ 2 = Q ^ 2 / M * (1 / 400) := by ring
    have e3 : Q ^ 2 / (100 * M) = Q ^ 2 / M * (1 / 100) := by ring
    have h3 : 0 ≤ Q ^ 2 / M := by positivity
    linarith [hAv.1, hAv.2]
  -- the split of the exponential moment
  obtain ⟨Y, hY⟩ : ∃ Y : LineEnv → ℝ, Y = fun ω => X ω / Q := ⟨_, rfl⟩
  have hYm : Measurable Y := by rw [hY]; exact hXm.div_const _
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => by rw [hY]; exact div_nonneg (hX0 ω) hQ0.le
  have hiY : Integrable (fun ω => 20 * M * Y ω ^ 2) (lawLeft lam) := by
    have e : (fun ω => 20 * M * Y ω ^ 2) = fun ω => 20 * M / Q ^ 2 * X ω ^ 2 := by
      funext ω; rw [hY]; ring
    rw [e]; exact hiX.const_mul _
  have hEY : ∫ ω, 20 * M * Y ω ^ 2 ∂lawLeft lam ≤ 1 / 5 := by
    have e : (fun ω => 20 * M * Y ω ^ 2) = fun ω => 20 * M / Q ^ 2 * X ω ^ 2 := by
      funext ω; rw [hY]; ring
    rw [e, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hEX (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h2m : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * Y ω)) ∂lawLeft lam ≤ ENNReal.ofReal M := by
    have e : momS lam N (Q / 2) = ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * Y ω)) ∂lawLeft lam := by
      unfold momS
      refine lintegral_congr fun ω => ?_
      have : errS lam ω 0 N 0 0 / (Q / 2) = 2 * Y ω := by
        rw [hY, hX]; ring
      rw [this]
    rw [← e]
    exact hStr.trans (ENNReal.ofReal_le_ofReal (by rw [hM]; exact le_max_left _ _))
  have hmom : momS lam N Q = ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂lawLeft lam := by
    unfold momS
    refine lintegral_congr fun ω => ?_
    rw [hY, hX]
  have hc0 : (0 : ℝ) ≤ 1 / (5 * M) := by positivity
  have hm2 : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * Y ω)) :=
    (Real.measurable_exp.comp (hYm.const_mul 2)).ennreal_ofReal
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (Y ω))
      ≤ ENNReal.ofReal (3 / 2)
        + ENNReal.ofReal (1 / (5 * M)) * ENNReal.ofReal (Real.exp (2 * Y ω))
        + ENNReal.ofReal (20 * M * Y ω ^ 2) := by
    intro ω
    have h1 : 0 ≤ 1 / (5 * M) * Real.exp (2 * Y ω) := mul_nonneg hc0 (Real.exp_nonneg _)
    have h2 : 0 ≤ 20 * M * Y ω ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (by norm_num) h1,
      ← ENNReal.ofReal_add (add_nonneg (by norm_num) h1) h2]
    exact ENNReal.ofReal_le_ofReal (P1_NoRecord_exp _ _ (hY0 ω) hM1)
  have h15 : ENNReal.ofReal (1 / (5 * M)) * ENNReal.ofReal M = ENNReal.ofReal (1 / 5) := by
    rw [← ENNReal.ofReal_mul hc0]
    congr 1
    field_simp
  have hlast : ∫⁻ ω, ENNReal.ofReal (20 * M * Y ω ^ 2) ∂lawLeft lam ≤ ENNReal.ofReal (1 / 5) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hiY
      (Eventually.of_forall fun ω => by positivity)]
    exact ENNReal.ofReal_le_ofReal hEY
  rw [hmom]
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  have hm3 : Measurable fun ω => ENNReal.ofReal (3 / 2)
      + ENNReal.ofReal (1 / (5 * M)) * ENNReal.ofReal (Real.exp (2 * Y ω)) :=
    measurable_const.add (hm2.const_mul _)
  rw [lintegral_add_left hm3, lintegral_add_left measurable_const, lintegral_const, measure_univ,
    mul_one,
    lintegral_const_mul _ hm2]
  refine lt_of_le_of_lt (add_le_add (add_le_add le_rfl
    (mul_le_mul le_rfl h2m bot_le bot_le)) hlast) ?_
  rw [h15, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_ofNat,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

end ArwHyper
