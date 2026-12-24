import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import ArwDensity.DensityConjectureFinal

/-!
Line 837: the number of terminal sleepers at zero source. The two stacks are shifted so that the
sample at zero source and zero input becomes a sample at the balanced source with second input
`-Δ(j)`; the box bound is applied in each of the shifted copies.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal

namespace ArwHyper

theorem ZeroCountStmt_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  by_cases hm : 0 < m
  · simp only [resp, respS, outS, dite_eq_left hm]
    rfl
  · simp only [resp, respS, outS, dite_eq_right hm]

theorem ZeroCountStmt_balanced (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (l : ℤ) :
    |(0 : ℤ → ℤ) l - balanced ρ 0 l| ≤ 1 := by
  have e : ((l : ℝ) - 1) * ρ + 0 = ((l : ℝ) * ρ + 0) - ρ := by ring
  have hmono : ⌊((l : ℝ) - 1) * ρ + 0⌋ ≤ ⌊(l : ℝ) * ρ + 0⌋ :=
    Int.floor_le_floor (by rw [e]; linarith)
  have hstep : ⌊(l : ℝ) * ρ + 0⌋ ≤ ⌊((l : ℝ) - 1) * ρ + 0⌋ + 1 := by
    rw [← Int.floor_add_one]
    exact Int.floor_le_floor (by rw [e]; linarith)
  rw [Pi.zero_apply, zero_sub, abs_neg, abs_le]
  unfold balanced
  omega

theorem ZeroCountStmt_sum (ρ : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.Ioc (0 : ℤ) (n : ℤ), balanced ρ 0 s = ⌊(n : ℝ) * ρ⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ)
        = insert ((n : ℤ) + 1) (Finset.Ioc (0 : ℤ) (n : ℤ)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp), ih]
    unfold balanced
    push_cast
    simp only [add_sub_cancel_right, add_zero]
    ring

theorem ZeroCountStmt_scales (lam : Model) (β K A : ℝ) (hK : 0 < K) (hKA : K ≤ A)
    (hmom : ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (errZero lam θ ω n / (K * (n : ℝ) ^ β))) ∂lawLeft lam ≤ 2)
    (n : ℕ) : ScalesUpTo lam β β (fun m : ℕ => A * (m : ℝ) ^ β) n := by
  have hA : 0 < A := lt_of_lt_of_le hK hKA
  have hpow : ∀ m : ℕ, 1 ≤ m → 0 < (m : ℝ) ^ β := fun m hm =>
    Real.rpow_pos_of_pos (by exact_mod_cast hm) β
  refine ⟨fun m hm _ => mul_pos hA (hpow m hm), ?_, ?_⟩
  · intro k m hk hkm _
    have e : A * (k : ℝ) ^ β / (A * (m : ℝ) ^ β) = ((k : ℝ) / m) ^ β := by
      rw [mul_div_mul_left _ _ hA.ne', Real.div_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg m)]
    exact ⟨e.ge, e.le⟩
  · intro m hm _ θ
    refine le_trans (lintegral_mono fun ω => ?_) (hmom m hm θ)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hz : 0 ≤ errZero lam θ ω m := le_trans (abs_nonneg _) (le_max_left _ _)
    exact div_le_div_of_nonneg_left hz (mul_pos hK (hpow m hm))
      (mul_le_mul_of_nonneg_right hKA (hpow m hm).le)

theorem ZeroCountStmt_holds (𝓜 : Set Model) : ZeroCountStmt 𝓜 := by
  intro hWalk hShiftLaw hShoot hBox _ lam β hlam hβ0 hβ hHB
  obtain ⟨K, hK, hmom⟩ := hHB
  obtain ⟨cs, Cs, hcs, hCs, hshoot⟩ := hShoot
  obtain ⟨Cb, hCb, hbox⟩ := hBox lam β β hlam hβ0 le_rfl (by linarith)
  set H : ℝ := max 1 Cs with hHdef
  have hH1 : 1 ≤ H := le_max_left _ _
  have hHC : Cs ≤ H := le_max_right _ _
  obtain ⟨Q0, hbox'⟩ := hbox H hH1
  set A : ℝ := max (max K Q0) 1 with hAdef
  have hKA : K ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have hQA : Q0 ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA1 : 1 ≤ A := le_max_right _ _
  set L : ℝ := Real.log (2 + H) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  set C : ℝ := max (2 * Cb * (1 + L) * A + 1) (Cs + 9) with hCdef
  have hC1 : 2 * Cb * (1 + L) * A + 1 ≤ C := le_max_left _ _
  have hC2 : Cs + 9 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  refine ⟨min cs 1, C, lt_min hcs one_pos, hC0, ?_⟩
  intro n hn t ht htn
  set ρ : ℝ := lam.rho with hρdef
  have hρ0 : 0 ≤ ρ := lam.nonneg
  have hρ1 : ρ ≤ 1 := by
    have := lam.le_one
    exact_mod_cast this
  set h : ℤ → ℤ := balanced ρ 0 with hhdef
  have hh : ∀ l, |(0 : ℤ → ℤ) l - h l| ≤ 1 := ZeroCountStmt_balanced ρ hρ0 hρ1
  set Q : ℕ → ℝ := fun m : ℕ => A * (m : ℝ) ^ β with hQdef
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnβ : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow hnR hβ0.le
  have hQn : 1 ≤ Q n := one_le_mul_of_one_le_of_one_le hA1 hnβ
  have hQ1 : Q0 ≤ Q 1 := by
    simp only [hQdef, Nat.cast_one, Real.one_rpow, mul_one]
    exact hQA
  have hsc : ScalesUpTo lam β β Q n := ZeroCountStmt_scales lam β K A hK hKA hmom n
  set E : Set LineEnv := {ω | ∃ a c : ℤ, |(a : ℝ) - 0| ≤ H * t * ((n + 1) * Q n) ∧
      |(c : ℝ) - 0| ≤ H * t * ((n + 1) * Q n) ∧
      Cb * (t + L) * Q n < resAt lam 0 ω 0 n a c} with hEdef
  have hR0 : 0 ≤ H * t * ((n + 1) * Q n) := by
    have : 0 ≤ Q n := by linarith
    have : 0 ≤ H := by linarith
    have : 0 ≤ t := by linarith
    positivity
  have h0R : |(0 : ℝ)| ≤ H * t * ((n + 1) * Q n) := by
    rw [abs_zero]
    exact hR0
  have hE : lawLeft lam E ≤ ENNReal.ofReal (Real.exp (-t)) :=
    hbox' n Q hn hsc hQ1 0 t 0 0 ht h0R h0R
  set W : ℤ → LineEnv → LineEnv := fun j => shiftEnv h 0 0 n j j with hWdef
  have hW : ∀ j, lawLeft lam (W j ⁻¹' E) ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro j
    have hmp := (hShiftLaw lam hlam h 0 0 n j j).2
    refine le_trans (Measure.le_map_apply hmp.measurable.aemeasurable E) ?_
    rw [hmp.map_eq]
    exact hE
  set Bad : Set LineEnv := {ω | ¬ ∃ j : ℤ, |j| ≤ 4 * (n : ℤ) ∧
      |(shootEnd n j h 0 ω : ℝ)| ≤ Cs * (n + 1) * t} with hBaddef
  have hBad : lawLeft lam Bad ≤ ENNReal.ofReal (Cs * (n + 1) * Real.exp (-(cs * t))) :=
    hshoot lam hlam n hn h 0 hh t ht htn
  set J : Finset ℤ := Finset.Icc (-(4 * (n : ℤ))) (4 * (n : ℤ)) with hJdef
  have hae : ∀ᵐ ω ∂lawLeft lam, ∀ j : ℤ, ∀ u m : ℕ, 1 ≤ m → u + m ≤ n → ∀ a c : ℤ,
      respS 0 ω u m (a + dlt h 0 0 j j ω u - fluxAt h 0 0 j u) (c + dlt h 0 0 j j ω (u + m))
        = respS h (shiftEnv h 0 0 n j j ω) u m a c
          + (-(fluxAt h 0 0 j u : ℝ), (fluxAt h 0 0 j (u + m) : ℝ)) :=
    ae_all_iff.2 fun j => hWalk lam hlam n j j h 0
  have hsub : {ω : LineEnv | C * t * (n : ℝ) ^ β
        < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - ρ * n|}
      ≤ᵐ[lawLeft lam] (Bad ∪ ⋃ j ∈ J, W j ⁻¹' E : Set LineEnv) := by
    filter_upwards [hae] with ω hω
    intro hbig
    change ω ∈ Bad ∪ ⋃ j ∈ J, W j ⁻¹' E
    change C * t * (n : ℝ) ^ β
      < |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - ρ * n| at hbig
    by_contra hno
    rw [Set.mem_union, not_or] at hno
    obtain ⟨hgood, hcov⟩ := hno
    have hex : ∃ j : ℤ, |j| ≤ 4 * (n : ℤ) ∧
        |(shootEnd n j h 0 ω : ℝ)| ≤ Cs * (n + 1) * t := not_not.1 hgood
    obtain ⟨j, hj, hΔ⟩ := hex
    have hjJ : j ∈ J := by
      rw [hJdef, Finset.mem_Icc]
      exact abs_le.1 hj
    have hnE : W j ω ∉ E := fun hm => hcov (Set.mem_iUnion₂.2 ⟨j, hjJ, hm⟩)
    set D : ℤ := shootEnd n j h 0 ω with hDdef
    have hΔR : |(D : ℝ)| ≤ H * t * ((n + 1) * Q n) := by
      refine le_trans hΔ ?_
      have h1 : Cs * (n + 1) * t = Cs * t * ((n + 1) * 1) := by ring
      rw [h1]
      have ht0 : 0 ≤ t := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hHC ht0)
        (mul_le_mul_of_nonneg_left hQn (by positivity)) (by positivity)
        (mul_nonneg (by linarith) ht0)
    have hres : resAt lam 0 (W j ω) 0 n 0 (-D) ≤ Cb * (t + L) * Q n := by
      by_contra hlt
      apply hnE
      refine ⟨0, -D, ?_, ?_, not_le.1 hlt⟩
      · rw [Int.cast_zero, sub_zero]
        exact h0R
      · rw [sub_zero, Int.cast_neg, abs_neg]
        exact hΔR
    have hflux0 : fluxAt h 0 0 j 0 = j := by simp [fluxAt]
    have hfluxn : fluxAt h 0 0 j n = j + ⌊(n : ℝ) * ρ⌋ := by
      unfold fluxAt
      simp only [zero_add, Pi.zero_apply, zero_sub]
      rw [Finset.sum_neg_distrib, sub_neg_eq_add, hhdef, ZeroCountStmt_sum]
    have hw := hω j 0 n hn (by omega) 0 (-D)
    have hd0 : dlt h 0 0 j j ω 0 = j := rfl
    have hdn : dlt h 0 0 j j ω n = D := rfl
    simp only [zero_add, Nat.cast_zero] at hw
    rw [hd0, hflux0, hdn, hfluxn, sub_self, neg_add_cancel] at hw
    have hw1 := congrArg Prod.fst hw
    have hw2 := congrArg Prod.snd hw
    simp only [Prod.fst_add, Prod.snd_add] at hw1 hw2
    unfold resAt at hres
    rw [ZeroCountStmt_resp, ← hρdef, ← hhdef] at hres
    have hWj : W j ω = shiftEnv h 0 0 n j j ω := rfl
    rw [← hWj] at hw1 hw2
    set F : ℝ := (respS h (W j ω) 0 n 0 (-D)).1 with hFdef
    set G : ℝ := (respS h (W j ω) 0 n 0 (-D)).2 with hGdef
    have hF := le_trans (le_max_left _ _) hres
    have hG := le_trans (le_max_right _ _) hres
    set e : ℝ := (D : ℝ) / (n + 1) with hedef
    have eF : (((0 : ℤ) : ℝ) - ((-D : ℤ) : ℝ)) / (n + 1) = e := by
      rw [hedef]; push_cast; ring
    have eG : (((-D : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) / (n + 1) = -e := by
      rw [hedef]; push_cast; ring
    rw [eF] at hF
    rw [eG, sub_neg_eq_add] at hG
    have hfl1 := Int.floor_le ((n : ℝ) * ρ)
    have hfl2 := Int.lt_floor_add_one ((n : ℝ) * ρ)
    have htot : |(respS 0 ω 0 n 0 0).1 + (respS 0 ω 0 n 0 0).2 - ρ * n|
        ≤ 2 * (Cb * (t + L) * Q n) + 1 := by
      have hcomm : ρ * (n : ℝ) = (n : ℝ) * ρ := mul_comm _ _
      rw [hw1, hw2, hcomm, abs_le]
      rw [abs_le] at hF hG
      push_cast
      constructor <;> linarith [hF.1, hF.2, hG.1, hG.2]
    have htn1 : 1 ≤ t * (n : ℝ) ^ β := one_le_mul_of_one_le_of_one_le ht hnβ
    have htL : t + L ≤ (1 + L) * t := by nlinarith
    have hfin : 2 * (Cb * (t + L) * Q n) + 1 ≤ C * t * (n : ℝ) ^ β := by
      have h1 : Cb * (t + L) * Q n ≤ Cb * ((1 + L) * t) * Q n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htL hCb.le) (by linarith)
      have h2 : 2 * (Cb * ((1 + L) * t) * Q n) + 1
          ≤ (2 * Cb * (1 + L) * A + 1) * (t * (n : ℝ) ^ β) := by
        have h3 : (2 * Cb * (1 + L) * A + 1) * (t * (n : ℝ) ^ β)
            = 2 * (Cb * ((1 + L) * t) * Q n) + t * (n : ℝ) ^ β := by
          simp only [hQdef]; ring
        rw [h3]; linarith
      have h4 : (2 * Cb * (1 + L) * A + 1) * (t * (n : ℝ) ^ β) ≤ C * (t * (n : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right hC1 (by linarith)
      rw [mul_assoc C]
      linarith
    exact absurd hbig (not_lt.2 (le_trans htot hfin))
  refine le_trans (measure_mono_ae hsub) (le_trans (measure_union_le _ _) ?_)
  have hU : lawLeft lam (⋃ j ∈ J, W j ⁻¹' E)
      ≤ ENNReal.ofReal ((8 * n + 1) * Real.exp (-t)) := by
    refine le_trans (measure_biUnion_finset_le J _)
      (le_trans (Finset.sum_le_sum fun j _ => hW j) ?_)
    have hcard : J.card = 8 * n + 1 := by
      rw [hJdef, Int.card_Icc]
      omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 8 * n + 1)]
    apply le_of_eq
    congr 1
    rw [show (8 * (n : ℝ) + 1) = ((8 * n + 1 : ℕ) : ℝ) by push_cast; ring,
      ENNReal.ofReal_natCast]
  refine le_trans (add_le_add hBad hU) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht0 : 0 ≤ t := by linarith
  have e1 : Real.exp (-(cs * t)) ≤ Real.exp (-(min cs 1 * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) ht0))
  have e2 : Real.exp (-t) ≤ Real.exp (-(min cs 1 * t)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right (min_le_right cs 1) ht0
    linarith
  set X := Real.exp (-(min cs 1 * t)) with hXdef
  have hX : 0 < X := Real.exp_pos _
  have h1 : Cs * (n + 1) * Real.exp (-(cs * t)) ≤ Cs * (n + 1) * X :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have h2 : (8 * (n : ℝ) + 1) * Real.exp (-t) ≤ 8 * ((n : ℝ) + 1) * X :=
    mul_le_mul (by linarith) e2 (Real.exp_pos _).le (by positivity)
  have h3 : (Cs + 8) * ((n : ℝ) + 1) * X ≤ C * ((n : ℝ) + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hX.le
  linarith

end ArwHyper
