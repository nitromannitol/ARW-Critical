/-
`RatMeanPiece` (l.1855-1865 of the source): the sum over the paths is split by the value `x` of
`X_j`; for each `x` the two logarithms are bounded by `TiltLog`, and the sum of the terms in `1/x`
is bounded by `InverseMean`.
-/
import PairedD1.Parity.TiltLog

open scoped ENNReal NNReal

namespace ArwPaired

open Parity Parity.LogCostCut

namespace RatMeanProof

/-- A summable family, summed along the fibres of a map to `ℕ`. -/
lemma split {ι : Type*} {F : ι → ℝ} (hF : Summable F) (e : ι → ℕ) :
    HasSum (fun x => ∑' i, if e i = x then F i else 0) (∑' i, F i) := by
  have h1 : HasSum (F ∘ Equiv.sigmaFiberEquiv e) (∑' i, F i) :=
    (Equiv.sigmaFiberEquiv e).hasSum_iff.2 hF.hasSum
  refine h1.sigma fun x => ?_
  have h2 := (h1.summable.sigma_factor x).hasSum
  convert h2 using 1
  rw [show (∑' c : {i // e i = x}, (F ∘ Equiv.sigmaFiberEquiv e) ⟨x, c⟩) =
      ∑' c : ({i | e i = x} : Set ι), F c from rfl, tsum_subtype]
  exact tsum_congr fun i => by simp [Set.indicator_apply]

end RatMeanProof

open TiltLog RatMeanProof

theorem RatMeanPiece_holds : RatMeanPiece := by
  classical
  intro hdom htilt hinv
  obtain ⟨C, hC, hT⟩ := TiltLog.bounds htilt
  obtain ⟨D, hD, hI⟩ := hinv
  refine ⟨C + 2 * C * D, by positivity, fun k hk s j hj hjs f hsum => ?_⟩
  set P := (extinctionProb k s).toReal with hP
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hq : (0 : ℝ) < (s : ℝ) - j := by
    have : (j : ℝ) < s := by exact_mod_cast hjs
    linarith
  set A : ℝ := 1 / (j : ℝ) + 1 / ((s : ℝ) - j) with hA
  have A0 : 0 ≤ A := by positivity
  have hpos : ∀ X : Fin (s + 1) → ℕ, ExtinctAt k s X → 1 ≤ pathVal X j :=
    fun X h => pathVal_pos h hjs
  -- the mean of `1 / X_j`
  have hQle : ∀ X : Fin (s + 1) → ℕ, ext k s X / pathVal X j ≤ ext k s X := by
    intro X
    by_cases h : ExtinctAt k s X
    · exact div_le_self (ext_nonneg k s X) (by exact_mod_cast hpos X h)
    · simp [ext, h]
  have hQsum : Summable (fun X : Fin (s + 1) → ℕ => ext k s X / pathVal X j) :=
    Summable.of_nonneg_of_le
      (fun X => div_nonneg (ext_nonneg k s X) (Nat.cast_nonneg _)) hQle
      (hasSum_ext k s).summable
  set Q := ∑' X : Fin (s + 1) → ℕ, ext k s X / pathVal X j with hQdef
  have hQ : Q ≤ D * A * P := by
    have hjs' : j < s + 1 := by omega
    have hI' := hI k hk s ⟨j, hjs'⟩ hj hjs
    have e : ∀ X : Fin (s + 1) → ℕ,
        ext k s X / pathVal X j = (inverseTerm k s ⟨j, hjs'⟩ X).toReal := by
      intro X
      unfold ext inverseTerm
      rw [pathVal, dite_eq_left hjs']
      split_ifs <;> simp
    have hfin : ∀ X : Fin (s + 1) → ℕ, inverseTerm k s ⟨j, hjs'⟩ X ≠ ⊤ := by
      intro X
      unfold inverseTerm
      split_ifs with h
      · refine ENNReal.div_ne_top ENNReal.coe_ne_top ?_
        have := hpos X h
        rw [pathVal, dite_eq_left hjs'] at this
        exact_mod_cast (show X ⟨j, hjs'⟩ ≠ 0 by omega)
      · exact ENNReal.zero_ne_top
    have hDA : 0 ≤ D * A := by positivity
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (extinct_ne_top k s)) hI'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDA, ENNReal.tsum_toReal_eq hfin] at h
    rw [hQdef, tsum_congr e]
    exact h
  -- the bound on the paths with `X_j = x`
  have hx : ∀ x : ℕ,
      -(C * A * (∑' X : Fin (s + 1) → ℕ, if pathVal X j = x then ext k s X else 0) +
        2 * C * (∑' X : Fin (s + 1) → ℕ,
          if pathVal X j = x then ext k s X / pathVal X j else 0)) ≤
        ∑' X : Fin (s + 1) → ℕ, if pathVal X j = x then ratWeight k s f j X else 0 := by
    intro x
    have hM : (∑' X : Fin (s + 1) → ℕ, if pathVal X j = x then ext k s X else 0) =
        ∑' X, fib k s j x X := by
      refine tsum_congr fun X => ?_
      by_cases h1 : pathVal X j = x <;> by_cases h2 : ExtinctAt k s X <;> simp [ext, fib, h1, h2]
    have hN : (∑' X : Fin (s + 1) → ℕ,
        if pathVal X j = x then ext k s X / pathVal X j else 0) =
          (∑' X, fib k s j x X) / x := by
      rw [← tsum_div_const]
      refine tsum_congr fun X => ?_
      by_cases h1 : pathVal X j = x <;> by_cases h2 : ExtinctAt k s X <;> simp [ext, fib, h1, h2]
    rw [hM, hN]
    have hfib := summable_fib k s j x
    set M := ∑' X, fib k s j x X with hMdef
    have M0 : 0 ≤ M := tsum_nonneg (fib_nonneg k s j x)
    have hrhs : 0 ≤ C * A * M + 2 * C * (M / x) := by
      have h1 : 0 ≤ C * A * M := mul_nonneg (mul_nonneg hC.le A0) M0
      have h2 : 0 ≤ 2 * C * (M / x) :=
        mul_nonneg (by positivity) (div_nonneg M0 (Nat.cast_nonneg _))
      linarith
    by_cases hx0 : x = 0
    · have : ∀ X : Fin (s + 1) → ℕ,
          (if pathVal X j = x then ratWeight k s f j X else 0) = 0 := by
        intro X
        split_ifs with h1
        · have h2 : ¬ExtinctAt k s X := fun h => by
            have := hpos X h
            omega
          simp [ratWeight, h2]
        · rfl
      rw [tsum_congr this, tsum_zero]
      linarith
    have hx1 : 1 ≤ x := by omega
    by_cases hpar : (x : ZMod 2) = f j
    · have : ∀ X : Fin (s + 1) → ℕ,
          (if pathVal X j = x then ratWeight k s f j X else 0) = 0 := by
        intro X
        split_ifs with h1
        · have h2 : ratTerm f j X = 0 := by
            unfold ratTerm
            rw [ite_eq_right (by rw [h1]; exact not_not.2 hpar)]
          simp [ratWeight, h2]
        · rfl
      rw [tsum_congr this, tsum_zero]
      linarith
    have hxr : (0 : ℝ) < x := by exact_mod_cast hx1
    have hF : ∀ X : Fin (s + 1) → ℕ,
        (if pathVal X j = x then ratWeight k s f j X else 0) =
          fib k s j x X *
            (Real.log (((x : ℝ) + pathVal X (j - 1)) / (2 * ((x : ℝ) + 1))) +
              Real.log (((x : ℝ) + pathVal X (j + 1)) / (2 * x))) := by
      intro X
      by_cases h1 : pathVal X j = x
      · by_cases h2 : ExtinctAt k s X
        · simp [ratWeight, ratTerm, fib, h1, h2, hpar]
        · simp [ratWeight, fib, h1, h2]
      · simp [fib, h1]
    have hFs : Summable (fun X : Fin (s + 1) → ℕ =>
        if pathVal X j = x then ratWeight k s f j X else 0) := by
      refine Summable.of_norm_bounded hsum.norm fun X => ?_
      split_ifs <;> simp
    have hFs' := hFs.congr hF
    rw [tsum_congr hF]
    set L := Real.log (((x : ℝ) + 1) / x) with hLdef
    set g1 : (Fin (s + 1) → ℕ) → ℝ :=
      fun X => Real.log (((x : ℝ) + pathVal X (j + 1)) / x) with hg1
    set g2 : (Fin (s + 1) → ℕ) → ℝ :=
      fun X => Real.log (((x : ℝ) + pathVal X (j - 1)) / x) with hg2
    have hg0 : ∀ y : ℕ, 0 ≤ Real.log (((x : ℝ) + y) / x) := fun y => by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hxr]
      have := Nat.cast_nonneg (α := ℝ) y
      linarith
    have e2 : ∀ y : ℕ, Real.log (((x : ℝ) + y) / (2 * x)) =
        Real.log (((x : ℝ) + y) / x) - Real.log 2 := by
      intro y
      have h0 : ((x : ℝ) + y) / x ≠ 0 := (div_pos (by positivity) hxr).ne'
      rw [show ((x : ℝ) + y) / (2 * x) = ((x : ℝ) + y) / x / 2 by field_simp,
        Real.log_div h0 two_ne_zero]
    have e3 : ∀ y : ℕ, Real.log (((x : ℝ) + y) / (2 * ((x : ℝ) + 1))) =
        Real.log (((x : ℝ) + y) / x) - Real.log 2 - L := by
      intro y
      have h0 : ((x : ℝ) + y) / x ≠ 0 := (div_pos (by positivity) hxr).ne'
      have h1 : ((x : ℝ) + 1) / x ≠ 0 := (div_pos (by positivity) hxr).ne'
      rw [show ((x : ℝ) + y) / (2 * ((x : ℝ) + 1)) =
          ((x : ℝ) + y) / x / (2 * (((x : ℝ) + 1) / x)) by field_simp,
        Real.log_div h0 (mul_ne_zero two_ne_zero h1), Real.log_mul two_ne_zero h1]
      ring
    have h12 : Summable (fun X => fib k s j x X * g1 X + fib k s j x X * g2 X) := by
      refine (hFs'.add (hfib.mul_left (2 * Real.log 2 + L))).congr fun X => ?_
      rw [e2, e3]
      simp only [hg1, hg2]
      ring
    have h1s : Summable (fun X => fib k s j x X * g1 X) :=
      Summable.of_nonneg_of_le (fun X => mul_nonneg (fib_nonneg k s j x X) (hg0 _))
        (fun X => le_add_of_nonneg_right (mul_nonneg (fib_nonneg k s j x X) (hg0 _))) h12
    have h2s : Summable (fun X => fib k s j x X * g2 X) :=
      Summable.of_nonneg_of_le (fun X => mul_nonneg (fib_nonneg k s j x X) (hg0 _))
        (fun X => le_add_of_nonneg_left (mul_nonneg (fib_nonneg k s j x X) (hg0 _))) h12
    obtain ⟨hnext, hprev⟩ := hdom k hk s j x hj hjs hx1
    have b1 := (hT k s j x (j + 1) (s - j) hx1 (by omega) hnext h1s).1
    have b2 := (hT k s j x (j - 1) j hx1 hj hprev h2s).2
    rw [Nat.cast_sub hjs.le] at b1
    have s1 : Summable (fun X : Fin (s + 1) → ℕ =>
        fib k s j x X * Real.log (((x : ℝ) + pathVal X (j + 1)) / (2 * x))) := by
      refine (h1s.sub (hfib.mul_left (Real.log 2))).congr fun X => ?_
      rw [e2]
      simp only [hg1]
      ring
    have s2 : Summable (fun X : Fin (s + 1) → ℕ =>
        fib k s j x X * Real.log (((x : ℝ) + pathVal X (j - 1)) / (2 * ((x : ℝ) + 1)))) := by
      refine (h2s.sub (hfib.mul_left (Real.log 2 + L))).congr fun X => ?_
      rw [e3]
      simp only [hg2]
      ring
    have e4 : (∑' X : Fin (s + 1) → ℕ, fib k s j x X *
          (Real.log (((x : ℝ) + pathVal X (j - 1)) / (2 * ((x : ℝ) + 1))) +
            Real.log (((x : ℝ) + pathVal X (j + 1)) / (2 * x)))) =
        (∑' X : Fin (s + 1) → ℕ,
            fib k s j x X * Real.log (((x : ℝ) + pathVal X (j - 1)) / (2 * ((x : ℝ) + 1)))) +
          ∑' X : Fin (s + 1) → ℕ,
            fib k s j x X * Real.log (((x : ℝ) + pathVal X (j + 1)) / (2 * x)) := by
      rw [← Summable.tsum_add s2 s1]
      exact tsum_congr fun X => mul_add _ _ _
    rw [e4]
    have key : -(C * A * M + 2 * C * (M / x)) =
        -C * (1 / (j : ℝ) + 1 / (x : ℝ)) * M +
          -C * (1 / ((s : ℝ) - j) + 1 / (x : ℝ)) * M := by
      rw [hA]; ring
    rw [key]
    exact add_le_add b2 b1
  have hsumM := split (hasSum_ext k s).summable (fun X : Fin (s + 1) → ℕ => pathVal X j)
  rw [(hasSum_ext k s).tsum_eq, ← hP] at hsumM
  have hsumN := split hQsum (fun X : Fin (s + 1) → ℕ => pathVal X j)
  rw [← hQdef] at hsumN
  have h := hasSum_le hx ((hsumM.mul_left (C * A)).add (hsumN.mul_left (2 * C))).neg
    (split hsum (fun X : Fin (s + 1) → ℕ => pathVal X j))
  have hQ' := mul_le_mul_of_nonneg_left hQ (show (0 : ℝ) ≤ 2 * C by positivity)
  linarith

end ArwPaired

#print axioms ArwPaired.RatMeanPiece_holds
