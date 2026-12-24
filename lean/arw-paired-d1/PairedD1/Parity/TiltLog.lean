/-
The two logarithmic means under a law that dominates the tilt (l.1855-1862 of the source): for
`x, h ≥ 1`, the means of `log((x+Y)/(2x))` and of `log((x+Y)/(2(x+1)))` are at least
`-C (1/h + 1/x)`. Here `Y` is the state at time `n` on the paths from `k` that die out at time `s`
and have `X_j = x`, and both means are written without normalization.
-/
import PairedD1.Parity.LogCostCut

open scoped ENNReal NNReal

namespace ArwPaired

open Parity Parity.LogCostCut

namespace TiltLog

/-- The weight of a path from `k` that dies out at time `s`, and `0` for other paths. -/
noncomputable def ext (k s : ℕ) (X : Fin (s + 1) → ℕ) : ℝ := by
  classical
  exact if ExtinctAt k s X then (pathWeight s X : ℝ) else 0

/-- The weight of a path from `k` that dies out at time `s` and has `X_j = x`. -/
noncomputable def fib (k s j x : ℕ) (X : Fin (s + 1) → ℕ) : ℝ := by
  classical
  exact if ExtinctAt k s X ∧ pathVal X j = x then (pathWeight s X : ℝ) else 0

lemma ext_nonneg (k s : ℕ) (X : Fin (s + 1) → ℕ) : 0 ≤ ext k s X := by
  unfold ext; split_ifs <;> simp

lemma fib_nonneg (k s j x : ℕ) (X : Fin (s + 1) → ℕ) : 0 ≤ fib k s j x X := by
  unfold fib; split_ifs <;> simp

lemma fib_le (k s j x : ℕ) (X : Fin (s + 1) → ℕ) : fib k s j x X ≤ ext k s X := by
  unfold fib ext
  split_ifs with h h'
  · exact le_rfl
  · exact absurd h.1 h'
  · exact NNReal.coe_nonneg _
  · exact le_rfl

lemma extinct_ne_top (k s : ℕ) : extinctionProb k s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (extinct_le k s)

lemma hasSum_ext (k s : ℕ) : HasSum (ext k s) (extinctionProb k s).toReal := by
  classical
  have e : ∀ X : Fin (s + 1) → ℕ, ext k s X =
      (if ExtinctAt k s X then (pathWeight s X : ℝ≥0∞) else 0).toReal := by
    intro X
    unfold ext
    split_ifs <;> simp
  have hs : Summable (ext k s) := by
    rw [funext e]
    refine ENNReal.summable_toReal ?_
    have h := extinct_ne_top k s
    rw [extinctionProb] at h
    exact h
  have hv : ∑' X, ext k s X = (extinctionProb k s).toReal := by
    rw [tsum_congr e, ← ENNReal.tsum_toReal_eq (fun X => by split_ifs <;> simp), extinctionProb]
  exact hv ▸ hs.hasSum

lemma summable_fib (k s j x : ℕ) : Summable (fib k s j x) :=
  Summable.of_nonneg_of_le (fib_nonneg k s j x) (fib_le k s j x) (hasSum_ext k s).summable

lemma nbrMass_eq (k s j x n : ℕ) (g : ℕ → ℝ≥0∞) :
    nbrMass k s j x n g = ∑' X, ENNReal.ofReal (fib k s j x X) * g (pathVal X n) := by
  unfold nbrMass fib
  refine tsum_congr fun X => ?_
  split_ifs <;> simp

theorem bounds (htilt : TiltMean) : ∃ C : ℝ, 0 < C ∧ ∀ k s j x n h : ℕ, 1 ≤ x → 1 ≤ h →
    Dominates k s j x n h →
    Summable (fun X : Fin (s + 1) → ℕ =>
      fib k s j x X * Real.log (((x : ℝ) + pathVal X n) / x)) →
    -C * (1 / (h : ℝ) + 1 / (x : ℝ)) * ∑' X, fib k s j x X ≤
        ∑' X : Fin (s + 1) → ℕ,
          fib k s j x X * Real.log (((x : ℝ) + pathVal X n) / (2 * x)) ∧
      -C * (1 / (h : ℝ) + 1 / (x : ℝ)) * ∑' X, fib k s j x X ≤
        ∑' X : Fin (s + 1) → ℕ,
          fib k s j x X * Real.log (((x : ℝ) + pathVal X n) / (2 * ((x : ℝ) + 1))) := by
  obtain ⟨C, hC, hm⟩ := htilt
  refine ⟨C + 1, by linarith, fun k s j x n h hx hh hdom hsum => ?_⟩
  obtain ⟨hS, -, -, -, -, hSlog, hlow⟩ := hm x h hx hh
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have ht0 : ∀ y, 0 ≤ tiltWeight x h y := fun y =>
    mul_nonneg (NNReal.coe_nonneg _)
      (pow_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) _)
  set g : ℕ → ℝ := fun y => Real.log (((x : ℝ) + y) / x) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hxr]
    have := Nat.cast_nonneg (α := ℝ) y
    linarith
  have hgm : Monotone (fun y => ENNReal.ofReal (g y)) := by
    intro a b hab
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  have e2 : ∀ y : ℕ, Real.log (((x : ℝ) + y) / (2 * x)) = g y - Real.log 2 := by
    intro y
    have h0 : ((x : ℝ) + y) / x ≠ 0 := (div_pos (by positivity) hxr).ne'
    rw [show ((x : ℝ) + y) / (2 * x) = ((x : ℝ) + y) / x / 2 by field_simp,
      Real.log_div h0 two_ne_zero]
  have e3 : ∀ y : ℕ, Real.log (((x : ℝ) + y) / (2 * ((x : ℝ) + 1))) =
      g y - Real.log 2 - Real.log (((x : ℝ) + 1) / x) := by
    intro y
    have h0 : ((x : ℝ) + y) / x ≠ 0 := (div_pos (by positivity) hxr).ne'
    have h1 : ((x : ℝ) + 1) / x ≠ 0 := (div_pos (by positivity) hxr).ne'
    rw [show ((x : ℝ) + y) / (2 * ((x : ℝ) + 1)) =
        ((x : ℝ) + y) / x / (2 * (((x : ℝ) + 1) / x)) by field_simp,
      Real.log_div h0 (mul_ne_zero two_ne_zero h1), Real.log_mul two_ne_zero h1]
    simp only [hg]
    ring
  have htg : Summable (fun y => tiltWeight x h y * g y) := by
    refine (hSlog.add (hS.mul_left (Real.log 2))).congr fun y => ?_
    rw [e2]; ring
  set T := ∑' y, tiltWeight x h y with hTdef
  set G := ∑' y, tiltWeight x h y * g y with hGdef
  have hT : 0 < T := by
    refine hS.tsum_pos ht0 0 ?_
    simp only [tiltWeight, pow_zero, mul_one]
    rw [offspring, ite_eq_right (by omega), add_zero, Nat.choose_zero_right, Nat.cast_one]
    positivity
  have hG : (Real.log 2 - C * (1 / (h : ℝ) + 1 / (x : ℝ))) * T ≤ G := by
    have : ∑' y : ℕ, tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x)) =
        G - Real.log 2 * T := by
      rw [hGdef, hTdef, ← tsum_mul_left, ← Summable.tsum_sub htg (hS.mul_left _)]
      refine tsum_congr fun y => ?_
      rw [e2]; ring
    rw [this] at hlow
    linarith
  have hfib := summable_fib k s j x
  set M := ∑' X, fib k s j x X with hMdef
  set H := ∑' X : Fin (s + 1) → ℕ, fib k s j x X * g (pathVal X n) with hHdef
  have M0 : 0 ≤ M := tsum_nonneg (fib_nonneg k s j x)
  have H0 : 0 ≤ H := tsum_nonneg fun X => mul_nonneg (fib_nonneg k s j x X) (hg0 _)
  have hH : (Real.log 2 - C * (1 / (h : ℝ) + 1 / (x : ℝ))) * M ≤ H := by
    have hd := hdom _ hgm
    rw [nbrMass_eq, nbrMass_eq] at hd
    simp only [mul_one] at hd
    have a1 : ∑' X, ENNReal.ofReal (fib k s j x X) = ENNReal.ofReal M :=
      (ENNReal.ofReal_tsum_of_nonneg (fib_nonneg k s j x) hfib).symm
    have a2 : ∑' y, ENNReal.ofReal (tiltWeight x h y) * ENNReal.ofReal (g y) =
        ENNReal.ofReal G := by
      rw [hGdef, ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (ht0 y) (hg0 y)) htg]
      exact tsum_congr fun y => (ENNReal.ofReal_mul (ht0 y)).symm
    have a3 : ∑' X : Fin (s + 1) → ℕ,
        ENNReal.ofReal (fib k s j x X) * ENNReal.ofReal (g (pathVal X n)) =
          ENNReal.ofReal H := by
      rw [hHdef, ENNReal.ofReal_tsum_of_nonneg
        (fun X => mul_nonneg (fib_nonneg k s j x X) (hg0 _)) hsum]
      exact tsum_congr fun X => (ENNReal.ofReal_mul (fib_nonneg k s j x X)).symm
    have a4 : ∑' y, ENNReal.ofReal (tiltWeight x h y) = ENNReal.ofReal T :=
      (ENNReal.ofReal_tsum_of_nonneg ht0 hS).symm
    rw [a1, a2, a3, a4, ← ENNReal.ofReal_mul M0, ← ENNReal.ofReal_mul H0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg H0 hT.le)] at hd
    refine le_of_mul_le_mul_right ?_ hT
    have := (mul_le_mul_of_nonneg_left hG M0).trans hd
    linarith
  have E2 : ∑' X : Fin (s + 1) → ℕ,
      fib k s j x X * Real.log (((x : ℝ) + pathVal X n) / (2 * x)) = H - Real.log 2 * M := by
    rw [hHdef, hMdef, ← tsum_mul_left, ← Summable.tsum_sub hsum (hfib.mul_left _)]
    refine tsum_congr fun X => ?_
    rw [e2]; ring
  have E3 : ∑' X : Fin (s + 1) → ℕ,
      fib k s j x X * Real.log (((x : ℝ) + pathVal X n) / (2 * ((x : ℝ) + 1))) =
        H - (Real.log 2 + Real.log (((x : ℝ) + 1) / x)) * M := by
    rw [hHdef, hMdef, ← tsum_mul_left, ← Summable.tsum_sub hsum (hfib.mul_left _)]
    refine tsum_congr fun X => ?_
    rw [e3]; ring
  have hL : Real.log (((x : ℝ) + 1) / x) ≤ 1 / (x : ℝ) := by
    refine (Real.log_le_sub_one_of_pos (div_pos (by positivity) hxr)).trans (le_of_eq ?_)
    field_simp
    ring
  have hLM := mul_le_mul_of_nonneg_right hL M0
  have hh0 : (0 : ℝ) ≤ 1 / (h : ℝ) * M := mul_nonneg (by positivity) M0
  have hx0 : (0 : ℝ) ≤ 1 / (x : ℝ) * M := mul_nonneg (by positivity) M0
  rw [E2, E3]
  constructor
  · linarith
  · linarith

end TiltLog

end ArwPaired
