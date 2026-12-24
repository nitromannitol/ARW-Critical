/-
For the branching process of crossing numbers started at `t ≥ 1`, extinction at time `s ≥ 1`
together with any prescribed parities of the states before `s` has probability at most `2^(1-s)`.

Induction on `s`: the first step is split off, and the next state is positive with a prescribed
parity with probability at most `1/2`.
-/
import PairedD1.Parity.Departures
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory
open scoped ENNReal NNReal
namespace ArwPaired
open Parity

/-- The generating function of the transition numbers from a positive state. -/
private lemma hasSum_offspring (t : ℕ) (ht : 1 ≤ t) (w : ℝ) (hw : |w| ≤ 1) :
    HasSum (fun y : ℕ => (offspring t y : ℝ) * w ^ y) ((1 / (2 - w)) ^ t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k (r := w / 2) (by
    rw [Real.norm_eq_abs, abs_div, abs_two]; linarith)
  have h2 := h.mul_left ((1 / 2 : ℝ) ^ (k + 1))
  convert h2 using 1
  · funext y
    have hc : (k + 1 + y - 1).choose y = (y + k).choose k := by
      rw [show k + 1 + y - 1 = y + k by omega, Nat.choose_symm_add]
    simp only [offspring, Nat.succ_ne_zero, ite_false, hc]
    push_cast
    rw [pow_add, div_pow, div_pow, one_pow]
    ring
  · have e : (1 : ℝ) / (2 - w) = 1 / 2 * (1 / (1 - w / 2)) := by
      rw [one_div_mul_one_div]
      congr 1
      ring
    rw [e, mul_pow, one_div_pow (1 - w / 2)]

/-- The next state is positive and has a prescribed parity with probability at most `1/2`. -/
private lemma mass_parity_le (t : ℕ) (ht : 1 ≤ t) (p : ZMod 2) :
    ∑' y : ℕ, (if y ≠ 0 ∧ (y : ZMod 2) = p then (offspring t y : ℝ≥0∞) else 0)
      ≤ ENNReal.ofReal 2⁻¹ := by
  set q : ℕ → ℝ := fun y => if y ≠ 0 ∧ (y : ZMod 2) = p then (offspring t y : ℝ) else 0
    with hq
  have h1 : HasSum (fun y : ℕ => (offspring t y : ℝ)) 1 := by
    have h := hasSum_offspring t ht 1 (by simp)
    norm_num at h
    exact h
  have h2 : HasSum (fun y : ℕ => (offspring t y : ℝ) * (-1) ^ y) ((1 / 3) ^ t) := by
    have h := hasSum_offspring t ht (-1) (by simp)
    rwa [show (1 : ℝ) / (2 - -1) = 1 / 3 by norm_num] at h
  have h0 : (offspring t 0 : ℝ) = (1 / 2) ^ t := by
    have : t ≠ 0 := by omega
    simp [offspring, this]
  have hcast : ∀ y : ℕ, (y : ZMod 2) = if Even y then 0 else 1 := by
    intro y
    split_ifs with h
    · exact ZMod.natCast_eq_zero_iff_even.2 h
    · exact ZMod.natCast_eq_one_iff_odd.2 (Nat.not_even_iff_odd.1 h)
  have h01 : ∀ p : ZMod 2, p = 0 ∨ p = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h3 : (1 / 3 : ℝ) ^ t ≤ (1 / 2) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hhalf : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  have h3' : (0 : ℝ) ≤ (1 / 3) ^ t := by positivity
  obtain ⟨v, hv, hle⟩ : ∃ v, HasSum q v ∧ v ≤ 2⁻¹ := by
    rcases h01 p with rfl | rfl
    · refine ⟨(1 + (1 / 3) ^ t) / 2 - (1 / 2) ^ t, ?_, by linarith⟩
      have h := ((h1.add h2).div_const 2).sub (hasSum_ite_eq (0 : ℕ) ((1 / 2 : ℝ) ^ t))
      refine h.congr_fun fun y => ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hq, h0]
      · rcases Nat.even_or_odd y with he | ho
        · simp [hq, hy, hcast y, he, he.neg_one_pow]
        · simp [hq, hy, hcast y, Nat.not_even_iff_odd.2 ho, ho.neg_one_pow, h10]
    · refine ⟨(1 - (1 / 3) ^ t) / 2, ?_, by linarith⟩
      have h := (h1.sub h2).div_const 2
      refine h.congr_fun fun y => ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hq]
      · rcases Nat.even_or_odd y with he | ho
        · simp [hq, hcast y, he, he.neg_one_pow, h10.symm]
        · simp [hq, hy, hcast y, Nat.not_even_iff_odd.2 ho, ho.neg_one_pow]
  have hq0 : ∀ y, 0 ≤ q y := by
    intro y
    simp only [hq]
    split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  have he : (fun y : ℕ => if y ≠ 0 ∧ (y : ZMod 2) = p then (offspring t y : ℝ≥0∞) else 0)
      = fun y => ENNReal.ofReal (q y) := by
    funext y
    simp only [hq]
    split_ifs <;> simp
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg hq0 hv.summable, hv.tsum_eq]
  exact ENNReal.ofReal_le_ofReal hle

/-- Splitting off the first step. -/
private lemma prescribedMass_succ (t s : ℕ) (ht : 1 ≤ t) (hs : 1 ≤ s) (f : ℕ → ZMod 2) :
    prescribedMass t (s + 1) f = ∑' y : ℕ, (if y ≠ 0 ∧ (y : ZMod 2) = f 1 then
      (offspring t y : ℝ≥0∞) * prescribedMass y s (fun j => f (j + 1)) else 0) := by
  classical
  have ht0 : t ≠ 0 := by omega
  have hpos : ∀ (Y : Fin (s + 1) → ℕ) (y : ℕ), ExtinctAt y s Y → y ≠ 0 := by
    intro Y y h hy
    have h' := (h.2 0).1 (h.1.trans hy)
    rw [Fin.ext_iff, Fin.val_last, Fin.val_zero] at h'
    omega
  have key : ∀ (a : ℕ) (Y : Fin (s + 1) → ℕ),
      (ExtinctAt t (s + 1) (Fin.cons a Y) ∧ HasParities (s + 1) f (Fin.cons a Y)) ↔
        a = t ∧ (Y 0 : ZMod 2) = f 1 ∧
          (ExtinctAt (Y 0) s Y ∧ HasParities s (fun j => f (j + 1)) Y) := by
    intro a Y
    constructor
    · rintro ⟨⟨h0, hz⟩, hp⟩
      rw [Fin.cons_zero] at h0
      refine ⟨h0, ?_, ⟨rfl, fun i => ?_⟩, fun j hj hjs => ?_⟩
      · have := hp (Fin.succ 0) (by simp) (by simp; omega)
        simpa using this
      · have := hz i.succ
        rwa [Fin.cons_succ, Fin.succ_eq_last_succ] at this
      · have := hp j.succ (by simp) (by simpa using hjs)
        simpa using this
    · rintro ⟨ha, h1, ⟨-, hz⟩, hp⟩
      refine ⟨⟨by rw [Fin.cons_zero, ha], fun j => ?_⟩, fun j => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) j
        · rw [Fin.cons_zero, Fin.ext_iff, Fin.val_last, Fin.val_zero]
          omega
        · rw [Fin.cons_succ, Fin.succ_eq_last_succ]
          exact hz i
      · refine Fin.cases ?_ (fun i => ?_) j
        · intro h
          simp at h
        · intro _ hjs
          rw [Fin.cons_succ, Fin.val_succ]
          rw [Fin.val_succ] at hjs
          rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
          · have : i = 0 := Fin.ext hi
            subst this
            simpa using h1
          · exact hp i hi (by omega)
  have hw : ∀ (a : ℕ) (Y : Fin (s + 1) → ℕ), (pathWeight (s + 1) (Fin.cons a Y) : ℝ≥0∞)
      = (offspring a (Y 0) : ℝ≥0∞) * (pathWeight s Y : ℝ≥0∞) := by
    intro a Y
    rw [← ENNReal.coe_mul]
    congr 1
    unfold pathWeight
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  have hR : ∀ y : ℕ, (if y ≠ 0 ∧ (y : ZMod 2) = f 1 then
        (offspring t y : ℝ≥0∞) * prescribedMass y s (fun j => f (j + 1)) else 0)
      = ∑' Y : Fin (s + 1) → ℕ, if (y ≠ 0 ∧ (y : ZMod 2) = f 1) ∧
          (ExtinctAt y s Y ∧ HasParities s (fun j => f (j + 1)) Y)
        then (offspring t y : ℝ≥0∞) * (pathWeight s Y : ℝ≥0∞) else 0 := by
    intro y
    by_cases h : y ≠ 0 ∧ (y : ZMod 2) = f 1
    · rw [ite_eq_left h]
      unfold prescribedMass
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun Y => ?_
      by_cases hQ : ExtinctAt y s Y ∧ HasParities s (fun j => f (j + 1)) Y
      · rw [ite_eq_left hQ, ite_eq_left ⟨h, hQ⟩]
      · rw [ite_eq_right hQ, ite_eq_right (fun h' => hQ h'.2), mul_zero]
    · rw [ite_eq_right h]
      exact (ENNReal.tsum_eq_zero.2 fun Y => ite_eq_right fun h' => h h'.1).symm
  rw [tsum_congr hR, ENNReal.tsum_comm]
  unfold prescribedMass
  have hsplit : ∀ g : (Fin (s + 2) → ℕ) → ℝ≥0∞, ∑' X, g X = ∑' a, ∑' Y, g (Fin.cons a Y) := by
    intro g
    rw [← (Fin.consEquiv fun _ : Fin (s + 2) => ℕ).tsum_eq, ENNReal.tsum_prod']
    rfl
  rw [hsplit, ENNReal.tsum_comm]
  refine tsum_congr fun Y => ?_
  rw [tsum_eq_single t (fun a ha => ite_eq_right fun h => ha ((key a Y).1 h).1),
    tsum_eq_single (Y 0) (fun y hy => ite_eq_right fun h => hy h.2.1.1.symm)]
  by_cases h : (Y 0 : ZMod 2) = f 1 ∧
      (ExtinctAt (Y 0) s Y ∧ HasParities s (fun j => f (j + 1)) Y)
  · rw [ite_eq_left ((key t Y).2 ⟨rfl, h⟩), ite_eq_left ⟨⟨hpos Y _ h.2.1, h.1⟩, h.2⟩, hw]
  · rw [ite_eq_right (fun h' => h ((key t Y).1 h').2), ite_eq_right (fun h' => h ⟨h'.1.2, h'.2⟩)]

/-- Upper bound on the probability of prescribed parities up to extinction. -/
theorem ParityUpper_holds : ParityUpper := by
  classical
  intro t s ht hs
  revert t ht
  induction s, hs using Nat.le_induction with
  | base =>
    intro t ht f
    have hle : offspring t 0 ≤ 1 := by
      have : t ≠ 0 := by omega
      simp only [offspring, this, ite_false, Nat.choose_zero_right, Nat.cast_one, add_zero,
        one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hw : pathWeight 1 ![t, 0] = offspring t 0 := by simp [pathWeight]
    unfold prescribedMass
    rw [tsum_eq_single ![t, 0]]
    · rw [show (2 : ℝ) ^ (1 - ((1 : ℕ) : ℤ)) = 1 by simp, ENNReal.ofReal_one]
      split_ifs
      · rw [hw]
        exact_mod_cast hle
      · exact zero_le
    · intro X hX
      refine ite_eq_right fun h => hX ?_
      have hX1 : X 1 = 0 := (h.1.2 1).2 rfl
      funext i
      fin_cases i
      · exact h.1.1
      · exact hX1
  | succ s hs ih =>
    intro t ht f
    rw [prescribedMass_succ t s ht hs]
    have e : (2 : ℝ) ^ (1 - ((s + 1 : ℕ) : ℤ)) = 2⁻¹ * 2 ^ (1 - (s : ℤ)) := by
      rw [show 1 - ((s + 1 : ℕ) : ℤ) = -1 + (1 - (s : ℤ)) by push_cast; ring,
        zpow_add₀ two_ne_zero, zpow_neg_one]
    calc ∑' y : ℕ, (if y ≠ 0 ∧ (y : ZMod 2) = f 1 then
          (offspring t y : ℝ≥0∞) * prescribedMass y s (fun j => f (j + 1)) else 0)
        ≤ ∑' y : ℕ, (if y ≠ 0 ∧ (y : ZMod 2) = f 1 then (offspring t y : ℝ≥0∞) else 0)
            * ENNReal.ofReal ((2 : ℝ) ^ (1 - (s : ℤ))) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          split_ifs with h
          · exact mul_le_mul' le_rfl (ih y (Nat.one_le_iff_ne_zero.2 h.1) _)
          · exact zero_le
      _ ≤ ENNReal.ofReal 2⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (1 - (s : ℤ))) := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul' (mass_parity_le t ht (f 1)) le_rfl
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 - ((s + 1 : ℕ) : ℤ))) := by
          rw [e, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]

end ArwPaired
